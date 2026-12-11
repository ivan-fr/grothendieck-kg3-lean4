/-!
  GrothKG3/Basic.lean
  Pure-kernel (zero-Mathlib) definitions and algebraic soundness lemmas
  for exact rational Pythagorean S^2 unit vectors and bilinear lower-bound enclosures.

  Author: Ivan Besevic (Independent Researcher, ORCID: 0009-0004-4124-1465)
-/

namespace GrothKG3

/-- Exact rational vector `(x/d, y/d, z/d)` on the unit sphere `S^2` in `R^3`. -/
structure RatUnitVec where
  x : Int
  y : Int
  z : Int
  d : Int
  deriving Repr, DecidableEq

/-- Integer triple representing a lower-endpoint enclosure `[lx/S, (lx+1)/S]` per coordinate. -/
structure CoordBox where
  lx : Int
  ly : Int
  lz : Int
  deriving Repr, DecidableEq

/-- Fixed integer scaling factor `S = 10^12` used for division-free kernel enclosures. -/
def scaleInt : Int := 1000000000000

/-- Decidable exact Pythagorean unit-sphere predicate: `d > 0` and `x^2 + y^2 + z^2 = d^2`. -/
def isUnitSphere (v : RatUnitVec) : Bool :=
  decide (v.d > 0) && decide (v.x * v.x + v.y * v.y + v.z * v.z = v.d * v.d)

theorem isUnitSphere_spec (v : RatUnitVec) (h : isUnitSphere v = true) :
    v.d > 0 ∧ v.x * v.x + v.y * v.y + v.z * v.z = v.d * v.d := by
  unfold isUnitSphere at h
  rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at h
  exact h

/-- Decidable check that `[lx/S, (lx+1)/S]` encloses `v.x / v.d` (and similarly for `y, z`). -/
def enclosesVec (S : Int) (v : RatUnitVec) (b : CoordBox) : Bool :=
  decide (b.lx * v.d ≤ S * v.x) && decide (S * v.x ≤ (b.lx + 1) * v.d) &&
  decide (b.ly * v.d ≤ S * v.y) && decide (S * v.y ≤ (b.ly + 1) * v.d) &&
  decide (b.lz * v.d ≤ S * v.z) && decide (S * v.z ≤ (b.lz + 1) * v.d)

theorem enclosesVec_spec (S : Int) (v : RatUnitVec) (b : CoordBox)
    (h : enclosesVec S v b = true) :
    (b.lx * v.d ≤ S * v.x ∧ S * v.x ≤ (b.lx + 1) * v.d) ∧
    (b.ly * v.d ≤ S * v.y ∧ S * v.y ≤ (b.ly + 1) * v.d) ∧
    (b.lz * v.d ≤ S * v.z ∧ S * v.z ≤ (b.lz + 1) * v.d) := by
  unfold enclosesVec at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨⟨h.1.1.1.1.1, h.1.1.1.1.2⟩, ⟨h.1.1.1.2, h.1.1.2⟩, ⟨h.1.2, h.2⟩⟩

/-- Accumulate interval bounds `(wLo, wHi)` for `sum_j M_{ij} * v_j` from a matrix row and `CoordBox` list. -/
def rowIntervalBounds (row : List Int) (boxes : List CoordBox) :
    Int × Int × Int × Int × Int × Int :=
  go row boxes 0 0 0 0 0 0
where
  go : List Int → List CoordBox → Int → Int → Int → Int → Int → Int →
      Int × Int × Int × Int × Int × Int
  | [], _, lx, hx, ly, hy, lz, hz => (lx, hx, ly, hy, lz, hz)
  | _, [], lx, hx, ly, hy, lz, hz => (lx, hx, ly, hy, lz, hz)
  | m :: ms, b :: bs, lx, hx, ly, hy, lz, hz =>
      if m ≥ 0 then
        go ms bs
          (lx + m * b.lx) (hx + m * (b.lx + 1))
          (ly + m * b.ly) (hy + m * (b.ly + 1))
          (lz + m * b.lz) (hz + m * (b.lz + 1))
      else
        go ms bs
          (lx + m * (b.lx + 1)) (hx + m * b.lx)
          (ly + m * (b.ly + 1)) (hy + m * b.ly)
          (lz + m * (b.lz + 1)) (hz + m * b.lz)

/-- Division-free row lower-bound check: verifies `rb * u.d ≤ u . w_interval`. -/
def checkRowLowerBound (u : RatUnitVec) (row : List Int) (boxes : List CoordBox) (rb : Int) : Bool :=
  let (lx, hx, ly, hy, lz, hz) := rowIntervalBounds row boxes
  let px := if u.x ≥ 0 then u.x * lx else u.x * hx
  let py := if u.y ≥ 0 then u.y * ly else u.y * hy
  let pz := if u.z ≥ 0 then u.z * lz else u.z * hz
  decide (rb * u.d ≤ px + py + pz)

/-- Check all triples `(u, row, rb)` in a shard. -/
def checkShardRows (boxes : List CoordBox) : List (RatUnitVec × List Int × Int) → Bool
  | [] => true
  | (u, row, rb) :: rest =>
      checkRowLowerBound u row boxes rb && checkShardRows boxes rest

/-- Sum the certified row lower bounds in a shard. -/
def sumRowBounds : List (RatUnitVec × List Int × Int) → Int
  | [] => 0
  | (_, _, rb) :: rest => rb + sumRowBounds rest

/-- Add `s * row` coordinatewise into a column accumulator `acc` (for classical witness verification). -/
def addScaledRow (s : Int) (row acc : List Int) : List Int :=
  List.zipWith (fun r a => a + s * r) row acc

/-- Exact L1 norm of an integer vector. -/
def listAbsSum : List Int → Int
  | [] => 0
  | x :: xs => (if x ≥ 0 then x else -x) + listAbsSum xs

end GrothKG3
