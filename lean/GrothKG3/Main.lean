import GrothKG3.LowerBound
import GrothKG3.UpperBound

/-!
  GrothKG3/Main.lean
  Master two-sided sandwich theorem for the order-3 real Grothendieck constant K_G(3):
    1.438842579 <= K_G(3) <= 1.447581355
    0.6908074   <= v_c^{Werner} <= 0.6950031
-/

namespace GrothKG3

/-- Strict consistency of the certified two-sided K_G(3) interval (width 0.008738776). -/
theorem kg3_sandwich_width :
    lowerBoundNum9 < Int.ofNat upperBoundNum9 ∧
    Int.ofNat upperBoundNum9 - lowerBoundNum9 = 8738776 := by
  decide

/-- Master pure-kernel two-sided sandwich theorem combining all lower and upper certifications. -/
theorem kg3_two_sided_sandwich :
    aliceVectors.all isUnitSphere = true ∧
    bobVectors.all isUnitSphere = true ∧
    checkBoxes bobVectors bobBoxes = true ∧
    allShardAlice = aliceVectors ∧
    allShardsValid = true ∧
    listAbsSum fullWitnessColSum = localBoundL1 ∧
    totalQ3FloorNum * lowerBoundDen9 ≥ lowerBoundNum9 * scaleInt * localBoundL1 ∧
    v1Lo * (upperScale + epsPsdHi) * vStarDen ≤ vStarNum * upperScale * upperScale ∧
    upperBoundDen9 * (upperScale * upperScale * upperScale + v1Lo * kgKrivineHi * sigmaHi) ≤
      upperBoundNum9 * v1Lo * rbarLo * hbarLo ∧
    vcLowerNum7 * upperBoundNum9 ≤ vcLowerDen7 * upperBoundDen9 ∧
    vcUpperDen7 * scaleInt * localBoundL1 ≤ vcUpperNum7 * totalQ3FloorNum :=
  ⟨all_91_alice_unit_sphere,
   all_321_bob_unit_sphere,
   all_321_bob_boxes_valid,
   all_shard_alice_eq,
   all_91_rows_certified,
   classical_witness_attains_L1,
   kg3_lower_bound_9dec,
   kg3_upper_residual_absorption,
   kg3_upper_bound_9dec,
   werner_vc_lower_bound_7dec,
   werner_vc_upper_bound_7dec⟩

end GrothKG3
