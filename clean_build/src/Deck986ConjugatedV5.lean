import Deck986DetV6
noncomputable section
set_option autoImplicit false
open scoped Topology ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.Reentry986
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open GG06.Rescue809 GG02.Reentry983
/-- The original registered deck has determinant one after the actual tangent-gauge conjugation.
No commutation between the gauge and the deck is assumed. -/
theorem retained986_normalized_deck_det (n:ℕ) (k:ZMod n) (a:ℝ) (z:Model 4):
    (fderiv ℝ (fun v=>retained950NativeGauge a
      (retained949Deck n k ((retained950NativeGauge a).symm v)))
      (retained950NativeGauge a z)).det=1 := by
  rw [native950_frame_conjugate_det (retained950NativeGauge a) (retained949Deck n k) z
    (retained949Deck n k).differentiableAt]
  rw [(retained949Deck n k).hasFDerivAt.fderiv]
  exact retained986_deck_det n k
#print axioms retained986_normalized_deck_det
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.Reentry986
