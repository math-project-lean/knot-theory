import DifferentialGeometry.External.CanonicalTopology.Topology.Homology.LocalLinearMaps
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSectionVars false
open Set Function CategoryTheory DifferentialGeometry.Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD05
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
theorem linearPreservesPuncture (A : E ≃L[ℝ] E) : MapsTo A ({(0:E)}ᶜ) ({(0:E)}ᶜ) :=
  fun _ hx h => hx (A.injective (h.trans (A.map_zero).symm))
theorem positive_linear_local_degree (A : E ≃L[ℝ] E) (hA : 0 < LinearMap.det A.toLinearMap)
    (d : ℕ) (hd : Module.finrank ℝ E = d) :
    integralRelativeHomologyMap d (A : C(E,E)) (linearPreservesPuncture A) = LinearMap.id := by
  have h := integralRelativeHomologyMap_linearEquiv_eq_det_sign A
  rw [hd,sign_pos hA] at h
  simpa using h
#print axioms positive_linear_local_degree
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD05
