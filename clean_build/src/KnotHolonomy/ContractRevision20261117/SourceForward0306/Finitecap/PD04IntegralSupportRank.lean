import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD04AllPointSupportRestriction
noncomputable section
set_option autoImplicit false
open Metric Set Function CategoryTheory DifferentialGeometry.Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD04
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {K : Set E}
#check integralRelativeConnectingEquivOfContractible
def integralSupportSphere (j : ℕ) (h0 : (0:E) ∈ K) (hs : StarConvex ℝ 0 K) (hc : IsCompact K) :
    (integralRelativeHomology (j+2) Kᶜ) ≃ₗ[ℤ] integralSingularHomology (j+1) (sphere (0:E) 1) :=
  ((integralBoundedStarConvexLocalHomologyIso (j+2) h0 hs hc.isBounded).toLinearEquiv.trans
    (integralRelativeConnectingEquivOfContractible (j+1) (by omega) ({(0:E)}ᶜ))).trans (integralPuncturedSpaceSphereHomologyEquiv E (j+1))
def integralSupportTopRank (j : ℕ) (rank : Module.finrank ℝ E = j+2) (h0 : (0:E) ∈ K)
    (hs : StarConvex ℝ 0 K) (hc : IsCompact K) : (integralRelativeHomology (j+2) Kᶜ) ≃ₗ[ℤ] ℤ :=
  (integralSupportSphere j h0 hs hc).trans (integralSphereTopHomologyEquiv j E rank)
theorem integralSupportAboveRank (j k : ℕ) (rank : Module.finrank ℝ E = j+2) (above : j+2 < k)
    (h0 : (0:E) ∈ K) (hs : StarConvex ℝ 0 K) (hc : IsCompact K) :
    Subsingleton (integralRelativeHomology k Kᶜ) := by
  obtain ⟨m,rfl⟩ : ∃ m,k=m+2 := ⟨k-2,by omega⟩
  haveI := integralSphereHomology_subsingleton (j+1) (m+1) E rank (by omega) (by omega)
  exact (integralSupportSphere m h0 hs hc).injective.subsingleton
#print axioms integralSupportTopRank
#print axioms integralSupportAboveRank
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD04
