import KnotHolonomy.ProofExecution20261113.OriginalASDReferenceHasItsActualPerturbedEndRestrictions
import KnotHolonomy.ProofExecution20261113.NativeBoundaryNormalFormDescentAndHessian
import KnotHolonomy.ProofExecution20261113.OriginalASDDiagonalBoundaryHasItsActualMeridionalCartanInvariants
import KnotHolonomy.ProofExecution20261113.OriginalCompactInteriorHolonomyNativeSupport

noncomputable section
open Set Function Filter Topology Manifold MeasureTheory Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement KnotHolonomy.Dots.Development KnotHolonomy.Dots.Development.GaugeGeometry KnotHolonomy.Dots.Development.ManifoldConnections KnotHolonomy.Dots.Development.ReferenceConnection KnotHolonomy.Dots.Development.SingularAnalysis KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone KnotHolonomy.Dots.Development.FixedConeBridge KnotHolonomy.Dots.Development.FixedConeFamilyBridge KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Family.KnotTubeMap KnotHolonomy.Family.KnotTubularNeighborhood KnotHolonomy.Dots.Development.SphereIntegration KnotHolonomy.Dots.Development.SingularAnalysis.NormalCone KnotHolonomy.Unknotting.DiagramEquivalence KnotHolonomy.FullContracts20261013
open scoped Manifold ContDiff InnerProductSpace Matrix Matrix.Norms.Elementwise BigOperators Topology
open KnotHolonomy.Dots.Development.FlatCorrespondence
open KnotHolonomy.Dots.Development.RepresentationDeformation
open KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Family.KnotBoundaryTorus
open KnotHolonomy.Family
open KnotHolonomy.Dots.Development.SmoothTorusDescent
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 16500000
set_option maxRecDepth 14000
open KnotHolonomy.Dots.Development.BoundaryTransport (planeToTorus)
open KnotHolonomy.Analysis.SU2BoundaryAngular (transportPhase boundaryTransportMatrix)
open KnotHolonomy.Dots.Development.SingularAnalysis.CompatibleCover

open KnotHolonomy.Dots.Development.BoundaryTransport
attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology
open KnotHolonomy.FullContracts20261013.BoundaryFloerGauge
open KnotHolonomy.ProofExecution20261113.B2853CompactTupleTransport
open scoped Classical
open KnotHolonomy.Dots.Development.HolonomyPerturbation
open scoped unitInterval
open KnotHolonomy.FullContracts20261013.FloerPerturbations
open KnotHolonomy.FullContracts20261013.CobordismPerturbations
open KnotHolonomy.Dots.Development.GaugeGeometry
open scoped ENNReal NNReal ComplexConjugate
open KnotHolonomy.ProofContracts20261013.ModuliSmoothComplement (act)
open KnotHolonomy.Dots.Development.SingularAnalysis.SU2HilbertTrace
open KnotHolonomy.Geometry

namespace KnotHolonomy.ProofExecution20261113.OriginalCyclicMeridionalCocyclesAreActualCoboundaries

universe u

theorem a_cocycle_on_the_group_generated_by_the_actual_meridian_is_a_coboundary_if_its_meridional_value_is_exact :
  ∀ (G : Type) [Group G] (ρ : G →* SU2) (m : G),
    (∀ g : G, ∃ k : ℤ, g = m ^ k) →
    ∀ z : groupCohomology.cocycles₁ (adjointRep ρ), z ∈ meridionalCocycles ρ m →
      (∃ X : su2, z = coboundaryCocycle ρ X) ∧ groupCohomology.H1π (adjointRep ρ) z = 0 := by
  intro G _ ρ m hgen z hz
  obtain ⟨X, hX⟩ := (mem_meridionalCocycles ρ m z).mp hz
  have hval : z m = coboundaryCocycle ρ X m :=
    hX.symm.trans (coboundaryCocycle_apply ρ X m).symm
  have hmeridian : cocycleLift ρ z m = cocycleLift ρ (coboundaryCocycle ρ X) m := by
    apply SemidirectProduct.ext
    · change Multiplicative.ofAdd (z m) = Multiplicative.ofAdd (coboundaryCocycle ρ X m)
      rw [hval]
    · rfl
  have hzX : z = coboundaryCocycle ρ X := by
    apply cocycleLift_injective ρ
    apply MonoidHom.ext
    intro g
    obtain ⟨k, rfl⟩ := hgen g
    simp only [map_zpow, hmeridian]
  refine ⟨⟨X, hzX⟩, ?_⟩
  rw [hzX]
  exact coboundaryCocycle_H1_zero ρ X

end KnotHolonomy.ProofExecution20261113.OriginalCyclicMeridionalCocyclesAreActualCoboundaries
