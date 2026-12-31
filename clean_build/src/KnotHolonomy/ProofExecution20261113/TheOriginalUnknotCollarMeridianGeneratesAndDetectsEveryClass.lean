import KnotHolonomy.ProofExecution20261113.PositiveGeneratorWhiskeringAcrossTheActualChoiceOfBasepoint
import KnotHolonomy.ProofExecution20261113.OriginalASDReferenceHasItsActualPerturbedEndRestrictions
import KnotHolonomy.ProofExecution20261113.NativeBoundaryNormalFormDescentAndHessian
import KnotHolonomy.ProofExecution20261113.OriginalASDDiagonalBoundaryHasItsActualMeridionalCartanInvariants
import KnotHolonomy.ProofExecution20261113.OriginalCompactInteriorHolonomyNativeSupport
import KnotHolonomy.ProofExecution20261113.OriginalIncomingUnknotComplementHasItsLiteralDiskAndPositiveCircle
import KnotHolonomy.ProofExecution20261113.S3ActualIncomingUnknotComplexCoordinate
import KnotHolonomy.ProofExecution20261113.S3OriginalIncomingMeridionalHessianSupply
import KnotHolonomy.ProofExecution20261113.OriginalIncomingPositiveMeridianGeneratesTheActualComplementGroup
import KnotHolonomy.ProofExecution20261113.OriginalCyclicMeridionalCocyclesAreActualCoboundaries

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
open KnotHolonomy.ProofExecution20261113.S3ActualIncomingUnknotComplexCoordinate
open KnotHolonomy.ProofExecution20261113.PositiveGeneratorWhiskeringAcrossTheActualChoiceOfBasepoint
open KnotHolonomy.ProofExecution20261113.OriginalIncomingUnknotComplementHasItsLiteralDiskAndPositiveCircle
open KnotHolonomy.ProofExecution20261113.OriginalIncomingPositiveMeridianGeneratesTheActualComplementGroup
open KnotHolonomy.ProofExecution20261113.OriginalCyclicMeridionalCocyclesAreActualCoboundaries

namespace KnotHolonomy.ProofExecution20261113.TheOriginalUnknotCollarMeridianGeneratesAndDetectsEveryClass

universe u

theorem the_original_collar_meridian_generates_the_unknot_group_and_detects_every_cocycle :
  let K : Representative := unknotRepresentative
    ∀ (b : Complement K) (paths : (x : Complement K) → Path.Homotopic.Quotient b x),
      let m := collarBasedPositiveMeridian K b paths
      (∀ g : FundamentalGroup (Complement K) b, ∃ k : ℤ, g = m ^ k) ∧
      ∀ (ρ : FundamentalGroup (Complement K) b →* SU2)
          (z : groupCohomology.cocycles₁ (adjointRep ρ)),
        z ∈ meridionalCocycles ρ m →
        (∃ X : su2, z = coboundaryCocycle ρ X) ∧
        groupCohomology.H1π (adjointRep ρ) z = 0 ∧
        ∀ γ : FundamentalGroup (Complement K) b, z ∈ meridionalCocycles ρ γ := by
  dsimp only
  intro b paths
  let K : Representative := unknotRepresentative
  let r := collarBaseRadius K
  have hr : 0 < r := collarBaseRadius_pos K
  have hrR : r < tubeRadius K := collarBaseRadius_lt_tube K
  let γ := positiveNormalMeridianLoop K r hr hrR 1
  let η := collarPositiveMeridian K
  have hpoint (t : unitInterval) : γ t = η t := by
    apply Subtype.ext
    exact (positiveNormalMeridianLoop_actual K r hr hrR 1 t).trans
      (collarPositiveMeridian_actual K t).symm
  obtain ⟨e, _, hpowers, _⟩ :=
    the_actual_positive_meridian_generates_the_incoming_group_and_controls_all_intertwiners.{0}
      r hr hrR 1
  let m := collarBasedPositiveMeridian K b paths
  have hgen : ∀ g : FundamentalGroup (Complement K) b, ∃ k : ℤ, g = m ^ k :=
    changing_basepoint_and_casting_the_loop_preserves_positive_integral_generation
      (Complement K) b (meridianCurve K r hr hrR 1 0) (collarComplementCover K 0)
      (paths (collarComplementCover K 0)) γ η hpoint
      (fun g => ⟨Multiplicative.toAdd (e g), hpowers g⟩)
  refine ⟨hgen, ?_⟩
  intro ρ z hz
  obtain ⟨hcob, hclass⟩ :=
    a_cocycle_on_the_group_generated_by_the_actual_meridian_is_a_coboundary_if_its_meridional_value_is_exact
      (FundamentalGroup (Complement K) b) ρ m hgen z hz
  refine ⟨hcob, hclass, ?_⟩
  obtain ⟨X, hX⟩ := hcob
  intro δ
  rw [hX]
  exact coboundaryCocycle_mem_meridional ρ δ X

end KnotHolonomy.ProofExecution20261113.TheOriginalUnknotCollarMeridianGeneratesAndDetectsEveryClass
