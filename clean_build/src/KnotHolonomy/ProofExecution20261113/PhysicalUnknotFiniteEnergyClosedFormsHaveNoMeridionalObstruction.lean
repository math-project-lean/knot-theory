import KnotHolonomy.ProofExecution20261113.TheOriginalConeL2ReadingHasTheExactNativeMeridionalConstraint
import KnotHolonomy.ProofExecution20261113.OriginalASDReferenceHasItsActualPerturbedEndRestrictions
import KnotHolonomy.ProofExecution20261113.NativeBoundaryNormalFormDescentAndHessian
import KnotHolonomy.ProofExecution20261113.OriginalASDDiagonalBoundaryHasItsActualMeridionalCartanInvariants
import KnotHolonomy.ProofExecution20261113.OriginalCompactInteriorHolonomyNativeSupport
import KnotHolonomy.ProofExecution20261020.Task0505MeridionalL2PeriodZero
import KnotHolonomy.ProofExecution20261113.PositiveGeneratorWhiskeringAcrossTheActualChoiceOfBasepoint
import KnotHolonomy.ProofExecution20261113.OriginalIncomingUnknotComplementHasItsLiteralDiskAndPositiveCircle
import KnotHolonomy.ProofExecution20261113.S3ActualIncomingUnknotComplexCoordinate
import KnotHolonomy.ProofExecution20261113.S3OriginalIncomingMeridionalHessianSupply
import KnotHolonomy.ProofExecution20261113.OriginalIncomingPositiveMeridianGeneratesTheActualComplementGroup
import KnotHolonomy.ProofExecution20261113.OriginalCyclicMeridionalCocyclesAreActualCoboundaries
import KnotHolonomy.ProofExecution20261113.TheOriginalUnknotCollarMeridianGeneratesAndDetectsEveryClass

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
open KnotHolonomy.Handoff20261011.BirthOriginalCompactPhysicalCore
open KnotHolonomy.ProofExecution20261020.Task0505MeridionalL2PeriodZero
open KnotHolonomy.ProofExecution20261113.TheOriginalConeL2ReadingHasTheExactNativeMeridionalConstraint
open KnotHolonomy.ProofExecution20261113.PositiveGeneratorWhiskeringAcrossTheActualChoiceOfBasepoint
open KnotHolonomy.ProofExecution20261113.OriginalIncomingUnknotComplementHasItsLiteralDiskAndPositiveCircle
open KnotHolonomy.ProofExecution20261113.OriginalIncomingPositiveMeridianGeneratesTheActualComplementGroup
open KnotHolonomy.ProofExecution20261113.OriginalCyclicMeridionalCocyclesAreActualCoboundaries
open KnotHolonomy.ProofExecution20261113.TheOriginalUnknotCollarMeridianGeneratesAndDetectsEveryClass

namespace KnotHolonomy.ProofExecution20261113.PhysicalUnknotFiniteEnergyClosedFormsHaveNoMeridionalObstruction

universe u

theorem physical_unknot_finite_energy_supplies_all_meridional_constraints_and_the_zero_class :
  let K : Representative := unknotRepresentative
    ∀ (R : SmoothConnection K)
      (flat : ∀ p, complementCurvature K R.val p = 0)
      (b : Complement K) (paths : (x : Complement K) → Path.Homotopic.Quotient b x)
      (ν : ℕ) (hν : 0 < (ν : ℝ)),
    let ρ := complementFlatHolonomy K R.val R.property.1 R.property.2 flat b
    let iso := complementClosedReconstruction K R.val R.property.1 R.property.2 flat b paths
    let μ := patchedConeMeasure K (ν : ℝ)
    let read := fun (β : ConeSmoothOneForm K HilbertSU2) (p : Complement K) =>
      (WithLp.toLp 2 (fun i => β p (patchedConeFrame K (ν : ℝ) 1 p i)) :
        PiLp 2 (fun _ : Fin 3 => HilbertSU2))
    ∀ (β : ConeSmoothOneForm K HilbertSU2), MemLp (read β) 2 μ →
    ∀ α : complementOriginalClosedOneForms K R.val R.property.1,
      (∀ p v, toActual (β p v) = α.val p v) →
      let τ := complementClosedFormCocycle K b paths ρ (iso.symm α)
      (∃ X : su2, τ = coboundaryCocycle ρ X) ∧
      groupCohomology.H1π (adjointRep ρ) τ = 0 ∧
      ∀ γ : FundamentalGroup (Complement K) b, τ ∈ meridionalCocycles ρ γ := by
  dsimp only
  intro R flat b paths ν hν β hRead α hActual
  let K : Representative := unknotRepresentative
  let ρ := complementFlatHolonomy K R.val R.property.1 R.property.2 flat b
  let iso := complementClosedReconstruction K R.val R.property.1 R.property.2 flat b paths
  let τ := complementClosedFormCocycle K b paths ρ (iso.symm α)
  have hNative :=
    the_original_cone_reading_supplies_the_actual_native_l2_collar_constraint
      K R flat b paths ν hν β hRead α hActual
  exact (the_original_collar_meridian_generates_the_unknot_group_and_detects_every_cocycle
    b paths).2 ρ τ hNative.2

end KnotHolonomy.ProofExecution20261113.PhysicalUnknotFiniteEnergyClosedFormsHaveNoMeridionalObstruction
