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

namespace KnotHolonomy.ProofExecution20261113.PositiveGeneratorWhiskeringAcrossTheActualChoiceOfBasepoint

universe u

theorem changing_basepoint_and_casting_the_loop_preserves_positive_integral_generation :
  ∀ (X : Type u) [TopologicalSpace X] (b x y : X)
      (c : Path.Homotopic.Quotient b y) (γ : Path x x) (η : Path y y),
    (∀ t, γ t = η t) →
    (∀ g : FundamentalGroup X x, ∃ k : ℤ, g = (FundamentalGroup.fromPath ⟦γ⟧) ^ k) →
    let m : FundamentalGroup X b := (c.trans ⟦η⟧).trans c.symm
    ∀ g : FundamentalGroup X b, ∃ k : ℤ, g = m ^ k := by
  intro X _ b x y c γ η hpoint hgen
  have hxy : x = y := γ.source.symm.trans ((hpoint 0).trans η.source)
  subst x
  have hloops : γ = η := by
    apply Path.ext
    funext t
    exact hpoint t
  subst γ
  dsimp only
  induction c using Path.Homotopic.Quotient.ind with
  | mk p =>
    intro g
    let e := (FundamentalGroup.fundamentalGroupMulEquivOfPath p).symm
    have hmeridian : e (FundamentalGroup.fromPath ⟦η⟧) =
        ((Path.Homotopic.Quotient.mk p).trans ⟦η⟧).trans (Path.Homotopic.Quotient.mk p).symm := by
      exact (Path.Homotopic.Quotient.trans_assoc ⟦p⟧ ⟦η⟧ ⟦p.symm⟧).symm
    obtain ⟨k, hk⟩ := hgen (e.symm g)
    refine ⟨k, ?_⟩
    calc
      g = e (e.symm g) := (e.apply_symm_apply g).symm
      _ = e ((FundamentalGroup.fromPath ⟦η⟧) ^ k) := congrArg e hk
      _ = (e (FundamentalGroup.fromPath ⟦η⟧)) ^ k := map_zpow e _ _
      _ = _ := congrArg (fun h : FundamentalGroup X b => h ^ k) hmeridian

end KnotHolonomy.ProofExecution20261113.PositiveGeneratorWhiskeringAcrossTheActualChoiceOfBasepoint
