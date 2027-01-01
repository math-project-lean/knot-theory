import P026CurvatureTensor
import P026FoundationGG31
import P026RetainedCurvature
import P026CurvatureMetric
import P026RecoveredCurvatureDeck
import P026PullbackCurvature
import P026SignedCurvature

/-! Original P026 curvature material. Every retained value is built from
GG30's exact original reference coefficient. No solution, heat coefficient,
curvature tensor, covariance law, or fixedness assumption is an input. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 100000
open Set Function Bundle Manifold
open scoped Topology ContDiff Manifold BigOperators Matrix

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P026Curvature
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.FullContracts20261013 FloerObjects ASDAdjoint ASDSectors ASDGeometry
open KnotHolonomy.ContractRevision20261020
open NativeCoverCoefficientCurvature NativeCoverCartanCalculus NativeWeakCurvatureConstruction
open NativeCovariantCalculus
open P026Connection P026ArrowCurvature
open Geometry.GG32Original Geometry.GG32Metric Geometry.GG32Deck Geometry.GG33AxisAlgebra
universe u v

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) {n : ℕ}
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)

def retainedCurvature (p : Completion.Surface d.disk) :=
  curvatureFromCoefficients (retainedCoefficients x d S hS p)

theorem retainedCurvature_apply (p : Completion.Surface d.disk) (z v w : Model 4) :
    retainedCurvature x d S hS p z ![v,w] = retainedBilinear S hS p z v w := rfl

theorem retainedCurvature_smooth (p : Completion.Surface d.disk) :
    ContDiffOn ℝ ∞ (retainedCurvature x d S hS p)
      (uniformizingSource S.completion n (S.atlas.charts p).chart) :=
  curvatureFromCoefficients_smooth _ _ (S.atlas.charts p).uniformizing_open
    (retainedCoefficients_smooth x d S hS p)

/-- The exact covariant commutator of the coefficient already used by GG31.
This identifies the adjoint action of R, with no later curvature input. -/
theorem retainedCurvature_commutator (p : Completion.Surface d.disk)
    (s : Model 4 → AdjointModel)
    (hs : ContDiffOn ℝ ∞ s
      (uniformizingSource S.completion n (S.atlas.charts p).chart))
    (z : Model 4) (hz : z ∈ uniformizingSource S.completion n (S.atlas.charts p).chart)
    (v w : Model 4) :
    localDerivative (retainedCoefficients x d S hS p)
        (fun y => localDerivative (retainedCoefficients x d S hS p) s y w) z v -
      localDerivative (retainedCoefficients x d S hS p)
        (fun y => localDerivative (retainedCoefficients x d S hS p) s y v) z w =
      actualCommutator SU2Model (retainedCurvature x d S hS p z ![v,w]) (s z) := by
  have h := retained_commutator S hS p s hs z hz v w
  change _ = commutatorContinuous SU2Model
    (recoveredCoverBilinear (referenceCoverCoefficients S hS p) z v w) (s z)
  rw [original_recovered_curvature_adjoint S hS p z hz v w]
  exact h

/-- Both real tangent slots carry the true base differential. -/
theorem retainedCurvature_original_readback
    (Fref : ASDClosedGraph.TwoForm S.bundle)
    (hFref : ASDClosedGraph.CurvatureRepresents S.bundle S.reference.val.val Fref)
    (p : Completion.Surface d.disk)
    (z : OffAxisSource (G := S.completion) n (S.atlas.charts p).chart)
    (v w : Model 4) :
    retainedCurvature x d S hS p z.val ![v,w] =
      (S.atlas.charts p).fiberIsometry z
        (Fref (coverPoint n (S.atlas.charts p).chart z)
          ![coverTangent n (S.atlas.charts p).chart z v,
            coverTangent n (S.atlas.charts p).chart z w]) :=
  retained_same_physical_curvature S hS Fref hFref p z v w

/-- Actual covariance on the full uniformizing source, including the axis. -/
theorem retainedCurvature_deck (p : Completion.Surface d.disk) (k : ℤ)
    (z : Model 4) (hz : z ∈ uniformizingSource S.completion n (S.atlas.charts p).chart)
    (v w : Model 4) :
    retainedCurvature x d S hS p (deckCoordinates n k z)
        ![Geometry.GG17.deckCoordinateCLM n k v, Geometry.GG17.deckCoordinateCLM n k w] =
      (S.atlas.charts p).isotropy k (retainedCurvature x d S hS p z ![v,w]) :=
  actual_recovered_curvature_deck S hS p k z hz v w

/-- Six entries are evaluations of the actual alternating tensor. -/
def retainedSixComponents (p : Completion.Surface d.disk) (z : Model 4) : Fin 6 → AdjointModel :=
  actualTwoFormFrameCoefficient (retainedCurvature x d S hS p z)
    (EuclideanSpace.basisFun (Fin 4) ℝ)

theorem retainedSixComponents_actual (p : Completion.Surface d.disk)
    (z : Model 4) (j : Fin 6) :
    retainedSixComponents x d S hS p z j =
      retainedCurvature x d S hS p z
        ![EuclideanSpace.basisFun (Fin 4) ℝ (pairFirst j),
          EuclideanSpace.basisFun (Fin 4) ℝ (pairSecond j)] := rfl


#print axioms retainedCurvature_deck
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P026Curvature
