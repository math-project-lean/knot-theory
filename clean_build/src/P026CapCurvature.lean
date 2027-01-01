import P026FoundationGG31
import P026AlternatingProjection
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

variable (hAb : EndpointIndexContracts.AbelianBoundary S) (anchor : Circle)
open Geometry.GG26CanonicalFibre

/-- The cap curvature is the literal zero in the same physical initial fibre. -/
def capCurvature (_z : Model 4) :
    ContinuousAlternatingMap ℝ (Model 4) (V S hS hAb anchor) (Fin 2) := 0

theorem capCurvature_zero (z : Model 4) : capCurvature x d S hS hAb anchor z = 0 := rfl

theorem capCurvature_smooth (U : Set (Model 4)) :
    ContDiffOn ℝ ∞ (capCurvature x d S hS hAb anchor) U := contDiffOn_const

theorem capCurvature_operator (z : Model 4) :
    operatorCurvature (capCoefficients x d S hS hAb anchor) z = 0 :=
  operatorCurvature_zero z

theorem capCurvature_commutator (s : Model 4 → V S hS hAb anchor)
    (z v w : Model 4) (hs : ContDiffAt ℝ ∞ s z) :
    localDerivative (capCoefficients x d S hS hAb anchor)
        (fun y => localDerivative (capCoefficients x d S hS hAb anchor) s y w) z v -
      localDerivative (capCoefficients x d S hS hAb anchor)
        (fun y => localDerivative (capCoefficients x d S hS hAb anchor) s y v) z w =
      originalFibreBracket (capCurvature x d S hS hAb anchor z ![v,w]) (s z) := by
  have h := direction_Cartan (capCoefficients x d S hS hAb anchor) s z v w hs
    (differentiableAt_const 0)
  rw [capCurvature_operator x d S hS hAb anchor z] at h
  change _ = commutatorContinuous
    (S.bundle.Fiber (initialPoint S hS hAb anchor)) 0 (s z)
  rw [map_zero, ContinuousLinearMap.zero_apply]
  exact h


#print axioms capCurvature_commutator
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P026Curvature
