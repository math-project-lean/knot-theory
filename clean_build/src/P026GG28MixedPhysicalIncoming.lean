import P012WholeOriginal
import P026FibrePieces
import P026MixedOperatorCalculus
import P026FoundationGG30

/-! Actual incoming cap--retained fibre comparison.  Its local representative
is the original P012 full-axis parallel frame, with the one original initial
fibre.  Both directions and the full connection law are proved on its original
open native ball. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 100000
set_option synthInstance.maxHeartbeats 10000
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Manifold Bundle
open scoped Topology ContDiff Manifold

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P026GG28MixedPhysical
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry
open Geometry.GG01 Geometry.GG13 Geometry.GG17 Geometry.GG20 Geometry.GG25Canonical
open Geometry.GG26CanonicalFibre Window812 P012Original
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry ASDCharacteristicNumbers
open KnotHolonomy.FullContracts20261013.ASDNormalConventions
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
open KnotHolonomy.ContractRevision20261020 NativeEndParameterGeometry NativeCoverCoefficientCurvature
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.Development.SingularAnalysis NormalCone

universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) {n : ℕ}
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : AbelianBoundary S) (anchor : Circle)
  (hR : ReductionEndCondition S.bundle S.normalReduction)
  (s : Completion.Surface d.disk) {a : axisPlane} {δ : ℝ}
  {L : C(axisBox a δ, IncomingNativeFilledSeam x d n)}
  (D : P012IncomingAxisFrame x d S hS anchor hR hAb s a δ L)

local instance : NormedAddCommGroup (V S hS hAb anchor →L[ℝ] AdjointModel) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance : NormedSpace ℝ (V S hS hAb anchor →L[ℝ] AdjointModel) :=
  ContinuousLinearMap.toNormedSpace
local instance : NormedAddCommGroup (AdjointModel →L[ℝ] V S hS hAb anchor) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance : NormedSpace ℝ (AdjointModel →L[ℝ] V S hS hAb anchor) :=
  ContinuousLinearMap.toNormedSpace

def incomingOperator (t : Model 4) : V S hS hAb anchor →L[ℝ] AdjointModel :=
  (D.X t).comp (initialFrame S hS hAb anchor).symm.toContinuousLinearEquiv.toContinuousLinearMap

def incomingInverseOperator (t : Model 4) : AdjointModel →L[ℝ] V S hS hAb anchor :=
  (initialFrame S hS hAb anchor).toContinuousLinearEquiv.toContinuousLinearMap.comp
    (D.inverseOperator x d S hS anchor hR hAb s t)

def incomingIsometry (t : Model 4) (ht : t ∈ Metric.ball (a : Model 4) D.radius) :
    V S hS hAb anchor ≃ₗᵢ[ℝ] AdjointModel :=
  (initialFrame S hS hAb anchor).symm.trans (D.iso x d S hS anchor hR hAb s t ht)

theorem incomingIsometry_apply (t : Model 4)
    (ht : t ∈ Metric.ball (a : Model 4) D.radius) (v : V S hS hAb anchor) :
    incomingIsometry x d S hS hAb anchor hR s D t ht v =
      incomingOperator x d S hS hAb anchor hR s D t v := rfl

theorem incomingInverseOperator_apply (t : Model 4)
    (ht : t ∈ Metric.ball (a : Model 4) D.radius) (v : AdjointModel) :
    incomingInverseOperator x d S hS hAb anchor hR s D t v =
      (incomingIsometry x d S hS hAb anchor hR s D t ht).symm v := by
  change initialFrame S hS hAb anchor (D.inverseOperator x d S hS anchor hR hAb s t v) = _
  rw [D.inverseOperator_apply x d S hS anchor hR hAb s t ht]
  rfl

theorem incomingOperator_smooth :
    ContDiffOn ℝ ∞ (incomingOperator x d S hS hAb anchor hR s D)
      (Metric.ball (a : Model 4) D.radius) :=
  D.smooth.clm_comp contDiffOn_const

theorem incomingInverseOperator_smooth :
    ContDiffOn ℝ ∞ (incomingInverseOperator x d S hS hAb anchor hR s D)
      (Metric.ball (a : Model 4) D.radius) :=
  contDiffOn_const.clm_comp (D.inverse_smooth x d S hS anchor hR hAb s)

theorem incomingOperator_all_slots (t : Model 4)
    (ht : t ∈ Metric.ball (a : Model 4) D.radius) (w : Model 4) (v : V S hS hAb anchor) :
    fderiv ℝ (fun y => incomingOperator x d S hS hAb anchor hR s D y v) t w +
      referenceCoverCoefficients S hS s t w
        (incomingOperator x d S hS hAb anchor hR s D t v) = 0 :=
  D.referencePDE t ht w ((initialFrame S hS hAb anchor).symm v)

theorem incomingOperator_physical_read (t : Model 4)
    (ht : t ∈ Metric.ball (a : Model 4) D.radius)
    (hr : (D.nativePoint x d S hS anchor hR hAb s t ht).val.2 ≠ 0)
    (v : V S hS hAb anchor) :
    incomingOperator x d S hS hAb anchor hR s D t v =
      (S.atlas.charts s).fiberIsometry (D.offAxisPoint x d S hS anchor hR hAb s t ht hr)
        (Eq.ndrec (motive := fun p => Fiber S.bundle p)
          (p012IncomingPhysicalFrame x d S hS anchor hR hAb
            (D.nativePoint x d S hS anchor hR hAb s t ht) hr
            ((initialFrame S hS hAb anchor).symm v))
          (D.physicalPointEq x d S hS anchor hR hAb s t ht hr)) := by
  have h := D.originalPhysicalReadback x d S hS anchor hR hAb s t ht hr
    ((initialFrame S hS hAb anchor).symm v)
  rw [D.iso_apply x d S hS anchor hR hAb s t ht] at h
  exact h

theorem incomingInverseOperator_connection (t : Model 4)
    (ht : t ∈ Metric.ball (a : Model 4) D.radius) (w : Model 4) (T : AdjointModel) :
    fderiv ℝ (incomingInverseOperator x d S hS hAb anchor hR s D) t w T =
      incomingInverseOperator x d S hS hAb anchor hR s D t
        (referenceCoverCoefficients S hS s t w T) := by
  let E := incomingOperator x d S hS hAb anchor hR s D
  let F := incomingInverseOperator x d S hS hAb anchor hR s D
  have hE := ((incomingOperator_smooth x d S hS hAb anchor hR s D).contDiffAt
    (Metric.isOpen_ball.mem_nhds ht)).differentiableAt (by simp)
  have hF := ((incomingInverseOperator_smooth x d S hS hAb anchor hR s D).contDiffAt
    (Metric.isOpen_ball.mem_nhds ht)).differentiableAt (by simp)
  apply P026MixedOperatorCalculus.inverse_parallel Metric.isOpen_ball t ht E F hE hF
  · intro y hy v
    change incomingInverseOperator x d S hS hAb anchor hR s D y
      (incomingOperator x d S hS hAb anchor hR s D y v) = v
    rw [incomingInverseOperator_apply x d S hS hAb anchor hR s D y hy]
    rw [← incomingIsometry_apply x d S hS hAb anchor hR s D y hy]
    exact (incomingIsometry x d S hS hAb anchor hR s D y hy).symm_apply_apply v
  · intro z
    change incomingOperator x d S hS hAb anchor hR s D t
      (incomingInverseOperator x d S hS hAb anchor hR s D t z) = z
    rw [incomingInverseOperator_apply x d S hS hAb anchor hR s D t ht,
      ← incomingIsometry_apply x d S hS hAb anchor hR s D t ht]
    exact (incomingIsometry x d S hS hAb anchor hR s D t ht).apply_symm_apply z
  · exact incomingOperator_all_slots x d S hS hAb anchor hR s D t ht

def incomingLiftedIsometry (t : Model 4) (ht : t ∈ Metric.ball (a : Model 4) D.radius) :
    V S hS hAb anchor ≃ₗᵢ[ℝ] ULift.{u} AdjointModel :=
  (incomingIsometry x d S hS hAb anchor hR s D t ht).trans
    (LinearIsometryEquiv.ulift ℝ AdjointModel).symm

theorem incomingLiftedIsometry_actual_read (t : Model 4)
    (ht : t ∈ Metric.ball (a : Model 4) D.radius) (v : V S hS hAb anchor) :
    (incomingLiftedIsometry x d S hS hAb anchor hR s D t ht v).down =
      D.X t ((initialFrame S hS hAb anchor).symm v) := rfl

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P026GG28MixedPhysical
