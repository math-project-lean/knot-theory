import P026GG28MixedPhysicalOutgoing

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 100000
set_option synthInstance.maxHeartbeats 10000
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Manifold Bundle
open scoped Topology ContDiff Manifold

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P026MixedOutgoingOperators
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry
open Geometry.GG01 Geometry.GG13 Geometry.GG14 Geometry.GG16 Geometry.GG17 Geometry.GG20
open Geometry.GG25Canonical Geometry.GG26CanonicalFibre P012Original GG28Construction
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.FullContracts20261013.ASDNormalConventions
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.Development.SingularAnalysis NormalCone

universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) {n : ℕ}
  (S : ASDSetup.Raw.{u} d.disk n x.omega) [NeZero n]
  (hS : S.GeometryConditions) (hAb : AbelianBoundary S) (anchor : Circle)
  (T : TruePhysicalFrameChart x d S hS hAb anchor)

open P026GG28MixedPhysical
variable (hPositive : PositiveNormalConvention S) (D20 : GG20Data x d S anchor)
  (g : ∀ _z : CapFilledCarrier x d n, Model 4 →L[ℝ] Model 4 →L[ℝ] ℝ) (β : ℝ)
  (Q : SelectedOutgoingGG25Match x d n S hS hAb hPositive anchor D20 T g β)

local instance : NormedAddCommGroup (V S hS hAb anchor →L[ℝ] AdjointModel) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance : NormedSpace ℝ (V S hS hAb anchor →L[ℝ] AdjointModel) :=
  ContinuousLinearMap.toNormedSpace
local instance : NormedAddCommGroup (AdjointModel →L[ℝ] V S hS hAb anchor) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance : NormedSpace ℝ (AdjointModel →L[ℝ] V S hS hAb anchor) :=
  ContinuousLinearMap.toNormedSpace

/-- Q's original residue and the actual arrow's local positive exponent are
both retained in the same original GG26 action. -/
def action (m : ℕ) : V S hS hAb anchor ≃ₗᵢ[ℝ] V S hS hAb anchor :=
  rho S hS hAb anchor ((m+Q.residue : ℕ) : ZMod n)

def forward (m : ℕ) (t : Model 4) : V S hS hAb anchor →L[ℝ] AdjointModel :=
  (outgoingOperator x d S hS hAb anchor T t).comp
    (action x d S hS hAb anchor T hPositive D20 g β Q m).symm.toContinuousLinearEquiv.toContinuousLinearMap

def inverse (m : ℕ) (t : Model 4) : AdjointModel →L[ℝ] V S hS hAb anchor :=
  (action x d S hS hAb anchor T hPositive D20 g β Q m).toContinuousLinearEquiv.toContinuousLinearMap.comp
    (outgoingInverseOperator x d S hS hAb anchor T t)

def isometry (m : ℕ) (t : Model 4)
    (ht : t ∈ outgoingSource x d S hS hAb anchor T) :
    V S hS hAb anchor ≃ₗᵢ[ℝ] AdjointModel :=
  (action x d S hS hAb anchor T hPositive D20 g β Q m).symm.trans
    (outgoingIsometry x d S hS hAb anchor T t ht)

theorem isometry_apply (m : ℕ) (t : Model 4)
    (ht : t ∈ outgoingSource x d S hS hAb anchor T) (v : V S hS hAb anchor) :
    isometry x d S hS hAb anchor T hPositive D20 g β Q m t ht v =
      forward x d S hS hAb anchor T hPositive D20 g β Q m t v := rfl

theorem inverse_apply (m : ℕ) (t : Model 4)
    (ht : t ∈ outgoingSource x d S hS hAb anchor T) (v : AdjointModel) :
    inverse x d S hS hAb anchor T hPositive D20 g β Q m t v =
      (isometry x d S hS hAb anchor T hPositive D20 g β Q m t ht).symm v := by
  unfold inverse isometry
  rw [ContinuousLinearMap.comp_apply, outgoingInverseOperator_apply x d S hS hAb anchor T t ht]
  rfl

theorem forward_smooth (m : ℕ) :
    ContDiffOn ℝ ∞ (forward x d S hS hAb anchor T hPositive D20 g β Q m)
      (outgoingSource x d S hS hAb anchor T) :=
  (outgoingOperator_smooth x d S hS hAb anchor T).clm_comp contDiffOn_const

theorem inverse_smooth (m : ℕ) :
    ContDiffOn ℝ ∞ (inverse x d S hS hAb anchor T hPositive D20 g β Q m)
      (outgoingSource x d S hS hAb anchor T) :=
  contDiffOn_const.clm_comp (outgoingInverseOperator_smooth x d S hS hAb anchor T)

theorem forward_parallel (m : ℕ) (t : Model 4)
    (ht : t ∈ outgoingSource x d S hS hAb anchor T) (w : Model 4) (v : V S hS hAb anchor) :
    fderiv ℝ (fun y => forward x d S hS hAb anchor T hPositive D20 g β Q m y v) t w +
      actualReferenceCoverCoefficients S hS T.p t w
        (forward x d S hS hAb anchor T hPositive D20 g β Q m t v) = 0 :=
  outgoingOperator_all_slots x d S hS hAb anchor T t ht w
    ((action x d S hS hAb anchor T hPositive D20 g β Q m).symm v)

theorem inverse_parallel (m : ℕ) (t : Model 4)
    (ht : t ∈ outgoingSource x d S hS hAb anchor T) (w : Model 4) (v : AdjointModel) :
    fderiv ℝ (inverse x d S hS hAb anchor T hPositive D20 g β Q m) t w v =
      inverse x d S hS hAb anchor T hPositive D20 g β Q m t
        (actualReferenceCoverCoefficients S hS T.p t w v) := by
  let E := forward x d S hS hAb anchor T hPositive D20 g β Q m
  let F := inverse x d S hS hAb anchor T hPositive D20 g β Q m
  have hE := ((forward_smooth x d S hS hAb anchor T hPositive D20 g β Q m).contDiffAt
    ((outgoingSource_open x d S hS hAb anchor T).mem_nhds ht)).differentiableAt (by simp)
  have hF := ((inverse_smooth x d S hS hAb anchor T hPositive D20 g β Q m).contDiffAt
    ((outgoingSource_open x d S hS hAb anchor T).mem_nhds ht)).differentiableAt (by simp)
  apply P026MixedOperatorCalculus.inverse_parallel
    (outgoingSource_open x d S hS hAb anchor T) t ht E F hE hF
  · intro y hy a
    change inverse x d S hS hAb anchor T hPositive D20 g β Q m y
      (forward x d S hS hAb anchor T hPositive D20 g β Q m y a) = a
    rw [inverse_apply x d S hS hAb anchor T hPositive D20 g β Q m y hy,
      ← isometry_apply x d S hS hAb anchor T hPositive D20 g β Q m y hy]
    exact (isometry x d S hS hAb anchor T hPositive D20 g β Q m y hy).symm_apply_apply a
  · intro a
    change forward x d S hS hAb anchor T hPositive D20 g β Q m t
      (inverse x d S hS hAb anchor T hPositive D20 g β Q m t a) = a
    rw [inverse_apply x d S hS hAb anchor T hPositive D20 g β Q m t ht,
      ← isometry_apply x d S hS hAb anchor T hPositive D20 g β Q m t ht]
    exact (isometry x d S hS hAb anchor T hPositive D20 g β Q m t ht).apply_symm_apply a
  · exact forward_parallel x d S hS hAb anchor T hPositive D20 g β Q m t ht

#print axioms forward_parallel
#print axioms inverse_parallel
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P026MixedOutgoingOperators
