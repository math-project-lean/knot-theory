import P012WholeOriginal
import P026FibrePieces
import P026MixedAdjointCalculus

/-! The outgoing mixed comparison uses the actual original GG25 frame,
its already fixed seed, and its full native parallel extension. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 100000
set_option synthInstance.maxHeartbeats 10000
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Manifold Bundle
open scoped Topology ContDiff Manifold

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P026GG28MixedPhysical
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

local instance : NormedAddCommGroup (V S hS hAb anchor →L[ℝ] AdjointModel) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance : NormedSpace ℝ (V S hS hAb anchor →L[ℝ] AdjointModel) :=
  ContinuousLinearMap.toNormedSpace
local instance : NormedAddCommGroup (AdjointModel →L[ℝ] V S hS hAb anchor) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance : NormedSpace ℝ (AdjointModel →L[ℝ] V S hS hAb anchor) :=
  ContinuousLinearMap.toNormedSpace
local instance : NormedAddCommGroup (AdjointModel →L[ℝ] AdjointModel) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance : NormedSpace ℝ (AdjointModel →L[ℝ] AdjointModel) :=
  ContinuousLinearMap.toNormedSpace

def outgoingSource : Set (Model 4) :=
  fixedNativeBox T.a.val (actualFlatMetricRadius S hS hAb T.p T.a.val T.strict)

theorem outgoingSource_open : IsOpen (outgoingSource x d S hS hAb anchor T) :=
  fixedNativeBox_isOpen _ _

def outgoingOperator (t : Model 4) : V S hS hAb anchor →L[ℝ] AdjointModel :=
  (actualLocalColourField S hS T.p T.a.val t).comp
    T.A.seedIso.toContinuousLinearEquiv.toContinuousLinearMap

def outgoingIsometry (t : Model 4) (ht : t ∈ outgoingSource x d S hS hAb anchor T) :
    V S hS hAb anchor ≃ₗᵢ[ℝ] AdjointModel :=
  T.A.seedIso.trans (actualFlatMetricFrame S hS hAb T.p T.a.val T.strict t ht)

theorem outgoingIsometry_apply (t : Model 4)
    (ht : t ∈ outgoingSource x d S hS hAb anchor T) (v : V S hS hAb anchor) :
    outgoingIsometry x d S hS hAb anchor T t ht v = outgoingOperator x d S hS hAb anchor T t v := rfl

def outgoingInverseOperator (t : Model 4) : AdjointModel →L[ℝ] V S hS hAb anchor :=
  T.A.seedIso.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    (ContinuousLinearMap.adjoint (actualLocalColourField S hS T.p T.a.val t))

theorem outgoingInverseOperator_apply (t : Model 4)
    (ht : t ∈ outgoingSource x d S hS hAb anchor T) (v : AdjointModel) :
    outgoingInverseOperator x d S hS hAb anchor T t v =
      (outgoingIsometry x d S hS hAb anchor T t ht).symm v := by
  have he : (actualFlatMetricFrame S hS hAb T.p T.a.val T.strict t ht).toContinuousLinearEquiv.toContinuousLinearMap =
      actualLocalColourField S hS T.p T.a.val t := rfl
  rw [outgoingInverseOperator, ← he, LinearIsometryEquiv.adjoint_eq_symm]
  rfl

theorem outgoingOperator_smooth :
    ContDiffOn ℝ ∞ (outgoingOperator x d S hS hAb anchor T)
      (outgoingSource x d S hS hAb anchor T) :=
  ((actualLocalColourField_smooth S hS T.p T.a.val T.strict.1).mono
    (actualFlatMetricBox_in_metric S hS hAb T.p T.a.val T.strict)).clm_comp contDiffOn_const

theorem outgoingModel_smooth :
    ContDiffOn ℝ ∞ (actualLocalColourField S hS T.p T.a.val)
      (outgoingSource x d S hS hAb anchor T) :=
    (actualLocalColourField_smooth S hS T.p T.a.val T.strict.1).mono
      (actualFlatMetricBox_in_metric S hS hAb T.p T.a.val T.strict)

theorem outgoingModelInverse_smooth : ContDiffOn ℝ ∞
      (fun t => ContinuousLinearMap.adjoint (actualLocalColourField S hS T.p T.a.val t))
      (outgoingSource x d S hS hAb anchor T) :=
    P026MixedOperatorCalculus.adjoint_contDiffOn (outgoingModel_smooth x d S hS hAb anchor T)

theorem outgoingInverseOperator_smooth :
    ContDiffOn ℝ ∞ (outgoingInverseOperator x d S hS hAb anchor T)
      (outgoingSource x d S hS hAb anchor T) :=
  contDiffOn_const.clm_comp (outgoingModelInverse_smooth x d S hS hAb anchor T)

theorem outgoingOperator_all_slots (t : Model 4)
    (ht : t ∈ outgoingSource x d S hS hAb anchor T) (w : Model 4) (v : V S hS hAb anchor) :
    fderiv ℝ (fun y => outgoingOperator x d S hS hAb anchor T y v) t w +
      actualReferenceCoverCoefficients S hS T.p t w
        (outgoingOperator x d S hS hAb anchor T t v) = 0 :=
  actualFlatMetricVector_parallel S hS hAb T.p T.a.val T.strict t ht w (T.A.seedIso v)

theorem outgoingIsometry_bracket (t : Model 4)
    (ht : t ∈ outgoingSource x d S hS hAb anchor T) (v w : V S hS hAb anchor) :
    outgoingIsometry x d S hS hAb anchor T t ht (originalFibreBracket v w) =
      nativeBracket (outgoingIsometry x d S hS hAb anchor T t ht v)
        (outgoingIsometry x d S hS hAb anchor T t ht w) := by
  change actualFlatMetricFrame S hS hAb T.p T.a.val T.strict t ht
    (T.A.seedIso (originalFibreBracket v w)) = _
  rw [T.A.bracket, actualFlatMetricFrame_bracket]
  rfl

theorem outgoingIsometry_orientation (t : Model 4)
    (ht : t ∈ outgoingSource x d S hS hAb anchor T) (v : Fin 3 → V S hS hAb anchor) :
    nativeOrientation (fun j => outgoingIsometry x d S hS hAb anchor T t ht (v j)) =
      capOrientation S hS hAb anchor v := by
  rw [nativeOrientation_metric_bracket, capOrientation_original]
  rw [← outgoingIsometry_bracket, (outgoingIsometry x d S hS hAb anchor T t ht).inner_map_map]
  rfl

theorem outgoingOperator_original_frame (q : axisBox T.a T.A.r) (v : V S hS hAb anchor) :
    outgoingOperator x d S hS hAb anchor T (boxPost q) v =
      fullRealPostingFrame x d S hS hAb anchor T.A q v := rfl

theorem outgoingOperator_physical_read (hPositive : PositiveNormalConvention S)
    (D20 : GG20Data x d S anchor) (z : ActualOutgoingFilledSeam x d n)
    (q : punctBox (a := T.a) (R := T.A.r)) (v : V S hS hAb anchor)
    (same : T.X.F (boxIncl T.A.le (incDiskBox q)) = z) :
    HEq (outgoingFrame x d S hS hAb hPositive anchor D20 z v)
      (((S.atlas.charts T.p).fiberIsometry
        ⟨origPunctPos q, T.X.off_axis (punctResize (T.A.le.trans T.X.le) q)⟩).symm
        (outgoingOperator x d S hS hAb anchor T (origPunctPos q) v)) :=
  outgoing_frame_regular_read x d S hS hAb hPositive anchor D20 T z q v same

theorem outgoingInverseOperator_connection (t : Model 4)
    (ht : t ∈ outgoingSource x d S hS hAb anchor T) (w : Model 4) (l : AdjointModel) :
    fderiv ℝ (outgoingInverseOperator x d S hS hAb anchor T) t w l =
      outgoingInverseOperator x d S hS hAb anchor T t
        (actualReferenceCoverCoefficients S hS T.p t w l) := by
  let E := outgoingOperator x d S hS hAb anchor T
  let F := outgoingInverseOperator x d S hS hAb anchor T
  have hE := ((outgoingOperator_smooth x d S hS hAb anchor T).contDiffAt
    ((outgoingSource_open x d S hS hAb anchor T).mem_nhds ht)).differentiableAt (by simp)
  have hF := ((outgoingInverseOperator_smooth x d S hS hAb anchor T).contDiffAt
    ((outgoingSource_open x d S hS hAb anchor T).mem_nhds ht)).differentiableAt (by simp)
  apply P026MixedOperatorCalculus.inverse_parallel
    (outgoingSource_open x d S hS hAb anchor T) t ht E F hE hF
  · intro y hy v
    change outgoingInverseOperator x d S hS hAb anchor T y
      (outgoingOperator x d S hS hAb anchor T y v) = v
    rw [outgoingInverseOperator_apply x d S hS hAb anchor T y hy]
    rw [← outgoingIsometry_apply x d S hS hAb anchor T y hy]
    exact (outgoingIsometry x d S hS hAb anchor T y hy).symm_apply_apply v
  · intro z
    change outgoingOperator x d S hS hAb anchor T t
      (outgoingInverseOperator x d S hS hAb anchor T t z) = z
    rw [outgoingInverseOperator_apply x d S hS hAb anchor T t ht,
      ← outgoingIsometry_apply x d S hS hAb anchor T t ht]
    exact (outgoingIsometry x d S hS hAb anchor T t ht).apply_symm_apply z
  · exact outgoingOperator_all_slots x d S hS hAb anchor T t ht

def outgoingLiftedIsometry (t : Model 4) (ht : t ∈ outgoingSource x d S hS hAb anchor T) :
    V S hS hAb anchor ≃ₗᵢ[ℝ] ULift.{u} AdjointModel :=
  (outgoingIsometry x d S hS hAb anchor T t ht).trans
    (LinearIsometryEquiv.ulift ℝ AdjointModel).symm

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P026GG28MixedPhysical
