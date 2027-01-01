import P037OutgoingCalibration

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxHeartbeats 3500000
set_option maxRecDepth 4096
open Set Function Filter Topology Manifold
open scoped Topology Manifold ContDiff
attribute [local instance 1001] NormedAddCommGroup.toAddCommGroup AddCommGroup.toAddCommMonoid
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P037OutgoingCalibration
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
open SourceCapFilledChartedSpace SourceCapFilledSmoothManifold SourceOpenCollarGluing
open SourceInteriorEuclideanCharts SourceActualCapInteriorModel
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment
open Geometry.GG25Canonical Geometry.GG41Original Geometry.GG41Product Geometry.GG41ProductMeasure
open GG40OutgoingAuxiliary Geometry.GG40OutgoingAuxiliary
open P037OpenPartial P037OutgoingAtlas

/-- Actual signed-to-original time map in a translated original boundary chart. -/
def reflectedCoordinate (a : ℝ) (z : E4) : E4 :=
  originalProductCoordinates.symm (rawTranslate a (rawReflection (originalProductCoordinates z)))

def reflectedDerivative : E4 →L[ℝ] E4 :=
  originalProductCoordinates.symm.toContinuousLinearMap.comp
    (reflectionDerivative.comp originalProductCoordinates.toContinuousLinearMap)

theorem reflectedCoordinate_coordinates (a : ℝ) (z : E4) :
    originalProductCoordinates (reflectedCoordinate a z) =
      ((originalProductCoordinates z).1,-(originalProductCoordinates z).2+a) :=
  originalProductCoordinates.apply_symm_apply _

theorem reflectedCoordinate_hasFDerivAt (a : ℝ) (z : E4) :
    HasFDerivAt (reflectedCoordinate a) reflectedDerivative z := by
  have h := originalProductCoordinates.symm.hasFDerivAt.comp z
    ((rawTranslate_hasFDerivAt a (rawReflection (originalProductCoordinates z))).comp z
      ((rawReflection_hasFDerivAt (originalProductCoordinates z)).comp z originalProductCoordinates.hasFDerivAt))
  rw [ContinuousLinearMap.id_comp] at h
  exact h

theorem reflectedDerivative_det : reflectedDerivative.toLinearMap.det = -1 := by
  have h := LinearMap.det_conj reflectionDerivative.toLinearMap originalProductCoordinates.symm.toLinearEquiv
  change reflectedDerivative.toLinearMap.det = reflectionDerivative.toLinearMap.det at h
  rw [h]
  change ((LinearMap.id : BoundaryCoord →ₗ[ℝ] BoundaryCoord).prodMap
    (-LinearMap.id : ℝ →ₗ[ℝ] ℝ)).det = -1
  rw [LinearMap.det_prodMap,LinearMap.det_id,one_mul]
  simp

universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (anchor : Circle)
  (B : GG41OriginalSelection x d n S hn anchor) (hS : S.GeometryConditions) [NeZero n]
local notation "Y" => OutgoingBoundary x d n
local notation "U" => nativeAuxCapInterior x d n
local notation "Tail" => Y × gg40SignedTailTime B.gamma
local notation "K" => modelWithCornersEuclideanHalfSpace 4
local notation "J" => OutgoingNativeProductModel
local instance : ChartedSpace (EuclideanHalfSpace 4) (CapFilledCarrier x d n) :=
  capFilledChartedSpace x d n (NeZero.pos n)
local instance : IsManifold K ∞ (CapFilledCarrier x d n) := capFilledIsManifold x d n (NeZero.pos n)
local instance : ChartedSpace BoundaryCoord Y := outgoingBoundaryChartedSpace x d n (NeZero.pos n)
local instance : IsManifold 𝓘(ℝ,BoundaryCoord) ∞ Y := outgoingBoundary_smoothAtlas x d n (NeZero.pos n)

def tailToCap (i : OutgoingChartIndex x d n hn × ℝ) (p : U) :
    PartialDiffeomorph 𝓘(ℝ,E4) 𝓘(ℝ,E4) E4 E4 ∞ :=
  ((tailChart x d n hn S anchor B i).symm.trans (overlap x d n hn S anchor B hS).symm).trans
    (capChart x d n hn p)

/-- The actual coordinate change is exactly the accepted original fixed
parameter after the required raw-time reflection; both domains are proved. -/
theorem tailToCap_original (i : OutgoingChartIndex x d n hn × ℝ) (p : U) (z : E4)
    (hz : z ∈ (tailToCap x d n hn S anchor B hS i p).source) :
    reflectedCoordinate i.2 z ∈ (outgoingFixedOrientationChart x d n S hn anchor B i.1 p.val).source ∧
    tailToCap x d n hn S anchor B hS i p z =
      outgoingFixedOrientationChart x d n S hn anchor B i.1 p.val (reflectedCoordinate i.2 z) := by
  let e := tailChart x d n hn S anchor B i
  let o := overlap x d n hn S anchor B hS
  let q := e.symm z
  let a := o.symm q
  have hq : q ∈ o.target := hz.1.2
  have ha : a ∈ o.source := o.map_target hq
  have hpost := (overlap_bridge x d n hn S anchor B hS a q).mpr ⟨ha,o.right_inv hq⟩
  have hneg := actualGG40SignedTailPosting_overlap_negative x d n hn S anchor B q a hpost
  have hcap := actualGG40SignedTailPosting_overlap_exact x d n hn S anchor B q a hpost
  have hchart : q.1 ∈ (outgoingFixedBoundaryChart x d n hn i.1).source :=
    tailChart_original_source x d n hn S anchor B i q (e.map_target hz.1.1)
  have hcoords : (outgoingFixedBoundaryChart x d n hn i.1 q.1,q.2.val+i.2) = originalProductCoordinates z := by
    have he := congrArg originalProductCoordinates (e.right_inv hz.1.1)
    rw [tailChart_value,ContinuousLinearEquiv.apply_symm_apply] at he
    exact he
  let w := reflectedCoordinate i.2 z
  have hwtime : (originalProductCoordinates w).2 = -q.2.val := by
    rw [reflectedCoordinate_coordinates]
    have ht := congrArg Prod.snd hcoords
    change -(originalProductCoordinates z).2+i.2 = -q.2.val
    linarith
  have hwboundary : (originalProductCoordinates w).1 = outgoingFixedBoundaryChart x d n hn i.1 q.1 := by
    rw [reflectedCoordinate_coordinates]
    exact (congrArg Prod.fst hcoords).symm
  have hw : w ∈ outgoingFixedParameterSource x d n hn B.gamma i.1 := by
    change w ∈ univ ∧ _
    refine ⟨mem_univ _,?_⟩
    change (originalProductCoordinates w).1 ∈ (outgoingFixedBoundaryChart x d n hn i.1).target ∧
      (originalProductCoordinates w).2 ∈ Ioo 0 B.gamma
    rw [hwtime,hwboundary]
    exact ⟨(outgoingFixedBoundaryChart x d n hn i.1).map_source hchart,
      neg_pos.mpr hneg,by have h := q.2.property;change -B.gamma < q.2.val at h;linarith⟩
  have hp : outgoingFixedParameterProduct x d n hn B.gamma i.1 ⟨w,hw⟩ =
      actualGG40SignedToRaw x d n hn S anchor B (q.1,⟨q.2.val,q.2.property,hneg⟩) := by
    apply Prod.ext
    · change (outgoingFixedBoundaryChart x d n hn i.1).symm (originalProductCoordinates w).1 = q.1
      rw [hwboundary]
      exact (outgoingFixedBoundaryChart x d n hn i.1).left_inv hchart
    · apply Subtype.ext
      exact hwtime
  have hactual : outgoingFixedCapParameter x d n hn B.gamma B.gamma_pos B.gamma_lt_width.le i.1 w = a.val := by
    rw [outgoingFixedCapParameter_apply x d n hn B.gamma B.gamma_pos B.gamma_lt_width.le i.1 ⟨w,hw⟩]
    change outgoingAcceptedProductCap x d n B.gamma B.gamma_lt_width.le
      (outgoingFixedParameterProduct x d n hn B.gamma i.1 ⟨w,hw⟩) = a.val
    rw [hp]
    exact hcap
  have hap : a ∈ (capChart x d n hn p).source := hz.2
  have hap' : a.val ∈ (euclideanChart K p.val).source := by
    rw [capChart,restrictDomain_source] at hap
    exact hap
  constructor
  · change w ∈ (outgoingFixedCapParameter x d n hn B.gamma B.gamma_pos B.gamma_lt_width.le i.1).source ∧
      outgoingFixedCapParameter x d n hn B.gamma B.gamma_pos B.gamma_lt_width.le i.1 w ∈
        (euclideanChart K p.val).source
    exact ⟨(outgoingFixedCapParameter_source x d n hn B.gamma B.gamma_pos B.gamma_lt_width.le i.1).symm ▸ hw,
      hactual.symm ▸ hap'⟩
  · change euclideanChart K p.val a.val = euclideanChart K p.val
      (outgoingFixedCapParameter x d n hn B.gamma B.gamma_pos B.gamma_lt_width.le i.1 w)
    exact congrArg (fun b => euclideanChart K p.val b) hactual.symm

/-- Full tangent determinant of the actual signed overlap, including all
native ramification points, read from the original accepted derivative. -/
theorem tailToCap_derivative_det (i : OutgoingChartIndex x d n hn × ℝ) (p : U) (z : E4)
    (hz : z ∈ (tailToCap x d n hn S anchor B hS i p).source) :
    (fderiv ℝ (tailToCap x d n hn S anchor B hS i p) z).det =
      -(fderiv ℝ (outgoingFixedOrientationChart x d n S hn anchor B i.1 p.val)
        (reflectedCoordinate i.2 z)).det := by
  let F := tailToCap x d n hn S anchor B hS i p
  let G := outgoingFixedOrientationChart x d n S hn anchor B i.1 p.val
  have horig := tailToCap_original x d n hn S anchor B hS i p z hz
  have he : F =ᶠ[𝓝 z] (G ∘ reflectedCoordinate i.2) := by
    filter_upwards [F.open_source.mem_nhds hz] with w hw
    exact (tailToCap_original x d n hn S anchor B hS i p w hw).2
  have hG : DifferentiableAt ℝ G (reflectedCoordinate i.2 z) :=
    ((outgoingFixedOrientationChart_smooth x d n S hn anchor B hS i.1 p.val).contDiffAt
      (G.open_source.mem_nhds horig.1)).differentiableAt (by simp)
  have hd := (hG.hasFDerivAt.comp z (reflectedCoordinate_hasFDerivAt i.2 z)).fderiv
  have hF : fderiv ℝ F z = (fderiv ℝ G (reflectedCoordinate i.2 z)).comp reflectedDerivative :=
    he.fderiv_eq.trans hd
  rw [hF]
  change ((fderiv ℝ G (reflectedCoordinate i.2 z)).toLinearMap.comp reflectedDerivative.toLinearMap).det = _
  rw [LinearMap.det_comp,reflectedDerivative_det]
  ring

theorem tailToCap_positive (i : OutgoingChartIndex x d n hn × ℝ) (p : U) (z : E4)
    (hz : z ∈ (tailToCap x d n hn S anchor B hS i p).source) :
    0 < capSign x d n p (tailToCap x d n hn S anchor B hS i p z) *
      (fderiv ℝ (tailToCap x d n hn S anchor B hS i p) z).det * tailSign x d n hn i z := by
  have horig := tailToCap_original x d n hn S anchor B hS i p z hz
  have h := outgoingFixedSignedJacobian_negative x d n S hn anchor B hS i.1 p.val
    (reflectedCoordinate i.2 z) horig.1
  have hcap : capSign x d n p (tailToCap x d n hn S anchor B hS i p z) =
      -GC01.actualFilledCoordinateCalibration x d n p.val
        (capFilledChartAt x d n hn p.val
          (outgoingFixedCapParameter x d n hn B.gamma B.gamma_pos B.gamma_lt_width.le i.1
            (reflectedCoordinate i.2 z))) := by
    rw [horig.2]
    let pint : capInteriorOpen x d n hn := ⟨p.val,by
      apply SourceActualCapInteriorMembership.capInteriorOpen_of_norm_lt_one x d n hn
      have hp : (capBranchedProjection x d n p.val).val ∈ Metric.ball (0 : E4) 1 := p.property
      simpa only [Metric.mem_ball,dist_zero_right] using hp⟩
    exact congrArg Neg.neg (outgoingSC02_at_actual_euclidean_chart x d n hn pint
      (outgoingFixedCapParameter x d n hn B.gamma B.gamma_pos B.gamma_lt_width.le i.1
        (reflectedCoordinate i.2 z)))
  have htail : tailSign x d n hn i z =
      -outgoingBoundaryOrientation x d n hn i.1.val (originalProductCoordinates (reflectedCoordinate i.2 z)).1 := by
    rw [reflectedCoordinate_coordinates]
    rfl
  rw [hcap,htail,tailToCap_derivative_det x d n hn S anchor B hS i p z hz]
  change _ < 0 at h
  simpa only [outgoingFixedSignedJacobian,neg_mul,mul_neg,neg_neg] using neg_pos.mpr h

#print axioms reflectedDerivative_det
#print axioms tailToCap_original
#print axioms tailToCap_derivative_det
#print axioms tailToCap_positive
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P037OutgoingCalibration
