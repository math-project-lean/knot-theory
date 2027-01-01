import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG01IncomingActualAtlasNormalDet
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG01IncomingPhysicalPhase
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG01SpatialPhysicalClass

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Function
open scoped Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG01
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SingularAnalysis NormalCone
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier SourceUnknotNormalCoordinates
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment SourceActualTwoCapGluing001 SourceActualIncomingAttachment001
open GG25Canonical GP01 GG13
open ASDNormalConventions GG21PositiveNormalDictionary
open KnotHolonomy.ContractRevision20261020.PositiveWeightSupply
open KnotHolonomy.ContractRevision20261110.SourceOriginalOutgoingNormalOrientation
open KnotHolonomy.ContractRevision20261031.ActualOriginalEndNormalBlock
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hPositive : PositiveNormalConvention S) (p : Completion.Surface d.disk)
set_option quotPrecheck false
local notation "C" => (S.atlas.charts p).chart
open KnotHolonomy.ContractRevision20261031.ActualOriginalEndTubeDerivative
open KnotHolonomy.ContractRevision20261029.ActualAxisCoordinateSplit
open KnotHolonomy.Family.KnotTubeMap
open scoped ContDiff Manifold
open GG21PositiveNormalWinding GG19 DifferentialGeometry.Topology
open KnotHolonomy.Family.KnotComplement KnotHolonomy.Family.KnotTubularNeighborhood KnotHolonomy.Family.KnotBoundaryTorus
open GG20
open SourceActualIncomingUnknotCollar001
open IncomingTube IncomingDet
theorem locateActualIncomingCenter (a : axisPlane) (ha : a.val∈(C).chart.source)
    (hp : (C).chart a.val∈range (originalCollarAmbient x d S.completion false)) :
    ∃ z : Model 2,0<z 1 ∧ originalEndTube (d:=d.disk) false z 0=(C).chart a.val := by
  obtain ⟨b,hb⟩ := hp
  have surf : (C).chart a.val∈range (Completion.surfaceMap d.disk) := by
    rw [(C).surface_iff _ ha,←normalProjection_eq_zero_iff]; exact a.property
  have so : originalCollarAmbient x d S.completion false b∈range (Completion.surfaceMap d.disk) := hb.symm ▸ surf
  have div := (actualIncomingAttachment_divisor_iff x d S.completion b).mpr so
  obtain ⟨s,hs⟩ := (incomingCapPoint_divisor_iff _ _ b).mp div
  obtain ⟨θ,hθ⟩ : ∃ θ : ℝ,Circle.exp θ=s := Circle.exp_surjective s
  let t := capAttachmentShift x d b.2
  let z : Model 2 := WithLp.toLp 2 ![θ,t.val]
  have hz : 0<z 1 := t.property
  refine ⟨z,hz,?_⟩
  have ht : Completion.positiveTimeToEndTime t=(⟨max (z 1) 0,by change (0:ℝ)≤max (z 1) 0; exact le_max_right _ _⟩ : Completion.EndTime) :=
    Subtype.ext (max_eq_left hz.le).symm
  apply Eq.trans _ hb
  change originalEndTube (d:=d.disk) false z 0=openEndMap (d:=d.disk) false (b.1,t)
  simp only [openEndMap,endKnot,originalEndTube,Bool.false_eq_true,ite_false,Completion.innerOpenEnd,ht,tubeMap_zero]
  rw [show Circle.exp (z 0)=s from hθ,hs]
include hS hPositive in
theorem incomingPostedBoxMeridianClass (z : Model 2) (hz : 0<z 1)
    (hp : originalEndTube (d:=d.disk) false z 0∈(C).chart.target) (a : axisPlane) (R : ℝ) (hR : 0<R) :
    let F := actualMeridianSlice x d n S p false z
    ∃ ε>0,∀ r (hr : 0<r),r<ε →
    ∃ hc : Continuous (fun v : Circle=>nativeComplexMap F (circleVector r v)),
    ∃ hrR : r<R, ∃ hs : ∀ v : Circle, ‖nativeComplexMap F (circleVector r v)‖<R ∧ nativeComplexMap F (circleVector r v)≠0,
    ∀ B : C(Circle,Metric.ball a R),
    integralSingularHomologyMap 1 (nativeBoxCircle B ((ballToNative R).comp (ballMap R _ hc hs))) positiveCircleClass =
    integralSingularHomologyMap 1 (((centerNative (a:=a) hR).comp (ballToNative R)).comp (positiveBallCircle R r hr hrR)) positiveCircleClass := by
  let F := actualMeridianSlice x d n S p false z
  let N := endNormalTransitionInFrame S.completion C (originalEndTube (d:=d.disk)) false z
  obtain ⟨hd,hi,h0,T,hT,ct⟩ := actualMeridianSlice_differential x d n S p false z hz hp
  let A : Model 2 ≃L[ℝ] Model 2 := ContinuousLinearEquiv.ofBijective N (LinearMap.ker_eq_bot.mpr hi) (LinearMap.range_eq_top.mpr (LinearMap.injective_iff_surjective.mp hi))
  have pa : 0<nativeDet A := by rw [nativeDet_ordered_basis]; exact incomingActualAtlas_normalDet x d n S hS hPositive p z hz hp
  obtain ⟨ε,hε,hall⟩ := exists_native_bounded_tube_class F h0 A hd pa R hR
  refine ⟨min ε T,lt_min hε hT,?_⟩
  intro r hr he
  let hc := native_restricted_circle_continuous F T ct r hr (he.trans_le (min_le_right _ _))
  obtain ⟨hrR,hs,eq⟩ := hall r hr (he.trans_le (min_le_left _ _)) hc
  refine ⟨hc,hrR,hs,?_⟩
  intro B
  have flat := congrArg (fun L=>L positiveCircleClass) (integralSingularHomologyMap_homotopic 1 (literalBoxCircleFlatten hR B ((ballToNative R).comp (ballMap R _ hc hs))))
  exact flat.trans (eq _ (centerNative (a:=a) hR))
theorem incomingSliceBoxGerm (z : Model 2) (hz : 0<z 1) (a : axisPlane) (ha : a.val∈(C).chart.source)
    (e : originalEndTube (d:=d.disk) false z 0=(C).chart a.val) (R : ℝ) (hR : 0<R) :
    ∃ T : ℝ,0<T ∧ ∃ V : C(Metric.ball (0:Model 2) T, axisBox a R), ∀ v,
      (C).chart (originalBoxPos (V v))=originalEndTube (d:=d.disk) false z v.val ∧
      (V v).2.val=actualMeridianSlice x d n S p false z v.val := by
  let G := S.completion
  letI := G.ambientCharts; letI := G.ambientManifold
  let A := originalIncomingTubeParameter d.disk z hz
  have ca := (originalIncomingTubeParameter_smooth d.disk G z hz (z,0)).continuousAt
  let P (v : Model 2) := A (z,v)
  have ep (v) : P v=originalEndTube (d:=d.disk) false z v := by
    change openEndMap false (originalEndTubeParameter false z hz (z,v))=_
    have ht : Completion.positiveTimeToEndTime (⟨z 1,hz⟩ : Completion.PositiveTime)=
      (⟨max (z 1) 0,by change (0:ℝ)≤max (z 1) 0; exact le_max_right _ _⟩ : Completion.EndTime) := Subtype.ext (max_eq_left hz.le).symm
    simp only [originalEndTubeParameter,sub_self,actualPositiveExponentialTime_zero,openEndMap,endKnot,originalEndTube,Bool.false_eq_true,ite_false,Completion.innerOpenEnd,ht]
  have cp : Continuous P := (originalIncomingTubeParameter_smooth d.disk G z hz).continuous.comp (continuous_const.prodMk continuous_id)
  let Y := (C).chart.symm ∘ P
  have hp0 : P 0∈(C).chart.target := (ep 0).symm ▸ e.symm ▸ (C).chart.map_source ha
  have co : (fun v=>P v) ⁻¹' (C).chart.target ∈ 𝓝 (0:Model 2) := ((C).chart.open_target.preimage cp).mem_nhds hp0
  have cy0 : ContinuousAt Y 0 := ((C).chart.continuousAt_symm hp0).comp cp.continuousAt
  have y0 : Y 0=a.val := by change (C).chart.symm (P 0)=_; rw [ep,e,(C).chart.left_inv ha]
  have hf : Y ⁻¹' {w | boxFits a R w} ∈ 𝓝 (0:Model 2) := cy0 (by rw [y0];exact (boxFits_open a R).mem_nhds (boxFits_center a hR))
  obtain ⟨T,hT,sub⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem co hf)
  let D := Metric.ball (0:Model 2) T
  have cy : Continuous (fun v : D=>Y v.val) := (C).chart.continuousOn_symm.comp_continuous (cp.comp continuous_subtype_val) (fun v=>(sub v.property).1)
  let V (v : D) := boxRestrict (Y v.val) (sub v.property).2
  have cv : Continuous V := ((continuous_fst.comp (boxSplit_cont.comp cy)).subtype_mk _).prodMk ((continuous_snd.comp (boxSplit_cont.comp cy)).subtype_mk _)
  refine ⟨T,hT,⟨V,cv⟩,?_⟩
  intro v
  have eq : originalBoxPos (V v)=Y v.val := boxPost_restrict _ _
  refine ⟨?_,?_⟩
  · change (C).chart (originalBoxPos (V v))=_; rw [eq]; exact ((C).chart.right_inv (sub v.property).1).trans (ep v.val)
  · change normalProjection ((C).chart.symm (P v.val))=_
    rw [ep]; rfl
include hS hPositive in
theorem incomingPhysicalMeridian_punctBoxClass (z : Model 2) (hz : 0<z 1) (a : axisPlane) (ha : a.val∈(C).chart.source)
    (e : originalEndTube (d:=d.disk) false z 0=(C).chart a.val) (R : ℝ) (hR : 0<R) :
    ∃ ε>0,∀ r (hr : 0<r),r<ε → ∃ hrR : r<R,∃ W : C(Circle,punctBox (a:=a) (R:=R)),
      (∀ v,(C).chart (origPunctPos (W v))=originalEndTube (d:=d.disk) false z (nativeCircleVector r v)) ∧
      integralSingularHomologyMap 1 W positiveCircleClass =
        integralSingularHomologyMap 1 (((centerNative (a:=a) hR).comp (ballToNative R)).comp (positiveBallCircle R r hr hrR)) positiveCircleClass := by
  have hp : originalEndTube (d:=d.disk) false z 0∈(C).chart.target := e.symm ▸ (C).chart.map_source ha
  obtain ⟨ε,hε,hclass⟩ := incomingPostedBoxMeridianClass x d n S hS hPositive p z hz hp a R hR
  obtain ⟨T,hT,V,hV⟩ := incomingSliceBoxGerm x d n S p z hz a ha e R hR
  refine ⟨min ε T,lt_min hε hT,?_⟩
  intro r hr he
  obtain ⟨hc,hrR,hs,eq⟩ := hclass r hr (he.trans_le (min_le_left _ _))
  have bd (v : Circle) : nativeCircleVector r v ∈ Metric.ball (0:Model 2) T := by
    rw [Metric.mem_ball,dist_zero_right,nativeCircleVector_norm r hr];exact he.trans_le (min_le_right _ _)
  let U : C(Circle,Metric.ball (0:Model 2) T) :=
    ⟨fun v=>⟨nativeCircleVector r v,bd v⟩,((complexToNative.continuous.comp continuous_subtype_val).const_smul r).subtype_mk bd⟩
  let B := ContinuousMap.fst.comp (V.comp U)
  let F := actualMeridianSlice x d n S p false z
  let Z := (ballToNative R).comp (ballMap R (fun v=>nativeComplexMap F (circleVector r v)) hc hs)
  let W := nativeBoxCircle B Z
  refine ⟨hrR,W,?_,eq B⟩
  intro v
  have ev : origPunctPos (W v)=originalBoxPos (V (U v)) := by
    apply congrArg axisBoxJoin
    refine Prod.ext ?_ ?_
    · rfl
    exact (native_ball_curve_readback F R r hc hs v).trans (hV (U v)).2.symm
  rw [ev]; exact (hV (U v)).1
theorem incomingTubeSpatialPosting (b : UnitS3 × capAttachmentTimeOpen x d) (z v : Model 2)
    (hz : 0<z 1) (eq : originalCollarAmbient x d S.completion false b=originalEndTube (d:=d.disk) false z v) :
    b.1=tubeMap unknotRepresentative (Circle.exp (z 0),v) := by
  have ht : Completion.positiveTimeToEndTime (⟨z 1,hz⟩ : Completion.PositiveTime)=
      (⟨max (z 1) 0,by change (0:ℝ)≤max (z 1) 0; exact le_max_right _ _⟩ : Completion.EndTime) :=
    Subtype.ext (max_eq_left hz.le).symm
  have ee : openEndMap (d:=d.disk) false (b.1,capAttachmentShift x d b.2)=
      openEndMap (d:=d.disk) false (tubeMap unknotRepresentative (Circle.exp (z 0),v),⟨z 1,hz⟩) := by
    change _=originalEndTube (d:=d.disk) false z v at eq
    refine eq.trans ?_
    simp only[openEndMap,endKnot,originalEndTube,Bool.false_eq_true,ite_false,Completion.innerOpenEnd,ht]
  exact congrArg Prod.fst ((actualOpenEnd_isOpenEmbedding S.completion false).injective ee)
include hS hPositive in
theorem incomingSpatialNativeMeridian_class (z : Model 2) (hz : 0<z 1) (a : axisPlane) (ha : a.val∈(C).chart.source)
    (e : originalEndTube (d:=d.disk) false z 0=(C).chart a.val) (R : ℝ) (hR : 0<R)
    (k : C(axisBox a R,UnitS3 × capAttachmentTimeOpen x d))
    (Q : C(punctBox (a:=a) (R:=R),Complement unknotRepresentative))
    (hk : ∀ q,(Q q).val=(k (incDiskBox q)).1 ∧ originalCollarAmbient x d S.completion false (k (incDiskBox q))=(C).chart (origPunctPos q)) :
    ∃ ε>0,∀ r (hr : 0<r),r<ε → ∃ hrR : r<R,
      integralSingularHomologyMap 1 (Q.comp (((centerNative (a:=a) hR).comp (ballToNative R)).comp (positiveBallCircle R r hr hrR))) positiveCircleClass =
      originalExteriorPositiveMeridianClass unknotRepresentative (Circle.exp (z 0)) := by
  obtain ⟨ε,hε,hall⟩ := incomingPhysicalMeridian_punctBoxClass x d n S hS hPositive p z hz a ha e R hR
  refine ⟨min ε (tubeRadius unknotRepresentative),lt_min hε (tubeRadius_pos _),?_⟩
  intro r hr he
  obtain ⟨hrR,W,hW,eq⟩ := hall r hr (he.trans_le (min_le_left _ _))
  have hrK := he.trans_le (min_le_right ε (tubeRadius unknotRepresentative))
  have spatial : Q.comp W=originalRadiusMeridian unknotRepresentative (Circle.exp (z 0)) r hr hrK := by
    apply ContinuousMap.ext; intro v; apply Subtype.ext
    apply Eq.trans _ (originalRadiusMeridian_readback unknotRepresentative (Circle.exp (z 0)) r hr hrK v).symm
    change (Q (W v)).val=_
    rw [(hk _).1,←nativeActualCircle_coordinates]
    exact incomingTubeSpatialPosting x d n S _ z _ hz ((hk _).2.trans (hW v))
  refine ⟨hrR,?_⟩
  rw [integralSingularHomologyMap_comp,LinearMap.comp_apply,←eq,←LinearMap.comp_apply,←integralSingularHomologyMap_comp,spatial]
  exact originalRadiusMeridian_homology_positive _ _ _ _ _
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG01
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG01.incomingSpatialNativeMeridian_class
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG01.locateActualIncomingCenter
