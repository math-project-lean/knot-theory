import P037ProductMetricSmooth
import P037IncomingShortAtlas
import P015SameWitnessCylinder

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096
open Set Function Filter Topology Manifold
open scoped Topology Manifold ContDiff

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P037IncomingMetric
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceOpenCollarGluing
open SourceActualCapSphereRegularity
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment
open SourceActualIncomingUnknotCollar001 SourceActualIncomingAttachment001
open SourceActualIncomingGlobalMetric001 SourceActualIncomingMetricWindows001
open Geometry.GG41 Geometry.GG41Original Geometry.GG41Product
open P037MetricGluing P037OpenPartial P037IncomingAuxiliary P037IncomingGeometry P037IncomingShort

universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (anchor : Circle)
  (B : GG41OriginalSelection x d n S hn anchor) (hS : S.GeometryConditions)

local notation "K" => (𝓡 4)
local notation "J" => SphereTimeModel
local notation "V3" => EuclideanSpace ℝ (Fin 3)
local notation "VT" => (V3 × ℝ)
local notation "Tail" => ShortTail B.gamma

/-- The literal original incoming full-ball tensor. -/
def capMetric (p : incomingCapBall) : E4 →L[ℝ] E4 →L[ℝ] ℝ := incomingGlobalTensor x d S hn p

/-- The same native incoming boundary tensor on its own shortened signed tail. -/
def tailMetric (p : Tail) : VT →L[ℝ] VT →L[ℝ] ℝ :=
  realProductForm (incomingNativeBoundaryTensor x d S hn p.1)

theorem capMetric_symmetric (p : incomingCapBall) (v w : E4) :
    capMetric x d n hn S p v w = capMetric x d n hn S p w v :=
  incomingGlobalTensor_symmetric x d S hn p v w

theorem capMetric_positive (p : incomingCapBall) (v : E4) (hv : v ≠ 0) :
    0 < capMetric x d n hn S p v v := incomingGlobalTensor_positive x d S hn p v hv

theorem tailMetric_symmetric (p : Tail) (v w : VT) :
    tailMetric x d n hn S anchor B p v w = tailMetric x d n hn S anchor B p w v :=
  realProductForm_symmetric _ (incomingNativeBoundaryTensor_symmetric x d S hn _) v w

theorem tailMetric_positive (p : Tail) (v : VT) (hv : v ≠ 0) :
    0 < tailMetric x d n hn S anchor B p v v :=
  realProductForm_positive _ (incomingNativeBoundaryTensor_positive x d S hn _) v hv

include hS in
theorem capMetric_chart_smooth :
    ContDiffOn ℝ ∞ (chartTensor K (capMetric x d n hn S) ballChart) ballChart.target :=
  chartTensor_smooth_of_quadratic K _ (capMetric_symmetric x d n hn S)
    (incomingGlobalTensor_quadratic_smooth x d S hS hn) _

include hS in
theorem tailMetric_quadratic_smooth : ContMDiff (J).tangent 𝓘(ℝ,ℝ) ∞
    (fun z : TangentBundle J Tail => tailMetric x d n hn S anchor B z.proj z.snd z.snd) :=
  realProductMetric_quadratic_smooth (𝓡 3) (shortTime B.gamma)
    (incomingNativeBoundaryTensor x d S hn)
    (incomingNativeBoundaryTensor_quadratic_smooth x d S hn hS)

include hS in
theorem tailMetric_chart_smooth (i : IncomingChartIndex × ℝ) :
    ContDiffOn ℝ ∞ (chartTensor J (tailMetric x d n hn S anchor B)
      (P037IncomingShort.tailChart x d B.gamma B.gamma_pos i))
      (P037IncomingShort.tailChart x d B.gamma B.gamma_pos i).target :=
  chartTensor_smooth_of_quadratic J _ (tailMetric_symmetric x d n hn S anchor B)
    (tailMetric_quadratic_smooth x d n hn S anchor B hS) _

private def clockReflect (s : capAttachmentTimeOpen x d) : outwardTime x d :=
  ⟨-s.val,neg_lt_neg s.property.2⟩

private theorem clockReflect_smooth : ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ) ∞ (clockReflect x d) := by
  apply (ContMDiff.subtypeVal_comp_iff (outwardTime x d) _).mp
  exact (contMDiff_subtype_val (U := capAttachmentTimeOpen x d)).neg

private theorem clockReflect_derivative (t : capAttachmentTimeOpen x d) :
    mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ) (clockReflect x d) t = -(ContinuousLinearMap.id ℝ ℝ) := by
  have h := mfderiv_comp t
    (((contMDiff_subtype_val (I := 𝓘(ℝ,ℝ)) (n := ∞) (U := outwardTime x d)) _).mdifferentiableAt (by simp))
    (((clockReflect_smooth x d) t).mdifferentiableAt (by simp))
  rw [GC01.openSubtype_mfderiv_identity] at h
  change mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ) (fun s : capAttachmentTimeOpen x d => -s.val) t =
    mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ) (clockReflect x d) t at h
  have hneg : (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ)
      (fun s : capAttachmentTimeOpen x d => -s.val) t : ℝ →L[ℝ] ℝ) =
      -(ContinuousLinearMap.id ℝ ℝ) := by
    change mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ) (-(Subtype.val : capAttachmentTimeOpen x d → ℝ)) t = _
    rw [mfderiv_neg,GC01.openSubtype_mfderiv_identity]
  exact h.symm.trans hneg

/-- The original incoming attachment reverses only the actual real-time slot. -/
theorem tailLeg_derivative (z : IncomingNativeProduct x d) (v : VT) :
    mfderiv J J (tailLeg x d) z v = (v.1,-v.2) := by
  have he : (tailLeg x d : IncomingNativeProduct x d → ActualIncomingTail x d) =
      Prod.map (id : UnitS3 → UnitS3) (clockReflect x d) := by
    funext p
    rw [tailLeg_value]
    rfl
  rw [he,mfderiv_prodMap mdifferentiableAt_id
    (((clockReflect_smooth x d) z.2).mdifferentiableAt (by simp))]
  change (mfderiv (𝓡 3) (𝓡 3) (id : UnitS3 → UnitS3) z.1 v.1,
    mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ) (clockReflect x d) z.2 v.2) = _
  rw [mfderiv_id,clockReflect_derivative]
  rfl

/-- Restricting the signed ray preserves all native tangent coordinates. -/
theorem shortInclusion_derivative (q : Tail) :
    mfderiv J J (tailInclusionDiffeomorph x d B.gamma B.gamma_pos) q =
      ContinuousLinearMap.id ℝ VT := by
  apply productBetweenOpens_derivative (𝓡 3)
  intro t ht
  exact lt_of_le_of_lt (neg_le_neg B.gamma_lt_width.le) ht

theorem shortInclusion_inverse_derivative (q : ActualIncomingTail x d)
    (hq : q ∈ (tailInclusionDiffeomorph x d B.gamma B.gamma_pos).target) (v : VT) :
    mfderiv J J (tailInclusionDiffeomorph x d B.gamma B.gamma_pos).symm q v = v := by
  let l := tailInclusionDiffeomorph x d B.gamma B.gamma_pos
  have h := partial_right_tangent J J l q hq v
  have he := congrArg (fun D : VT →L[ℝ] VT => D (mfderiv J J l.symm q v))
    (shortInclusion_derivative x d n hn S anchor B (l.symm q))
  exact he.symm.trans h

/-- The genuine shorter overlap retains precisely the original accepted width. -/
theorem overlap_original_time (p : incomingCapBall)
    (hp : p ∈ (P037IncomingShort.overlap x d B.gamma B.gamma_pos).source) :
    ((capLeg x d).symm p).2.val < B.gamma := by
  let l := tailInclusionDiffeomorph x d B.gamma B.gamma_pos
  let z := (capLeg x d).symm p
  let q := (P037IncomingShort.overlap x d B.gamma B.gamma_pos) p
  have he : l q = tailLeg x d z := l.right_inv hp.2
  have ht := congrArg (fun r : ActualIncomingTail x d => r.2.val) he
  rw [tailInclusionDiffeomorph_value x d B.gamma B.gamma_pos B.gamma_lt_width.le,
    tailLeg_value] at ht
  change q.2.val = -z.2.val at ht
  have hq : -B.gamma < q.2.val := q.2.property
  rw [ht] at hq
  change z.2.val < B.gamma
  linarith

include hS in
/-- Both actual tangent slots of the incoming shorter overlap preserve the
same original full-native cap metric; the clock reflection is explicit. -/
theorem overlap_metric (p : incomingCapBall)
    (hp : p ∈ (P037IncomingShort.overlap x d B.gamma B.gamma_pos).source) (v w : E4) :
    tailMetric x d n hn S anchor B (P037IncomingShort.overlap x d B.gamma B.gamma_pos p)
      (mfderiv K J (P037IncomingShort.overlap x d B.gamma B.gamma_pos) p v)
      (mfderiv K J (P037IncomingShort.overlap x d B.gamma B.gamma_pos) p w) =
      capMetric x d n hn S p v w := by
  let c := capLeg x d
  let t := tailLeg x d
  let l := tailInclusionDiffeomorph x d B.gamma B.gamma_pos
  let z := c.symm p
  let q := P037IncomingShort.overlap x d B.gamma B.gamma_pos p
  have hpC : p ∈ c.target := hp.1.1
  have hzT : z ∈ t.source := hp.1.2
  have hpL : smoothOverlap x d p ∈ l.target := hp.2
  have hcp : c z = p := c.right_inv hpC
  have hd0 (a : E4) : mfderiv K J (smoothOverlap x d) p a =
      ((mfderiv K J c.symm p a).1,-(mfderiv K J c.symm p a).2) := by
    have hc := mfderiv_comp p (t.mdifferentiableAt (by simp) hzT)
      (c.symm.mdifferentiableAt (by simp) hpC)
    have ha := congrArg (fun D : E4 →L[ℝ] VT => D a) hc
    change mfderiv K J (smoothOverlap x d) p a = mfderiv J J t z (mfderiv K J c.symm p a) at ha
    exact ha.trans (tailLeg_derivative x d z _)
  have hd (a : E4) : mfderiv K J (P037IncomingShort.overlap x d B.gamma B.gamma_pos) p a =
      ((mfderiv K J c.symm p a).1,-(mfderiv K J c.symm p a).2) := by
    have hc := mfderiv_comp p (l.symm.mdifferentiableAt (by simp) hpL)
      ((smoothOverlap x d).mdifferentiableAt (by simp) hp.1)
    have ha := congrArg (fun D : E4 →L[ℝ] VT => D a) hc
    change mfderiv K J (P037IncomingShort.overlap x d B.gamma B.gamma_pos) p a =
      mfderiv J J l.symm (smoothOverlap x d p) (mfderiv K J (smoothOverlap x d) p a) at ha
    exact ha.trans ((shortInclusion_inverse_derivative x d n hn S anchor B _ hpL _).trans (hd0 a))
  have hqLong : l q = t z := l.right_inv hpL
  have hqFirst := congrArg (fun r : ActualIncomingTail x d => r.1) hqLong
  rw [tailInclusionDiffeomorph_value x d B.gamma B.gamma_pos B.gamma_lt_width.le,
    tailLeg_value] at hqFirst
  change q.1 = z.1 at hqFirst
  have ht := (overlap_original_time x d n hn S anchor B p hp).trans_le B.gamma_le_incoming
  have hm := incomingNativeProductTensor_product x d S hS hn z ht
    (mfderiv K J c.symm p v) (mfderiv K J c.symm p w)
  have hcFun : (incomingAttachmentCapPoint x d : IncomingNativeProduct x d → incomingCapBall) = c := by
    funext a
    exact (capLeg_value x d a).symm
  change incomingGlobalTensor x d S hn (incomingAttachmentCapPoint x d z)
    (mfderiv J K (incomingAttachmentCapPoint x d) z (mfderiv K J c.symm p v))
    (mfderiv J K (incomingAttachmentCapPoint x d) z (mfderiv K J c.symm p w)) = _ at hm
  rw [hcFun] at hm
  have hv := partial_right_tangent J K c p hpC v
  have hw := partial_right_tangent J K c p hpC w
  rw [hv,hw,hcp] at hm
  rw [hd v,hd w]
  change realProductForm (incomingNativeBoundaryTensor x d S hn q.1)
    ((mfderiv K J c.symm p v).1,-(mfderiv K J c.symm p v).2)
    ((mfderiv K J c.symm p w).1,-(mfderiv K J c.symm p w).2) = incomingGlobalTensor x d S hn p v w
  rw [realProductForm_apply,hqFirst,neg_mul_neg]
  exact hm.symm

/-- Native positive smooth metric on the unchanged incoming auxiliary cap,
with the original global cap and its own actual uniform-width product tail. -/
def nativeMetric : NativeMetricData
    (P037IncomingShort.nativeAtlas x d B.gamma B.gamma_pos B.gamma_lt_width.le) := by
  let C := P037IncomingShort.charts x d B.gamma B.gamma_pos B.gamma_lt_width.le
  let cov := P037IncomingShort.charts_cover x d B.gamma B.gamma_pos B.gamma_lt_width.le
  let sm := P037IncomingShort.charts_smooth x d B.gamma B.gamma_pos B.gamma_lt_width.le
  letI := P037IncomingShort.chartedSpace x d B.gamma B.gamma_pos B.gamma_lt_width.le
  let D := P037SmoothGluing.coverPartialDiffeomorph C cov sm
  let T := gluedTensor K J (fun _ : Unit => ballChart) (P037IncomingShort.tailChart x d B.gamma B.gamma_pos)
    (capMetric x d n hn S) (tailMetric x d n hn S anchor B)
  refine nativeOfCoordinateTensors (𝓡 4) D cov T ?_ ?_ ?_ ?_
  · intro i
    rcases i with i | i
    · exact capMetric_chart_smooth x d n hn S hS
    · exact tailMetric_chart_smooth x d n hn S anchor B hS i
  · intro i z _ v w
    exact gluedTensor_symmetric K J (fun _ : Unit => ballChart) (P037IncomingShort.tailChart x d B.gamma B.gamma_pos)
      (capMetric x d n hn S) (tailMetric x d n hn S anchor B)
      (capMetric_symmetric x d n hn S) (tailMetric_symmetric x d n hn S anchor B) i z v w
  · intro i z hz v hv
    rcases i with i | i
    · exact chartTensor_positive K _ (capMetric_positive x d n hn S) _ z hz v hv
    · exact chartTensor_positive J _ (tailMetric_positive x d n hn S anchor B) _ z hz v hv
  · intro i j z hz v w
    let F := liftedChartFamily K J (fun _ : Unit => ballChart) (P037IncomingShort.tailChart x d B.gamma B.gamma_pos)
      (capPoint x d) (shortTailPoint x d B.gamma B.gamma_lt_width.le)
      (capPoint_isOpenEmbedding x d) (shortTailPoint_isOpenEmbedding x d B.gamma B.gamma_lt_width.le)
    have hC : F = C := by funext a; cases a <;> rfl
    change z ∈ ((C i).symm.trans (C j)).source at hz
    change T j (((C i).symm.trans (C j)) z)
      (fderiv ℝ ((C i).symm.trans (C j)) z v) (fderiv ℝ ((C i).symm.trans (C j)) z w) = T i z v w
    rw [←hC] at hz ⊢
    exact liftedTensor_covariant K J (P037IncomingShort.overlap x d B.gamma B.gamma_pos)
      (fun _ : Unit => ballChart) (P037IncomingShort.tailChart x d B.gamma B.gamma_pos)
      (capPoint x d) (shortTailPoint x d B.gamma B.gamma_lt_width.le)
      (capPoint_isOpenEmbedding x d) (shortTailPoint_isOpenEmbedding x d B.gamma B.gamma_lt_width.le)
      (P037IncomingShort.overlap_bridge x d B.gamma B.gamma_pos B.gamma_lt_width.le)
      (capMetric x d n hn S) (tailMetric x d n hn S anchor B)
      (overlap_metric x d n hn S anchor B hS) i j z hz v w

#print axioms capMetric_chart_smooth
#print axioms tailMetric_quadratic_smooth
#print axioms tailLeg_derivative
#print axioms shortInclusion_inverse_derivative
#print axioms overlap_original_time
#print axioms overlap_metric
#print axioms nativeMetric
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P037IncomingMetric
