import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25ComposedOriginalPosting
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25Canonical
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.ContractRevision20261020 NativeEndParameterGeometry PositiveWeightSupply
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.Development ReferenceConnection SingularAnalysis.NormalCone
open GG17 GG20 GG22 GG24 GG01 GG13CoverNative
universe u


open GG13 GG14
variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) {n : ℕ}
  (S : ASDSetup.Raw.{u} d.disk n x.omega)
  (p₁ p₂ : Completion.Surface d.disk)
local notation "N" => normalUniformizingCoordinates n
set_option quotPrecheck false
local notation "C₁" => (S.atlas.charts p₁).chart
local notation "C₂" => (S.atlas.charts p₂).chart
local notation "F₁" => uniformizingMap S.completion n C₁
local notation "F₂" => uniformizingMap S.completion n C₂

open KnotHolonomy.ContractRevision20261109.SourceNativeProductAngleCover
open KnotHolonomy.ContractRevision20261020 NativeOriginalConeCoverMetric NativeNormalCoverMetricRegularity
local notation "m(" p ")" => actualCoverMetricTensor n (S.metricData.surfaceMetrics p) (S.metricData.normalConnections p)
open MeasureTheory
open GG26CanonicalFibre KnotHolonomy.FullContracts20261013.ASDNormalConventions
variable (hS : S.GeometryConditions) (hAb : AbelianBoundary S) (hPositive : PositiveNormalConvention S)
  (anchor : Circle) (D20 : GG20Data x d S anchor)
variable {a : axisPlane} {r : ℝ} (f : C(axisBox a r,Model 4)) (post : axisBoxPosting x d S p₁ p₂ f)




open GG21AdjointConjugation
local instance windowFrameNormedGroup : NormedAddCommGroup ActualModelEnd := ContinuousLinearMap.toNormedAddCommGroup
local instance windowFrameNormedSpace : NormedSpace ℝ ActualModelEnd := ContinuousLinearMap.toNormedSpace
local instance windowOneNormedGroup : NormedAddCommGroup (Model 4 →L[ℝ] ActualModelEnd) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance windowOneNormedSpace : NormedSpace ℝ (Model 4 →L[ℝ] ActualModelEnd) :=
  ContinuousLinearMap.toNormedSpace
structure PhysicalOutgoingWindow (a : axisPlane) where
  radius : ℝ
  positive : 0 < radius
  base : C(axisBox a radius,Model 4)
  post : axisBoxPosting x d S p₁ p₂ base
  W : Set (Model 4)
  isOpen : IsOpen W
  center : a.val∈W
  fits : ∀ y∈W, boxFits a radius y
  endW : ∀ y∈W, F₁ y∈actualEndOpen S.completion true
  smooth : ∀ y∈W, ContDiffAt ℝ ∞ (boxTotal base) y
  u : Model 4 → Model 4
  v : Model 4 → Model 4
  posting : PairedPosting x d S p₁ p₂ u v
  J : Model 4 → ActualModelEnd
  smoothJ : ContDiffOn ℝ ∞ J W
  read : ∀ y∈W, normalProjection y ≠ 0 → u y=y ∧ v y=boxTotal base y ∧ ∀ l, J y l=gaugeAlong x d S p₁ p₂ u v posting y l
  signed : ∀ y∈W, normalProjection y ≠ 0 → reciprocalSignedAt x d S p₁ p₂ hS hAb anchor u v posting y
  derivative : ∀ y∈W,∀ l,HasFDerivAt (fun z=>J z l) (trueGaugeDifferential x d S p₁ p₂ hS base J l y) y
include hPositive D20 in
theorem actual_outgoing_window [NeZero n] (b : axisPlane) (ha : a.val∈actualStrictTail S p₁)
    (hb : b.val∈actualStrictTail S p₂) (hq : F₁ a.val=F₂ b.val) (he : F₁ a.val∈actualEndOpen S.completion true) :
    Nonempty (PhysicalOutgoingWindow x d S p₁ p₂ hS hAb anchor a) := by
  obtain ⟨r,s,f,g,U,V,ou,ov,au,bv,fu,fv,pf,pg,mf,mg,lt,rt,iso⟩ :=
    exists_actualAllPointDistance x d S p₁ p₂ hS a b ha hb hq
  have sm (z) (hz : z∈U) := real_isometry_smooth_at x d S p₁ p₂ hS U V ou ov (boxTotal f) (boxTotal g) z hz (mf hz)
      (boxTotal_contAt f z (fu hz)) (boxTotal_contAt g _ (fv (mf hz))) (lt hz) rt iso
  let W := U ∩ F₁ ⁻¹' (actualEndOpen S.completion true)
  have ow : IsOpen W := by
    apply ContinuousOn.isOpen_inter_preimage _ ou (actualEndOpen S.completion true).isOpen
    apply continuousOn_of_forall_continuousAt; intro z hz
    have sc := (actualBox_post_at x d S p₁ p₂ f pf z (fu hz)).1.1
    exact ((C₁).chart.continuousOn.continuousAt ((C₁).chart.open_source.mem_nhds sc)).comp (normalUniformizingCoordinates_continuous n).continuousAt
  have aw : a.val∈W := ⟨au,he⟩
  have fit (t) (ht : t∈W) := fu ht.1
  have sW (t) (ht : t∈W) := sm t ht.1
  obtain ⟨u,v,dat,J,uv,jc,reg,fr,der⟩ := actual_glued_differential x d S p₁ p₂ hS hAb hPositive anchor D20 f pf W ow ⟨_,aw⟩ fit (fun _ h => h.2) sW
  have read (y) (hy : y∈W) (ny : normalProjection y ≠ 0) := And.intro (uv y ⟨fit y hy,ny,hy.2⟩).1
    (And.intro (uv y ⟨fit y hy,ny,hy.2⟩).2 (reg y hy ny))
  obtain ⟨u',v',dat',signed⟩ := replace_posting_by_signed x d S p₁ p₂ hS hAb hPositive anchor D20 f pf W ow ⟨_,aw⟩ fit (fun _ h => h.2) u v dat J read
  have hr : 0<r := (norm_nonneg _).trans_lt (fit _ aw).2
  refine ⟨⟨r,hr,f,pf,W,ow,aw,fit,fun _ h => h.2,sW,u',v',dat',J,
    original_operator_bootstrap x d S p₁ p₂ hS f pf J W ow jc fit sW der,?_,?_,der⟩⟩
  · intro y hy n; obtain ⟨a,b,r,_⟩ := signed y hy n; exact ⟨a,b,r⟩
  · intro y hy n; exact (signed y hy n).2.2.2
#print axioms actual_outgoing_window
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25Canonical
