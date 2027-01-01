import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25SmoothTrueOperatorInduction
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25GluedSignedPostingReadback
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
local instance finalFrameNormedGroup : NormedAddCommGroup ActualModelEnd := ContinuousLinearMap.toNormedAddCommGroup
local instance finalFrameNormedSpace : NormedSpace ℝ ActualModelEnd := ContinuousLinearMap.toNormedSpace
local instance finalOneNormedGroup : NormedAddCommGroup (Model 4 →L[ℝ] ActualModelEnd) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance finalOneNormedSpace : NormedSpace ℝ (Model 4 →L[ℝ] ActualModelEnd) :=
  ContinuousLinearMap.toNormedSpace
include hAb hPositive D20 in
theorem actual_smooth_signed_outgoing_clutch [NeZero n] (b : axisPlane) (ha : a.val∈actualStrictTail S p₁)
    (hb : b.val∈actualStrictTail S p₂) (hq : F₁ a.val=F₂ b.val) (he : F₁ a.val∈actualEndOpen S.completion true) :
    ∃ r s : ℝ, ∃ (f : C(axisBox a r,Model 4)) (g : C(axisBox b s,Model 4)) (W U V : Set (Model 4)),
      IsOpen W ∧ a.val∈W ∧ W⊆U ∧ IsOpen U ∧ IsOpen V ∧ b.val∈V ∧
      axisBoxPosting x d S p₁ p₂ f ∧ axisBoxPosting x d S p₂ p₁ g ∧
      LeftInvOn (boxTotal g) (boxTotal f) U ∧ LeftInvOn (boxTotal f) (boxTotal g) V ∧
      ContDiffOn ℝ ∞ (boxTotal f) U ∧
      ∃ (u v : Model 4 → Model 4) (dat : PairedPosting x d S p₁ p₂ u v) (J : Model 4 → ActualModelEnd),
        (∀ y∈W, normalProjection y ≠ 0 → u y = y ∧ v y = boxTotal f y ∧ ∀ l, J y l=gaugeAlong x d S p₁ p₂ u v dat y l) ∧
        (∀ y∈W, normalProjection y ≠ 0 → reciprocalSignedAt x d S p₁ p₂ hS hAb anchor u v dat y) ∧
        ContDiffOn ℝ ∞ J W ∧
        (∀ y∈W, ∃ E : AdjointModel ≃ₗᵢ[ℝ] AdjointModel, (∀ l, E l=J y l) ∧
          ∀ i j, E (GG16.actualModelBracket i j)=GG16.actualModelBracket (E i) (E j)) ∧
        ∀ y∈W,∀ l, HasFDerivAt (fun z=>J z l) (trueGaugeDifferential x d S p₁ p₂ hS f J l y) y := by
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
  refine ⟨r,s,f,g,W,U,V,ow,aw,inter_subset_left,ou,ov,bv,pf,pg,lt,rt,(fun z hz => (sm z hz).contDiffWithinAt),u',v',dat',J,?_,?_,?_,fr,der⟩
  · intro y hy n; obtain ⟨a,b,r,_⟩ := signed y hy n; exact ⟨a,b,r⟩
  · intro y hy n; exact (signed y hy n).2.2.2
  · exact original_operator_bootstrap x d S p₁ p₂ hS f pf J W ow jc fit sW der
#print axioms actual_smooth_signed_outgoing_clutch
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25Canonical
