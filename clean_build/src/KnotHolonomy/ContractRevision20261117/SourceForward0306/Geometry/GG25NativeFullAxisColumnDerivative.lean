import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25BundledPhysicalGaugeDifferential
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
local notation "U" => outgoingPuncture x d S p₁ (a:=a) (r:=r)




open GG21AdjointConjugation
local instance actualColumnNormedGroup : NormedAddCommGroup ActualModelEnd := ContinuousLinearMap.toNormedAddCommGroup
local instance actualColumnNormedSpace : NormedSpace ℝ ActualModelEnd := ContinuousLinearMap.toNormedSpace
local instance actualColumnOneNormedGroup : NormedAddCommGroup (Model 4 →L[ℝ] ActualModelEnd) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance actualColumnOneNormedSpace : NormedSpace ℝ (Model 4 →L[ℝ] ActualModelEnd) :=
  ContinuousLinearMap.toNormedSpace
include hS hAb hPositive D20 post in
theorem actual_glued_differential (W : Set (Model 4)) (ow : IsOpen W) (nw : W.Nonempty)
    (fit : ∀ y∈W, boxFits a r y) (endW : ∀ y∈W, F₁ y ∈ actualEndOpen S.completion true)
    (sm : ∀ y∈W, ContDiffAt ℝ ∞ (boxTotal f) y) :
    ∃ (u v : Model 4 → Model 4) (dat : PairedPosting x d S p₁ p₂ u v) (J : Model 4 → ActualModelEnd),
    (∀ y ∈ U, u y = y ∧ v y = boxTotal f y) ∧ ContinuousOn J W ∧
    (∀ y∈W, normalProjection y ≠ 0 → ∀ l, J y l = gaugeAlong x d S p₁ p₂ u v dat y l) ∧
    (∀ y∈W, ∃ E : AdjointModel ≃ₗᵢ[ℝ] AdjointModel, (∀ l, E l=J y l) ∧
        ∀ i j, E (GG16.actualModelBracket i j)=GG16.actualModelBracket (E i) (E j)) ∧
    ∀ y∈W, ∀ l, HasFDerivAt (fun z=>J z l) (trueGaugeDifferential x d S p₁ p₂ hS f J l y) y := by
  obtain ⟨t₀,wt,nt⟩ := actualNormalComplement_dense.inter_open_nonempty W ow nw
  have useU (y) (hy : y∈W) (n : normalProjection y≠0) : y∈U := ⟨fit y hy,n,endW y hy⟩
  have ht := useU t₀ wt nt
  obtain ⟨u,v,dat,uv,O,J,oo,inside,jc,reg,frame⟩ := actual_outgoing_glued_field x d S p₁ p₂ hS hAb hPositive anchor D20 f post t₀ ht
  have wo : W ⊆ O := fun y hy => inside y (fit y hy) (endW y hy)
  obtain ⟨g,h,p,conn⟩ := originalOutgoingConnectionOnFilledLift x d S p₁ p₂ hS hAb hPositive anchor D20 f post t₀ ht
  have agree (y) (hy : y∈U) (l : AdjointModel) : J y l = gaugeAlong x d S p₁ p₂ g h p y l := by
    have eq := gaugeAlong_same_postings x d S p₁ p₂ u v g h dat p y
      ((uv y hy).1.trans (conn y hy).1.eq_of_nhds.symm)
      ((uv y hy).2.trans (conn y hy).2.1.eq_of_nhds.symm)
    exact (reg y (inside y hy.1 hy.2.2) hy.2.1 l).trans (congrArg (fun E : AdjointModel ≃ₗᵢ[ℝ] AdjointModel => E l) eq)
  have germ (t) (ht : t∈U) (l) : (fun z => J z l) =ᶠ[𝓝 t] (fun z => gaugeAlong x d S p₁ p₂ g h p z l) :=
    Filter.eventuallyEq_of_mem ((outgoingPuncture_open x d S p₁ p₂ f post).mem_nhds ht) (fun y hy => agree y hy l)
  refine ⟨u,v,dat,J,uv,jc.mono wo,fun y hy n l => reg y (wo hy) n l,fun y hy => frame y (wo hy),?_⟩
  apply differentiate_glued_in_window x d S p₁ p₂ hS f post W ow J (jc.mono wo) fit sm
  · intro t wt n l
    have htu := useU t wt n
    have u₁ := (conn t htu).1
    have v₂ := (conn t htu).2.1
    have sf := actualOutgoing_gauge_jointSmooth x d S p₁ p₂ hS hAb hPositive anchor D20 g h p t l
      (contDiffAt_id.congr_of_eventuallyEq u₁) ((sm t wt).congr_of_eventuallyEq v₂)
    have df : DifferentiableAt ℝ (fun y => gaugeAlong x d S p₁ p₂ g h p y l) t := (sf.comp t (contDiffAt_id.prodMk (contDiffAt_const (c:=l)))).differentiableAt (by simp)
    exact df.congr_of_eventuallyEq (germ t htu l)
  · intro t wt n w l
    have htu := useU t wt n
    unfold originalExtendedRHS
    rw [(germ t htu l).fderiv_eq,agree t htu l,agree t htu]
    exact eq_sub_of_add_eq ((conn t htu).2.2 w l)
#print axioms actual_glued_differential
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25Canonical
