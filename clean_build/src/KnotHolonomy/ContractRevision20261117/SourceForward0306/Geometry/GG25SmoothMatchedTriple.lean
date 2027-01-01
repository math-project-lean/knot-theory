import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25BasedSignedWindow
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25ComposedPhysicalFibreEquality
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
local instance tripleBuiltNormedGroup : NormedAddCommGroup ActualModelEnd := ContinuousLinearMap.toNormedAddCommGroup
local instance tripleBuiltNormedSpace : NormedSpace ℝ ActualModelEnd := ContinuousLinearMap.toNormedSpace
local instance tripleBuiltOneNormedGroup : NormedAddCommGroup (Model 4 →L[ℝ] ActualModelEnd) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance tripleBuiltOneNormedSpace : NormedSpace ℝ (Model 4 →L[ℝ] ActualModelEnd) :=
  ContinuousLinearMap.toNormedSpace
include hPositive D20 in
theorem compose_outgoing_native_windows [NeZero n] (p₃ : Completion.Surface d.disk) (a b : axisPlane)
    (hb : b.val∈actualStrictTail S p₂) (hq : F₁ a.val=F₂ b.val)
    (P : PhysicalOutgoingWindow x d S p₁ p₂ hS hAb anchor a)
    (Q : PhysicalOutgoingWindow x d S p₂ p₃ hS hAb anchor b) :
    ∃ R : PhysicalOutgoingWindow x d S p₁ p₃ hS hAb anchor a,
      ∀ y∈R.W, y∈P.W ∧ boxTotal P.base y∈Q.W ∧
        boxTotal R.base y=boxTotal Q.base (boxTotal P.base y) ∧ R.J y=(Q.J (boxTotal P.base y)).comp (P.J y) := by
  obtain ⟨ε,pos,h,ph,matchB⟩ := physical_composed_posting x d S p₁ p₂ p₃ P.positive Q.positive P.base Q.base P.post Q.post hb hq
  let F := boxTotal P.base
  have z := actualBox_post_at x d S p₁ p₂ P.base P.post a.val (P.fits _ P.center)
  have ab : F a.val=b.val := actualStrictTail_axis_fibre_unique x d S p₂ _ _ z.2.1 hb (z.2.2.2.mpr a.property) b.property (z.2.2.1.trans hq)
  let W := {t | boxFits a ε t} ∩ (P.W ∩ F ⁻¹' Q.W)
  have op : IsOpen W := (boxFits_open _ _).inter
    ((continuousOn_of_forall_continuousAt fun t ht => (P.smooth t ht).continuousAt).isOpen_inter_preimage P.isOpen Q.isOpen)
  have aw : a.val∈W := ⟨boxFits_center a pos,P.center,by change F a.val∈Q.W; rw [ab]; exact Q.center⟩
  have endW (y) (hy : y∈W) := P.endW y hy.2.1
  have sm (y) (hy : y∈W) : ContDiffAt ℝ ∞ (boxTotal h) y := by
    apply ((Q.smooth _ hy.2.2).comp y (P.smooth y hy.2.1)).congr_of_eventuallyEq
    filter_upwards [op.mem_nhds hy] with t ht; exact (matchB t ht.1).2.2
  obtain ⟨u,v,dat,J,uv,jc,reg,fr,der⟩ := actual_glued_differential x d S p₁ p₃ hS hAb hPositive anchor D20 h ph W op ⟨_,aw⟩ (fun _ h => h.1) endW sm
  have rd (y) (hy : y∈W) (ny : normalProjection y ≠ 0) := And.intro (uv y ⟨hy.1,ny,endW y hy⟩).1
    (And.intro (uv y ⟨hy.1,ny,endW y hy⟩).2 (reg y hy ny))
  obtain ⟨g,k,p,sg⟩ := replace_posting_by_signed x d S p₁ p₃ hS hAb hPositive anchor D20 h ph W op ⟨_,aw⟩ (fun _ h=>h.1) endW u v dat J rd
  let R : PhysicalOutgoingWindow x d S p₁ p₃ hS hAb anchor a :=
    ⟨ε,pos,h,ph,W,op,aw,fun _ h=>h.1,endW,sm,g,k,p,J,
    original_operator_bootstrap x d S p₁ p₃ hS h ph J W op jc (fun _ h=>h.1) sm der,
    fun y hy n=>⟨(sg y hy n).1,(sg y hy n).2.1,(sg y hy n).2.2.1⟩,fun y hy n=>(sg y hy n).2.2.2,der⟩
  let M := fun y => (Q.J (F y)).comp (P.J y)
  have co : ContinuousOn M W := ((Q.smoothJ.continuousOn.comp
    ((continuousOn_of_forall_continuousAt fun t ht => (P.smooth t ht).continuousAt).mono (fun _ hy=>hy.2.1))
    (fun _ h=>h.2.2)).clm_comp (P.smoothJ.continuousOn.mono (fun _ h=>h.2.1)))
  let T := W ∩ {y : Model 4 | normalProjection y≠0}
  have den : W ⊆ closure T := actualNormalComplement_dense.open_subset_closure_inter op
  have eq (y) (hy : y∈T) : J y=M y := by
    have w := hy.1
    have nf : normalProjection (F y)≠0 := fun z => hy.2 ((actualBox_post_at x d S p₁ p₂ P.base P.post y (P.fits y w.2.1)).2.2.2.mp z)
    obtain ⟨u1,v1,j1⟩ := P.read y w.2.1 hy.2
    obtain ⟨u2,v2,j2⟩ := Q.read (F y) w.2.2 nf
    obtain ⟨u3,v3,j3⟩ := R.read y w hy.2
    apply ContinuousLinearMap.ext; intro l
    change R.J y l=Q.J (F y) (P.J y l)
    rw [j3,j1,j2]
    exact (three_posting_comp x d S p₁ p₂ p₃ P.u P.v Q.u Q.v R.u R.v P.posting Q.posting R.posting y (F y)
      (u1.trans u3.symm) (v1.trans u2.symm) (v2.trans ((matchB y w.1).2.2.symm.trans v3.symm)) l).symm
  refine ⟨R,?_⟩; intro y hy
  refine ⟨hy.2.1,hy.2.2,(matchB y hy.1).2.2,?_⟩
  haveI := mem_closure_iff_nhdsWithin_neBot.mp (den hy)
  exact tendsto_nhds_unique_of_eventuallyEq ((jc.continuousAt (op.mem_nhds hy)).continuousWithinAt (s:=T))
    ((co.continuousAt (op.mem_nhds hy)).continuousWithinAt (s:=T)) (eventually_nhdsWithin_of_forall eq)
#print axioms compose_outgoing_native_windows
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25Canonical
