import P015FullProductAtlas
import P015OriginalProductMeasure
import P015ProductOrientation

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
open Set Function MeasureTheory Topology
open scoped ContDiff Manifold

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG41Product
open GG41ProductMeasure

/-- A full native cylinder is constructed from its genuine finite boundary
atlas, positive boundary tensor and absolute metric volume. -/
structure FullCylinderGeometry (Y I : Type) [TopologicalSpace Y] [MeasurableSpace Y] where
  boundaryChart : I → OpenPartialHomeomorph Y BoundaryCoord
  cover : ∀ y : Y, ∃ i : I, y ∈ (boundaryChart i).source
  overlap_smooth : ∀ i j, ContDiffOn ℝ ∞
    (fun u => boundaryChart j ((boundaryChart i).symm u))
    ((boundaryChart i).symm.trans (boundaryChart j)).source
  boundaryMetric : I → BoundaryCoord → BoundaryForm
  smooth : ∀ i, ContDiffOn ℝ ∞ (boundaryMetric i) (boundaryChart i).target
  symmetric : ∀ i p u v, boundaryMetric i p u v = boundaryMetric i p v u
  positive : ∀ i p, p ∈ (boundaryChart i).target → ∀ v, v ≠ 0 →
    0 < boundaryMetric i p v v
  covariant : ∀ i j p u v, p ∈ ((boundaryChart i).symm.trans (boundaryChart j)).source →
    let T := fun z => boundaryChart j ((boundaryChart i).symm z)
    boundaryMetric j (T p) (fderiv ℝ T p u) (fderiv ℝ T p v) = boundaryMetric i p u v
  boundaryMeasure : Measure Y
  finite : IsFiniteMeasure boundaryMeasure
  absolute_chart : ∀ i (Q : Set BoundaryCoord), MeasurableSet Q → Q ⊆ (boundaryChart i).target →
    boundaryMeasure ((boundaryChart i).symm '' Q) =
      ∫⁻ u in Q, boundaryDensity (boundaryMetric i) u

namespace FullCylinderGeometry
variable {Y I : Type} [TopologicalSpace Y] [MeasurableSpace Y]
  (C : FullCylinderGeometry Y I)

abbrev Carrier := Y × ℝ

def atlas : ChartedSpace Model (Y × ℝ) := translatedProductAtlas C.boundaryChart C.cover

def translatedChart (i : I) (a : ℝ) := chart (C.boundaryChart i) a

def tail (i : I) (a c : ℝ) := tailChart (C.boundaryChart i) a c

def metric (i : I) (p : Model) := productForm (C.boundaryMetric i p.1)

def measure : Measure (Y × ℝ) := C.boundaryMeasure.prod volume

theorem literal_full_product : C.measure = C.boundaryMeasure.prod (volume : Measure ℝ) := rfl

theorem metric_raw_time (i : I) (p : Model) (u : BoundaryCoord) (s : ℝ) :
    C.metric i p (0,1) (0,1) = 1 ∧ C.metric i p (u,0) (0,s) = 0 ∧
      C.metric i p (0,s) (u,0) = 0 := by simp [metric]

theorem metric_symmetric (i : I) (p u v : Model) : C.metric i p u v = C.metric i p v u :=
  productForm_symm _ (C.symmetric i p.1) u v

theorem metric_positive (i : I) (p v : Model) (hp : p.1 ∈ (C.boundaryChart i).target)
    (hv : v ≠ 0) : 0 < C.metric i p v v :=
  productForm_pos _ (C.positive i p.1 hp) v hv

/-- The actual full product tensor is C∞ in all coordinate variables on each
whole fixed product chart, including the unbounded raw-time direction. -/
theorem metric_smooth (i : I) :
    ContDiffOn ℝ ∞ (C.metric i) ((C.boundaryChart i).target ×ˢ (univ : Set ℝ)) := by
  have hs : ContDiffOn ℝ ∞ (fun p : Model => C.boundaryMetric i p.1)
      ((C.boundaryChart i).target ×ˢ (univ : Set ℝ)) :=
    (C.smooth i).comp contDiffOn_fst (fun _ hp => hp.1)
  apply contDiffOn_clm_apply.mpr
  intro u
  apply contDiffOn_clm_apply.mpr
  intro v
  exact ((hs.clm_apply contDiffOn_const).clm_apply contDiffOn_const).add contDiffOn_const

theorem metric_smooth_in_translatedChart (i : I) (a : ℝ) :
    ContDiffOn ℝ ∞ (C.metric i) (C.translatedChart i a).target :=
  C.metric_smooth i

theorem metric_smooth_in_tail (i : I) (a c : ℝ) :
    ContDiffOn ℝ ∞ (C.metric i) (C.tail i a c).target :=
  (C.metric_smooth i).mono (fun _ hp => ⟨hp.1,mem_univ _⟩)

theorem metric_translation_both_slots (i : I) (a : ℝ) (p u v : Model) :
    C.metric i (rawTranslate a p)
      (fderiv ℝ (rawTranslate a : Model → Model) p u)
      (fderiv ℝ (rawTranslate a : Model → Model) p v) = C.metric i p u v := by
  rw [rawTranslate_fderiv]
  rfl

theorem metric_allFinite_translation_jets (i : I) (a : ℝ) (k : ℕ) (U : Set Model) (p : Model) :
    iteratedFDerivWithin ℝ k (C.metric i) (rawTranslate a '' U) (rawTranslate a p) =
      iteratedFDerivWithin ℝ k (C.metric i) U p := by
  rw [←iteratedFDerivWithin_rawTranslate]
  rfl

theorem measure_translation (a : ℝ) :
    MeasurePreserving (rawTranslate a : Y × ℝ → Y × ℝ) C.measure C.measure := by
  letI := C.finite
  exact rawTranslate_measurePreserving C.boundaryMeasure a

theorem tail_domain_inverse (i : I) (a c : ℝ) :
    (C.tail i a c).source = (C.boundaryChart i).source ×ˢ Ioi c ∧
    (C.tail i a c).target = (C.boundaryChart i).target ×ˢ Ioi (c+a) ∧
    (∀ p, C.tail i a c p = (C.boundaryChart i p.1,p.2+a)) ∧
    (∀ q, (C.tail i a c).symm q = ((C.boundaryChart i).symm q.1,q.2-a)) :=
  ⟨rfl,rfl,fun _ => rfl,fun _ => rfl⟩

theorem tail_left_inverse (i : I) (a c : ℝ) (p : Y × ℝ)
    (hp : p ∈ (C.tail i a c).source) : (C.tail i a c).symm (C.tail i a c p) = p :=
  (C.tail i a c).left_inv hp

theorem tail_right_inverse (i : I) (a c : ℝ) (q : Model)
    (hq : q ∈ (C.tail i a c).target) : C.tail i a c ((C.tail i a c).symm q) = q :=
  (C.tail i a c).right_inv hq

theorem absolute_product_gram (i : I) (p : Model) :
    ENNReal.ofReal (Real.sqrt |(actualProductGram (C.boundaryMetric i p.1)).det|) =
      boundaryDensity (C.boundaryMetric i) p.1 := by
  rw [actualProductGram_density]
  rfl


theorem atlas_smooth :
    letI := C.atlas
    IsManifold (modelWithCornersSelf ℝ Model) ∞ (Y × ℝ) :=
  translatedProductAtlas_smooth C.boundaryChart C.cover C.overlap_smooth

theorem translatedChart_all (i : I) (a : ℝ) : C.translatedChart i a ∈ C.atlas.atlas :=
  translatedProductAtlas_mem C.boundaryChart C.cover i a

theorem full_chart_cover (a : I → ℝ) (p : Y × ℝ) :
    ∃ i, p ∈ (C.translatedChart i (a i)).source :=
  chart_cover C.boundaryChart C.cover a p

theorem actual_overlap_both_slots (i j : I) (a b : ℝ) (p u v : Model)
    (hp : p ∈ ((C.translatedChart i a).symm.trans (C.translatedChart j b)).source) :
    let T := fun q => ((C.translatedChart i a).symm.trans (C.translatedChart j b)) q
    let F := fun q => C.boundaryChart j ((C.boundaryChart i).symm q)
    fderiv ℝ T p u = (fderiv ℝ F p.1 u.1,u.2) ∧
    fderiv ℝ T p v = (fderiv ℝ F p.1 v.1,v.2) :=
  chart_transition_both_slots _ _ _ _ _ _ _ (C.overlap_smooth i j) hp


/-- The actual full native tensor transforms in both tangent slots on every
translated-chart overlap, so it defines one metric on the full cylinder. -/
theorem metric_overlap_both_slots (i j : I) (a b : ℝ) (p u v : Model)
    (hp : p ∈ ((C.translatedChart i a).symm.trans (C.translatedChart j b)).source) :
    let T := fun q => ((C.translatedChart i a).symm.trans (C.translatedChart j b)) q
    C.metric j (T p) (fderiv ℝ T p u) (fderiv ℝ T p v) = C.metric i p u v := by
  have hp' : p.1 ∈ ((C.boundaryChart i).symm.trans (C.boundaryChart j)).source := by
    change p ∈ ((chart (C.boundaryChart i) a).symm.trans (chart (C.boundaryChart j) b)).source at hp
    rw [chart_transition_source_set] at hp
    exact hp.1
  dsimp only
  have h := C.actual_overlap_both_slots i j a b p u v hp
  dsimp only at h
  rw [h.1,h.2]
  change C.boundaryMetric j (C.boundaryChart j ((C.boundaryChart i).symm p.1))
    (fderiv ℝ (fun z => C.boundaryChart j ((C.boundaryChart i).symm z)) p.1 u.1)
    (fderiv ℝ (fun z => C.boundaryChart j ((C.boundaryChart i).symm z)) p.1 v.1) + u.2*v.2 =
    C.boundaryMetric i p.1 u.1 v.1 + u.2*v.2
  rw [C.covariant i j p.1 u.1 v.1 hp']

theorem absolute_rectangle (i : I) (Q : Set BoundaryCoord) (J : Set ℝ)
    (hQ : MeasurableSet Q) (hsub : Q ⊆ (C.boundaryChart i).target) :
    C.measure (((C.boundaryChart i).symm '' Q) ×ˢ J) =
      (∫⁻ u in Q, boundaryDensity (C.boundaryMetric i) u) * volume J := by
  rw [measure,Measure.prod_prod,C.absolute_chart i Q hQ hsub]


#print axioms metric_smooth
#print axioms metric_smooth_in_translatedChart
#print axioms metric_smooth_in_tail

end FullCylinderGeometry
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG41Product
