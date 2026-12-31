import KnotHolonomy.ProofExecution20261113.OriginalASDEndMetricVolumeIsTheLiteralCylinderProduct
import Mathlib.MeasureTheory.Measure.SeparableMeasure

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 8000000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDBoundaryColorL2HasItsActualTimeSlices

open _root_.Topology

private def recordBoundary (label : String) : Lean.Elab.Command.CommandElabM Unit := do
  let time ← IO.monoMsNow
  let err ← IO.getStderr
  err.putStrLn s!"B1013_BOUNDARY {label} {time}"
  err.flush

run_cmd recordBoundary "SOURCE_BEGIN"

local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

private theorem measurable_from_center_distances {A F : Type*} [MeasurableSpace A]
    [MetricSpace F] [SecondCountableTopology F] [MeasurableSpace F] [BorelSpace F]
    {g : A → F} (hg : ∀ c : F, Measurable (fun t => dist (g t) c)) : Measurable g := by
  apply measurable_of_isOpen
  intro s hs
  have hball (x : s) : ∃ r : ℝ, 0 < r ∧ Metric.ball x.val r ⊆ s :=
    Metric.isOpen_iff.mp hs x.val x.property
  choose r hr hsub using hball
  have hcover : s ⊆ ⋃ x : s, Metric.ball x.val (r x) := by
    intro x hx
    exact Set.mem_iUnion.mpr ⟨⟨x,hx⟩, Metric.mem_ball_self (hr ⟨x,hx⟩)⟩
  obtain ⟨J,hJ,hJcover⟩ := (HereditarilyLindelofSpace.isLindelof s).elim_countable_subcover
    (fun x : s => Metric.ball x.val (r x)) (fun _ => Metric.isOpen_ball) hcover
  have heq : s = ⋃ x ∈ J, Metric.ball x.val (r x) :=
    Set.Subset.antisymm hJcover (Set.iUnion₂_subset fun x _ => hsub x)
  rw [heq]
  simp only [Set.preimage_iUnion]
  exact MeasurableSet.biUnion hJ (fun x _ => measurableSet_lt (hg x.val) measurable_const)

section Slices

variable {B A F : Type*} [MeasurableSpace B] [MeasurableSpace A]
  [NormedAddCommGroup F]

private theorem eLpNorm_two {X : Type*} [MeasurableSpace X] {μ : Measure X} {f : X → F}
    (hf : AEStronglyMeasurable f μ) :
    eLpNorm f 2 μ = (∫⁻ x, ‖f x‖ₑ ^ (2 : ℝ) ∂μ) ^ ((1 : ℝ) / 2) := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by simp) hf]
  norm_num

private theorem memLp_two {X : Type*} [MeasurableSpace X] {μ : Measure X} {f : X → F}
    (hf : StronglyMeasurable f) :
    MemLp f 2 μ ↔ (∫⁻ x, ‖f x‖ₑ ^ (2 : ℝ) ∂μ) < ⊤ := by
  have he : eLpNorm f 2 μ < ⊤ ↔ (∫⁻ x, ‖f x‖ₑ ^ (2 : ℝ) ∂μ) < ⊤ := by
    simpa using
      (eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top (p := (2 : ℝ≥0∞))
        (by norm_num) (by simp) hf.aestronglyMeasurable)
  exact he

private theorem lp_enorm_sq {X : Type*} [MeasurableSpace X] {μ : Measure X} (v : Lp F 2 μ) :
    ‖v‖ₑ ^ (2 : ℝ) = ∫⁻ x, ‖v x‖ₑ ^ (2 : ℝ) ∂μ := by
  rw [Lp.enorm_def,eLpNorm_two (Lp.aestronglyMeasurable v),← ENNReal.rpow_mul]
  norm_num

private def squareMass (μ : Measure B) (f : B × A → F) (t : A) : ℝ≥0∞ :=
  ∫⁻ y, ‖f (y,t)‖ₑ ^ (2 : ℝ) ∂μ

private theorem squareMass_measurable (μ : Measure B) [SFinite μ] {f : B × A → F}
    (hf : StronglyMeasurable f) : Measurable (squareMass μ f) := by
  let : MeasurableSpace F := borel F
  let : BorelSpace F := ⟨rfl⟩
  exact (hf.measurable.enorm.pow_const (2 : ℝ)).lintegral_prod_left'

private theorem stronglyMeasurable_slice {f : B × A → F} (hf : StronglyMeasurable f) (t : A) :
    StronglyMeasurable (fun y => f (y,t)) :=
  hf.comp_measurable (measurable_id.prodMk measurable_const)

private theorem memLp_slice (μ : Measure B) {f : B × A → F} (hf : StronglyMeasurable f) {t : A}
    (ht : squareMass μ f t < ⊤) : MemLp (fun y => f (y,t)) 2 μ :=
  (memLp_two (stronglyMeasurable_slice hf t)).mpr ht

private def actualSlice (μ : Measure B) (f : B × A → F) (hf : StronglyMeasurable f) (t : A) :
    Lp F 2 μ := by
  classical
  exact if ht : squareMass μ f t < ⊤
    then (memLp_slice μ hf ht).toLp (fun y => f (y,t)) else 0

private theorem actualSlice_values (μ : Measure B) {f : B × A → F} (hf : StronglyMeasurable f)
    {t : A} (ht : squareMass μ f t < ⊤) :
    (actualSlice μ f hf t : B → F) =ᵐ[μ] fun y => f (y,t) := by
  rw [actualSlice,dite_eq_left ht]
  exact (memLp_slice μ hf ht).coeFn_toLp

private theorem actualSlice_sq (μ : Measure B) {f : B × A → F} (hf : StronglyMeasurable f)
    {t : A} (ht : squareMass μ f t < ⊤) :
    ‖actualSlice μ f hf t‖ₑ ^ (2 : ℝ) = squareMass μ f t := by
  rw [lp_enorm_sq]
  apply lintegral_congr_ae
  filter_upwards [actualSlice_values μ hf ht] with y hy
  rw [hy]

private theorem actualSlice_measurable (μ : Measure B) [SFinite μ]
    [SecondCountableTopology (Lp F 2 μ)] [MeasurableSpace (Lp F 2 μ)] [BorelSpace (Lp F 2 μ)]
    {f : B × A → F} (hf : StronglyMeasurable f) :
    Measurable (actualSlice μ f hf) := by
  classical
  let D : Set A := {t | squareMass μ f t < ⊤}
  have hD : MeasurableSet D := measurableSet_lt (squareMass_measurable μ hf) measurable_const
  apply measurable_from_center_distances
  intro v
  let difference := fun p : B × A => f p - v p.1
  have hd : StronglyMeasurable difference :=
    hf.sub ((Lp.stronglyMeasurable v).comp_measurable measurable_fst)
  let distFormula := fun t => (squareMass μ difference t ^ ((1 : ℝ) / 2)).toReal
  have hFormula : Measurable distFormula :=
    ((squareMass_measurable μ hd).pow_const _).ennreal_toReal
  have hEq : (fun t => dist (actualSlice μ f hf t) v) =
      D.piecewise distFormula (fun _ => dist 0 v) := by
    funext t
    by_cases ht : t ∈ D
    · rw [Set.piecewise_eq_of_mem D _ _ ht,Lp.dist_edist,Lp.edist_def]
      have hNorm : eLpNorm (⇑(actualSlice μ f hf t) - ⇑v) 2 μ =
          eLpNorm (fun y => difference (y,t)) 2 μ :=
        eLpNorm_congr_ae ((actualSlice_values μ hf ht).sub Filter.EventuallyEq.rfl)
      rw [hNorm,eLpNorm_two (stronglyMeasurable_slice hd t).aestronglyMeasurable]
      rfl
    · have hbad : ¬ squareMass μ f t < ⊤ := ht
      rw [Set.piecewise_eq_of_notMem D _ _ ht,actualSlice,dite_eq_right hbad]
  rw [hEq]
  exact hFormula.piecewise hD measurable_const

run_cmd recordBoundary "ACTUAL_SLICE_AND_BOCHNER_MEASURABILITY_END"

variable (μ : Measure B) (τ : Measure A) [SFinite μ] [SFinite τ]

private theorem squareMass_integral {f : B × A → F} (hf : StronglyMeasurable f) :
    (∫⁻ t, squareMass μ f t ∂τ) = ∫⁻ p, ‖f p‖ₑ ^ (2 : ℝ) ∂(μ.prod τ) := by
  let : MeasurableSpace F := borel F
  let : BorelSpace F := ⟨rfl⟩
  exact (lintegral_prod_symm _ (hf.measurable.enorm.pow_const (2 : ℝ)).aemeasurable).symm

private theorem ae_finite_slice (f : Lp F 2 (μ.prod τ)) :
    ∀ᵐ t ∂τ, squareMass μ f t < ⊤ := by
  apply ae_lt_top (squareMass_measurable μ (Lp.stronglyMeasurable f))
  rw [squareMass_integral μ τ (Lp.stronglyMeasurable f), ← lp_enorm_sq f]
  exact (ENNReal.rpow_lt_top_of_nonneg (by norm_num) enorm_ne_top).ne

private theorem ae_nested {p : B × A → Prop} (h : ∀ᵐ q ∂(μ.prod τ), p q) :
    ∀ᵐ t ∂τ, ∀ᵐ y ∂μ, p (y,t) :=
  Measure.ae_ae_of_ae_prod
    ((Measure.measurePreserving_swap (μ := τ) (ν := μ)).quasiMeasurePreserving.ae h)

private theorem slice_integral (f : Lp F 2 (μ.prod τ)) :
    (∫⁻ t, ‖actualSlice μ f (Lp.stronglyMeasurable f) t‖ₑ ^ (2 : ℝ) ∂τ) =
      ∫⁻ p, ‖f p‖ₑ ^ (2 : ℝ) ∂(μ.prod τ) := by
  rw [← squareMass_integral μ τ (Lp.stronglyMeasurable f)]
  apply lintegral_congr_ae
  filter_upwards [ae_finite_slice μ τ f] with t ht
  exact actualSlice_sq μ (Lp.stronglyMeasurable f) ht

variable [SecondCountableTopology (Lp F 2 μ)]

private theorem slices_memLp (f : Lp F 2 (μ.prod τ)) :
    MemLp (actualSlice μ f (Lp.stronglyMeasurable f)) 2 τ := by
  let : MeasurableSpace (Lp F 2 μ) := borel _
  let : BorelSpace (Lp F 2 μ) := ⟨rfl⟩
  apply (memLp_two (actualSlice_measurable μ (Lp.stronglyMeasurable f)).stronglyMeasurable).mpr
  rw [slice_integral μ τ f, ← lp_enorm_sq f]
  exact ENNReal.rpow_lt_top_of_nonneg (by norm_num) enorm_ne_top

private def curryLp (f : Lp F 2 (μ.prod τ)) : Lp (Lp F 2 μ) 2 τ :=
  (slices_memLp μ τ f).toLp (actualSlice μ f (Lp.stronglyMeasurable f))

private theorem curryLp_values (f : Lp F 2 (μ.prod τ)) :
    ∀ᵐ t ∂τ, ∀ᵐ y ∂μ, (curryLp μ τ f t : Lp F 2 μ) y = f (y,t) := by
  filter_upwards [ae_finite_slice μ τ f,(slices_memLp μ τ f).coeFn_toLp] with t ht hrep
  change curryLp μ τ f t = actualSlice μ f (Lp.stronglyMeasurable f) t at hrep
  rw [hrep]
  exact actualSlice_values μ (Lp.stronglyMeasurable f) ht

private theorem curryLp_norm (f : Lp F 2 (μ.prod τ)) :
    ‖curryLp μ τ f‖ = ‖f‖ := by
  let : MeasurableSpace (Lp F 2 μ) := borel _
  let : BorelSpace (Lp F 2 μ) := ⟨rfl⟩
  rw [curryLp,Lp.norm_toLp,Lp.norm_def,
    eLpNorm_two (slices_memLp μ τ f).aestronglyMeasurable,eLpNorm_two (Lp.aestronglyMeasurable f),
    slice_integral μ τ f]

run_cmd recordBoundary "TONELLI_ACTUAL_NORM_AND_SLICE_VALUES_END"

variable [NormedSpace ℝ F]

omit [SFinite μ] [SFinite τ] [SecondCountableTopology (Lp F 2 μ)] [NormedSpace ℝ F] in
private theorem iteratedLp_ext {g h : Lp (Lp F 2 μ) 2 τ}
    (hv : ∀ᵐ t ∂τ, ∀ᵐ y ∂μ, (g t : Lp F 2 μ) y = (h t : Lp F 2 μ) y) :
    g = h := by
  apply Lp.ext
  filter_upwards [hv] with t ht
  exact Lp.ext ht

private def curryIsometry : Lp F 2 (μ.prod τ) →ₗᵢ[ℝ] Lp (Lp F 2 μ) 2 τ where
  toFun := curryLp μ τ
  map_add' := by
    intro f g
    apply iteratedLp_ext μ τ
    filter_upwards [curryLp_values μ τ (f+g), curryLp_values μ τ f, curryLp_values μ τ g,
      ae_nested μ τ (Lp.coeFn_add f g), Lp.coeFn_add (curryLp μ τ f) (curryLp μ τ g)]
      with t hfg hf hg hProd hTime
    change (curryLp μ τ f + curryLp μ τ g) t = curryLp μ τ f t + curryLp μ τ g t at hTime
    rw [hTime]
    filter_upwards [hfg,hf,hg,hProd,Lp.coeFn_add (curryLp μ τ f t) (curryLp μ τ g t)]
      with y hfg' hf' hg' hProd' hRead
    change (curryLp μ τ (f+g) t : Lp F 2 μ) y =
      ((curryLp μ τ f t + curryLp μ τ g t : Lp F 2 μ)) y
    rw [hfg',hRead]
    exact hProd'.trans (congrArg₂ (· + ·) hf'.symm hg'.symm)
  map_smul' := by
    intro a f
    change curryLp μ τ (a • f) = a • curryLp μ τ f
    apply iteratedLp_ext μ τ
    filter_upwards [curryLp_values μ τ (a • f), curryLp_values μ τ f,
      ae_nested μ τ (Lp.coeFn_smul a f), Lp.coeFn_smul a (curryLp μ τ f)]
      with t haf hf hProd hTime
    change (a • curryLp μ τ f) t = a • curryLp μ τ f t at hTime
    rw [hTime]
    filter_upwards [haf,hf,hProd,Lp.coeFn_smul a (curryLp μ τ f t)]
      with y haf' hf' hProd' hRead
    rw [haf',hRead]
    exact hProd'.trans (congrArg (a • ·) hf'.symm)
  norm_map' := curryLp_norm μ τ

run_cmd recordBoundary "L2_LINEAR_ISOMETRY_END"

omit [NormedSpace ℝ F] in
private theorem curryLp_indicator (v : Lp F 2 μ) {s : Set A} (hs : MeasurableSet s)
    (hfin : τ s < ⊤) : ∃ f : Lp F 2 (μ.prod τ), curryLp μ τ f = indicatorConstLp 2 hs hfin.ne v := by
  let F₀ : B × A → F := (Prod.snd ⁻¹' s).indicator (fun p : B × A => v p.1)
  have hmeas : StronglyMeasurable F₀ :=
    ((Lp.stronglyMeasurable v).comp_measurable measurable_fst).indicator (measurable_snd hs)
  have hInside (t : A) (ht : t ∈ s) (y : B) : F₀ (y,t) = v y :=
    Set.indicator_of_mem (show (y,t) ∈ Prod.snd ⁻¹' s from ht) _
  have hOutside (t : A) (ht : t ∉ s) (y : B) : F₀ (y,t) = 0 :=
    Set.indicator_of_notMem (show (y,t) ∉ Prod.snd ⁻¹' s from ht) _
  have hSq : squareMass μ F₀ = s.indicator (fun _ => ‖v‖ₑ ^ (2 : ℝ)) := by
    funext t
    by_cases ht : t ∈ s
    · rw [Set.indicator_of_mem ht,lp_enorm_sq v]
      exact lintegral_congr (fun y => by rw [hInside t ht y])
    · rw [Set.indicator_of_notMem ht]
      simp [squareMass,hOutside t ht]
  have hf : MemLp F₀ 2 (μ.prod τ) := by
    apply (memLp_two hmeas).mpr
    rw [← squareMass_integral μ τ hmeas,hSq,lintegral_indicator hs,lintegral_const,
      Measure.restrict_apply_univ]
    exact ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg (by norm_num) enorm_ne_top) hfin
  let f := hf.toLp F₀
  refine ⟨f,?_⟩
  apply Lp.ext
  have hInd : (indicatorConstLp 2 hs hfin.ne v : A → Lp F 2 μ) =ᵐ[τ] s.indicator (fun _ => v) :=
    indicatorConstLp_coeFn
  filter_upwards [curryLp_values μ τ f,ae_nested μ τ hf.coeFn_toLp,hInd] with t hc hc₀ h'
  rw [h']
  by_cases ht : t ∈ s
  · rw [Set.indicator_of_mem ht]
    apply Lp.ext
    filter_upwards [hc,hc₀] with y hy hy₀
    exact (hy.trans hy₀).trans (hInside t ht y)
  · rw [Set.indicator_of_notMem ht]
    apply Lp.ext
    filter_upwards [hc,hc₀,Lp.coeFn_zero F 2 μ] with y hy hy₀ hz
    exact (hy.trans hy₀).trans ((hOutside t ht y).trans hz.symm)

private theorem curryIsometry_surjective [CompleteSpace F] :
    Function.Surjective (curryIsometry μ τ : Lp F 2 (μ.prod τ) → Lp (Lp F 2 μ) 2 τ) := by
  let L : Lp F 2 (μ.prod τ) →ₗᵢ[ℝ] Lp (Lp F 2 μ) 2 τ := curryIsometry μ τ
  have hClosed : IsClosed (Set.range L) := L.isometry.isClosedEmbedding.isClosed_range
  intro g
  change g ∈ Set.range L
  refine Lp.induction (by simp) (fun g => g ∈ Set.range L) ?_ ?_ hClosed g
  · intro v s hs hfin
    rw [Lp.simpleFunc.coe_indicatorConst]
    exact curryLp_indicator μ τ v hs hfin
  · intro v w hv hw _ hvR hwR
    obtain ⟨f,hf⟩ := hvR
    obtain ⟨g,hg⟩ := hwR
    exact ⟨f+g,(map_add L f g).trans (congrArg₂ (· + ·) hf hg)⟩

private theorem productCurryEquivalence [CompleteSpace F] :
    ∃ U : Lp F 2 (μ.prod τ) ≃ₗᵢ[ℝ] Lp (Lp F 2 μ) 2 τ,
      (∀ f : Lp F 2 (μ.prod τ), ∀ᵐ t ∂τ, ∀ᵐ y ∂μ, (U f t : Lp F 2 μ) y = f (y,t)) ∧
      (∀ g : Lp (Lp F 2 μ) 2 τ, ∀ᵐ t ∂τ, ∀ᵐ y ∂μ, (U.symm g) (y,t) = (g t : Lp F 2 μ) y) := by
  let U : Lp F 2 (μ.prod τ) ≃ₗᵢ[ℝ] Lp (Lp F 2 μ) 2 τ :=
    LinearIsometryEquiv.ofSurjective (curryIsometry (F := F) μ τ) (curryIsometry_surjective (F := F) μ τ)
  have hf (f : Lp F 2 (μ.prod τ)) : ∀ᵐ t ∂τ, ∀ᵐ y ∂μ, (U f t : Lp F 2 μ) y = f (y,t) :=
    curryLp_values μ τ f
  refine ⟨U,hf,?_⟩
  intro g
  have h := hf (U.symm g)
  rw [U.apply_symm_apply] at h
  filter_upwards [h] with t ht
  filter_upwards [ht] with y hy
  exact hy.symm

run_cmd recordBoundary "DENSE_TIME_INDICATORS_ONTO_AND_INVERSE_END"

end Slices

private theorem restrictedTime_equivalence {X F : Type*} [MeasurableSpace X]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (μ : Measure X) (s : Set X) (hs : MeasurableSet s) :
    let ν := μ.comap (Subtype.val : s → X);
    ∃ R : Lp F 2 (μ.restrict s) ≃ₗᵢ[ℝ] Lp F 2 ν,
      ∀ g : Lp F 2 (μ.restrict s), ∀ᵐ t : s ∂ν, R g t = g t.val := by
  intro ν
  let i : s → X := Subtype.val
  have hi : MeasurableEmbedding i := MeasurableEmbedding.subtype_coe hs
  have hPres : MeasurePreserving i ν (μ.restrict s) := measurePreserving_subtype_coe hs
  let R := Lp.compMeasurePreservingₗᵢ (E := F) (p := (2 : ℝ≥0∞)) ℝ i hPres
  have hOnto : Function.Surjective R := by
    intro f
    let f₀ : X → F := Function.extend i f (fun _ => 0)
    have hmeas : StronglyMeasurable f₀ :=
      hi.stronglyMeasurable_extend (Lp.stronglyMeasurable f) stronglyMeasurable_const
    have hcomp : f₀ ∘ i = f := by
      funext t
      change Function.extend i (f : s → F) (fun _ : X => 0) (i t) = f t
      exact hi.injective.extend_apply (f : s → F) (fun _ : X => 0) t
    have hmem : MemLp f₀ 2 (μ.restrict s) := by
      rw [← hPres.map_eq]
      apply (memLp_map_measure_iff hmeas.aestronglyMeasurable hi.measurable.aemeasurable).mpr
      rw [hcomp]
      exact Lp.memLp f
    refine ⟨hmem.toLp f₀, Lp.ext ?_⟩
    change Lp.compMeasurePreserving i hPres (hmem.toLp f₀) =ᵐ[ν] f
    refine (Lp.coeFn_compMeasurePreserving _ hPres).trans ?_
    exact (hPres.quasiMeasurePreserving.ae_eq_comp hmem.coeFn_toLp).trans (EventuallyEq.of_eq hcomp)
  refine ⟨LinearIsometryEquiv.ofSurjective R hOnto,fun g => ?_⟩
  exact Lp.coeFn_compMeasurePreserving g hPres

run_cmd recordBoundary "ACTUAL_MEASURE_PRESERVING_TAIL_SUBTYPE_END"

run_cmd recordBoundary "EXACT_PUBLIC_TYPE_BEGIN"

theorem actual_boundary_color_product_L2_is_the_same_space_of_time_slices :
∀ (K : Representative) (ν : ℝ), 0 < ν →
  let B := KnotHolonomy.Family.KnotComplement.Complement K;
  let μ := KnotHolonomy.Dots.Development.SphereIntegration.patchedConeMeasure K ν;
  let Color := KnotHolonomy.Dots.Development.SingularAnalysis.SU2HilbertTrace.HilbertSU2;
  let H := Lp (α := B) Color 2 μ;
  let T : Set ℝ := Set.Ioi 1;
  let dt := (volume : Measure ℝ);
  let dtTail := dt.restrict T;
  let dtSub := Measure.comap (fun t : ↥T => (t.val : ℝ)) dt;
  let M := μ.prod dt;
  let Mtail := μ.prod dtSub;
  ∃ U : Lp Color 2 M ≃ₗᵢ[ℝ] Lp H 2 dt,
    ∃ Ut : Lp Color 2 Mtail ≃ₗᵢ[ℝ] Lp H 2 dtTail,
      (∀ (f : Lp Color 2 M), ∀ᵐ (t : ℝ) ∂dt, ∀ᵐ (y : B) ∂μ,
        ((U f) t : H) y = f (y,t)) ∧
      (∀ (g : Lp H 2 dt), ∀ᵐ (t : ℝ) ∂dt, ∀ᵐ (y : B) ∂μ,
        (U.symm g) (y,t) = (g t : H) y) ∧
      (∀ (f : Lp Color 2 Mtail), ∀ᵐ (t : ↥T) ∂dtSub, ∀ᵐ (y : B) ∂μ,
        ((Ut f) t.val : H) y = f (y,t)) ∧
      (∀ (g : Lp H 2 dtTail), ∀ᵐ (t : ↥T) ∂dtSub, ∀ᵐ (y : B) ∂μ,
        (Ut.symm g) (y,t) = (g t.val : H) y)
:= by
  intro K ν hν B μ Color H T dt dtTail dtSub M Mtail
  let : IsFiniteMeasure μ :=
    KnotHolonomy.Dots.Development.SphereIntegration.patchedConeMeasure_isFinite K hν
  let : SigmaFinite dtSub := SigmaFinite.of_map dtSub measurable_subtype_coe.aemeasurable (by
    rw [map_comap_subtype_coe isOpen_Ioi.measurableSet]
    infer_instance)
  let : MeasurableSpace.CountablyGenerated B :=
    inferInstanceAs (MeasurableSpace.CountablyGenerated (KnotHolonomy.Family.KnotComplement.Complement K))
  let : IsSeparable μ := isSeparable_of_sigmaFinite μ
  let : SecondCountableTopology Color :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℂ).toHomeomorph.secondCountableTopology
  let : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨by simp⟩
  let : SecondCountableTopology H := Lp.SecondCountableTopology (E := Color) (μ := μ) (p := 2)
  obtain ⟨U,hU,hUinv⟩ := productCurryEquivalence (F := Color) μ dt
  obtain ⟨V,hV,hVinv⟩ := productCurryEquivalence (F := Color) μ dtSub
  obtain ⟨R,hR⟩ := restrictedTime_equivalence (F := H) dt T isOpen_Ioi.measurableSet
  let Ut : Lp Color 2 Mtail ≃ₗᵢ[ℝ] Lp H 2 dtTail := V.trans R.symm
  refine ⟨U,Ut,hU,hUinv,?_,?_⟩
  · intro f
    have he : R (Ut f) = V f := R.apply_symm_apply _
    filter_upwards [hR (Ut f),hV f] with t ht hf
    rw [he] at ht
    exact ht ▸ hf
  · intro g
    have he : Ut.symm g = V.symm (R g) := rfl
    rw [he]
    filter_upwards [hR g,hVinv (R g)] with t ht hg
    rw [ht] at hg
    exact hg

run_cmd recordBoundary "EXACT_ORIGINAL_FOUR_SLICE_VALUES_CHECKED"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalASDBoundaryColorL2HasItsActualTimeSlices
