import KnotHolonomy.ProofExecution20261113.OriginalASDTrueCAndIncomingAngularModesSupplyTheirWeightedNormalInverses

noncomputable section
open KnotHolonomy.ProofExecution20261021 KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open Set Function Filter Topology Manifold MeasureTheory Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement KnotHolonomy.Dots.Development KnotHolonomy.Dots.Development.GaugeGeometry KnotHolonomy.Dots.Development.ManifoldConnections KnotHolonomy.Dots.Development.ReferenceConnection KnotHolonomy.Dots.Development.SingularAnalysis KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone KnotHolonomy.Dots.Development.FixedConeBridge KnotHolonomy.Dots.Development.FixedConeFamilyBridge KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Family.KnotTubeMap KnotHolonomy.Family.KnotTubularNeighborhood KnotHolonomy.Dots.Development.SphereIntegration KnotHolonomy.Dots.Development.SingularAnalysis.NormalCone KnotHolonomy.Unknotting.DiagramEquivalence
open scoped Manifold ContDiff InnerProductSpace Matrix Matrix.Norms.Elementwise BigOperators Topology ENNReal
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false

open KnotHolonomy.FullContracts20261013 KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Dots.Development.EuclideanDirac KnotHolonomy.Dots.Development.SingularAnalysis.SpatialHessian KnotHolonomy.Dots.Development.SingularAnalysis.SU2OneForm

namespace KnotHolonomy.ProofExecution20261113.OriginalASDArclengthTimeProfilesHaveTheirJointMeasuredL2Values

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B1264:{stage}:TIMING_ONLY {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_611422a457f3_B1264_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "IMPORTS_READY"

/- Generic slicing follows the checked B1013 proof with time-first product order and complex linearity. -/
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

private def squareMass (μ : Measure B) (f : A × B → F) (t : A) : ℝ≥0∞ :=
  ∫⁻ y, ‖f (t,y)‖ₑ ^ (2 : ℝ) ∂μ

private theorem squareMass_measurable (μ : Measure B) [SFinite μ] {f : A × B → F}
    (hf : StronglyMeasurable f) : Measurable (squareMass μ f) := by
  let : MeasurableSpace F := borel F
  let : BorelSpace F := ⟨rfl⟩
  exact (hf.measurable.enorm.pow_const (2 : ℝ)).lintegral_prod_right'

private theorem stronglyMeasurable_slice {f : A × B → F} (hf : StronglyMeasurable f) (t : A) :
    StronglyMeasurable (fun y => f (t,y)) :=
  hf.comp_measurable (measurable_const.prodMk measurable_id)

private theorem memLp_slice (μ : Measure B) {f : A × B → F} (hf : StronglyMeasurable f) {t : A}
    (ht : squareMass μ f t < ⊤) : MemLp (fun y => f (t,y)) 2 μ :=
  (memLp_two (stronglyMeasurable_slice hf t)).mpr ht

private def actualSlice (μ : Measure B) (f : A × B → F) (hf : StronglyMeasurable f) (t : A) :
    Lp F 2 μ := by
  classical
  exact if ht : squareMass μ f t < ⊤
    then (memLp_slice μ hf ht).toLp (fun y => f (t,y)) else 0

private theorem actualSlice_values (μ : Measure B) {f : A × B → F} (hf : StronglyMeasurable f)
    {t : A} (ht : squareMass μ f t < ⊤) :
    (actualSlice μ f hf t : B → F) =ᵐ[μ] fun y => f (t,y) := by
  rw [actualSlice,dite_eq_left ht]
  exact (memLp_slice μ hf ht).coeFn_toLp

private theorem actualSlice_sq (μ : Measure B) {f : A × B → F} (hf : StronglyMeasurable f)
    {t : A} (ht : squareMass μ f t < ⊤) :
    ‖actualSlice μ f hf t‖ₑ ^ (2 : ℝ) = squareMass μ f t := by
  rw [lp_enorm_sq]
  apply lintegral_congr_ae
  filter_upwards [actualSlice_values μ hf ht] with y hy
  rw [hy]

private theorem actualSlice_measurable (μ : Measure B) [SFinite μ]
    [SecondCountableTopology (Lp F 2 μ)] [MeasurableSpace (Lp F 2 μ)] [BorelSpace (Lp F 2 μ)]
    {f : A × B → F} (hf : StronglyMeasurable f) :
    Measurable (actualSlice μ f hf) := by
  classical
  let D : Set A := {t | squareMass μ f t < ⊤}
  have hD : MeasurableSet D := measurableSet_lt (squareMass_measurable μ hf) measurable_const
  apply measurable_from_center_distances
  intro v
  let difference := fun p : A × B => f p - v p.2
  have hd : StronglyMeasurable difference :=
    hf.sub ((Lp.stronglyMeasurable v).comp_measurable measurable_snd)
  let distFormula := fun t => (squareMass μ difference t ^ ((1 : ℝ) / 2)).toReal
  have hFormula : Measurable distFormula :=
    ((squareMass_measurable μ hd).pow_const _).ennreal_toReal
  have hEq : (fun t => dist (actualSlice μ f hf t) v) =
      D.piecewise distFormula (fun _ => dist 0 v) := by
    funext t
    by_cases ht : t ∈ D
    · rw [Set.piecewise_eq_of_mem D _ _ ht,Lp.dist_edist,Lp.edist_def]
      have hNorm : eLpNorm (⇑(actualSlice μ f hf t) - ⇑v) 2 μ =
          eLpNorm (fun y => difference (t,y)) 2 μ :=
        eLpNorm_congr_ae ((actualSlice_values μ hf ht).sub Filter.EventuallyEq.rfl)
      rw [hNorm,eLpNorm_two (stronglyMeasurable_slice hd t).aestronglyMeasurable]
      rfl
    · have hbad : ¬ squareMass μ f t < ⊤ := ht
      rw [Set.piecewise_eq_of_notMem D _ _ ht,actualSlice,dite_eq_right hbad]
  rw [hEq]
  exact hFormula.piecewise hD measurable_const

run_cmd recordBoundary "ACTUAL_SLICE_AND_BOCHNER_MEASURABILITY_END"

variable (μ : Measure B) (τ : Measure A) [SFinite μ]

private theorem squareMass_integral {f : A × B → F} (hf : StronglyMeasurable f) :
    (∫⁻ t, squareMass μ f t ∂τ) = ∫⁻ p, ‖f p‖ₑ ^ (2 : ℝ) ∂(τ.prod μ) := by
  let : MeasurableSpace F := borel F
  let : BorelSpace F := ⟨rfl⟩
  exact (lintegral_prod _ (hf.measurable.enorm.pow_const (2 : ℝ)).aemeasurable).symm

private theorem ae_finite_slice (f : Lp F 2 (τ.prod μ)) :
    ∀ᵐ t ∂τ, squareMass μ f t < ⊤ := by
  apply ae_lt_top (squareMass_measurable μ (Lp.stronglyMeasurable f))
  rw [squareMass_integral μ τ (Lp.stronglyMeasurable f), ← lp_enorm_sq f]
  exact (ENNReal.rpow_lt_top_of_nonneg (by norm_num) enorm_ne_top).ne

private theorem ae_nested {p : A × B → Prop} (h : ∀ᵐ q ∂(τ.prod μ), p q) :
    ∀ᵐ t ∂τ, ∀ᵐ y ∂μ, p (t,y) :=
  Measure.ae_ae_of_ae_prod h

private theorem slice_integral (f : Lp F 2 (τ.prod μ)) :
    (∫⁻ t, ‖actualSlice μ f (Lp.stronglyMeasurable f) t‖ₑ ^ (2 : ℝ) ∂τ) =
      ∫⁻ p, ‖f p‖ₑ ^ (2 : ℝ) ∂(τ.prod μ) := by
  rw [← squareMass_integral μ τ (Lp.stronglyMeasurable f)]
  apply lintegral_congr_ae
  filter_upwards [ae_finite_slice μ τ f] with t ht
  exact actualSlice_sq μ (Lp.stronglyMeasurable f) ht

variable [SecondCountableTopology (Lp F 2 μ)]

private theorem slices_memLp (f : Lp F 2 (τ.prod μ)) :
    MemLp (actualSlice μ f (Lp.stronglyMeasurable f)) 2 τ := by
  let : MeasurableSpace (Lp F 2 μ) := borel _
  let : BorelSpace (Lp F 2 μ) := ⟨rfl⟩
  apply (memLp_two (actualSlice_measurable μ (Lp.stronglyMeasurable f)).stronglyMeasurable).mpr
  rw [slice_integral μ τ f, ← lp_enorm_sq f]
  exact ENNReal.rpow_lt_top_of_nonneg (by norm_num) enorm_ne_top

private def curryLp (f : Lp F 2 (τ.prod μ)) : Lp (Lp F 2 μ) 2 τ :=
  (slices_memLp μ τ f).toLp (actualSlice μ f (Lp.stronglyMeasurable f))

private theorem curryLp_values (f : Lp F 2 (τ.prod μ)) :
    ∀ᵐ t ∂τ, ∀ᵐ y ∂μ, (curryLp μ τ f t : Lp F 2 μ) y = f (t,y) := by
  filter_upwards [ae_finite_slice μ τ f,(slices_memLp μ τ f).coeFn_toLp] with t ht hrep
  change curryLp μ τ f t = actualSlice μ f (Lp.stronglyMeasurable f) t at hrep
  rw [hrep]
  exact actualSlice_values μ (Lp.stronglyMeasurable f) ht

private theorem curryLp_norm (f : Lp F 2 (τ.prod μ)) :
    ‖curryLp μ τ f‖ = ‖f‖ := by
  let : MeasurableSpace (Lp F 2 μ) := borel _
  let : BorelSpace (Lp F 2 μ) := ⟨rfl⟩
  rw [curryLp,Lp.norm_toLp,Lp.norm_def,
    eLpNorm_two (slices_memLp μ τ f).aestronglyMeasurable,eLpNorm_two (Lp.aestronglyMeasurable f),
    slice_integral μ τ f]

run_cmd recordBoundary "TONELLI_ACTUAL_NORM_AND_SLICE_VALUES_END"

variable [NormedSpace ℂ F]

omit [SFinite μ] [SecondCountableTopology (Lp F 2 μ)] [NormedSpace ℂ F] in
private theorem iteratedLp_ext {g h : Lp (Lp F 2 μ) 2 τ}
    (hv : ∀ᵐ t ∂τ, ∀ᵐ y ∂μ, (g t : Lp F 2 μ) y = (h t : Lp F 2 μ) y) :
    g = h := by
  apply Lp.ext
  filter_upwards [hv] with t ht
  exact Lp.ext ht

private def curryIsometry : Lp F 2 (τ.prod μ) →ₗᵢ[ℂ] Lp (Lp F 2 μ) 2 τ where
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

omit [NormedSpace ℂ F] in
private theorem curryLp_indicator (v : Lp F 2 μ) {s : Set A} (hs : MeasurableSet s)
    (hfin : τ s < ⊤) : ∃ f : Lp F 2 (τ.prod μ), curryLp μ τ f = indicatorConstLp 2 hs hfin.ne v := by
  let F₀ : A × B → F := (Prod.fst ⁻¹' s).indicator (fun p : A × B => v p.2)
  have hmeas : StronglyMeasurable F₀ :=
    ((Lp.stronglyMeasurable v).comp_measurable measurable_snd).indicator (measurable_fst hs)
  have hInside (t : A) (ht : t ∈ s) (y : B) : F₀ (t,y) = v y :=
    Set.indicator_of_mem (show (t,y) ∈ Prod.fst ⁻¹' s from ht) _
  have hOutside (t : A) (ht : t ∉ s) (y : B) : F₀ (t,y) = 0 :=
    Set.indicator_of_notMem (show (t,y) ∉ Prod.fst ⁻¹' s from ht) _
  have hSq : squareMass μ F₀ = s.indicator (fun _ => ‖v‖ₑ ^ (2 : ℝ)) := by
    funext t
    by_cases ht : t ∈ s
    · rw [Set.indicator_of_mem ht,lp_enorm_sq v]
      exact lintegral_congr (fun y => by rw [hInside t ht y])
    · rw [Set.indicator_of_notMem ht]
      simp [squareMass,hOutside t ht]
  have hf : MemLp F₀ 2 (τ.prod μ) := by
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
    Function.Surjective (curryIsometry μ τ : Lp F 2 (τ.prod μ) → Lp (Lp F 2 μ) 2 τ) := by
  let L : Lp F 2 (τ.prod μ) →ₗᵢ[ℂ] Lp (Lp F 2 μ) 2 τ := curryIsometry μ τ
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
    ∃ U : Lp F 2 (τ.prod μ) ≃ₗᵢ[ℂ] Lp (Lp F 2 μ) 2 τ,
      (∀ f : Lp F 2 (τ.prod μ), ∀ᵐ t ∂τ, ∀ᵐ y ∂μ, (U f t : Lp F 2 μ) y = f (t,y)) ∧
      (∀ g : Lp (Lp F 2 μ) 2 τ, ∀ᵐ t ∂τ, ∀ᵐ y ∂μ, (U.symm g) (t,y) = (g t : Lp F 2 μ) y) := by
  let U : Lp F 2 (τ.prod μ) ≃ₗᵢ[ℂ] Lp (Lp F 2 μ) 2 τ :=
    LinearIsometryEquiv.ofSurjective (curryIsometry (F := F) μ τ) (curryIsometry_surjective (F := F) μ τ)
  have hf (f : Lp F 2 (τ.prod μ)) : ∀ᵐ t ∂τ, ∀ᵐ y ∂μ, (U f t : Lp F 2 μ) y = f (t,y) :=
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

run_cmd recordBoundary "EXACT_ORIGINAL_ARCLENGTH_COROLLARY"

set_option linter.style.haveILetI false in
set_option maxHeartbeats 3000000 in
set_option backward.isDefEq.respectTransparency false in
theorem the_actual_arclength_time_L2_is_joint_L2_with_exact_slices :
  let dt := (volume : Measure ℝ);
let dx := (volume : Measure Spatial);
let M := dt.prod dx;
let X := EuclideanDerivatives.L2 Spatial ComplexForm;
let Time := Lp X 2 dt;
let Joint := Lp ComplexForm 2 M;
∃ J : Time ≃ₗᵢ[ℂ] Joint,
  (∀ f : Time, ∀ᵐ t ∂dt, (fun x : Spatial => J f (t,x)) =ᵐ[dx] fun x => f t x) ∧
  (∀ h : Joint, ∀ᵐ t ∂dt, (fun x : Spatial => J.symm h t x) =ᵐ[dx] fun x => h (t,x)) ∧
  (∀ (h : Joint) (f : Time), (∀ᵐ t ∂dt,
    (fun x : Spatial => h (t,x)) =ᵐ[dx] fun x => f t x) → h = J f) ∧
  ∀ f g : Time,
    Integrable (fun z : ℝ × Spatial => inner ℂ (J f z) (J g z)) M ∧
    Integrable (fun t : ℝ => inner ℂ (f t) (g t)) dt ∧
    (∫ z : ℝ × Spatial, inner ℂ (J f z) (J g z) ∂M) =
      ∫ t : ℝ, inner ℂ (f t) (g t) ∂dt := by
  intro dt dx M X Time Joint
  letI : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨by simp⟩
  letI : IsSeparable dx := isSeparable_of_sigmaFinite dx
  letI : SecondCountableTopology X := Lp.SecondCountableTopology (E := ComplexForm) (μ := dx) (p := 2)
  obtain ⟨K, hK, hJ⟩ := productCurryEquivalence (F := ComplexForm) dx dt
  refine ⟨K.symm, hJ, hK, ?_, ?_⟩
  · intro h f hh
    have he : K h = f := by
      apply iteratedLp_ext dx dt
      filter_upwards [hK h, hh] with t hSlice hGiven
      filter_upwards [hSlice, hGiven] with x hx hy
      exact hx.trans hy
    exact K.injective (he.trans (K.apply_symm_apply f).symm)
  · intro f g
    refine ⟨L2.integrable_inner (𝕜 := ℂ) (K.symm f) (K.symm g),
      L2.integrable_inner (𝕜 := ℂ) f g, ?_⟩
    calc
      (∫ z, inner ℂ (K.symm f z) (K.symm g z) ∂M) =
          inner ℂ (K.symm f) (K.symm g) := (L2.inner_def (𝕜 := ℂ) _ _).symm
      _ = inner ℂ f g := K.symm.inner_map_map f g
      _ = ∫ t, inner ℂ (f t) (g t) ∂dt := L2.inner_def (𝕜 := ℂ) _ _

run_cmd recordBoundary "SAME_ORIGINAL_TWO_SLICES_UNIQUENESS_AND_COMPLEX_PAIRING"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalASDArclengthTimeProfilesHaveTheirJointMeasuredL2Values
