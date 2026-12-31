import KnotHolonomy.ProofExecution20261113.OriginalASDOrbifoldOverlapCarriesItsActualFullEndTransition
import KnotHolonomy.ProofExecution20261113.OriginalASDNativeWeakEndTensorsGiveTheirPhysicalChartTests

noncomputable section
open Set Function MeasureTheory Filter ContinuousLinearMap KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofExecution20261113
open scoped _root_.Topology ContDiff MeasureTheory ENNReal InnerProductSpace BigOperators Matrix.Norms.Elementwise Pointwise
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option linter.unusedVariables false
set_option synthInstance.maxHeartbeats 380000
set_option maxHeartbeats 24000000

open KnotHolonomy.FullContracts20261013.ASDSectors

open Bundle Manifold KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open scoped Manifold

namespace KnotHolonomy.ProofExecution20261113.OriginalASDCompactOverlapTransfersSameMixedOrderedGaugeJets
universe u


private abbrev Z := EuclideanSpace ℝ (Fin 4)
private abbrev Word := List (Fin 4)

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

private def dir (i : Fin 4) : Z := EuclideanSpace.single i 1

private def coordDeriv (i : Fin 4) {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : Z → F) (z : Z) : F := fderiv ℝ f z (dir i)

private def ordered (w : Word) (f : Z → X) : Z → X := w.foldr (fun i g => coordDeriv i g) f

private theorem partial_smooth {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : Z → F} (hf : ContDiff ℝ ∞ f) (i : Fin 4) :
    ContDiff ℝ ∞ (coordDeriv i f) :=
  (hf.fderiv_right (by simp)).clm_apply contDiff_const

private theorem ordered_smooth (w : Word) {f : Z → X} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (ordered w f) := by
  induction w with
  | nil => exact hf
  | cons i w ih => exact partial_smooth ih i

private theorem zero_off_support {F : Type*} [Zero F] {f : Z → F} {K : Set Z}
    (h : tsupport f ⊆ K) {y : Z} (hy : y ∉ K) : f y = 0 := by
  by_contra hne
  exact hy (h (subset_tsupport f hne))

private theorem tsupport_subset_closed {F : Type*} [Zero F] {f : Z → F} {K : Set Z}
    (hK : IsClosed K) (h : ∀ y ∉ K, f y = 0) : tsupport f ⊆ K :=
  closure_minimal (fun y hy => by
    by_contra hn
    exact hy (h y hn)) hK

private theorem eventually_zero_off {F : Type*} [Zero F] {f : Z → F} {K : Set Z}
    (hK : IsClosed K) (h : tsupport f ⊆ K) {y : Z} (hy : y ∉ K) :
    f =ᶠ[𝓝 y] (fun _ => 0) :=
  Filter.Eventually.mono (hK.isOpen_compl.mem_nhds hy) fun _ hz => zero_off_support h hz

private theorem partial_support {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : Z → F} {K : Set Z} (hK : IsClosed K) (h : tsupport f ⊆ K) (i : Fin 4) :
    tsupport (coordDeriv i f) ⊆ K := by
  apply tsupport_subset_closed hK
  intro y hy
  simp [coordDeriv, (eventually_zero_off hK h hy).fderiv_eq (𝕜 := ℝ)]

private def wordsUpTo : ℕ → Finset Word
  | 0 => {[]}
  | n + 1 => insert [] (Finset.univ.biUnion fun j : Fin 4 =>
      (wordsUpTo n).image (List.cons j))

private theorem mem_wordsUpTo (n : ℕ) (a : Word) :
    a ∈ wordsUpTo n ↔ a.length ≤ n := by
  induction n generalizing a with
  | zero => cases a <;> simp [wordsUpTo]
  | succ n ih =>
    cases a with
    | nil => simp [wordsUpTo]
    | cons j a =>
      simp [wordsUpTo, Finset.mem_biUnion, Finset.mem_image, ih]

private def initial (φ : OpenPartialHomeomorph Z Z) (χ : Z → ℝ)
    (B : Z → X →L[ℝ] X) : Z → X →L[ℝ] X :=
  φ.source.indicator fun y => χ y • B y

private theorem initial_support (φ : OpenPartialHomeomorph Z Z) (χ : Z → ℝ)
    (B : Z → X →L[ℝ] X) : tsupport (initial φ χ B) ⊆ tsupport χ := by
  apply tsupport_subset_closed isClosed_closure
  intro y hy
  by_cases h : y ∈ φ.source
  · simp [initial, h, zero_off_support (Subset.rfl : tsupport χ ⊆ tsupport χ) hy]
  · simp [initial, h]

private theorem initial_smooth (φ : OpenPartialHomeomorph Z Z) {χ : Z → ℝ}
    {B : Z → X →L[ℝ] X} (hχ : ContDiff ℝ ∞ χ) (hχs : tsupport χ ⊆ φ.source)
    (hB : ContDiffOn ℝ ∞ B φ.source) : ContDiff ℝ ∞ (initial φ χ B) := by
  rw [contDiff_iff_contDiffAt]
  intro y
  by_cases hy : y ∈ φ.source
  · have h := φ.open_source.mem_nhds hy
    exact ((hχ.contDiffOn.smul hB y hy).contDiffAt h).congr_of_eventuallyEq
      (Filter.Eventually.mono h fun z hz => Set.indicator_of_mem hz _)
  · exact contDiffAt_const.congr_of_eventuallyEq
      (eventually_zero_off isClosed_closure (initial_support φ χ B) (fun hz => hy (hχs hz)))

private def chainCoeff (φ : OpenPartialHomeomorph Z Z) (χ : Z → ℝ) (B : Z → X →L[ℝ] X) :
    Word → Word → Z → X →L[ℝ] X
  | [], _ => initial φ χ B
  | i :: w, a => fun y =>
    (if a ∈ wordsUpTo w.length then coordDeriv i (chainCoeff φ χ B w a) y else 0) +
    match a with
    | [] => 0
    | j :: b => if b ∈ wordsUpTo w.length then
        coordDeriv i (fun z => φ z) y j • chainCoeff φ χ B w b y else 0

private theorem chain_coeff_properties (φ : OpenPartialHomeomorph Z Z) {χ : Z → ℝ}
    {B : Z → X →L[ℝ] X} (hχ : ContDiff ℝ ∞ χ) (hχs : tsupport χ ⊆ φ.source)
    (hB : ContDiffOn ℝ ∞ B φ.source)
    (hφ : ContDiffOn ℝ ∞ (fun y : Z => φ y) φ.source) (w : Word) :
    ∀ a, ContDiff ℝ ∞ (chainCoeff φ χ B w a) ∧
      tsupport (chainCoeff φ χ B w a) ⊆ tsupport χ := by
  classical
  induction w with
  | nil =>
    intro a
    exact ⟨initial_smooth φ hχ hχs hB, initial_support φ χ B⟩
  | cons i w ih =>
    intro a
    let d : Z → X →L[ℝ] X := fun y =>
      if a ∈ wordsUpTo w.length then coordDeriv i (chainCoeff φ χ B w a) y else 0
    have hd : ContDiff ℝ ∞ d ∧ tsupport d ⊆ tsupport χ := by
      by_cases ha : a ∈ wordsUpTo w.length
      · have he : d = coordDeriv i (chainCoeff φ χ B w a) := by
          funext y
          simp [d, ha]
        rw [he]
        exact ⟨partial_smooth (ih a).1 i, partial_support isClosed_closure (ih a).2 i⟩
      · simpa [d, ha] using And.intro
          (contDiff_const : ContDiff ℝ ∞ (fun _ : Z => (0 : X →L[ℝ] X)))
          (show tsupport (fun _ : Z => (0 : X →L[ℝ] X)) ⊆ tsupport χ by simp)
    cases a with
    | nil => simpa [chainCoeff, d] using hd
    | cons j b =>
      by_cases hb : b ∈ wordsUpTo w.length
      · let e : Z → X →L[ℝ] X := fun y =>
          coordDeriv i (fun z => φ z) y j • chainCoeff φ χ B w b y
        have heSupport : tsupport e ⊆ tsupport χ := by
          apply tsupport_subset_closed isClosed_closure
          intro y hy
          simp [e, zero_off_support (ih b).2 hy]
        have heLocal : ContDiffOn ℝ ∞ e φ.source := by
          have hc : ContDiffOn ℝ ∞ (coordDeriv i (fun y : Z => φ y)) φ.source :=
            (hφ.fderiv_of_isOpen φ.open_source (by simp)).clm_apply contDiffOn_const
          change ContDiffOn ℝ ∞ (fun y => (coordDeriv i (fun z => φ z) y j) • _) _
          have hj : ContDiffOn ℝ ∞ (fun y => coordDeriv i (fun z => φ z) y j) φ.source :=
            by
              change ContDiffOn ℝ ∞ ((EuclideanSpace.proj j) ∘ coordDeriv i (fun y : Z => φ y)) _
              exact (EuclideanSpace.proj j).contDiff.comp_contDiffOn hc
          exact hj.smul (ih b).1.contDiffOn
        have he : ContDiff ℝ ∞ e := by
          rw [contDiff_iff_contDiffAt]
          intro y
          by_cases hy : y ∈ φ.source
          · exact (heLocal y hy).contDiffAt (φ.open_source.mem_nhds hy)
          · exact contDiffAt_const.congr_of_eventuallyEq
              (eventually_zero_off isClosed_closure heSupport (fun hz => hy (hχs hz)))
        have heq : chainCoeff φ χ B (i :: w) (j :: b) = fun y => d y + e y := by
          funext y
          simp [chainCoeff, d, e, hb]
        rw [heq]
        refine ⟨hd.1.add he, tsupport_subset_closed isClosed_closure ?_⟩
        intro y hy
        simp [zero_off_support hd.2 hy, zero_off_support heSupport hy]
      · simpa [chainCoeff, d, hb] using hd

private theorem direction_expansion (d : Z) : (∑ j : Fin 4, d j • dir j) = d := by
  simpa [EuclideanSpace.basisFun_apply, EuclideanSpace.basisFun_repr, dir] using
    (EuclideanSpace.basisFun (Fin 4) ℝ).sum_repr d

private theorem partial_eval_comp (φ : OpenPartialHomeomorph Z Z) (i : Fin 4)
    {A : Z → X →L[ℝ] X} {g : Z → X} (hA : ContDiff ℝ ∞ A) (hg : ContDiff ℝ ∞ g)
    (hφ : ContDiffOn ℝ ∞ (fun y : Z => φ y) φ.source) {y : Z} (hy : y ∈ φ.source) :
    coordDeriv i (fun x => A x (g (φ x))) y =
      coordDeriv i A y (g (φ y)) +
      ∑ j : Fin 4, coordDeriv i (fun z => φ z) y j • A y (coordDeriv j g (φ y)) := by
  have hφAt := ((hφ y hy).contDiffAt (φ.open_source.mem_nhds hy)).differentiableAt
    (by simp : (∞ : WithTop ℕ∞) ≠ 0)
  have hder := (hA.differentiable (by simp) y).hasFDerivAt.clm_apply
    (((hg.differentiable (by simp) (φ y)).hasFDerivAt).comp y hφAt.hasFDerivAt)
  unfold coordDeriv
  have hderEq := hder.fderiv
  simp only [Function.comp_def] at hderEq
  rw [hderEq]
  simp only [add_apply,  ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply]
  rw [add_comm]
  congr 1
  let d := fderiv ℝ (fun z : Z => φ z) y (dir i)
  change (A y).comp (fderiv ℝ g (φ y)) d = ∑ j, d j • A y (fderiv ℝ g (φ y) (dir j))
  conv_lhs => rw [← direction_expansion d]
  simp

private theorem sum_front {F : Type*} [AddCommMonoid F] (n : ℕ) (f : Word → F) :
    ∑ a ∈ wordsUpTo (n + 1), f a = f [] + ∑ j : Fin 4, ∑ b ∈ wordsUpTo n, f (j :: b) := by
  classical
  rw [wordsUpTo]
  rw [Finset.sum_insert (by simp [Finset.mem_biUnion, Finset.mem_image])]
  congr 1
  rw [Finset.sum_biUnion]
  · apply Finset.sum_congr rfl
    intro j hj
    rw [Finset.sum_image (fun a _ b _ h => (List.cons.inj h).2)]
  · intro j hj k hk hne
    change Disjoint ((wordsUpTo n).image (List.cons j)) ((wordsUpTo n).image (List.cons k))
    rw [Finset.disjoint_left]
    intro a ha hb
    obtain ⟨b, hb', rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨c, hc', hc⟩ := Finset.mem_image.mp hb
    exact hne (List.cons.inj hc).1.symm

private theorem chain_formula (φ : OpenPartialHomeomorph Z Z) {χ : Z → ℝ}
    {B : Z → X →L[ℝ] X} (hχ : ContDiff ℝ ∞ χ) (hχs : tsupport χ ⊆ φ.source)
    (hB : ContDiffOn ℝ ∞ B φ.source)
    (hφ : ContDiffOn ℝ ∞ (fun y : Z => φ y) φ.source)
    (w : Word) {f : Z → X} (hf : ContDiff ℝ ∞ f) :
    ordered w (fun y => initial φ χ B y (f (φ y))) =
      fun y => ∑ a ∈ wordsUpTo w.length, chainCoeff φ χ B w a y (ordered a f (φ y)) := by
  classical
  let A := chainCoeff φ χ B
  have hA := chain_coeff_properties φ hχ hχs hB hφ
  induction w with
  | nil => simp [ordered, wordsUpTo, chainCoeff]
  | cons i w ih =>
    change coordDeriv i (ordered w _) = _
    rw [ih]
    funext y
    by_cases hy : y ∈ φ.source
    · let c := coordDeriv i (fun z : Z => φ z) y
      let first : Word → X := fun a =>
        if a ∈ wordsUpTo w.length then coordDeriv i (A w a) y (ordered a f (φ y)) else 0
      let second (j : Fin 4) (a : Word) : X := c j • A w a y (ordered (j :: a) f (φ y))
      have hdiff (a : Word) :
          DifferentiableAt ℝ (fun x => A w a x (ordered a f (φ x))) y :=
        ((hA w a).1.differentiable (by simp) y).clm_apply
          (((ordered_smooth a hf).differentiable (by simp) (φ y)).comp y
            (((hφ y hy).contDiffAt (φ.open_source.mem_nhds hy)).differentiableAt
              (by simp)))
      have hsplit :
          coordDeriv i (fun x => ∑ a ∈ wordsUpTo w.length, A w a x (ordered a f (φ x))) y =
          (∑ a ∈ wordsUpTo w.length, first a) + ∑ j : Fin 4, ∑ a ∈ wordsUpTo w.length, second j a := by
        unfold coordDeriv
        rw [(HasFDerivAt.fun_sum fun a _ => (hdiff a).hasFDerivAt).fderiv]
        simp only [sum_apply]
        change (∑ a ∈ wordsUpTo w.length, coordDeriv i (fun x => A w a x (ordered a f (φ x))) y) = _
        calc
          _ = ∑ a ∈ wordsUpTo w.length, (first a + ∑ j : Fin 4, second j a) := by
            apply Finset.sum_congr rfl
            intro a ha
            simpa [first, second, ha, ordered, c] using
              partial_eval_comp φ i (hA w a).1 (ordered_smooth a hf) hφ hy
          _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_comm (s := wordsUpTo w.length)]
      have hfirst : (∑ a ∈ wordsUpTo w.length, first a) =
          ∑ a ∈ wordsUpTo (w.length + 1), first a := by
        apply Finset.sum_subset
        · intro a ha
          exact (mem_wordsUpTo _ _).2 ((mem_wordsUpTo _ _).1 ha |>.step)
        · intro a ha hn
          simp [first, hn]
      let tail : Word → X
        | [] => 0
        | j :: a => if a ∈ wordsUpTo w.length then second j a else 0
      have hsecond : (∑ a ∈ wordsUpTo (w.length + 1), tail a) =
          ∑ j : Fin 4, ∑ a ∈ wordsUpTo w.length, second j a := by
        rw [sum_front]
        simp only [tail, zero_add]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ ha => ite_eq_left ha
      change coordDeriv i (fun x => ∑ a ∈ wordsUpTo w.length, A w a x (ordered a f (φ x))) y = _
      rw [hsplit, hfirst, ← hsecond, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro a ha
      cases a with
      | nil =>
        have hempty : ([] : Word) ∈ wordsUpTo w.length := (mem_wordsUpTo _ _).2 (by simp)
        simp [first, tail, A, chainCoeff, hempty]
      | cons j b =>
        by_cases h₁ : j :: b ∈ wordsUpTo w.length <;>
          by_cases h₂ : b ∈ wordsUpTo w.length <;>
          simp [first, second, tail, A, chainCoeff, h₁, h₂, c]
    · have hz : y ∉ tsupport χ := fun hz => hy (hχs hz)
      have he : (fun x => ∑ a ∈ wordsUpTo w.length, A w a x (ordered a f (φ x))) =ᶠ[𝓝 y]
          (fun _ => 0) := by
        filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hz] with x hx
        exact Finset.sum_eq_zero fun a _ => by
          rw [show A w a x = 0 from zero_off_support (hA w a).2 hx]
          rfl
      rw [show coordDeriv i (fun x => ∑ a ∈ wordsUpTo w.length, A w a x (ordered a f (φ x))) y =
          0 by simp [coordDeriv, he.fderiv_eq (𝕜 := ℝ)]]
      symm
      exact Finset.sum_eq_zero fun a _ => by
        rw [zero_off_support (hA (i :: w) a).2 hz]
        rfl

private def chartMeasure (O : Set Z) (ρ : Z → ℝ) : Measure Z :=
  ((volume : Measure Z).restrict O).withDensity (fun z => ENNReal.ofReal (ρ z))

private theorem chart_restrict {K O : Set Z} (hK : MeasurableSet K) (hKO : K ⊆ O) (ρ : Z → ℝ) :
    (chartMeasure O ρ).restrict K = chartMeasure K ρ := by
  rw [chartMeasure, restrict_withDensity hK, Measure.restrict_restrict hK,
    Set.inter_eq_left.mpr hKO]
  rfl

private theorem compact_chart_measure (φ : OpenPartialHomeomorph Z Z)
    (ρs ρt : Z → ℝ) (hρs : Measurable ρs) (hρt : Measurable ρt)
    (hs : ContinuousOn ρs φ.target) (ht : ContinuousOn ρt φ.source)
    (hsPos : ∀ x ∈ φ.target, 0 < ρs x)
    (hφ : ContDiffOn ℝ ∞ (fun y : Z => φ y) φ.source)
    (hψ : ContDiffOn ℝ ∞ (fun x : Z => φ.symm x) φ.target)
    (K : Set Z) (hK : IsCompact K) (hKO : K ⊆ φ.source) :
    let μs := chartMeasure φ.target ρs
    let μt := chartMeasure φ.source ρt
    let ν := μs.restrict (φ '' K)
    let σ := μt.restrict K
    IsFiniteMeasure ν ∧ AEMeasurable (fun y : Z => φ y) σ ∧
      ∃ c : ℝ, 1 ≤ c ∧ Measure.map (fun y : Z => φ y) σ ≤ ENNReal.ofReal c • ν := by
  classical
  intro μs μt ν σ
  let J := φ '' K
  have hJ : IsCompact J := hK.image_of_continuousOn (hφ.continuousOn.mono hKO)
  have hJT : J ⊆ φ.target := Set.image_subset_iff.mpr fun y hy => φ.map_source (hKO hy)
  have hν : ν = chartMeasure J ρs := chart_restrict hJ.measurableSet hJT _
  have hσ : σ = chartMeasure K ρt := chart_restrict hK.measurableSet hKO _
  have hM : AEMeasurable (fun y : Z => φ y) σ := by
    rw [hσ]
    exact ((hφ.continuousOn.mono hKO).aemeasurable hK.measurableSet).mono_ac
      (withDensity_absolutelyContinuous _ _)
  refine ⟨?_, hM, ?_⟩
  · obtain ⟨C, hC⟩ := hJ.exists_bound_of_continuousOn (hs.mono hJT)
    constructor
    rw [hν, chartMeasure, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    calc
      _ ≤ ∫⁻ _ in J, ENNReal.ofReal C ∂volume := by
        apply setLIntegral_mono' hJ.measurableSet
        intro x hx
        exact ENNReal.ofReal_le_ofReal ((le_abs_self _).trans (by simpa using hC x hx))
      _ < (⊤ : ℝ≥0∞) := by
        rw [setLIntegral_const]
        exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hJ.measure_lt_top
  · let ψ : Z → Z := fun x => φ.symm x
    let jac : Z → ℝ := fun x => |(fderiv ℝ ψ x).det|
    have hjac : ContinuousOn jac φ.target := by
      have hD : ContDiffOn ℝ ∞ (fderiv ℝ ψ) φ.target :=
        hψ.fderiv_of_isOpen φ.open_target (by simp)
      exact (ContinuousLinearMap.continuous_det.comp_continuousOn hD.continuousOn).abs
    have hprod : ContinuousOn (fun x => jac x * ρt (ψ x)) J :=
      (hjac.mono hJT).mul ((ht.comp hψ.continuousOn (fun x hx => φ.map_target hx)).mono hJT)
    obtain ⟨C, hC⟩ := hJ.exists_bound_of_continuousOn hprod
    have hmin : ∃ l : ℝ, 0 < l ∧ ∀ x ∈ J, l ≤ ρs x := by
      by_cases he : J.Nonempty
      · obtain ⟨x, hx, hm⟩ := hJ.exists_isMinOn he (hs.mono hJT)
        exact ⟨ρs x, hsPos x (hJT hx), fun y hy => hm hy⟩
      · exact ⟨1, by norm_num, fun x hx => (he ⟨x, hx⟩).elim⟩
    obtain ⟨l, hl, hls⟩ := hmin
    let c := max 1 (C / l)
    have hc : 1 ≤ c := le_max_left _ _
    refine ⟨c, hc, Measure.le_iff.mpr ?_⟩
    intro s hsMeas
    rw [Measure.map_apply_of_aemeasurable hM hsMeas, hσ, hν]
    have hpre : MeasurableSet (φ ⁻¹' s ∩ K) := by
      have hcK : Continuous (fun x : K => φ x) :=
        continuousOn_iff_continuous_domRestrict.mp (hφ.continuousOn.mono hKO)
      have hSet := (MeasurableEmbedding.subtype_coe hK.measurableSet).measurableSet_image.mpr
        (hcK.measurable hsMeas)
      have heq : (Subtype.val '' ((fun x : K => φ x) ⁻¹' s)) = φ ⁻¹' s ∩ K := by
        ext y
        simp [and_comm]
      exact heq ▸ hSet
    have himage : ψ '' (s ∩ J) = φ ⁻¹' s ∩ K := by
      ext y
      constructor
      · rintro ⟨x, ⟨hxs, z, hz, rfl⟩, rfl⟩
        simpa [ψ, φ.left_inv (hKO hz)] using (show z ∈ φ ⁻¹' s ∩ K from ⟨hxs, hz⟩)
      · rintro ⟨hys, hyK⟩
        exact ⟨φ y, ⟨hys, ⟨y, hyK, rfl⟩⟩, φ.left_inv (hKO hyK)⟩
    have hfderiv (x : Z) (hx : x ∈ s ∩ J) :
        HasFDerivWithinAt ψ (fderiv ℝ ψ x) (s ∩ J) x :=
      (((hψ x (hJT hx.2)).contDiffAt (φ.open_target.mem_nhds (hJT hx.2))).differentiableAt
        (by simp)).hasFDerivAt.hasFDerivWithinAt
    have hinj : Set.InjOn ψ (s ∩ J) :=
      φ.symm.injOn.mono (fun _ hx => hJT hx.2)
    have heval : chartMeasure K ρt (φ ⁻¹' s) =
        ∫⁻ x in (φ ⁻¹' s ∩ K), ENNReal.ofReal (ρt x) ∂volume := by
      have he : chartMeasure K ρt ((φ ⁻¹' s ∩ K)ᶜ ∩ φ ⁻¹' s) = 0 := by
        apply withDensity_absolutelyContinuous _ _
        rw [Measure.restrict_apply' hK.measurableSet]
        have hempty : ((φ ⁻¹' s ∩ K)ᶜ ∩ φ ⁻¹' s) ∩ K = ∅ := by
          apply Set.eq_empty_iff_forall_notMem.mpr
          rintro x ⟨⟨hn, hp⟩, hk⟩
          exact hn ⟨hp, hk⟩
        simp [hempty]
      have hu : (φ ⁻¹' s ∩ K) ∪ ((φ ⁻¹' s ∩ K)ᶜ ∩ φ ⁻¹' s) = φ ⁻¹' s := by
        ext x
        by_cases hx : x ∈ K <;> simp [hx, and_comm]
      have hh : chartMeasure K ρt (φ ⁻¹' s) = chartMeasure K ρt (φ ⁻¹' s ∩ K) := by
        apply le_antisymm
        · calc
            _ = chartMeasure K ρt ((φ ⁻¹' s ∩ K) ∪ ((φ ⁻¹' s ∩ K)ᶜ ∩ φ ⁻¹' s)) :=
              congrArg (chartMeasure K ρt) hu.symm
            _ ≤ chartMeasure K ρt (φ ⁻¹' s ∩ K) +
                chartMeasure K ρt ((φ ⁻¹' s ∩ K)ᶜ ∩ φ ⁻¹' s) := measure_union_le _ _
            _ = _ := by rw [he, add_zero]
        · exact measure_mono Set.inter_subset_left
      rw [hh, chartMeasure, withDensity_apply _ hpre, Measure.restrict_restrict hpre,
        Set.inter_eq_left.mpr Set.inter_subset_right]
    rw [heval, ← himage,
      lintegral_image_eq_lintegral_abs_det_fderiv_mul volume (hsMeas.inter hJ.measurableSet)
        hfderiv hinj]
    rw [Measure.smul_apply, smul_eq_mul, chartMeasure, withDensity_apply _ hsMeas,
      Measure.restrict_restrict hsMeas,
      ← lintegral_const_mul _ (hρs.ennreal_ofReal)]
    apply setLIntegral_mono' (hsMeas.inter hJ.measurableSet)
    intro x hx
    rw [← ENNReal.ofReal_mul (abs_nonneg _),
      ← ENNReal.ofReal_mul (zero_le_one.trans hc)]
    apply ENNReal.ofReal_le_ofReal
    change jac x * ρt (ψ x) ≤ c * ρs x
    have hC' : |jac x * ρt (ψ x)| ≤ C := by simpa using hC x hx.2
    have hcl : C ≤ c * l := (div_le_iff₀ hl).mp (le_max_right 1 (C / l))
    exact (le_abs_self _).trans (hC'.trans (hcl.trans
      (mul_le_mul_of_nonneg_left (hls x hx.2) (zero_le_one.trans hc))))


private def exponent (m : ℕ) (w : Word) : ℝ≥0∞ :=
  if w.length + 4 ≤ m then ∞ else if w.length + 2 ≤ m then 8 else
    if w.length + 1 ≤ m then 4 else 2

private theorem exponent_ge_one (m : ℕ) (w : Word) : 1 ≤ exponent m w := by
  unfold exponent
  split_ifs <;> norm_num

private theorem exponent_anti {m : ℕ} {a w : Word} (ha : a.length ≤ w.length) :
    exponent m w ≤ exponent m a := by
  unfold exponent
  split_ifs <;> norm_num at * <;> omega

private theorem exponent_difference_nonneg {p q : ℝ≥0∞} (hp : 1 ≤ p) (hpq : p ≤ q) :
    0 ≤ 1 / p.toReal - 1 / q.toReal := by
  by_cases hq : q = ⊤
  · rw [hq, ENNReal.toReal_top, div_zero, sub_zero]
    positivity
  · have hp0 : 0 < p := zero_lt_one.trans_le hp
    have hpt : p ≠ ⊤ := ne_of_lt (hpq.trans_lt (lt_top_iff_ne_top.mpr hq))
    exact sub_nonneg.mpr (one_div_le_one_div_of_le (ENNReal.toReal_pos hp0.ne' hpt)
      (ENNReal.toReal_mono hq hpq))

private def pullBound (C : ℝ) (c : ℝ≥0∞) (ν : Measure Z) (p q : ℝ≥0∞) : ℝ≥0∞ :=
  ENNReal.ofReal C * (c ^ (1 / p).toReal * ν Set.univ ^ (1 / p.toReal - 1 / q.toReal))

private theorem pullBound_finite (C : ℝ) {c : ℝ≥0∞} (hc : c ≠ ⊤) (ν : Measure Z)
    [IsFiniteMeasure ν] {p q : ℝ≥0∞} (hp : 1 ≤ p) (hpq : p ≤ q) :
    pullBound C c ν p q < (⊤ : ℝ≥0∞) :=
  ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.mul_lt_top
    (ENNReal.rpow_lt_top_of_nonneg ENNReal.toReal_nonneg hc)
    (ENNReal.rpow_lt_top_of_nonneg (exponent_difference_nonneg hp hpq) (measure_ne_top _ _)))

private theorem pull_coefficient_lp {φ : Z → Z} {K : Set Z} (hK : MeasurableSet K)
    {μs μt ν : Measure Z} (hν : ν ≤ μs) [IsFiniteMeasure ν] {c : ℝ≥0∞} (hc : c ≠ ⊤)
    (hφ : AEMeasurable φ (μt.restrict K)) (hmap : Measure.map φ (μt.restrict K) ≤ c • ν)
    {A : Z → X →L[ℝ] X} (hA : Continuous A) (hAK : tsupport A ⊆ K)
    {C : ℝ} (hC : ∀ y ∈ K, ‖A y‖ ≤ C) {p q : ℝ≥0∞} (hp : 1 ≤ p) (hpq : p ≤ q)
    {f : Z → X} (hf : MemLp f q μs) :
    MemLp (fun y => A y (f (φ y))) p μt ∧
    eLpNorm (fun y => A y (f (φ y))) p μt ≤ pullBound C c ν p q * eLpNorm f q μs := by
  let σ := μt.restrict K
  let g := fun y => A y (f (φ y))
  have hfν := hf.mono_measure hν
  have hfp := hfν.mono_exponent hpq
  have hfmap := hfp.of_measure_le_smul hc hmap
  have hcomp : MemLp (f ∘ φ) p σ := hfmap.comp_of_map hφ
  have hgσ : AEStronglyMeasurable g σ :=
    isBoundedBilinearMap_apply.continuous.comp_aestronglyMeasurable₂
      hA.aestronglyMeasurable hcomp.aestronglyMeasurable
  have hSup : support g ⊆ K := by
    intro y hy
    by_contra hn
    exact hy (by simp [g, zero_off_support hAK hn])
  have hgMeas : AEStronglyMeasurable g μt := by
    have hi := (aestronglyMeasurable_indicator_iff hK).2 hgσ
    convert hi using 1
    exact (Set.indicator_eq_self.2 hSup).symm
  have hnorm : eLpNorm g p μt ≤ pullBound C c ν p q * eLpNorm f q μs := by
    rw [← eLpNorm_restrict_eq_of_support_subset hgMeas hSup]
    calc
      _ ≤ ENNReal.ofReal C * eLpNorm (f ∘ φ) p σ :=
        eLpNorm_le_mul_eLpNorm_of_ae_le_mul hgσ
          ((ae_restrict_mem hK).mono fun y hy =>
            ((A y).le_opNorm (f (φ y))).trans (mul_le_mul_of_nonneg_right (hC y hy) (norm_nonneg _))) _
      _ = ENNReal.ofReal C * eLpNorm f p (Measure.map φ σ) := by
        rw [eLpNorm_map_measure hfmap.aestronglyMeasurable hφ]
      _ ≤ ENNReal.ofReal C * (c ^ (1 / p).toReal * eLpNorm f p ν) := by
        gcongr
        exact eLpNorm_le_of_measure_le_smul hmap
      _ ≤ ENNReal.ofReal C * (c ^ (1 / p).toReal *
          (eLpNorm f q ν * ν Set.univ ^ (1 / p.toReal - 1 / q.toReal))) := by
        gcongr
        exact eLpNorm_le_eLpNorm_mul_rpow_measure_univ hpq hfν.aestronglyMeasurable
      _ = pullBound C c ν p q * eLpNorm f q ν := by
        simp only [pullBound]
        ac_rfl
      _ ≤ _ := by
        gcongr
  exact ⟨hnorm.trans_lt
    (ENNReal.mul_lt_top (pullBound_finite C hc ν hp hpq) hf.eLpNorm_lt_top), hnorm⟩

private def realFrame [NormedSpace ℂ X] (L : X ≃ₗᵢ[ℂ] X) : X →L[ℝ] X :=
  L.toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars ℝ

private def takeProfile [NormedSpace ℂ X] (φ : OpenPartialHomeomorph Z Z)
    (L : Z → X ≃ₗᵢ[ℂ] X) (χ : Z → ℝ) (f : Z → X) : Z → X :=
  φ.source.indicator (fun y => χ y • L y (f (φ y)))

private theorem take_eq_initial [NormedSpace ℂ X] (φ : OpenPartialHomeomorph Z Z)
    (L : Z → X ≃ₗᵢ[ℂ] X) (χ : Z → ℝ) (f : Z → X) :
    takeProfile φ L χ f = fun y => initial φ χ (fun z => realFrame (L z)) y (f (φ y)) := by
  funext y
  by_cases hy : y ∈ φ.source <;> simp [takeProfile, initial, hy, realFrame]

private theorem take_support [NormedSpace ℂ X] (φ : OpenPartialHomeomorph Z Z)
    (L : Z → X ≃ₗᵢ[ℂ] X) (χ : Z → ℝ) (f : Z → X) :
    tsupport (takeProfile φ L χ f) ⊆ tsupport χ := by
  rw [take_eq_initial]
  apply tsupport_subset_closed isClosed_closure
  intro y hy
  rw [zero_off_support (initial_support φ χ _) hy]
  rfl

private theorem take_smooth [NormedSpace ℂ X] (φ : OpenPartialHomeomorph Z Z)
    (L : Z → X ≃ₗᵢ[ℂ] X) {χ : Z → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hχs : tsupport χ ⊆ φ.source) (hL : ContDiffOn ℝ ∞ (fun y => realFrame (L y)) φ.source)
    (hφ : ContDiffOn ℝ ∞ (fun y : Z => φ y) φ.source) {f : Z → X} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (takeProfile φ L χ f) := by
  rw [contDiff_iff_contDiffAt]
  intro y
  by_cases hy : y ∈ φ.source
  · rw [take_eq_initial]
    exact ((initial_smooth φ hχ hχs hL).contDiffAt).clm_apply
      (((hf.contDiffOn.comp hφ (mapsTo_univ _ _)) y hy).contDiffAt (φ.open_source.mem_nhds hy))
  · exact contDiffAt_const.congr_of_eventuallyEq
      (eventually_zero_off isClosed_closure (take_support φ L χ f) (fun hz => hy (hχs hz)))

private theorem take_uniform [NormedSpace ℂ X] (φ : OpenPartialHomeomorph Z Z)
    (L : Z → X ≃ₗᵢ[ℂ] X) {χ : Z → ℝ} (hχ : Continuous χ) (hK : HasCompactSupport χ)
    (hχs : tsupport χ ⊆ φ.source) {v : ℕ → Z → X} {u : Z → X}
    (hu : TendstoUniformlyOn v u atTop φ.target) :
    TendstoUniformly (fun n => takeProfile φ L χ (v n)) (takeProfile φ L χ u) atTop := by
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hχ.continuousOn
  let B := max 1 C
  have hB : 0 < B := zero_lt_one.trans_le (le_max_left _ _)
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hu (ε / B) (div_pos hε hB)] with n hn y
  by_cases hy : y ∈ tsupport χ
  · have hys := hχs hy
    simp only [takeProfile, Set.indicator_of_mem hys, dist_eq_norm, ← smul_sub, norm_smul,
      ← map_sub, LinearIsometryEquiv.norm_map]
    calc
      _ ≤ B * ‖u (φ y) - v n (φ y)‖ :=
        mul_le_mul_of_nonneg_right ((hC y hy).trans (le_max_right _ _)) (norm_nonneg _)
      _ < B * (ε / B) :=
        mul_lt_mul_of_pos_left (by simpa [dist_eq_norm] using hn (φ y) (φ.map_source hys)) hB
      _ = ε := mul_div_cancel₀ _ hB.ne'
  · rw [zero_off_support (take_support φ L χ u) hy,
      zero_off_support (take_support φ L χ (v n)) hy, dist_self]
    exact hε


private def transportSpec [NormedSpace ℂ X]
    (φ : OpenPartialHomeomorph Z Z) (L : Z → X ≃ₗᵢ[ℂ] X) : Prop :=
  ∀ (ρs ρt : Z → ℝ), Measurable ρs → Measurable ρt →
    ContinuousOn ρs φ.target → ContinuousOn ρt φ.source →
    (∀ x ∈ φ.target, 0 < ρs x) → (∀ y ∈ φ.source, 0 < ρt y) →
  let μs := ((volume : Measure Z).restrict φ.target).withDensity (fun z => ENNReal.ofReal (ρs z));
  let μt := ((volume : Measure Z).restrict φ.source).withDensity (fun z => ENNReal.ofReal (ρt z));
  ∀ (χ : Z → ℝ), ContDiff ℝ ∞ χ → HasCompactSupport χ → tsupport χ ⊆ φ.source →
  ∀ (m : ℕ), 4 ≤ m →
  let expn : List (Fin 4) → ℝ≥0∞ := fun word =>
    if word.length + 4 ≤ m then ∞ else if word.length + 2 ≤ m then 8 else
      if word.length + 1 ≤ m then 4 else 2;
  let take := fun (f : Z → X) =>
    Set.indicator φ.source (fun y => χ y • L y (f (φ y)));
  ∃ (words : List (Fin 4) → Finset (List (Fin 4)))
    (A : List (Fin 4) → List (Fin 4) → Z → X →L[ℝ] X) (bound : ℝ),
    1 ≤ bound ∧
    (∀ w, w.length ≤ m →
      (∀ a ∈ words w, a.length ≤ w.length ∧ ContDiff ℝ ∞ (A w a) ∧ tsupport (A w a) ⊆ tsupport χ) ∧
      ∀ f : Z → X, ContDiff ℝ ∞ f →
        ordered w (take f) = fun y => ∑ a ∈ words w, A w a y (ordered a f (φ y))) ∧
    ∀ (v : ℕ → Z → X) (lim : List (Fin 4) → Z → X) (u : Z → X),
      (∀ n, ContDiff ℝ ∞ (v n)) →
      TendstoUniformlyOn v u atTop φ.target → (lim [] =ᵐ[μs] u) →
      (∀ w, w.length ≤ m →
        MemLp (lim w) (expn w) μs ∧
        (∀ n, MemLp (ordered w (v n)) (expn w) μs) ∧
        Tendsto (fun n => eLpNorm (fun z => ordered w (v n) z - lim w z) (expn w) μs)
          atTop (nhds 0)) →
      let newLim := fun w y => ∑ a ∈ words w, A w a y (lim a (φ y));
      (∀ n, ContDiff ℝ ∞ (take (v n)) ∧ tsupport (take (v n)) ⊆ tsupport χ) ∧
      (newLim [] =ᵐ[μt] take u) ∧ TendstoUniformly (fun n => take (v n)) (take u) atTop ∧
      ∀ w, w.length ≤ m →
        (∀ y, y ∉ tsupport χ → newLim w y = 0) ∧
        MemLp (newLim w) (expn w) μt ∧
        (∀ n, MemLp (ordered w (take (v n))) (expn w) μt ∧
          eLpNorm (fun y => ordered w (take (v n)) y - newLim w y) (expn w) μt ≤
            ENNReal.ofReal bound *
              ∑ a ∈ words w, eLpNorm (fun x => ordered a (v n) x - lim a x) (expn a) μs) ∧
        Tendsto (fun n => eLpNorm (fun y => ordered w (take (v n)) y - newLim w y)
          (expn w) μt) atTop (nhds 0)

private theorem transport [NormedSpace ℂ X] (φ : OpenPartialHomeomorph Z Z)
    (L : Z → X ≃ₗᵢ[ℂ] X) (hφ : ContDiffOn ℝ ∞ (fun y : Z => φ y) φ.source)
    (hψ : ContDiffOn ℝ ∞ (fun x : Z => φ.symm x) φ.target)
    (hL : ContDiffOn ℝ ∞ (fun y => realFrame (L y)) φ.source) :
    transportSpec φ L := by
  classical
  intro ρs ρt hρs hρt hs ht hsPos htPos μs μt χ hχ hK hχs m hm p take
  let K := tsupport χ
  let J := φ '' K
  let ν := μs.restrict J
  let σ := μt.restrict K
  have hKMeas : MeasurableSet K := hK.measurableSet
  have hmeasure := compact_chart_measure φ ρs ρt hρs hρt hs ht hsPos hφ hψ K hK hχs
  have : IsFiniteMeasure ν := hmeasure.1
  have hM : AEMeasurable (fun y : Z => φ y) σ := hmeasure.2.1
  obtain ⟨c, hc, hmap⟩ := hmeasure.2.2
  let A := chainCoeff φ χ (fun y => realFrame (L y))
  let words := fun w : Word => wordsUpTo w.length
  have hA (w a : Word) : ContDiff ℝ ∞ (A w a) ∧ tsupport (A w a) ⊆ K :=
    chain_coeff_properties φ hχ hχs hL hφ w a
  let C := fun w a : Word =>
    Classical.choose (hK.exists_bound_of_continuousOn (hA w a).1.continuous.continuousOn)
  have hC (w a : Word) : ∀ y ∈ K, ‖A w a y‖ ≤ C w a :=
    Classical.choose_spec (hK.exists_bound_of_continuousOn (hA w a).1.continuous.continuousOn)
  let termBound := fun w a : Word => pullBound (C w a) (ENNReal.ofReal c) ν (p w) (p a)
  let B : ℝ≥0∞ := 1 + ∑ w ∈ wordsUpTo m, ∑ a ∈ words w, termBound w a
  have hB : B < ⊤ := by
    refine ENNReal.add_lt_top.2 ⟨by norm_num, ENNReal.sum_lt_top.mpr ?_⟩
    intro w hw
    apply ENNReal.sum_lt_top.mpr
    intro a ha
    exact pullBound_finite _ ENNReal.ofReal_ne_top ν (exponent_ge_one m w)
      (exponent_anti ((mem_wordsUpTo _ _).1 ha))
  have hB1 : 1 ≤ B := by simp [B]
  have hBreal : ENNReal.ofReal B.toReal = B := ENNReal.ofReal_toReal hB.ne
  have hTerm (w : Word) (hw : w.length ≤ m) (a : Word) (ha : a ∈ words w) :
      termBound w a ≤ B := by
    calc
      _ ≤ ∑ b ∈ words w, termBound w b := Finset.single_le_sum (fun _ _ => bot_le) ha
      _ ≤ ∑ z ∈ wordsUpTo m, ∑ b ∈ words z, termBound z b :=
        Finset.single_le_sum (f := fun z => ∑ b ∈ words z, termBound z b) (fun _ _ => bot_le) ((mem_wordsUpTo _ _).2 hw)
      _ ≤ B := le_add_left (le_refl _)
  have hSingle (w : Word) (hw : w.length ≤ m) (a : Word) (ha : a ∈ words w)
      (f : Z → X) (hf : MemLp f (p a) μs) :
      MemLp (fun y => A w a y (f (φ y))) (p w) μt ∧
      eLpNorm (fun y => A w a y (f (φ y))) (p w) μt ≤ B * eLpNorm f (p a) μs := by
    have h := pull_coefficient_lp hKMeas (Measure.restrict_le_self (s := J) (μ := μs))
      ENNReal.ofReal_ne_top hM hmap (hA w a).1.continuous (hA w a).2 (hC w a)
      (exponent_ge_one m w) (exponent_anti ((mem_wordsUpTo _ _).1 ha)) hf
    exact ⟨h.1, h.2.trans (mul_le_mul_of_nonneg_right (hTerm w hw a ha) (by positivity))⟩
  have hChain (w : Word) (f : Z → X) (hf : ContDiff ℝ ∞ f) :
      ordered w (take f) = fun y => ∑ a ∈ words w, A w a y (ordered a f (φ y)) := by
    change ordered w (takeProfile φ L χ f) = _
    rw [take_eq_initial]
    exact chain_formula φ hχ hχs hL hφ w hf
  refine ⟨words, A, B.toReal, ?_, ?_, ?_⟩
  · simpa using ENNReal.toReal_mono hB.ne hB1
  · exact fun w _ => ⟨fun a ha => ⟨(mem_wordsUpTo _ _).1 ha, (hA w a).1, (hA w a).2⟩, hChain w⟩
  intro v lim u hv hu hzero hjet newLim
  have hzero_transfer : newLim [] =ᵐ[μt] take u := by
    have hac : Measure.map (fun y : Z => φ y) σ ≪ μs :=
      (Measure.absolutelyContinuous_of_le_smul hmap).trans Measure.restrict_le_self.absolutelyContinuous
    have heq (y : Z) : newLim [] y = take (lim []) y := by
      change (∑ a ∈ wordsUpTo 0, chainCoeff φ χ (fun z => realFrame (L z)) [] a y (lim a (φ y))) =
        takeProfile φ L χ (lim []) y
      rw [take_eq_initial]
      simp [wordsUpTo, chainCoeff]
    have hσeq : ∀ᵐ y ∂σ, lim [] (φ y) = u (φ y) :=
      (Measure.tendsto_ae_map hM).eventually (hac.ae_le hzero)
    have hout : ∀ᵐ y ∂μt, y ∈ K → lim [] (φ y) = u (φ y) :=
      (ae_restrict_iff' hKMeas).mp hσeq
    filter_upwards [hout] with y hy
    rw [heq]
    change takeProfile φ L χ (lim []) y = takeProfile φ L χ u y
    by_cases hyK : y ∈ K
    · simp only [takeProfile, Set.indicator_of_mem (hχs hyK), hy hyK]
    · rw [zero_off_support (take_support φ L χ (lim [])) hyK,
        zero_off_support (take_support φ L χ u) hyK]
  refine ⟨fun n => ⟨take_smooth φ L hχ hχs hL hφ (hv n), take_support φ L χ (v n)⟩,
    hzero_transfer, take_uniform φ L hχ.continuous hK hχs hu, ?_⟩
  intro w hw
  have hlen (a : Word) (ha : a ∈ words w) : a.length ≤ m :=
    ((mem_wordsUpTo _ _).1 ha).trans hw
  have hlim : MemLp (newLim w) (p w) μt :=
    memLp_finsetSum (words w) fun a ha => (hSingle w hw a ha _ (hjet a (hlen a ha)).1).1
  have herror (n : ℕ) :
      eLpNorm (fun y => ordered w (take (v n)) y - newLim w y) (p w) μt ≤
        B * ∑ a ∈ words w, eLpNorm (fun x => ordered a (v n) x - lim a x) (p a) μs := by
    let g : Word → Z → X := fun a x => ordered a (v n) x - lim a x
    let F : Word → Z → X := fun a y => A w a y (g a (φ y))
    have hF : (fun y => ordered w (take (v n)) y - newLim w y) = ∑ a ∈ words w, F a := by
      funext y
      rw [hChain w _ (hv n)]
      simp only [newLim, F, g, Finset.sum_apply, map_sub, Finset.sum_sub_distrib]
    rw [hF]
    calc
      _ ≤ ∑ a ∈ words w, eLpNorm (F a) (p w) μt := eLpNorm_sum_le (exponent_ge_one m w)
      _ ≤ ∑ a ∈ words w, B * eLpNorm (g a) (p a) μs := by
        apply Finset.sum_le_sum
        intro a ha
        have hj := hjet a (hlen a ha)
        exact (hSingle w hw a ha _ ((hj.2.1 n).sub hj.1)).2
      _ = _ := (Finset.mul_sum ..).symm
  refine ⟨?_, hlim, ?_, ?_⟩
  · intro y hy
    exact Finset.sum_eq_zero fun a _ => by
      rw [zero_off_support (hA w a).2 hy]
      rfl
  · intro n
    constructor
    · rw [hChain w _ (hv n)]
      exact memLp_finsetSum (words w) fun a ha =>
        (hSingle w hw a ha _ ((hjet a (hlen a ha)).2.1 n)).1
    · rw [hBreal]
      exact herror n
  · let N := fun n a => eLpNorm (fun x => ordered a (v n) x - lim a x) (p a) μs
    have hsum : Tendsto (fun n => ∑ a ∈ words w, N n a) atTop (𝓝 0) := by
      simpa using (tendsto_finsetSum (words w) (fun a ha => (hjet a (hlen a ha)).2.2))
    have hupper := ENNReal.Tendsto.const_mul (a := B) hsum (Or.inr hB.ne)
    have hupper' : Tendsto (fun n => B * ∑ a ∈ words w, N n a) atTop (𝓝 0) := by
      simpa only [mul_zero] using hupper
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper'
      (fun _ => bot_le) herror

theorem the_actual_overlap_transfers_the_same_compact_mixed_ordered_gauge_profiles :
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
  let G := S.completion;
  let M := ASDGeometry.Complement G;
  let E := S.bundle;
  let H := S.endGeometry;
  let V := SU2Model;
  let X := ASDWeightedGauge.EndModel;
  let Y := ASDWeightedGauge.EndFiber E;
  letI := G.ambientCharts;
  letI := G.ambientManifold;
  letI := H.fiberBundle;
  letI := H.vectorBundle;
  letI := H.smoothBundle;
  letI : ∀ q : M, NormedAddCommGroup (E.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber E q;
  letI : ∀ q : M, InnerProductSpace ℂ (E.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber E q;
  letI : ∀ q : M, NormedSpace ℝ (E.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber E q;
  letI : ∀ q : M, IsScalarTower ℝ ℂ (E.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower E q;
  letI : ∀ q : M, FiniteDimensional ℂ (E.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional E q;
  letI : ∀ q : M, CompleteSpace (E.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace E q;
  let Z := Model 4;
  let dir := fun i : Fin 4 => EuclideanSpace.single i (1 : ℝ);
  let D := fun (i : Fin 4) (f : Z → X) (z : Z) => fderiv ℝ f z (dir i);
  let DW := fun (w : List (Fin 4)) (f : Z → X) => w.foldr D f;
  let clm := fun (L : X ≃ₗᵢ[ℂ] X) =>
    L.toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars ℝ;
  let readEnd := fun (C : ASDAdjoint.OrbifoldChart E ν omega)
      (z : ASDAdjoint.OffAxisSource (G := G) ν C.chart)
      (T : Y (ASDAdjoint.coverPoint ν C.chart z)) =>
    (ASDAdjoint.FrobeniusEnd.operatorEquiv V).symm
      ((C.unitaryFrame z).toContinuousLinearEquiv.toContinuousLinearMap.comp
        ((ASDAdjoint.FrobeniusEnd.toEnd _ T).comp
          ((C.unitaryFrame z).symm.toContinuousLinearEquiv.toContinuousLinearMap)));
  let Transport := fun (φ : OpenPartialHomeomorph Z Z) (L : Z → X ≃ₗᵢ[ℂ] X) =>
    ∀ (ρs ρt : Z → ℝ), Measurable ρs → Measurable ρt →
      ContinuousOn ρs φ.target → ContinuousOn ρt φ.source →
      (∀ x ∈ φ.target, 0 < ρs x) → (∀ y ∈ φ.source, 0 < ρt y) →
    let μs := ((volume : Measure Z).restrict φ.target).withDensity (fun z => ENNReal.ofReal (ρs z));
    let μt := ((volume : Measure Z).restrict φ.source).withDensity (fun z => ENNReal.ofReal (ρt z));
    ∀ (χ : Z → ℝ), ContDiff ℝ ∞ χ → HasCompactSupport χ → tsupport χ ⊆ φ.source →
    ∀ (m : ℕ), 4 ≤ m →
    let expn : List (Fin 4) → ℝ≥0∞ := fun word =>
      if word.length + 4 ≤ m then ∞ else if word.length + 2 ≤ m then 8 else
        if word.length + 1 ≤ m then 4 else 2;
    let take := fun (f : Z → X) =>
      Set.indicator φ.source (fun y => χ y • L y (f (φ y)));
    ∃ (words : List (Fin 4) → Finset (List (Fin 4)))
      (A : List (Fin 4) → List (Fin 4) → Z → X →L[ℝ] X) (bound : ℝ),
      1 ≤ bound ∧
      (∀ w, w.length ≤ m →
        (∀ a ∈ words w, a.length ≤ w.length ∧ ContDiff ℝ ∞ (A w a) ∧ tsupport (A w a) ⊆ tsupport χ) ∧
        ∀ f : Z → X, ContDiff ℝ ∞ f →
          DW w (take f) = fun y => ∑ a ∈ words w, A w a y (DW a f (φ y))) ∧
      ∀ (v : ℕ → Z → X) (lim : List (Fin 4) → Z → X) (u : Z → X),
        (∀ n, ContDiff ℝ ∞ (v n)) →
        TendstoUniformlyOn v u atTop φ.target → (lim [] =ᵐ[μs] u) →
        (∀ w, w.length ≤ m →
          MemLp (lim w) (expn w) μs ∧
          (∀ n, MemLp (DW w (v n)) (expn w) μs) ∧
          Tendsto (fun n => eLpNorm (fun z => DW w (v n) z - lim w z) (expn w) μs)
            atTop (nhds 0)) →
        let newLim := fun w y => ∑ a ∈ words w, A w a y (lim a (φ y));
        (∀ n, ContDiff ℝ ∞ (take (v n)) ∧ tsupport (take (v n)) ⊆ tsupport χ) ∧
        (newLim [] =ᵐ[μt] take u) ∧ TendstoUniformly (fun n => take (v n)) (take u) atTop ∧
        ∀ w, w.length ≤ m →
          (∀ y, y ∉ tsupport χ → newLim w y = 0) ∧
          MemLp (newLim w) (expn w) μt ∧
          (∀ n, MemLp (DW w (take (v n))) (expn w) μt ∧
            eLpNorm (fun y => DW w (take (v n)) y - newLim w y) (expn w) μt ≤
              ENNReal.ofReal bound *
                ∑ a ∈ words w, eLpNorm (fun x => DW a (v n) x - lim a x) (expn a) μs) ∧
          Tendsto (fun n => eLpNorm (fun y => DW w (take (v n)) y - newLim w y)
            (expn w) μt) atTop (nhds 0);
  (∀ (φ : OpenPartialHomeomorph Z Z) (L : Z → X ≃ₗᵢ[ℂ] X),
    ContDiffOn ℝ ∞ (fun z : Z => φ z) φ.source →
    ContDiffOn ℝ ∞ (fun z : Z => φ.symm z) φ.target →
    ContDiffOn ℝ ∞ (fun z => clm (L z)) φ.source → Transport φ L) ∧
  ∃ (Lift : (ASDAdjoint.AdjointModel ≃ₗᵢ[ℝ] ASDAdjoint.AdjointModel) → X ≃ₗᵢ[ℂ] X),
    ∀ (s t : Completion.Surface disk),
      let C := S.atlas.charts s;
      let C' := S.atlas.charts t;
      ∀ (F : ASDAdjoint.OrbifoldTransition E C C'),
        let L := fun y => Lift (F.linear (F.change.symm y));
        Transport F.change.symm L ∧
        ∀ (z : ASDAdjoint.OffAxisSource (G := G) ν C.chart)
          (y : ASDAdjoint.OffAxisSource (G := G) ν C'.chart)
          (_hz : z.val ∈ F.change.source) (_hy : y.val = F.change z.val)
          (h : ASDAdjoint.coverPoint ν C'.chart y = ASDAdjoint.coverPoint ν C.chart z)
          (T : Y (ASDAdjoint.coverPoint ν C.chart z)),
          L y.val (readEnd C z T) = readEnd C' y (h.symm ▸ T)
:= by
  classical
  intro K disk ν omega S G M E H V X Y
  let _ : ∀ q : M, NormedAddCommGroup (E.Fiber q) := ASDSectors.FramedSU2Bundle.normedFiber E
  let _ : ∀ q : M, InnerProductSpace ℂ (E.Fiber q) := ASDSectors.FramedSU2Bundle.hermitianFiber E
  let _ : ∀ q : M, NormedSpace ℝ (E.Fiber q) := ASDSectors.FramedSU2Bundle.realNormedFiber E
  let _ : ∀ q : M, IsScalarTower ℝ ℂ (E.Fiber q) := ASDSectors.FramedSU2Bundle.scalarTower E
  let _ : ∀ q : M, FiniteDimensional ℂ (E.Fiber q) := ASDAdjoint.fiberFiniteDimensional E
  let _ : ∀ q : M, CompleteSpace (E.Fiber q) := ASDAdjoint.fiberCompleteSpace E
  intro Z dir D DW clm readEnd Transport
  have hTransport (φ : OpenPartialHomeomorph Z Z) (L : Z → X ≃ₗᵢ[ℂ] X)
      (hφ : ContDiffOn ℝ ∞ (fun z : Z => φ z) φ.source)
      (hψ : ContDiffOn ℝ ∞ (fun z : Z => φ.symm z) φ.target)
      (hL : ContDiffOn ℝ ∞ (fun z => clm (L z)) φ.source) : Transport φ L :=
    transport φ L hφ hψ hL
  refine ⟨hTransport, ?_⟩
  have hparent :=
    OriginalASDOrbifoldOverlapCarriesItsActualFullEndTransition.the_same_original_orbifold_adjoint_overlap_extends_to_its_actual_end_fibers S
  let Lift := Classical.choose hparent
  have hLift := (Classical.choose_spec hparent).2.2
  refine ⟨Lift, ?_⟩
  intro s t C C' F L
  have hActual := hLift s t F
  have hSmooth : ContDiffOn ℝ ∞ (fun y => clm (L y)) F.change.target :=
    hActual.1.comp F.smooth_inverse (fun _ hy => F.change.map_target hy)
  refine ⟨hTransport F.change.symm L F.smooth_inverse F.smooth hSmooth, ?_⟩
  intro z y hz hy h T
  have hpre : F.change.symm y.val = z.val := by rw [hy, F.change.left_inv hz]
  change Lift (F.linear (F.change.symm y.val)) (readEnd C z T) = _
  rw [hpre]
  exact hActual.2.2.1 z y hz hy h T

end KnotHolonomy.ProofExecution20261113.OriginalASDCompactOverlapTransfersSameMixedOrderedGaugeJets
