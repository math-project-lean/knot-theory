import KnotHolonomy.ProofExecution20261113.OriginalUnitBallP3SphereTraceHasItsActualChordCapKernel

noncomputable section
open MeasureTheory Filter Set Function Metric
open scoped InnerProductSpace BigOperators ENNReal NNReal Topology

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency true
set_option maxRecDepth 8192
set_option maxHeartbeats 750000

namespace KnotHolonomy.ProofExecution20261113.OriginalUnitBallP3SphereHasItsActualFarTracePair

universe u

private abbrev E4 := S4StereographicMetric.E4
private abbrev Sphere := ↥(Metric.sphere (0 : E4) 1)
private abbrev surface : Measure Sphere := (volume : Measure E4).toSphere

private def angle (x y : Sphere) : ℝ := Real.arccos (inner ℝ (x : E4) (y : E4))

private def kernel (x y : Sphere) : ℝ := (angle x y ^ 2)⁻¹

private def gap {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (f : Sphere → V) (q : Sphere × Sphere) : V :=
  ((angle q.1 q.2) ^ (5 / 3 : ℝ))⁻¹ • (f q.2 - f q.1)

private theorem angle_nonneg (x y : Sphere) : 0 ≤ angle x y := Real.arccos_nonneg _

private theorem angle_continuous : Continuous (fun q : Sphere × Sphere => angle q.1 q.2) :=
  Real.continuous_arccos.comp
    ((continuous_subtype_val.comp continuous_fst).inner
      (continuous_subtype_val.comp continuous_snd))

private theorem angle_symm (x y : Sphere) : angle x y = angle y x := by
  unfold angle
  rw [real_inner_comm]

private theorem kernel_measurable : Measurable (fun q : Sphere × Sphere => kernel q.1 q.2) :=
  (angle_continuous.pow 2).measurable.inv

private theorem kernel_nonneg (x y : Sphere) : 0 ≤ kernel x y := by
  unfold kernel
  positivity

private theorem left_kernel_bound {X : Type} [MeasurableSpace X] (μ : Measure X) [SFinite μ]
    (k : X → X → ℝ) (hkM : Measurable (fun q : X × X => k q.1 q.2))
    (hkN : ∀ x y, 0 ≤ k x y) (C : ℝ)
    (hK : ∀ x, Integrable (k x) μ ∧ (∫ y, k x y ∂μ) ≤ C)
    (g : X → ℝ) (hg : Measurable g) (hgN : ∀ x, 0 ≤ g x) (hgI : Integrable g μ) :
    Integrable (fun q : X × X => g q.1 * k q.1 q.2) (μ.prod μ) ∧
      (∫ q : X × X, g q.1 * k q.1 q.2 ∂(μ.prod μ)) ≤ C * (∫ x, g x ∂μ) := by
  let h : X × X → ℝ := fun q => g q.1 * k q.1 q.2
  let iter : X → ℝ := fun x => ∫ y, h (x, y) ∂μ
  change Integrable h (μ.prod μ) ∧ (∫ q, h q ∂(μ.prod μ)) ≤ _
  have hm : Measurable h := (hg.comp measurable_fst).mul hkM
  have hN (x y) : 0 ≤ h (x, y) := mul_nonneg (hgN x) (hkN x y)
  have hLe (x : X) : iter x ≤ C * g x := calc
    iter x = g x * (∫ y, k x y ∂μ) := integral_const_mul (μ := μ) (g x) (k x)
    _ ≤ g x * C := mul_le_mul_of_nonneg_left (hK x).2 (hgN x)
    _ = C * g x := mul_comm _ _
  have hgScaled : Integrable (fun x => C * g x) μ := hgI.const_mul C
  have hIter : Integrable iter μ := by
    apply hgScaled.mono' hm.aestronglyMeasurable.integral_prod_right'
    exact ae_of_all _ fun x => by
      rw [Real.norm_of_nonneg (integral_nonneg (hN x) : 0 ≤ iter x)]
      exact hLe x
  have hNorm : (fun x => ∫ y, ‖h (x, y)‖ ∂μ) = iter := by
    funext x
    apply integral_congr_ae
    exact ae_of_all _ fun y => Real.norm_of_nonneg (hN x y)
  have hInt : Integrable h (μ.prod μ) := by
    apply (integrable_prod_iff hm.aestronglyMeasurable).2
    refine ⟨ae_of_all _ fun x => (hK x).1.const_mul (g x), ?_⟩
    rwa [hNorm]
  refine ⟨hInt, ?_⟩
  rw [integral_prod h hInt]
  exact (integral_mono hIter hgScaled hLe).trans_eq (integral_const_mul C g)

private theorem right_kernel_bound {X : Type} [MeasurableSpace X] (μ : Measure X) [SFinite μ]
    (k : X → X → ℝ) (hkM : Measurable (fun q : X × X => k q.1 q.2))
    (hkN : ∀ x y, 0 ≤ k x y) (hkS : ∀ x y, k x y = k y x) (C : ℝ)
    (hK : ∀ x, Integrable (k x) μ ∧ (∫ y, k x y ∂μ) ≤ C)
    (g : X → ℝ) (hg : Measurable g) (hgN : ∀ x, 0 ≤ g x) (hgI : Integrable g μ) :
    Integrable (fun q : X × X => g q.2 * k q.1 q.2) (μ.prod μ) ∧
      (∫ q : X × X, g q.2 * k q.1 q.2 ∂(μ.prod μ)) ≤ C * (∫ x, g x ∂μ) := by
  obtain ⟨hI, hBound⟩ := left_kernel_bound μ k hkM hkN C hK g hg hgN hgI
  have hFun : (fun q : X × X => g q.2 * k q.1 q.2) =
      (fun q : X × X => g q.1 * k q.1 q.2) ∘ Prod.swap :=
    funext fun q => congrArg (g q.2 * ·) (hkS q.1 q.2)
  rw [hFun]
  exact ⟨hI.swap, (integral_prod_swap (fun q : X × X => g q.1 * k q.1 q.2)).le.trans hBound⟩

private theorem gap_cube {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (f : Sphere → V) (q : Sphere × Sphere) :
    ‖gap f q‖ ^ 3 = (angle q.1 q.2 ^ 5)⁻¹ * ‖f q.2 - f q.1‖ ^ 3 := by
  have hAngle := angle_nonneg q.1 q.2
  have hpow : ((angle q.1 q.2) ^ (5 / 3 : ℝ)) ^ (3 : ℕ) = angle q.1 q.2 ^ (5 : ℕ) := by
    rw [← Real.rpow_mul_natCast hAngle, show (5 / 3 : ℝ) * (3 : ℕ) = (5 : ℕ) by norm_num,
      Real.rpow_natCast]
  rw [gap, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (Real.rpow_nonneg hAngle _)),
    mul_pow, inv_pow, hpow]

private theorem far_cube_bound {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (f : Sphere → V) (δ : ℝ) (hδ : 0 < δ) (q : Sphere × Sphere) :
    (if δ ≤ angle q.1 q.2 then ‖gap f q‖ ^ 3 else 0) ≤
      (4 / δ ^ 3) * (‖f q.1‖ ^ 3 * kernel q.1 q.2 + ‖f q.2‖ ^ 3 * kernel q.1 q.2) := by
  by_cases h : δ ≤ angle q.1 q.2
  · rw [ite_eq_left h, gap_cube]
    have hAngle : 0 < angle q.1 q.2 := hδ.trans_le h
    have hInv : (angle q.1 q.2 ^ 5)⁻¹ ≤ (δ ^ 3)⁻¹ * kernel q.1 q.2 := by
      have hPow := pow_le_pow_left₀ hδ.le h (3 : ℕ)
      have hRev := (inv_le_inv₀ (pow_pos hAngle 3) (pow_pos hδ 3)).2 hPow
      calc
        _ = (angle q.1 q.2 ^ 3)⁻¹ * kernel q.1 q.2 := by
          rw [kernel, ← mul_inv, ← pow_add]
        _ ≤ _ := mul_le_mul_of_nonneg_right hRev (kernel_nonneg _ _)
    have hCube : (‖f q.2‖ + ‖f q.1‖) ^ 3 ≤ 4 * (‖f q.2‖ ^ 3 + ‖f q.1‖ ^ 3) := by
      nlinarith only
        [mul_nonneg (add_nonneg (norm_nonneg (f q.2)) (norm_nonneg (f q.1)))
          (sq_nonneg (‖f q.2‖ - ‖f q.1‖))]
    have hDiff := (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le (f q.2) (f q.1)) 3).trans hCube
    calc
      _ ≤ ((δ ^ 3)⁻¹ * kernel q.1 q.2) * (4 * (‖f q.2‖ ^ 3 + ‖f q.1‖ ^ 3)) :=
        mul_le_mul hInv hDiff (pow_nonneg (norm_nonneg _) 3)
          (mul_nonneg (inv_nonneg.mpr (pow_nonneg hδ.le 3)) (kernel_nonneg _ _))
      _ = _ := by ring
  · rw [ite_eq_right h]
    exact mul_nonneg (div_nonneg (by norm_num) (pow_nonneg hδ.le 3))
      (add_nonneg (mul_nonneg (pow_nonneg (norm_nonneg _) 3) (kernel_nonneg _ _))
        (mul_nonneg (pow_nonneg (norm_nonneg _) 3) (kernel_nonneg _ _)))

private theorem stronglyMeasurable_gap {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (f : Sphere → V) (hf : StronglyMeasurable f) : StronglyMeasurable (gap f) := by
  have hScalar : Measurable (fun q : Sphere × Sphere => ((angle q.1 q.2) ^ (5 / 3 : ℝ))⁻¹) :=
    ((Real.continuous_rpow_const (by norm_num : 0 ≤ (5 / 3 : ℝ))).comp angle_continuous).measurable.inv
  exact hScalar.stronglyMeasurable.smul
    ((hf.comp_measurable measurable_snd).sub (hf.comp_measurable measurable_fst))

private theorem original_far_integral {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (C : ℝ)
    (hK : ∀ x : Sphere, Integrable (kernel x) surface ∧ (∫ y, kernel x y ∂surface) ≤ C)
    (δ : ℝ) (hδ : 0 < δ) (f : Lp V 3 surface) :
    let far := fun q : Sphere × Sphere => if δ ≤ angle q.1 q.2 then ‖gap f q‖ ^ 3 else 0
    Integrable far (surface.prod surface) ∧
      (∫ q, far q ∂(surface.prod surface)) ≤
        8 * C / δ ^ 3 * (∫ x, ‖f x‖ ^ 3 ∂surface) := by
  dsimp only
  let g : Sphere → ℝ := fun x => ‖f x‖ ^ 3
  let left : Sphere × Sphere → ℝ := fun q => g q.1 * kernel q.1 q.2
  let right : Sphere × Sphere → ℝ := fun q => g q.2 * kernel q.1 q.2
  let far : Sphere × Sphere → ℝ := fun q => if δ ≤ angle q.1 q.2 then ‖gap f q‖ ^ 3 else 0
  let majorant : Sphere × Sphere → ℝ := fun q => (4 / δ ^ 3) * (left q + right q)
  change Integrable far _ ∧ (∫ q, far q ∂_) ≤ 8 * C / δ ^ 3 * (∫ x, g x ∂surface)
  have hgM : Measurable g := (Lp.stronglyMeasurable f).norm.measurable.pow_const (3 : ℕ)
  have hgN (x) : 0 ≤ g x := by unfold g; positivity
  have hgI : Integrable g surface :=
    (Lp.memLp f).integrable_norm_pow (p := 3) (by decide)
  obtain ⟨hlI, hl⟩ := left_kernel_bound surface kernel kernel_measurable kernel_nonneg C hK g hgM hgN hgI
  have hkS (x y : Sphere) : kernel x y = kernel y x := by simp only [kernel, angle_symm x y]
  obtain ⟨hrI, hr⟩ := right_kernel_bound surface kernel kernel_measurable kernel_nonneg hkS C hK g hgM hgN hgI
  have hM : Integrable majorant (surface.prod surface) := (hlI.add hrI).const_mul _
  have hfM : Measurable far :=
    Measurable.ite (measurableSet_le measurable_const angle_continuous.measurable)
      ((stronglyMeasurable_gap f (Lp.stronglyMeasurable f)).norm.measurable.pow_const (3 : ℕ)) measurable_const
  have hfN (q : Sphere × Sphere) : 0 ≤ far q := by
    unfold far
    split <;> positivity
  have hfLe : ∀ q, far q ≤ majorant q := far_cube_bound f δ hδ
  have hfI : Integrable far (surface.prod surface) :=
    hM.mono' hfM.aestronglyMeasurable (ae_of_all _ fun q => by
      simpa only [Real.norm_of_nonneg (hfN q)] using hfLe q)
  refine ⟨hfI, (integral_mono hfI hM hfLe).trans ?_⟩
  calc
    (∫ q, majorant q ∂(surface.prod surface)) =
        (4 / δ ^ 3) * ((∫ q, left q ∂(surface.prod surface)) +
          (∫ q, right q ∂(surface.prod surface))) := by
      change (∫ q, (4 / δ ^ 3) * (left q + right q) ∂(surface.prod surface)) = _
      rw [integral_const_mul, integral_add hlI hrI]
    _ ≤ (4 / δ ^ 3) * (C * (∫ x, g x ∂surface) + C * (∫ x, g x ∂surface)) :=
      mul_le_mul_of_nonneg_left (add_le_add hl hr) (by positivity)
    _ = _ := by ring


theorem the_same_unit_ball_p3_sphere_has_its_actual_far_trace_pair :
  ∀ (V : Type u) [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V],
    let E4 := S4StereographicMetric.E4
    let S := ↥(Metric.sphere (0 : E4) 1)
    let σ : Measure S := (volume : Measure E4).toSphere
    letI : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
    let B₀ := Lp V 3 σ
    let B₁ := Lp V 3 (σ.prod σ)
    let dS := fun (x y : S) => Real.arccos (inner ℝ (x : E4) (y : E4))
    let gap := fun (h : S → V) (q : S × S) =>
      ((dS q.1 q.2) ^ (5 / 3 : ℝ))⁻¹ • (h q.2 - h q.1)
    ∀ (Trace : Submodule ℝ (B₀ × B₁)),
      (Trace : Set (B₀ × B₁)) =
        {a | (fun q : S × S => a.2 q) =ᵐ[σ.prod σ] gap (fun x : S => a.1 x)} →
      ∃ C : ℝ, 0 < C ∧
        ∀ (δ : ℝ), 0 < δ → ∀ f : B₀,
          let near := fun q : S × S =>
            if dS q.1 q.2 < δ then ‖gap (fun x : S => f x) q‖ ^ 3 else 0
          let far := fun q : S × S =>
            if δ ≤ dS q.1 q.2 then ‖gap (fun x : S => f x) q‖ ^ 3 else 0
          Integrable far (σ.prod σ) ∧
          (∫ q, far q ∂(σ.prod σ)) ≤ 8 * C / δ ^ 3 * (∫ x, ‖f x‖ ^ 3 ∂σ) ∧
          (Integrable near (σ.prod σ) →
            ∃! a : Trace, a.val.1 = f ∧
              (∫ q, ‖a.val.2 q‖ ^ 3 ∂(σ.prod σ)) ≤
                (∫ q, near q ∂(σ.prod σ)) + 8 * C / δ ^ 3 * (∫ x, ‖f x‖ ^ 3 ∂σ)) := by
  intro V _ _ _
  dsimp only
  intro Trace hTrace
  obtain ⟨C, hC, _, hK⟩ :=
    KnotHolonomy.ProofExecution20261113.OriginalUnitBallP3SphereTraceHasItsActualChordCapKernel.the_same_original_sphere_trace_has_its_actual_chord_cap_kernel.2
  refine ⟨C, hC, ?_⟩
  intro δ hδ f
  change
    let near := fun q : Sphere × Sphere => if angle q.1 q.2 < δ then ‖gap f q‖ ^ 3 else 0
    let far := fun q : Sphere × Sphere => if δ ≤ angle q.1 q.2 then ‖gap f q‖ ^ 3 else 0
    Integrable far (surface.prod surface) ∧
      (∫ q, far q ∂(surface.prod surface)) ≤ 8 * C / δ ^ 3 * (∫ x, ‖f x‖ ^ 3 ∂surface) ∧
      (Integrable near (surface.prod surface) →
        ∃! a : Trace, a.val.1 = f ∧
          (∫ q, ‖a.val.2 q‖ ^ 3 ∂(surface.prod surface)) ≤
            (∫ q, near q ∂(surface.prod surface)) + 8 * C / δ ^ 3 * (∫ x, ‖f x‖ ^ 3 ∂surface))
  intro near far
  have hK' : ∀ x : Sphere, Integrable (kernel x) surface ∧ (∫ y, kernel x y ∂surface) ≤ C := hK
  obtain ⟨hfarI, hfarBound⟩ := original_far_integral C hK' δ hδ f
  refine ⟨hfarI, hfarBound, ?_⟩
  intro hnearI
  have hSplit : (fun q : Sphere × Sphere => ‖gap f q‖ ^ 3) = fun q => near q + far q := by
    funext q
    by_cases hq : angle q.1 q.2 < δ
    · simp [near, far, hq, not_le.mpr hq]
    · simp [near, far, hq, le_of_not_gt hq]
  have hCubeI : Integrable (fun q : Sphere × Sphere => ‖gap f q‖ ^ 3) (surface.prod surface) := by
    rw [hSplit]
    exact hnearI.add hfarI
  have hMem : MemLp (gap f) 3 (surface.prod surface) := by
    apply (integrable_norm_rpow_iff (stronglyMeasurable_gap f (Lp.stronglyMeasurable f)).aestronglyMeasurable
      (by norm_num : (3 : ℝ≥0∞) ≠ 0) (by norm_num : (3 : ℝ≥0∞) ≠ ∞)).mp
    simpa only [show (3 : ℝ≥0∞).toReal = (3 : ℕ) by norm_num, Real.rpow_natCast] using hCubeI
  let jet := hMem.toLp (gap f)
  have hJet : (fun q : Sphere × Sphere => jet q) =ᵐ[surface.prod surface] gap f :=
    hMem.coeFn_toLp
  have hTracePair : (f, jet) ∈ (Trace : Set _) := by
    rw [hTrace]
    exact hJet
  refine ⟨⟨(f, jet), hTracePair⟩, ⟨rfl, ?_⟩, ?_⟩
  · have hCubedRead : (fun q : Sphere × Sphere => ‖jet q‖ ^ 3) =ᵐ[surface.prod surface]
        (fun q => ‖gap f q‖ ^ 3) := by
      filter_upwards [hJet] with q hq
      rw [hq]
    change (∫ q, ‖jet q‖ ^ 3 ∂(surface.prod surface)) ≤ _
    rw [integral_congr_ae hCubedRead, hSplit, integral_add hnearI hfarI]
    exact add_le_add_right hfarBound _
  · intro b hb
    have hRead := b.property
    change b.val ∈ (Trace : Set _) at hRead
    rw [hTrace] at hRead
    change (fun q : Sphere × Sphere => b.val.2 q) =ᵐ[surface.prod surface] gap (fun x => b.val.1 x) at hRead
    rw [hb.1] at hRead
    exact Subtype.ext (Prod.ext hb.1 (Lp.ext (hRead.trans hJet.symm)))

#print axioms the_same_unit_ball_p3_sphere_has_its_actual_far_trace_pair

end KnotHolonomy.ProofExecution20261113.OriginalUnitBallP3SphereHasItsActualFarTracePair
