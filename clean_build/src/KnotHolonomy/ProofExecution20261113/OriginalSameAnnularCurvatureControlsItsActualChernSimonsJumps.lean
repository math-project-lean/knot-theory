import KnotHolonomy.ProofExecution20261113.OriginalFourDimensionalChernSimonsDifferential
import KnotHolonomy.ProofExecution20261113.OriginalNativeLogAnnuliSupplyTheirActualGoodSpheres

noncomputable section

open Set Function MeasureTheory Matrix
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.SphereIntegration (E4 sphereSurfaceMeasure)
open scoped ContDiff ENNReal NNReal BigOperators Matrix.Norms.Elementwise
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false

namespace KnotHolonomy.ProofExecution20261113.OriginalSameAnnularCurvatureControlsItsActualChernSimonsJumps

def ExpectedWholeB2730 : Prop :=
  let K := Matrix (Fin 2) (Fin 2) ℂ
  let b := fun i : Fin 4 => (EuclideanSpace.single i (1 : ℝ) : E4)
  let d := fun (i : Fin 4) (f : E4 → K) x => fderiv ℝ f x (b i)
  let dc := fun (i : Fin 4) (f : E4 → ℂ) x => fderiv ℝ f x (b i)
  ∀ (center : E4) (O : Set E4) (A : Fin 4 → E4 → K)
    (raw : E4 → ℝ) (a C δ : ℝ) (N : ℕ),
    let da := fun (i j : Fin 4) x => d i (A j) x - d j (A i) x
    let F := fun (i j : Fin 4) x => da i j x + A i x * A j x - A j x * A i x
    let cube := fun (i j k : Fin 4) x =>
      A i x * A j x * A k x + A j x * A k x * A i x + A k x * A i x * A j x -
      A i x * A k x * A j x - A k x * A j x * A i x - A j x * A i x * A k x
    let CS := fun (i j k : Fin 4) x => Matrix.trace
      (A i x * da j k x + A j x * da k i x + A k x * da i j x + (2 / 3 : ℂ) • cube i j k x)
    let dCS := fun x : E4 =>
      dc 0 (CS 1 2 3) x - dc 1 (CS 0 2 3) x + dc 2 (CS 0 1 3) x - dc 3 (CS 0 1 2) x
    let wedge := fun x : E4 => (2 : ℂ) * Matrix.trace
      (F 0 1 x * F 2 3 x - F 0 2 x * F 1 3 x + F 0 3 x * F 1 2 x)
    let flux := fun (i : Fin 4) (x : E4) =>
      (![CS 1 2 3 x, -CS 0 2 3 x, CS 0 1 3 x, -CS 0 1 2 x] : Fin 4 → ℂ) i
    let periodRead := fun s : ℝ =>
      ∫ p : S3, (Real.exp s) ^ 3 *
        (∑ i : Fin 4, (p : E4) i * (flux i (center + Real.exp s • (p : E4))).re) /
          (8 * Real.pi ^ 2) ∂sphereSurfaceMeasure
    let annulus := fun l u : ℝ => {x : E4 | ‖x - center‖ ∈ Ioo (Real.exp l) (Real.exp u)}
    let q := fun x =>
      ∑ i : Fin 4, ∑ j : Fin 4, ∑ p : Fin 2, ∑ q : Fin 2, ‖F i j x p q‖ ^ 2
    IsOpen O → (∀ i, ContDiffOn ℝ ∞ (A i) O) → annulus a (a + (N : ℝ)) ⊆ O →
    Measurable raw → (∀ x, 0 ≤ raw x) →
    IntegrableOn raw (annulus a (a + (N : ℝ))) → 0 ≤ C → 0 ≤ δ →
    (∀ x ∈ annulus a (a + (N : ℝ)), q x ≤ C * raw x) →
    (∀ j : Fin N, (∫ x in annulus (a + (j.val : ℝ)) (a + (j.val : ℝ) + 1), raw x) ≤ δ) →
    (∀ l u, l ∈ Icc a (a + (N : ℝ)) → u ∈ Icc a (a + (N : ℝ)) → l < u →
      IntegrableOn (fun x => (dCS x).re / (8 * Real.pi ^ 2)) (annulus l u) ∧
      periodRead u - periodRead l = ∫ x in annulus l u, (dCS x).re / (8 * Real.pi ^ 2)) →
    (∀ x ∈ O, dCS x = wedge x ∧ |(wedge x).re| ≤ q x) ∧
    ∀ (t : Fin N → ℝ), (∀ j, t j ∈ Ioo (a + (j.val : ℝ)) (a + (j.val : ℝ) + 1)) →
      ∀ i j, j.val = i.val + 1 →
        |periodRead (t j) - periodRead (t i)| ≤ (C / (8 * Real.pi ^ 2)) * (2 * δ)


open OriginalFourDimensionalChernSimonsDifferential
  (the_original_chern_simons_differential_is_the_curvature_square)
open OriginalNativeLogAnnuliSupplyTheirActualGoodSpheres
  (the_same_native_log_annuli_supply_their_actual_good_spheres)

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096
set_option maxHeartbeats 3500000

private abbrev CMatrix := Matrix (Fin 2) (Fin 2) ℂ

private def entrySquare (M : CMatrix) : ℝ :=
  ∑ i : Fin 2, ∑ j : Fin 2, ‖M i j‖ ^ 2

private theorem trace_pair_entry_square_bound (P Q : CMatrix) :
    2 * |(Matrix.trace (P * Q)).re| ≤ entrySquare P + entrySquare Q := by
  have hEntry (i j : Fin 2) :
      2 * |(P i j * Q j i).re| ≤ ‖P i j‖ ^ 2 + ‖Q j i‖ ^ 2 := by
    calc
      _ ≤ 2 * ‖P i j * Q j i‖ :=
        mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) (by norm_num)
      _ = 2 * (‖P i j‖ * ‖Q j i‖) := by rw [norm_mul]
      _ ≤ _ := by nlinarith only [sq_nonneg (‖P i j‖ - ‖Q j i‖)]
  have hRead : (Matrix.trace (P * Q)).re = ∑ i : Fin 2, ∑ j : Fin 2, (P i j * Q j i).re := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Complex.re_sum]
  have hAbs : |(Matrix.trace (P * Q)).re| ≤
      ∑ i : Fin 2, ∑ j : Fin 2, |(P i j * Q j i).re| := by
    rw [hRead]
    exact (Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun _ _ => Finset.abs_sum_le_sum_abs _ _)
  have hSwap : (∑ i : Fin 2, ∑ j : Fin 2, ‖Q j i‖ ^ 2) =
      ∑ i : Fin 2, ∑ j : Fin 2, ‖Q i j‖ ^ 2 := Finset.sum_comm
  calc
    _ ≤ 2 * ∑ i : Fin 2, ∑ j : Fin 2, |(P i j * Q j i).re| :=
      mul_le_mul_of_nonneg_left hAbs (by norm_num)
    _ = ∑ i : Fin 2, ∑ j : Fin 2, 2 * |(P i j * Q j i).re| := by
      simp only [Finset.mul_sum]
    _ ≤ ∑ i : Fin 2, ∑ j : Fin 2, (‖P i j‖ ^ 2 + ‖Q j i‖ ^ 2) :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hEntry i j
    _ = _ := by simp only [Finset.sum_add_distrib, hSwap, entrySquare]

private theorem signed_six_curvature_entries_bound (F : Fin 4 → Fin 4 → CMatrix) :
    |((2 : ℂ) * Matrix.trace
        (F 0 1 * F 2 3 - F 0 2 * F 1 3 + F 0 3 * F 1 2)).re| ≤
      ∑ i : Fin 4, ∑ j : Fin 4, ∑ p : Fin 2, ∑ q : Fin 2, ‖F i j p q‖ ^ 2 := by
  let x := (Matrix.trace (F 0 1 * F 2 3)).re
  let y := (Matrix.trace (F 0 2 * F 1 3)).re
  let z := (Matrix.trace (F 0 3 * F 1 2)).re
  have hTwo (q : ℂ) : ((2 : ℂ) * q).re = 2 * q.re := by simp [Complex.mul_re]
  have hRead :
      |((2 : ℂ) * Matrix.trace (F 0 1 * F 2 3 - F 0 2 * F 1 3 + F 0 3 * F 1 2)).re| =
        2 * |x - y + z| := by
    rw [hTwo, Matrix.trace_add, Matrix.trace_sub, Complex.add_re, Complex.sub_re, abs_mul]
    rw [abs_of_nonneg (by norm_num : 0 ≤ (2 : ℝ))]
  have hSub : |x - y| ≤ |x| + |y| := by
    simpa only [sub_eq_add_neg, abs_neg] using abs_add_le x (-y)
  have hTri : |x - y + z| ≤ |x| + |y| + |z| :=
    (abs_add_le (x-y) z).trans (add_le_add hSub (le_refl |z|))
  let e (i j : Fin 4) := entrySquare (F i j)
  have hE (i j : Fin 4) : 0 ≤ e i j := by
    change 0 ≤ ∑ p : Fin 2, ∑ q : Fin 2, ‖F i j p q‖ ^ 2
    positivity
  have hSix : e 0 1 + e 2 3 + e 0 2 + e 1 3 + e 0 3 + e 1 2 ≤
      ∑ i : Fin 4, ∑ j : Fin 4, e i j := by
    simp only [Fin.sum_univ_four]
    linarith only [hE 0 0, hE 1 0, hE 1 1, hE 2 0, hE 2 1, hE 2 2,
      hE 3 0, hE 3 1, hE 3 2, hE 3 3]
  have h₁ : 2 * |x| ≤ e 0 1 + e 2 3 := trace_pair_entry_square_bound (F 0 1) (F 2 3)
  have h₂ : 2 * |y| ≤ e 0 2 + e 1 3 := trace_pair_entry_square_bound (F 0 2) (F 1 3)
  have h₃ : 2 * |z| ≤ e 0 3 + e 1 2 := trace_pair_entry_square_bound (F 0 3) (F 1 2)
  rw [hRead]
  calc
    _ ≤ 2 * (|x| + |y| + |z|) := mul_le_mul_of_nonneg_left hTri (by norm_num)
    _ ≤ e 0 1 + e 2 3 + e 0 2 + e 1 3 + e 0 3 + e 1 2 := by linarith only [h₁,h₂,h₃]
    _ ≤ _ := hSix

private def logAnnulus (center : E4) (l u : ℝ) : Set E4 :=
  {x | ‖x - center‖ ∈ Ioo (Real.exp l) (Real.exp u)}

private theorem logAnnulus_mono (center : E4) {a b l u : ℝ} (ha : a ≤ l) (hb : u ≤ b) :
    logAnnulus center l u ⊆ logAnnulus center a b := by
  intro x hx
  exact ⟨(Real.exp_le_exp.mpr ha).trans_lt hx.1, hx.2.trans_le (Real.exp_le_exp.mpr hb)⟩

private theorem logAnnulus_measurable (center : E4) (l u : ℝ) :
    MeasurableSet (logAnnulus center l u) :=
  (continuous_id.sub continuous_const).norm.measurable measurableSet_Ioo

private theorem ofReal_integral_nonneg_on_annulus (raw : E4 → ℝ) (hNonneg : ∀ x, 0 ≤ raw x)
    (s : Set E4) (hf : IntegrableOn raw s) :
    ENNReal.ofReal (∫ x in s, raw x) = ∫⁻ x in s, ENNReal.ofReal (raw x) := by
  have hNorm := ofReal_integral_norm_eq_lintegral_enorm hf
  have hNormEq (x : E4) : ‖raw x‖ = raw x := Real.norm_of_nonneg (hNonneg x)
  simpa only [← ofReal_norm, hNormEq] using hNorm

private theorem two_log_intervals_with_null_seam (f : ℝ → ℝ≥0∞) (l m u : ℝ) :
    (∫⁻ s in Ioo l u, f s) ≤ (∫⁻ s in Ioo l m, f s) + (∫⁻ s in Ioo m u, f s) := by
  have hCover : Ioo l u ⊆ (Ioo l m ∪ Ioo m u) ∪ {m} := by
    intro s hs
    rcases lt_trichotomy s m with hlt | heq | hgt
    · exact Or.inl (Or.inl ⟨hs.1,hlt⟩)
    · exact Or.inr (mem_singleton_iff.mpr heq)
    · exact Or.inl (Or.inr ⟨hgt,hs.2⟩)
  have hNull : (volume : Measure ℝ).restrict ({m} : Set ℝ) = 0 :=
    Measure.restrict_eq_zero.mpr (measure_singleton m)
  have hZero : (∫⁻ s in ({m} : Set ℝ), f s) = 0 := by rw [hNull, lintegral_zero_measure]
  calc
    _ ≤ ∫⁻ s in (Ioo l m ∪ Ioo m u) ∪ {m}, f s := lintegral_mono_set hCover
    _ ≤ (∫⁻ s in Ioo l m ∪ Ioo m u, f s) + ∫⁻ s in ({m} : Set ℝ), f s :=
      lintegral_union_le f _ _
    _ = ∫⁻ s in Ioo l m ∪ Ioo m u, f s := by rw [hZero, add_zero]
    _ ≤ _ := lintegral_union_le f _ _

private theorem adjacent_sphere_raw_annulus_bound
    (center : E4) (raw : E4 → ℝ) (a δ : ℝ) (N : ℕ)
    (hRaw : Measurable raw) (hNonneg : ∀ x, 0 ≤ raw x)
    (hIntegrable : IntegrableOn raw (logAnnulus center a (a + (N : ℝ)))) (hδ : 0 ≤ δ)
    (hCellMass : ∀ k : Fin N,
      (∫ x in logAnnulus center (a + (k.val : ℝ)) (a + (k.val : ℝ) + 1), raw x) ≤ δ)
    (t : Fin N → ℝ)
    (ht : ∀ k, t k ∈ Ioo (a + (k.val : ℝ)) (a + (k.val : ℝ) + 1))
    (i j : Fin N) (hNext : j.val = i.val + 1) :
    t i ∈ Icc a (a + (N : ℝ)) ∧ t j ∈ Icc a (a + (N : ℝ)) ∧ t i < t j ∧
      (∫ x in logAnnulus center (t i) (t j), raw x) ≤ 2 * δ := by
  let l (k : Fin N) : ℝ := a + (k.val : ℝ)
  have hLeft (k : Fin N) : a ≤ l k :=
    le_add_of_nonneg_right (Nat.cast_nonneg k.val)
  have hRight (k : Fin N) : l k + 1 ≤ a + (N : ℝ) := by
    have hn : k.val + 1 ≤ N := Nat.succ_le_of_lt k.isLt
    have hc : (k.val : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast hn
    dsimp [l]
    linarith only [hc]
  have hWindow (k : Fin N) : t k ∈ Icc a (a + (N : ℝ)) :=
    ⟨(hLeft k).trans (ht k).1.le, (ht k).2.le.trans (hRight k)⟩
  have hMid : l i + 1 = l j := by
    have hCast : (j.val : ℝ) = (i.val : ℝ) + 1 := by exact_mod_cast hNext
    dsimp [l]
    linarith only [hCast]
  have htOrder : t i < t j := by
    have hi : t i < l i + 1 := (ht i).2
    exact (hi.trans_eq hMid).trans (ht j).1
  have hIjInt : IntegrableOn raw (logAnnulus center (t i) (t j)) :=
    hIntegrable.mono_set (logAnnulus_mono center (hWindow i).1 (hWindow j).2)
  have hCellInt (k : Fin N) : IntegrableOn raw (logAnnulus center (l k) (l k + 1)) :=
    hIntegrable.mono_set (logAnnulus_mono center (hLeft k) (hRight k))
  let e (x : E4) := ENNReal.ofReal (raw x)
  obtain ⟨_, hPolar, _⟩ := the_same_native_log_annuli_supply_their_actual_good_spheres
    center e (ENNReal.measurable_ofReal.comp hRaw)
  let w (s : ℝ) : ℝ≥0∞ := ENNReal.ofReal ((Real.exp s) ^ 4) *
    ∫⁻ p : S3, e (center + Real.exp s • (p : E4)) ∂sphereSurfaceMeasure
  have hLog (u v : ℝ) (h : u < v) :
      (∫⁻ x in logAnnulus center u v, e x) = ∫⁻ s in Ioo u v, w s :=
    hPolar u v h
  have hCell (k : Fin N) : (∫⁻ s in Ioo (l k) (l k + 1), w s) ≤ ENNReal.ofReal δ := by
    rw [← hLog _ _ (by linarith), ← ofReal_integral_nonneg_on_annulus raw hNonneg _ (hCellInt k)]
    exact ENNReal.ofReal_le_ofReal (hCellMass k)
  have hBound : (∫⁻ x in logAnnulus center (t i) (t j), e x) ≤
      ENNReal.ofReal δ + ENNReal.ofReal δ := by
    rw [hLog _ _ htOrder]
    calc
      _ ≤ ∫⁻ s in Ioo (l i) (l j + 1), w s :=
        lintegral_mono_set (fun _ hs => ⟨(ht i).1.trans hs.1, hs.2.trans (ht j).2⟩)
      _ ≤ (∫⁻ s in Ioo (l i) (l i + 1), w s) + (∫⁻ s in Ioo (l i + 1) (l j + 1), w s) :=
        two_log_intervals_with_null_seam w (l i) (l i + 1) (l j + 1)
      _ ≤ _ := add_le_add (hCell i) (by rw [hMid]; exact hCell j)
  change (∫⁻ x in logAnnulus center (t i) (t j), ENNReal.ofReal (raw x)) ≤ _ at hBound
  rw [← ofReal_integral_nonneg_on_annulus raw hNonneg _ hIjInt, ← ENNReal.ofReal_add hδ hδ] at hBound
  have hReal := (ENNReal.ofReal_le_ofReal_iff (add_nonneg hδ hδ)).mp hBound
  exact ⟨hWindow i, hWindow j, htOrder, by linarith only [hReal]⟩

private theorem jump_bound_of_supplied_stokes
    (center : E4) (raw density : E4 → ℝ) (periodRead : ℝ → ℝ) (a scale δ : ℝ) (N : ℕ)
    (hRaw : Measurable raw) (hNonneg : ∀ x, 0 ≤ raw x)
    (hIntegrable : IntegrableOn raw (logAnnulus center a (a + (N : ℝ)))) (hScale : 0 ≤ scale) (hδ : 0 ≤ δ)
    (hPoint : ∀ x ∈ logAnnulus center a (a + (N : ℝ)), ‖density x‖ ≤ scale * raw x)
    (hCells : ∀ k : Fin N, (∫ x in logAnnulus center (a + (k.val : ℝ)) (a + (k.val : ℝ) + 1), raw x) ≤ δ)
    (hStokes : ∀ l u, l ∈ Icc a (a + (N : ℝ)) → u ∈ Icc a (a + (N : ℝ)) → l < u →
      IntegrableOn density (logAnnulus center l u) ∧
      periodRead u - periodRead l = ∫ x in logAnnulus center l u, density x)
    (t : Fin N → ℝ) (ht : ∀ k, t k ∈ Ioo (a + (k.val : ℝ)) (a + (k.val : ℝ) + 1))
    (i j : Fin N) (hNext : j.val = i.val + 1) :
    |periodRead (t j) - periodRead (t i)| ≤ scale * (2 * δ) := by
  obtain ⟨hti, htj, hij, hEnergy⟩ :=
    adjacent_sphere_raw_annulus_bound center raw a δ N hRaw hNonneg hIntegrable hδ hCells t ht i j hNext
  obtain ⟨hLocal, hRead⟩ := hStokes (t i) (t j) hti htj hij
  let shell := logAnnulus center (t i) (t j)
  have hSub : shell ⊆ logAnnulus center a (a + (N : ℝ)) := logAnnulus_mono center hti.1 htj.2
  have hRawLocal : IntegrableOn raw shell := hIntegrable.mono_set hSub
  calc
    _ = ‖∫ x in shell, density x‖ := by rw [Real.norm_eq_abs, hRead]
    _ ≤ ∫ x in shell, ‖density x‖ := norm_integral_le_integral_norm density
    _ ≤ ∫ x in shell, scale * raw x :=
      setIntegral_mono_on hLocal.norm (hRawLocal.const_mul scale)
        (logAnnulus_measurable center (t i) (t j)) (fun x hx => hPoint x (hSub hx))
    _ = scale * (∫ x in shell, raw x) := integral_const_mul scale raw
    _ ≤ _ := mul_le_mul_of_nonneg_left hEnergy hScale

theorem the_same_annular_curvature_controls_its_actual_chern_simons_jumps : ExpectedWholeB2730 := by
  delta ExpectedWholeB2730
  intro K b d dc center O A raw a C δ N da F cube CS dCS wedge flux periodRead annulus q
    hOpen hSmooth hSub hRaw hNonneg hIntegrable hC hδ hCompare hCells hStokes
  have hCS : ∀ x ∈ O, dCS x = wedge x :=
    (the_original_chern_simons_differential_is_the_curvature_square O A hOpen hSmooth).2
  have hWedge (x : E4) : |(wedge x).re| ≤ q x :=
    signed_six_curvature_entries_bound (fun i j => F i j x)
  refine ⟨fun x hx => ⟨hCS x hx, hWedge x⟩, ?_⟩
  have hDenom : 0 ≤ 8 * Real.pi ^ 2 := by positivity
  have hPoint (x : E4) (hx : x ∈ annulus a (a + (N : ℝ))) :
      ‖(dCS x).re / (8 * Real.pi ^ 2)‖ ≤ (C / (8 * Real.pi ^ 2)) * raw x := by
    rw [Real.norm_eq_abs, abs_div, abs_of_nonneg hDenom, hCS x (hSub hx)]
    calc
      _ ≤ (C * raw x) / (8 * Real.pi ^ 2) :=
        div_le_div_of_nonneg_right ((hWedge x).trans (hCompare x hx)) hDenom
      _ = _ := by ring
  exact jump_bound_of_supplied_stokes center raw (fun x => (dCS x).re / (8 * Real.pi ^ 2))
    periodRead a (C / (8 * Real.pi ^ 2)) δ N hRaw hNonneg hIntegrable (div_nonneg hC hDenom)
    hδ hPoint hCells hStokes

end KnotHolonomy.ProofExecution20261113.OriginalSameAnnularCurvatureControlsItsActualChernSimonsJumps
