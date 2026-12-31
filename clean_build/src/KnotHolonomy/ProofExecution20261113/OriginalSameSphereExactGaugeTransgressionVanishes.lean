import KnotHolonomy.ProofExecution20261113.OriginalNativeSphereRealizesItsActualGaugeCSBoundaryDifference
import KnotHolonomy.ProofExecution20261113.OriginalExactChernSimonsFluxHasItsActualGlobalClosedShell
import KnotHolonomy.Dots.Development.SphereIntegration.OrthogonalInvariance
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.Deriv.Prod

noncomputable section
open Set Filter MeasureTheory Metric Matrix
open KnotHolonomy.ProofExecution20261113.OriginalNativeSphereRealizesItsActualGaugeCSBoundaryDifference
open KnotHolonomy.ProofExecution20261113.OriginalExactChernSimonsFluxHasItsActualGlobalClosedShell
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.SphereIntegration
open scoped ContDiff ENNReal NNReal BigOperators Matrix.Norms.Elementwise RealInnerProductSpace Topology
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false

namespace KnotHolonomy.ProofExecution20261113.OriginalSameSphereExactGaugeTransgressionVanishes
def ExpectedWholeB2736 : Prop :=
  let K := Matrix (Fin 2) (Fin 2) ℂ
  let b := fun i : Fin 4 => (EuclideanSpace.single i (1 : ℝ) : E4)
  let d := fun (i : Fin 4) (f : E4 → K) (x : E4) => fderiv ℝ f x (b i)
  ∀ (center : E4) (l a r b u : ℝ) (O : Set E4) (A : Fin 4 → E4 → K) (g h : E4 → K),
    let pAt := fun p : S3 => center + r • (p : E4)
    let theta := fun (i : Fin 4) (x : E4) => h x * d i g x
    let B := fun (i : Fin 4) (x : E4) => g x * A i x * h x - d i g x * h x
    let da := fun (D : Fin 4 → E4 → K) (i j : Fin 4) (x : E4) => d i (D j) x - d j (D i) x
    let cube := fun (D : Fin 4 → E4 → K) (i j k : Fin 4) (x : E4) =>
      D i x * D j x * D k x + D j x * D k x * D i x + D k x * D i x * D j x -
        D i x * D k x * D j x - D k x * D j x * D i x - D j x * D i x * D k x
    let cs := fun (D : Fin 4 → E4 → K) (i j k : Fin 4) (x : E4) =>
      Matrix.trace (D i x * da D j k x + D j x * da D k i x + D k x * da D i j x +
        (2 / 3 : ℂ) • cube D i j k x)
    let cubic := fun (i j k : Fin 4) (x : E4) =>
      (1 / 3 : ℂ) * Matrix.trace (cube theta i j k x)
    let _trans := fun (i j : Fin 4) (x : E4) => Matrix.trace (theta i x * A j x - theta j x * A i x)
    let flux := fun (f : Fin 4 → Fin 4 → Fin 4 → E4 → ℂ) (i : Fin 4) (x : E4) =>
      (![f 1 2 3 x, -f 0 2 3 x, f 0 1 3 x, -f 0 1 2 x] : Fin 4 → ℂ) i
    let density := fun (f : Fin 4 → Fin 4 → Fin 4 → E4 → ℂ) (p : S3) =>
      r ^ 3 * (∑ i, (p : E4) i * (flux f i (pAt p)).re) / (8 * Real.pi ^ 2)
    let read := fun f => ∫ p : S3, density f p ∂sphereSurfaceMeasure
    0 ≤ l → l < a → a < r → r < b → b < u → IsOpen O →
    { x : E4 | ‖x - center‖ ∈ Ioo l u } ⊆ O →
    (∀ i, ContDiffOn ℝ ∞ (A i) O) → ContDiffOn ℝ ∞ g O → ContDiffOn ℝ ∞ h O →
    (∀ x ∈ O, g x * h x = 1 ∧ h x * g x = 1) →
    read (cs B) - read (cs A) = read cubic

private abbrev e (i : Fin 4) : E4 := EuclideanSpace.single i (1 : ℝ)

private def aLine (i j : Fin 4) (t : ℝ) : E4 := e i + t • e j

private def ref (u : E4) : E4 ≃ₗᵢ[ℝ] E4 :=
  (Submodule.span ℝ {u}).reflection

private def rot (i j : Fin 4) (t : ℝ) : E4 ≃ₗᵢ[ℝ] E4 :=
  (ref (e i)).trans (ref (aLine i j t))

private def coeff (i j : Fin 4) (t : ℝ) (x : E4) : ℝ :=
  (2 * (x i - t * x j)) / (1 + t ^ 2)

private def rotFormula (i j : Fin 4) (t : ℝ) (x : E4) : E4 :=
  coeff i j t x • aLine i j t - ((2 * x i) • e i - x)

private theorem inner_e (i : Fin 4) (x : E4) : inner ℝ (e i) x = x i := by
  simp [e, EuclideanSpace.inner_single_left]

private theorem e_norm (i : Fin 4) : ‖e i‖ = 1 := by
  simp [e]

private theorem ref_e (i : Fin 4) (x : E4) : ref (e i) x = (2 * x i) • e i - x := by
  rw [ref, Submodule.reflection_singleton_apply, inner_e, e_norm]
  norm_num [two_nsmul, ← add_smul, ← two_mul]

private theorem aLine_norm_sq {i j : Fin 4} (hij : i ≠ j) (t : ℝ) :
    ‖aLine i j t‖ ^ 2 = 1 + t ^ 2 := by
  rw [← real_inner_self_eq_norm_sq]
  change inner ℝ (e i + t • e j) (e i + t • e j) = _
  rw [inner_add_left, real_inner_smul_left, inner_e, inner_e]
  simp [PiLp.add_apply, PiLp.smul_apply, e, hij, Ne.symm hij]; ring

private theorem rot_eq_formula {i j : Fin 4} (hij : i ≠ j) (t : ℝ) (x : E4) :
    rot i j t x = rotFormula i j t x := by
  have hInner : inner ℝ (aLine i j t) (ref (e i) x) = x i - t * x j := by
    unfold aLine
    simp [inner_add_left, real_inner_smul_left, inner_e, ref_e, PiLp.sub_apply,
      PiLp.smul_apply, e, Ne.symm hij]; ring
  change (Submodule.span ℝ {aLine i j t}).reflection (ref (e i) x) = _
  rw [Submodule.reflection_singleton_apply, hInner]
  change (2 : ℕ) • ((x i - t * x j) / ‖aLine i j t‖ ^ 2) • aLine i j t - ref (e i) x = _
  rw [aLine_norm_sq hij, ref_e, rotFormula, coeff]
  rw [two_nsmul, ← add_smul]
  congr 2; ring

private theorem rot_zero (i j : Fin 4) (x : E4) : rot i j 0 x = x := by
  simp [rot, aLine, ref]

private theorem rotFormula_zero {i j : Fin 4} (hij : i ≠ j) (x : E4) :
    rotFormula i j 0 x = x := by
  rw [← rot_eq_formula hij, rot_zero]

private theorem rotFormula_deriv_zero (i j : Fin 4) (x : E4) :
    HasDerivAt (fun t : ℝ => rotFormula i j t x)
      ((2 : ℝ) • (x i • e j - x j • e i)) 0 := by
  let num : ℝ → ℝ := fun t : ℝ => 2 * (x i - t * x j)
  let den : ℝ → ℝ := fun t : ℝ => 1 + t ^ 2
  have hnum : HasDerivAt num (-(2 * x j)) 0 := by
    simpa [num] using (((hasDerivAt_const (0 : ℝ) (x i)).sub
      ((hasDerivAt_id (0 : ℝ)).mul_const (x j))).const_mul (2 : ℝ))
  have hden : HasDerivAt den 0 0 := by
    simpa [den] using (((hasDerivAt_id (0 : ℝ)).pow 2).const_add (1 : ℝ))
  have hden0 : den 0 ≠ 0 := by norm_num [den]
  have hc : HasDerivAt (fun t => coeff i j t x) (-(2 * x j)) 0 := by
    convert hnum.div hden hden0 using 1
    · rfl
    · norm_num [den, num]
  have hn : HasDerivAt (aLine i j) (e j) 0 := by
    change HasDerivAt (fun t : ℝ => e i + t • e j) (e j) 0
    have hZ : HasDerivAt (fun t : ℝ => e i + t • e j) ((1 : ℝ) • e j) 0 :=
      ((hasDerivAt_id (0 : ℝ)).smul_const (e j)).const_add (e i)
    simpa only [one_smul] using hZ
  convert (hc.smul hn).sub_const ((2 * x i) • e i - x) using 1
  · rfl
  · simp [aLine, coeff, smul_sub, smul_smul, neg_smul]; abel

private theorem rotFormula_smooth (i j : Fin 4) :
    ContDiff ℝ ∞ (fun z : ℝ × E4 => rotFormula i j z.1 z.2) := by
  have hi (k : Fin 4) : ContDiff ℝ ∞ (fun z : ℝ × E4 => z.2 k) :=
    (EuclideanSpace.proj (𝕜 := ℝ) k).contDiff.comp contDiff_snd
  have ht : ContDiff ℝ ∞ (fun z : ℝ × E4 => z.1) := contDiff_fst
  have hc : ContDiff ℝ ∞ (fun z : ℝ × E4 => coeff i j z.1 z.2) :=
    (contDiff_const.mul ((hi i).sub (ht.mul (hi j)))).div
      (contDiff_const.add (ht.pow 2)) (fun z => by positivity)
  have hn : ContDiff ℝ ∞ (fun z : ℝ × E4 => aLine i j z.1) :=
    contDiff_const.add (ht.smul contDiff_const)
  exact (hc.smul hn).sub (((contDiff_const.mul (hi i)).smul contDiff_const).sub contDiff_snd)


private theorem sphere_lie_integral_zero
    {i j : Fin 4} (hij : i ≠ j) (center : E4) (r : ℝ) (hr : 0 < r)
    (f : E4 → ℝ) (hf : ContDiff ℝ ∞ f) :
    (∫ p : S3,
      let x := center + r • (p : E4)
      (p : E4) i * fderiv ℝ f x (e j) -
        (p : E4) j * fderiv ℝ f x (e i) ∂sphereSurfaceMeasure) = 0 := by
  let H := fun z : ℝ × E4 => f (center + r • rotFormula i j z.1 z.2)
  let F := fun (t : ℝ) (p : S3) => H (t, (p : E4))
  let D := fun (t : ℝ) (p : S3) => fderiv ℝ H (t, (p : E4)) ((1 : ℝ), (0 : E4))
  have hH : ContDiff ℝ ∞ H :=
    hf.comp (contDiff_const.add ((rotFormula_smooth i j).const_smul r))
  have hFp (t : ℝ) : Continuous (F t) :=
    hH.continuous.comp (continuous_const.prodMk continuous_subtype_val)
  have hDp : Continuous (fun z : ℝ × S3 => D z.1 z.2) :=
    (((hH.fderiv_right (m := ∞) (by simp)).continuous).clm_apply continuous_const).comp
      (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
  have hDpt (t : ℝ) (p : S3) : HasDerivAt (fun s : ℝ => F s p) (D t p) t := by
    have hp : HasDerivAt (fun s : ℝ => (s, (p : E4))) ((1 : ℝ), (0 : E4)) t :=
      HasDerivAt.prodMk (hasDerivAt_id t) (hasDerivAt_const t (p : E4))
    have hd : HasFDerivAt H (fderiv ℝ H (t, (p : E4))) (t, (p : E4)) :=
      (hH.differentiable (by simp) _).hasFDerivAt
    exact hd.comp_hasDerivAt t hp
  let G := fun p : S3 => f (center + r • (p : E4))
  have hG : Continuous G :=
    hf.continuous.comp (continuous_const.add (continuous_subtype_val.const_smul r))
  have hFcomp (t : ℝ) (p : S3) : F t p = G ((rot i j t).unitSphereIsometryEquiv p) := by
    simp only [F, H, G, LinearIsometryEquiv.coe_unitSphereIsometryEquiv_apply, rot_eq_formula hij]
  have hFconst :
      (fun t : ℝ => ∫ p : S3, F t p ∂sphereSurfaceMeasure) =
        fun _ : ℝ => ∫ p : S3, G p ∂sphereSurfaceMeasure := by
    funext t
    let e' := (rot i j t).unitSphereIsometryEquiv
    calc
      ∫ p : S3, F t p ∂sphereSurfaceMeasure =
          ∫ p : S3, G (e' p) ∂sphereSurfaceMeasure := by
        simp only [hFcomp, e']
      _ = ∫ p : S3, G p ∂Measure.map e' sphereSurfaceMeasure :=
        (integral_map_of_stronglyMeasurable e'.continuous.measurable hG.stronglyMeasurable).symm
      _ = ∫ p : S3, G p ∂sphereSurfaceMeasure := by
        change (∫ p : S3, G p ∂Measure.map (rot i j t).unitSphereIsometryEquiv sphereSurfaceMeasure) = _
        rw [sphereSurfaceMeasure_map_orthogonal]
  have hS : Icc (-1 : ℝ) 1 ∈ 𝓝 (0 : ℝ) := Icc_mem_nhds (by norm_num) (by norm_num)
  have hK : IsCompact (Icc (-1 : ℝ) 1 ×ˢ (univ : Set S3)) :=
    isCompact_Icc.prod isCompact_univ
  obtain ⟨C, hC⟩ := hK.bddAbove_image hDp.norm.continuousOn
  have hBound : ∀ᵐ p : S3 ∂sphereSurfaceMeasure, ∀ t ∈ Icc (-1 : ℝ) 1, ‖D t p‖ ≤ C :=
    Filter.Eventually.of_forall (fun p t hts =>
      hC ⟨(t,p), ⟨hts, mem_univ p⟩, rfl⟩)
  have hD0m : AEStronglyMeasurable (D 0) sphereSurfaceMeasure :=
    (hDp.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  have hiF : Integrable (F 0) sphereSurfaceMeasure :=
    (hFp 0).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hUnder := hasDerivAt_integral_of_dominated_loc_of_deriv_le hS
    (Filter.Eventually.of_forall (fun t => (hFp t).aestronglyMeasurable)) hiF hD0m
    hBound (integrable_const C)
    (Filter.Eventually.of_forall (fun p t _ => hDpt t p))
  have hDInt : (∫ p : S3, D 0 p ∂sphereSurfaceMeasure) = 0 := by
    rw [hFconst] at hUnder
    exact hUnder.2.unique (hasDerivAt_const 0 _)
  let L := fun p : S3 =>
    let x := center + r • (p : E4)
    (p : E4) i * fderiv ℝ f x (e j) - (p : E4) j * fderiv ℝ f x (e i)
  have hD0 (p : S3) : D 0 p = (2 * r) * L p := by
    let x : E4 := p
    have hpath : HasDerivAt (fun t : ℝ => center + r • rotFormula i j t x)
        (r • ((2 : ℝ) • (x i • e j - x j • e i))) 0 :=
      ((rotFormula_deriv_zero i j x).const_smul r).const_add center
    have hd : HasFDerivAt f
        (fderiv ℝ f (center + r • x)) (center + r • rotFormula i j 0 x) := by
      rw [rotFormula_zero hij]
      exact (hf.differentiable (by simp) _).hasFDerivAt
    have hChain : HasDerivAt (fun t : ℝ => F t p)
        (fderiv ℝ f (center + r • x) (r • ((2 : ℝ) • (x i • e j - x j • e i)))) 0 :=
      hd.comp_hasDerivAt 0 hpath
    have hAlg : fderiv ℝ f (center + r • x) (r • ((2 : ℝ) • (x i • e j - x j • e i))) =
        (2 * r) * L p := by
      simp [L, x, map_smul, map_sub, smul_eq_mul]; ring
    have hDiff := hAlg ▸ hChain
    exact (hDpt 0 p).unique hDiff
  have hProd : (2 * r) * (∫ p : S3, L p ∂sphereSurfaceMeasure) = 0 := by
    rw [← integral_const_mul]
    simpa only [hD0] using hDInt
  exact (mul_eq_zero.mp hProd).resolve_left (by positivity)

private abbrev Coeffs := Fin 4 → Fin 4 → E4 → ℂ

private def dT (T : Coeffs) (i j k : Fin 4) (x : E4) : ℂ :=
  fderiv ℝ (T j k) x (e i) - fderiv ℝ (T i k) x (e j) + fderiv ℝ (T i j) x (e k)

private def flux (T : Coeffs) (i : Fin 4) (x : E4) : ℂ :=
  (![dT T 1 2 3 x, -dT T 0 2 3 x, dT T 0 1 3 x, -dT T 0 1 2 x] : Fin 4 → ℂ) i

private def exactNativeDensity (center : E4) (r : ℝ) (T : Coeffs) (p : S3) : ℝ :=
  r ^ 3 * (∑ i, (p : E4) i * (flux T i (center + r • (p : E4))).re) / (8 * Real.pi ^ 2)

private theorem fderiv_re_apply {f : E4 → ℂ} (hf : ContDiff ℝ ∞ f) (x v : E4) :
    fderiv ℝ (fun y => (f y).re) x v = (fderiv ℝ f x v).re := by
  have H := Complex.reCLM.hasFDerivAt.comp x (hf.differentiable (by simp) x).hasFDerivAt
  exact congrArg (fun L : E4 →L[ℝ] ℝ => L v) H.fderiv

private theorem smooth_exactNativeDensity_integral_zero (center : E4) {r : ℝ} (hr : 0 < r)
    (T : Coeffs) (hT : ∀ i j, ContDiff ℝ ∞ (T i j)) :
    (∫ p : S3, exactNativeDensity center r T p ∂sphereSurfaceMeasure) = 0 := by
  let F := fun (k l : Fin 4) (x : E4) => (T k l x).re
  let Q := fun (i j k l : Fin 4) (p : S3) =>
    let x := center + r • (p : E4)
    (p : E4) i * fderiv ℝ (F k l) x (e j) - (p : E4) j * fderiv ℝ (F k l) x (e i)
  let signs := fun (n : Fin 6) (p : S3) =>
    (![Q 0 1 2 3 p, -Q 0 2 1 3 p, Q 0 3 1 2 p, Q 1 2 0 3 p, -Q 1 3 0 2 p,
        Q 2 3 0 1 p] : Fin 6 → ℝ) n
  have hF (k l : Fin 4) : ContDiff ℝ ∞ (F k l) :=
    Complex.reCLM.contDiff.comp (hT k l)
  have hP : Continuous (fun p : S3 => center + r • (p : E4)) :=
    continuous_const.add (continuous_subtype_val.const_smul r)
  have hQi (i j k l : Fin 4) : Integrable (Q i j k l) sphereSurfaceMeasure := by
    have hD (m : Fin 4) : Continuous (fun p : S3 =>
        fderiv ℝ (F k l) (center + r • (p : E4)) (e m)) :=
      (((hF k l).fderiv_right (m := ∞) (by simp)).continuous.comp hP).clm_apply continuous_const
    have hCoord (m : Fin 4) : Continuous (fun p : S3 => (p : E4) m) :=
      (EuclideanSpace.proj (𝕜 := ℝ) m).continuous.comp continuous_subtype_val
    exact (((hCoord i).mul (hD j)).sub ((hCoord j).mul (hD i))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hQz (i j k l : Fin 4) (hij : i ≠ j) :
      (∫ p : S3, Q i j k l p ∂sphereSurfaceMeasure) = 0 :=
    sphere_lie_integral_zero hij center r hr (F k l) (hF k l)
  have hSignsI (n : Fin 6) : Integrable (signs n) sphereSurfaceMeasure := by
    fin_cases n
    · exact hQi 0 1 2 3
    · exact (hQi 0 2 1 3).neg
    · exact hQi 0 3 1 2
    · exact hQi 1 2 0 3
    · exact (hQi 1 3 0 2).neg
    · exact hQi 2 3 0 1
  have hSignsZ (n : Fin 6) : (∫ p : S3, signs n p ∂sphereSurfaceMeasure) = 0 := by
    fin_cases n
    · exact hQz 0 1 2 3 (by decide)
    · change (∫ p : S3, -Q 0 2 1 3 p ∂sphereSurfaceMeasure) = 0
      rw [integral_neg, hQz 0 2 1 3 (by decide), neg_zero]
    · exact hQz 0 3 1 2 (by decide)
    · exact hQz 1 2 0 3 (by decide)
    · change (∫ p : S3, -Q 1 3 0 2 p ∂sphereSurfaceMeasure) = 0
      rw [integral_neg, hQz 1 3 0 2 (by decide), neg_zero]
    · exact hQz 2 3 0 1 (by decide)
  have hD : exactNativeDensity center r T = fun p : S3 =>
      (r ^ 3 / (8 * Real.pi ^ 2)) * (∑ n, signs n p) := by
    funext p
    simp [exactNativeDensity, flux, dT, signs, Q, F, fderiv_re_apply (hT _ _),
      Fin.sum_univ_succ, Complex.add_re, Complex.sub_re, Complex.neg_re]
    ring
  rw [hD, integral_const_mul, integral_finsetSum _ (fun n _ => hSignsI n)]
  simp [hSignsZ]

theorem the_same_shell_exact_chern_simons_integral_vanishes
    (center : E4) (l a r b u : ℝ) (O : Set E4) (trans : Coeffs)
    (hl : 0 ≤ l) (hla : l < a) (har : a < r) (hrb : r < b) (hbu : b < u)
    (hO : IsOpen O) (hShell : {x : E4 | ‖x - center‖ ∈ Ioo l u} ⊆ O)
    (hTrans : ∀ i j, ContDiffOn ℝ ∞ (trans i j) O) :
    (∫ p : S3, exactNativeDensity center r trans p ∂sphereSurfaceMeasure) = 0 := by
  obtain ⟨_, T, _, _, _, _, _, _, hT, _, _, _, _, _, hRead⟩ :=
    the_same_exact_chern_simons_flux_has_its_actual_global_closed_shell
      center l a r b u O trans hl hla har hrb hbu hO hShell hTrans
  have hEq :
      (∫ p : S3, exactNativeDensity center r T p ∂sphereSurfaceMeasure) =
        ∫ p : S3, exactNativeDensity center r trans p ∂sphereSurfaceMeasure := hRead
  exact hEq.symm.trans (smooth_exactNativeDensity_integral_zero center
    (hl.trans_lt (hla.trans har)) T (fun i j => (hT i j).1))

set_option maxHeartbeats 1500000 in
theorem the_same_native_sphere_gauge_cs_difference_is_its_actual_cubic_term : ExpectedWholeB2736 := by
  unfold ExpectedWholeB2736
  intro K basis deriv center l a r b u O A g h pAt theta B da cube cs cubic trans fluxRead density read
    hl hla har hrb hbu hO hShell hA hg hh hInv
  have hr : 0 < r := hl.trans_lt (hla.trans har)
  have hP (p : S3) : pAt p ∈ O := by
    apply hShell
    have hp : ‖(p : E4)‖ = 1 := by
      simpa only [mem_sphere, dist_zero_right] using p.property
    change ‖center + r • (p : E4) - center‖ ∈ Ioo l u
    rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hr, hp, mul_one]
    exact ⟨hla.trans har, hrb.trans hbu⟩
  obtain ⟨_, hTrans, _, _, _, hDiff⟩ :=
    the_same_native_sphere_realizes_its_actual_gauge_cs_boundary_difference
      center r O A g h hO hr hP hA hg hh hInv
  have hExact := the_same_shell_exact_chern_simons_integral_vanishes
    center l a r b u O trans hl hla har hrb hbu hO hShell hTrans
  change read (cs B) - read (cs A) = read cubic +
    ∫ p : S3, exactNativeDensity center r trans p ∂sphereSurfaceMeasure at hDiff
  rw [hExact, add_zero] at hDiff
  exact hDiff

end KnotHolonomy.ProofExecution20261113.OriginalSameSphereExactGaugeTransgressionVanishes
