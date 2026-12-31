import KnotHolonomy.ProofExecution20261113.OriginalCoulombOverlapHasItsActualRelativeGauge
import KnotHolonomy.ProofExecution20261113.OriginalRelativeCoulombOverlapKeepsItsActualLimit
import KnotHolonomy.ProofExecution20261113.OriginalCoulombOverlapWindowsShareTheirActualSubsequence
import KnotHolonomy.ProofExecution20261113.OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Set Filter MeasureTheory Matrix
open scoped _root_.Topology ContDiff NNReal ENNReal BigOperators Matrix Matrix.Norms.Elementwise Pointwise
open KnotHolonomy.Analysis.SU2AngularConnection (Matrix2)
open KnotHolonomy.Analysis.SU2BoundaryPlane (SU2)
open KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofExecution20261113
open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (E4 Ball V)
open OriginalCoulombOverlapHasItsActualRelativeGauge
open OriginalSmoothDilationGaugeHasItsActualUniformMatrixJets (direction)
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (matrixRead)
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 900000
set_option maxHeartbeats 15000000
open OriginalUnitBallSecondWeakJetsHaveTheirActualSymmetry (μ)
open OriginalH1GaugeHasItsActualWeakSecondJet (GaugeSecondJet weakMatrixSecond)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 20000000
open scoped BoundedContinuousFunction
open OriginalRelativeCoulombOverlapKeepsItsActualLimit
open OriginalCoulombOverlapWindowsShareTheirActualSubsequence
open OriginalGoodBallCoulombHasItsSameHolderFields (WholeWeakRow)

namespace KnotHolonomy.ProofExecution20261113.OriginalBoundedRelativeGaugeRowsHaveOneActualUniformValueLimit

private theorem relativeRowBudget (O : Set E4)
    (h : ℕ → E4 → Matrix2) (a b : ℕ → Fin 4 → E4 → V) (M : ℝ)
    (hOB : O ⊆ Ball) (hM : 0 ≤ M)
    (hU : ∀ n x, h n x ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) :
    let ν := (volume : Measure E4).restrict O
    let P := fun n => overlapRelativeRow (h n) (a n) (b n)
    (∀ n, MemLp (h n) ⊤ ν ∧
      ∀ i, MemLp (P n i) ⊤ ν ∧ overlapWeakDerivative O (h n) (P n i) i) →
    (∀ n, ∀ᵐ x ∂ν, ∀ i, ‖a n i x‖ ≤ M ∧ ‖b n i x‖ ≤ M) →
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n, MemLp (h n) 6 ν ∧ (eLpNorm (h n) 6 ν).toReal ≤ C ∧
      ∀ i, MemLp (P n i) 6 ν ∧ (eLpNorm (P n i) 6 ν).toReal ≤ C := by
  intro ν P hRows hFields
  letI : IsFiniteMeasure ν := {
    measure_univ_lt_top := by
      change (volume : Measure E4).restrict O Set.univ < ⊤
      rw [Measure.restrict_apply_univ]
      exact (measure_mono hOB).trans_lt measure_ball_lt_top }
  obtain ⟨hUnit, D, hD, hRead, hMul⟩ :=
    OriginalSmoothDilationGaugeHasItsActualUniformMatrixJets.the_actual_special_unitary_chart_matrices_have_their_uniform_bounds
  have hGauge (n : ℕ) (x : E4) : ‖h n x‖ ≤ 1 :=
    (hUnit ⟨h n x, hU n x⟩).1
  have hCoeff (v : V) (hv : ‖v‖ ≤ M) : ‖matrixRead v‖ ≤ D * M :=
    (hRead v).trans (mul_le_mul_of_nonneg_left hv hD.le)
  let R := D * (D * M)
  have hR : 0 ≤ R := mul_nonneg hD.le (mul_nonneg hD.le hM)
  have hLeft (U : Matrix2) (hu : ‖U‖ ≤ 1) (v : V) (hv : ‖v‖ ≤ M) :
      ‖U * matrixRead v‖ ≤ R := by
    calc
      _ ≤ D * ‖U‖ * ‖matrixRead v‖ := hMul _ _
      _ ≤ D * 1 * (D * M) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hu hD.le) (hCoeff v hv)
          (norm_nonneg _) (by positivity)
      _ = R := by simp only [mul_one, R]
  have hRight (v : V) (hv : ‖v‖ ≤ M) (U : Matrix2) (hu : ‖U‖ ≤ 1) :
      ‖matrixRead v * U‖ ≤ R := by
    calc
      _ ≤ D * ‖matrixRead v‖ * ‖U‖ := hMul _ _
      _ ≤ D * (D * M) * 1 :=
        mul_le_mul (mul_le_mul_of_nonneg_left (hCoeff v hv) hD.le) hu
          (norm_nonneg _) hR
      _ = R := mul_one _
  have hDerivative (n : ℕ) (i : Fin 4) : ∀ᵐ x ∂ν, ‖P n i x‖ ≤ R + R := by
    filter_upwards [hFields n] with x hx
    unfold P overlapRelativeRow
    exact (norm_sub_le _ _).trans (add_le_add
      (hLeft _ (hGauge n x) _ (hx i).2) (hRight _ (hx i).1 _ (hGauge n x)))
  -- Use one constant majorant on the restricted ball, including the case ν = 0.
  let B := max 1 (R + R)
  let g : E4 → ℝ := fun _ => B
  have hg : MemLp g 6 ν := memLp_const B
  have bound (f : E4 → Matrix2) (hf : MemLp f ⊤ ν)
      (hb : ∀ᵐ x ∂ν, ‖f x‖ ≤ B) :
      MemLp f 6 ν ∧ (eLpNorm f 6 ν).toReal ≤ (eLpNorm g 6 ν).toReal := by
    have hnorm : eLpNorm f 6 ν ≤ eLpNorm g 6 ν :=
      eLpNorm_mono_ae_real hf.aestronglyMeasurable hb
    exact ⟨hnorm.trans_lt hg.eLpNorm_lt_top,
      ENNReal.toReal_mono hg.eLpNorm_ne_top hnorm⟩
  refine ⟨(eLpNorm g 6 ν).toReal, ENNReal.toReal_nonneg, ?_⟩
  intro n
  have hv := bound (h n) (hRows n).1
    (Eventually.of_forall fun x => (hGauge n x).trans (le_max_left _ _))
  refine ⟨hv.1, hv.2, ?_⟩
  intro i
  apply bound (P n i) ((hRows n).2 i).1
  filter_upwards [hDerivative n i] with x hx
  exact hx.trans (le_max_right _ _)

private def entryCLM (c : MatrixSlot) : Matrix2 →L[ℝ] ℂ :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℂ) c.2.1).comp
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => Fin 2 → ℂ) c.1)

private def readCLM (c : MatrixSlot) : Matrix2 →L[ℝ] ℝ :=
  (if c.2.2 = 0 then Complex.reCLM else Complex.imCLM).comp (entryCLM c)

private theorem readCLM_apply (c : MatrixSlot) (M : Matrix2) : readCLM c M = slotRead c M := by
  by_cases hc : c.2.2 = 0 <;>
    simp only [readCLM, slotRead, hc, ite_true, ite_false] <;> rfl

private theorem matrix_norm_le_of_slots (A : Matrix2) (R : ℝ) (hR : 0 ≤ R)
    (h : ∀ c : MatrixSlot, ‖slotRead c A‖ ≤ R) : ‖A‖ ≤ 2 * R := by
  have h2 : 0 ≤ 2 * R := mul_nonneg (by norm_num) hR
  apply (Matrix.norm_le_iff h2).2
  intro i j
  have hr : |(A i j).re| ≤ R := by simpa [slotRead, Real.norm_eq_abs] using h (i,j,0)
  have hi : |(A i j).im| ≤ R := by simpa [slotRead, Real.norm_eq_abs] using h (i,j,1)
  exact (Complex.norm_le_abs_re_add_abs_im _).trans (by linarith)

private def rebuildBCF {K : Set E4} [CompactSpace K] (w : MatrixSlot → (K →ᵇ ℝ)) :
    K →ᵇ Matrix2 :=
  BoundedContinuousFunction.mkOfCompact ⟨fun x => rebuild (fun c => w c x), by
    apply continuous_pi
    intro i
    apply continuous_pi
    intro j
    have hc : Continuous (fun x : K => (w (i,j,0) x : ℂ) + (w (i,j,1) x : ℂ) * Complex.I) :=
      (Complex.continuous_ofReal.comp (w (i,j,0)).continuous).add
        ((Complex.continuous_ofReal.comp (w (i,j,1)).continuous).mul continuous_const)
    convert hc using 1
    funext x
    exact (Complex.re_add_im (rebuild (fun c => w c x) i j)).symm⟩

private theorem slot_rebuildBCF {K : Set E4} [CompactSpace K] (w : MatrixSlot → (K →ᵇ ℝ))
    (c : MatrixSlot) (x : K) : slotRead c (rebuildBCF w x) = w c x :=
  the_actual_matrix_slots_reassemble_their_original_value.2 (fun d => w d x) c

private theorem tendsto_rebuildBCF {K : Set E4} [CompactSpace K]
    (w : ℕ → MatrixSlot → (K →ᵇ ℝ)) (l : MatrixSlot → (K →ᵇ ℝ))
    (h : ∀ c : MatrixSlot, Tendsto (fun n => w n c) atTop (𝓝 (l c))) :
    Tendsto (fun n => rebuildBCF (w n)) atTop (𝓝 (rebuildBCF l)) := by
  apply Metric.tendsto_nhds.2
  intro ε hε
  have hε4 : 0 < ε / 4 := by positivity
  have hEventually : ∀ c : MatrixSlot, ∀ᶠ n in atTop, dist (w n c) (l c) < ε / 4 :=
    fun c => Metric.tendsto_nhds.1 (h c) _ hε4
  filter_upwards [Filter.eventually_all.mpr hEventually] with n hn
  have hHalf : 0 ≤ ε / 2 := by positivity
  have hdist : dist (rebuildBCF (w n)) (rebuildBCF l) ≤ ε / 2 := by
    apply (BoundedContinuousFunction.dist_le hHalf).2
    intro x
    rw [dist_eq_norm]
    have hb := matrix_norm_le_of_slots (rebuildBCF (w n) x - rebuildBCF l x) (ε / 4) hε4.le (by
      intro c
      rw [← readCLM_apply, map_sub, readCLM_apply, readCLM_apply, slot_rebuildBCF, slot_rebuildBCF, ← dist_eq_norm]
      exact (BoundedContinuousFunction.dist_coe_le_dist x).trans (hn c).le)
    linarith
  exact hdist.trans_lt (by linarith)

theorem the_actual_relative_equation_already_gives_uniform_compactness_of_the_same_gauge_values :
  ∀ (O K : Set E4) (h : ℕ → E4 → Matrix2)
    (a b : ℕ → Fin 4 → E4 → V) (M : ℝ),
    let ν := (volume : Measure E4).restrict O
    let P := fun n => overlapRelativeRow (h n) (a n) (b n)
    IsOpen O → O ⊆ Ball → IsCompact K → K ⊆ O → 0 ≤ M →
    (∀ n x, h n x ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) →
    (∀ n, MemLp (h n) ⊤ ν ∧
      ∀ i, MemLp (P n i) ⊤ ν ∧ overlapWeakDerivative O (h n) (P n i) i) →
    (∀ n, ∀ᵐ x ∂ν, ∀ i, ‖a n i x‖ ≤ M ∧ ‖b n i x‖ ≤ M) →
    (∃ C : ℝ, 0 ≤ C ∧ ∀ n, MemLp (h n) 6 ν ∧ (eLpNorm (h n) 6 ν).toReal ≤ C ∧
      ∀ i, MemLp (P n i) 6 ν ∧ (eLpNorm (P n i) 6 ν).toReal ≤ C) ∧
    ∃ (u : ℕ → (K →ᵇ Matrix2)) (s : ℕ → ℕ) (l : K →ᵇ Matrix2),
      StrictMono s ∧ (∀ n, MatrixRep K (h n) (u n)) ∧
      Tendsto (fun n => u (s n)) atTop (𝓝 l) ∧
      ∀ (β ε : ℝ), 0 < β → β < (1 / 3 : ℝ) → 0 < ε →
        ∀ᶠ n in atTop, ∀ x y : K,
          ‖(u (s n) x - l x) - (u (s n) y - l y)‖ ≤ ε * (dist x y) ^ β := by
  classical
  intro O K h a b M ν P hO hOB hK hKO hM hU hRows hFields
  obtain ⟨B, hB, hLp⟩ := relativeRowBudget O h a b M hOB hM hU hRows hFields
  refine ⟨⟨B, hB, hLp⟩, ?_⟩
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  obtain ⟨χ, W, _, hKW, _, hχ, hχc, hχO, hχ1⟩ :=
    the_actual_compact_overlap_has_its_common_supported_cutoff K O hK hO hKO
  obtain ⟨C, _, extract⟩ :=
    FourCoordinateLocalWeakL6FiniteHolderExtraction.original_local_w16_finite_collection_common_holder_subsequence
      O hO χ hχ hχc hχO
  let A := MatrixSlot
  let e : A ≃ Fin (Fintype.card A) := Fintype.equivFin A
  let F (n : ℕ) (c : A) (x : E4) := slotRead c (h n x)
  let G (n : ℕ) (c : A) (j : Fin 4) (x : E4) := slotRead c (P n j x)
  have slotBound {f : E4 → Matrix2} (hf : MemLp f 6 ν) (c : MatrixSlot) :
      MemLp (fun x => slotRead c (f x)) 6 ν ∧
      (eLpNorm (fun x => slotRead c (f x)) 6 ν).toReal ≤ (eLpNorm f 6 ν).toReal := by
    have hMeas : AEStronglyMeasurable (fun x => slotRead c (f x)) ν := by
      simpa only [Function.comp_apply, readCLM_apply] using
        (readCLM c).continuous.comp_aestronglyMeasurable hf.aestronglyMeasurable
    have hNorm : ∀ x, ‖slotRead c (f x)‖ ≤ ‖f x‖ := by
      intro x
      have hEntry : ‖f x c.1 c.2.1‖ ≤ ‖f x‖ :=
        (norm_le_pi_norm (f x c.1) c.2.1).trans (norm_le_pi_norm (f x) c.1)
      by_cases hc : c.2.2 = 0
      · simpa only [slotRead, hc, ite_true, Real.norm_eq_abs] using
          (Complex.abs_re_le_norm (f x c.1 c.2.1)).trans hEntry
      · simpa only [slotRead, hc, ite_false, Real.norm_eq_abs] using
          (Complex.abs_im_le_norm (f x c.1 c.2.1)).trans hEntry
    have hLe : eLpNorm (fun x => slotRead c (f x)) 6 ν ≤ eLpNorm f 6 ν :=
      eLpNorm_mono_ae hMeas (Eventually.of_forall hNorm)
    exact ⟨hLe.trans_lt hf.eLpNorm_lt_top, ENNReal.toReal_mono hf.eLpNorm_ne_top hLe⟩
  have hScalar (n : ℕ) (c : A) (j : Fin 4) :
      MemLp (F n c) 6 ν ∧ MemLp (G n c j) 6 ν ∧ WholeWeakRow O j (F n c) (G n c j) ∧
      (eLpNorm (F n c) 6 ν).toReal ≤ B ∧ (eLpNorm (G n c j) 6 ν).toReal ≤ B := by
    obtain ⟨hv, hvb, hj⟩ := hLp n
    obtain ⟨hg, hgb⟩ := hj j
    have hfS := slotBound hv c
    have hgS := slotBound hg c
    exact ⟨hfS.1, hgS.1, the_actual_matrix_weak_row_gives_its_scalar_overlaps O hO
      (h n) (P n j) j hv.aestronglyMeasurable hg.aestronglyMeasurable
      ((hRows n).2 j).2 c, hfS.2.trans hvb, hgS.2.trans hgb⟩
  have hBudget (n : ℕ) (a : A) :
      (eLpNorm (F n a) 6 ν).toReal + ∑ j : Fin 4, (eLpNorm (G n a j) 6 ν).toReal ≤ 5 * B := by
    have hsum := Finset.sum_le_sum (fun j (_ : j ∈ (Finset.univ : Finset (Fin 4))) =>
      (hScalar n a j).2.2.2.2)
    have h4 : (∑ _j : Fin 4, B) = 4 * B := by simp
    rw [h4] at hsum
    linarith [(hScalar n a 0).2.2.2.1]
  -- Transport the entire family to the finite index of the scalar extractor.
  -- In particular the weak row keeps the same index as its value.
  let m := Fintype.card A
  let f (n : ℕ) (k : Fin m) := F n (e.symm k)
  let g (n : ℕ) (k : Fin m) (j : Fin 4) := G n (e.symm k) j
  have hf (n : ℕ) (k : Fin m) : MemLp (f n k) 6 ν :=
    (hScalar n (e.symm k) 0).1
  have hg (n : ℕ) (k : Fin m) (j : Fin 4) :
      MemLp (g n k j) 6 ν ∧ WholeWeakRow O j (f n k) (g n k j) := by
    have hj := hScalar n (e.symm k) j
    exact ⟨hj.2.1, hj.2.2.1⟩
  have hfg (n : ℕ) (k : Fin m) :
      (eLpNorm (f n k) 6 ν).toReal +
        ∑ j : Fin 4, (eLpNorm (g n k j) 6 ν).toReal ≤ 5 * B :=
    hBudget n (e.symm k)
  obtain ⟨w, s, l, hs, hRep, _, _, hLimit, _, _, hHolder⟩ :=
    extract K hK (fun x hx => hχ1 x (hKW hx)) m f g (5 * B)
      (mul_nonneg (by norm_num) hB) hf hg hfg
  let wM (n : ℕ) := rebuildBCF (fun c => w n (e c))
  let lM := rebuildBCF (fun c => l (e c))
  have hRepM (n : ℕ) : MatrixRep K (h n) (wM n) := by
    have hall : ∀ c : MatrixSlot, ∀ᵐ x ∂(volume : Measure E4).restrict K,
        ∀ hx : x ∈ K, w n (e c) ⟨x,hx⟩ = slotRead c (h n x) := by
      intro c
      simpa only [f, F, Equiv.symm_apply_apply] using hRep n (e c)
    unfold MatrixRep
    filter_upwards [Filter.eventually_all.mpr hall] with x hx
    intro hxK
    change rebuild (fun c => w n (e c) ⟨x,hxK⟩) = h n x
    have hRead : (fun c => w n (e c) ⟨x,hxK⟩) = fun c => slotRead c (h n x) :=
      funext fun c => hx c hxK
    rw [hRead]
    exact the_actual_matrix_slots_reassemble_their_original_value.1 (h n x)
  have hLimitM : Tendsto (fun n => wM (s n)) atTop (𝓝 lM) :=
    tendsto_rebuildBCF (fun n c => w (s n) (e c)) (fun c => l (e c))
      (fun c => hLimit (e c))
  refine ⟨wM, s, lM, hs, hRepM, hLimitM, ?_⟩
  intro β ε hβ hβ' hε
  have hε2 : 0 < ε / 2 := by positivity
  filter_upwards [hHolder β (ε / 2) hβ hβ' hε2] with n hn x y
  have hR : 0 ≤ (ε / 2) * dist x y ^ β := mul_nonneg hε2.le (Real.rpow_nonneg dist_nonneg _)
  let Δ (z : K) := wM (s n) z - lM z
  have hReadError (c : MatrixSlot) (z : K) :
      slotRead c (Δ z) = w (s n) (e c) z - l (e c) z := by
    unfold Δ
    rw [← readCLM_apply, map_sub, readCLM_apply, readCLM_apply]
    simp only [wM, lM, slot_rebuildBCF]
  have hOsc (c : MatrixSlot) :
      ‖slotRead c (Δ x - Δ y)‖ ≤ (ε / 2) * dist x y ^ β := by
    rw [← readCLM_apply, map_sub, readCLM_apply, readCLM_apply,
      hReadError, hReadError]
    exact hn (e c) x y
  calc
    ‖Δ x - Δ y‖ ≤ 2 * ((ε / 2) * dist x y ^ β) :=
      matrix_norm_le_of_slots _ _ hR hOsc
    _ = ε * dist x y ^ β := by ring

end KnotHolonomy.ProofExecution20261113.OriginalBoundedRelativeGaugeRowsHaveOneActualUniformValueLimit
