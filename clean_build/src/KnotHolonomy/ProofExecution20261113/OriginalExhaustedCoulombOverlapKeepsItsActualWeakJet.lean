import KnotHolonomy.ProofExecution20261113.OriginalObservedBubbleAtlasHasItsActualOpenCocycle
import KnotHolonomy.ProofExecution20261113.OriginalRelativeCoulombOverlapKeepsItsActualLimit

noncomputable section
open Set Filter MeasureTheory Matrix KnotHolonomy.FullContracts20261013
open scoped _root_.Topology ENNReal ContDiff BigOperators InnerProductSpace Matrix Matrix.Norms.Elementwise
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option maxHeartbeats 16000000

namespace KnotHolonomy.ProofExecution20261113.OriginalExhaustedCoulombOverlapKeepsItsActualWeakJet

universe u

open KnotHolonomy.Analysis.SU2BoundaryPlane (SU2)
open KnotHolonomy.Analysis.SU2AngularConnection (Matrix2)
open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (E4 V Ball)
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (matrixRead)
open OriginalCoulombOverlapHasItsActualRelativeGauge
  (overlapWeakDerivative overlapRelativeRow overlapRelativeSecondRow overlapRelativeW26)
open OriginalRelativeCoulombOverlapKeepsItsActualLimit (MatrixOverlapJet)
open OriginalCoulombOverlapWindowsShareTheirActualSubsequence (OverlapWindowLimit)
open OriginalCoulombOverlapExhaustionHasItsActualGlobalLimits
  (IsActualOverlapCompactExhaustion ExhaustedOverlapRowsOf)

def StrongLocalSix {E : Type u} [NormedAddCommGroup E]
    (W : Set E4) (f : ℕ → E4 → E) (F : E4 → E) : Prop :=
  ∀ K : Set E4, IsCompact K → K ⊆ W →
    let μ := (volume : Measure E4).restrict K
    (∀ n, MemLp (f n) 6 μ) ∧ MemLp F 6 μ ∧
    Tendsto (fun n => eLpNorm (fun x => f n x - F x) 6 μ) atTop (𝓝 0)

def ExpectedActualExhaustedLimitGivesStrongSixOnEveryOriginalCompact : Prop :=
  ∀ (I : Type u) (W : I → Set E4) (K : I → ℕ → Set E4)
    (h : I → ℕ → E4 → Matrix2) (D : I → ℕ → Fin 4 → E4 → Matrix2)
    (L : (i : I) → (n : ℕ) → OverlapWindowLimit (K i n))
    (H : I → E4 → Matrix2) (DL : I → Fin 4 → E4 → Matrix2),
    (∀ i, IsOpen (W i) ∧ IsActualOverlapCompactExhaustion (W i) (K i)) →
    ExhaustedOverlapRowsOf W K h D L H DL →
    ∀ i, StrongLocalSix (W i) (h i) (H i) ∧
      ∀ k, StrongLocalSix (W i) (fun n => D i n k) (DL i k)

def ExpectedActualStrongLocalMatrixLimitsKeepTheirWeakOverlapRow : Prop :=
  ∀ (W : Set E4) (h D : ℕ → E4 → Matrix2) (H DL : E4 → Matrix2) (i : Fin 4),
    IsOpen W → StrongLocalSix W h H → StrongLocalSix W D DL →
    (∀ n, overlapWeakDerivative W (h n) (D n) i) →
    overlapWeakDerivative W H DL i

def ExpectedActualOriginalRelativeRowSurvivesStrongLocalSix : Prop :=
  ∀ (W : Set E4) (u v : ℕ → E4 → SU2) (H : E4 → Matrix2)
    (a b : ℕ → Fin 4 → E4 → V) (A B : Fin 4 → E4 → V)
    (P : Fin 4 → E4 → Matrix2),
    let h := fun n x => ((u n x * (v n x)⁻¹ : SU2) : Matrix2)
    let μ := (volume : Measure E4).restrict W
    IsOpen W → ContinuousOn H W → (∀ i, ContinuousOn (P i) W ∧
      ContinuousOn (A i) W ∧ ContinuousOn (B i) W) →
    StrongLocalSix W h H →
    (∀ i, MemLp (A i) ⊤ μ ∧ MemLp (B i) ⊤ μ) →
    (∀ i, StrongLocalSix W (fun n => a n i) (A i) ∧ StrongLocalSix W (fun n => b n i) (B i)) →
    (∀ i, StrongLocalSix W (fun n => overlapRelativeRow (h n) (a n) (b n) i) (P i)) →
    ∀ i x, x ∈ W → P i x = overlapRelativeRow H A B i x

def ExpectedActualExhaustedOverlapHasItsIdenticalPhysicalWeakSecondJet : Prop :=
  ∀ (I : Type u) (W : I → Set E4) (K : I → ℕ → Set E4)
    (u v : I → ℕ → E4 → SU2)
    (a b : I → ℕ → Fin 4 → E4 → V)
    (A B : I → Fin 4 → E4 → V)
    (J K' : I → Fin 4 → Fin 4 → E4 → V)
    (L : (i : I) → (n : ℕ) → OverlapWindowLimit (K i n))
    (H : I → E4 → Matrix2) (DL : I → Fin 4 → E4 → Matrix2),
    let h := fun i n x => ((u i n x * (v i n x)⁻¹ : SU2) : Matrix2)
    let D := fun i n => overlapRelativeRow (h i n) (a i n) (b i n)
    let μ := fun i => (volume : Measure E4).restrict (W i)
    (∀ i, IsOpen (W i) ∧ W i ⊆ Ball ∧ IsActualOverlapCompactExhaustion (W i) (K i)) →
    ExhaustedOverlapRowsOf W K h D L H DL →
    (∀ i n k, overlapWeakDerivative (W i) (h i n) (D i n k) k) →
    (∀ i x, x ∈ W i → H i x ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) →
    (∀ i k, ContinuousOn (A i k) (W i) ∧ ContinuousOn (B i k) (W i) ∧
      MemLp (A i k) ⊤ (μ i) ∧ MemLp (B i k) ⊤ (μ i)) →
    (∀ i k, StrongLocalSix (W i) (fun n => a i n k) (A i k) ∧
      StrongLocalSix (W i) (fun n => b i n k) (B i k)) →
    (∀ i l k, MemLp (J i l k) 6 (μ i) ∧ MemLp (K' i l k) 6 (μ i) ∧
      overlapWeakDerivative (W i) (fun x => matrixRead (A i k x)) (fun x => matrixRead (J i l k x)) l ∧
      overlapWeakDerivative (W i) (fun x => matrixRead (B i k x)) (fun x => matrixRead (K' i l k x)) l) →
    ∀ i,
      (∀ k x, x ∈ W i → DL i k x = overlapRelativeRow (H i) (A i) (B i) k x) ∧
      overlapRelativeW26 (W i) (H i) (A i) (B i) (J i) (K' i) ∧
      MatrixOverlapJet (W i) (H i) (DL i) (overlapRelativeSecondRow (H i) (A i) (B i) (J i) (K' i))


set_option backward.isDefEq.respectTransparency false

open OriginalCoulombOverlapWindowsShareTheirActualSubsequence (OverlapWindowLimitOf)
open OriginalRelativeCoulombOverlapKeepsItsActualLimit
  (onAmbient the_actual_open_overlap_matrix_values_are_determined_by_their_ae_values)
open OriginalSmoothDilationGaugeHasItsActualUniformMatrixJets
  (direction the_actual_special_unitary_chart_matrices_have_their_uniform_bounds)
open OriginalCoulombOverlapHasItsActualRelativeGauge
  (the_actual_relative_rows_are_its_bounded_weak_first_jet
   the_actual_relative_first_row_differentiates_to_its_ordered_second_row)
open OriginalSU2WeakGaugeRowsHaveTheirActualMatrixAlgebra
  (the_actual_adjoint_matrix_read_has_its_skew_trace_projection)

private theorem compact_is_inside_an_exhaustion_window {W C : Set E4} {K : ℕ → Set E4}
    (hK : IsActualOverlapCompactExhaustion W K) (hC : IsCompact C) (hCW : C ⊆ W) :
    ∃ n, C ⊆ interior (K n) := by
  have hCover : C ⊆ ⋃ n, interior (K n) := fun x hx =>
    mem_iUnion.mpr (hK.2 x (hCW hx))
  obtain ⟨s, hs⟩ := hC.elim_finite_subcover (fun n => interior (K n))
    (fun _ => isOpen_interior) hCover
  have hMono : Monotone (fun n => interior (K n)) :=
    monotone_nat_of_le_succ fun n => interior_subset.trans (hK.1 n).2.2
  refine ⟨s.sup id, fun x hx => ?_⟩
  obtain ⟨n, hn⟩ := mem_iUnion.mp (hs hx)
  obtain ⟨hns, hnx⟩ := mem_iUnion.mp hn
  exact hMono (Finset.le_sup (f := id) hns) hnx

private theorem restrict_strong_six {C K : Set E4} {f : ℕ → E4 → Matrix2}
    {F G : E4 → Matrix2} (hC : MeasurableSet C) (hCK : C ⊆ K) (hFG : EqOn F G C)
    (hf : ∀ n, MemLp (f n) 6 (volume.restrict K)) (hF : MemLp F 6 (volume.restrict K))
    (hLim : Tendsto (fun n => eLpNorm (fun x => f n x - F x) 6 (volume.restrict K))
      atTop (𝓝 0)) :
    (∀ n, MemLp (f n) 6 (volume.restrict C)) ∧ MemLp G 6 (volume.restrict C) ∧
      Tendsto (fun n => eLpNorm (fun x => f n x - G x) 6 (volume.restrict C))
        atTop (𝓝 0) := by
  have hμ : (volume : Measure E4).restrict C ≤ volume.restrict K :=
    Measure.restrict_mono hCK le_rfl
  have hAe : F =ᵐ[(volume : Measure E4).restrict C] G :=
    (ae_restrict_mem hC).mono hFG
  refine ⟨fun n => (hf n).mono_measure hμ, (memLp_congr_ae hAe).mp (hF.mono_measure hμ), ?_⟩
  refine tendsto_const_nhds.squeeze hLim (fun _ => bot_le) fun n => ?_
  rw [← eLpNorm_congr_ae (hAe.mono fun x hx => congrArg (fun z => f n x - z) hx)]
  exact eLpNorm_mono_measure _ hμ

theorem the_actual_exhausted_limit_gives_strong_six_on_every_original_compact :
    ExpectedActualExhaustedLimitGivesStrongSixOnEveryOriginalCompact := by
  intro I W K h D L H DL hW hEx i
  rcases hEx with ⟨hL, _, _, hValue, hFirstValue⟩
  have hAt (C : Set E4) (hC : IsCompact C) (hCW : C ⊆ W i) :
      ∃ n, C ⊆ interior (K i n) :=
    compact_is_inside_an_exhaustion_window (hW i).2 hC hCW
  constructor
  · intro C hC hCW
    obtain ⟨n, hn⟩ := hAt C hC hCW
    have window : OverlapWindowLimitOf (h i) (D i) (L i n) := hL i n
    rcases window with ⟨_, _, _, _, _, hMem, _, hLimMem, _, hLim, _⟩
    exact restrict_strong_six hC.isClosed.measurableSet (hn.trans interior_subset)
      ((hValue i n).mono hn) hMem hLimMem hLim
  · intro k C hC hCW
    obtain ⟨n, hn⟩ := hAt C hC hCW
    have window : OverlapWindowLimitOf (h i) (D i) (L i n) := hL i n
    rcases window with ⟨_, _, _, _, _, _, hMem, _, hLimMem, _, hLim⟩
    exact restrict_strong_six hC.isClosed.measurableSet (hn.trans interior_subset)
      ((hFirstValue i n k).mono hn) (fun m => hMem m k) (hLimMem k) (hLim k)

private theorem continuous_test_bound {ψ : E4 → ℝ} (hψ : Continuous ψ)
    (hc : HasCompactSupport ψ) : ∃ M : ℝ, 0 ≤ M ∧ ∀ x, ‖ψ x‖ ≤ M := by
  obtain ⟨B, hB⟩ := hc.exists_bound_of_continuousOn hψ.continuousOn
  refine ⟨max B 0, le_max_right _ _, fun x => ?_⟩
  by_cases hx : x ∈ tsupport ψ
  · exact (hB x hx).trans (le_max_left _ _)
  · rw [image_eq_zero_of_notMem_tsupport hx, norm_zero]
    exact le_max_right _ _

private theorem restrict_test_integral {C W : Set E4} {ψ : E4 → ℝ}
    (hCW : C ⊆ W) (hsupp : tsupport ψ ⊆ C) (f : E4 → Matrix2) :
    (∫ x, ψ x • f x ∂(volume.restrict W)) = ∫ x, ψ x • f x ∂(volume.restrict C) := by
  have integral_eq {S : Set E4} (hS : tsupport ψ ⊆ S) :
      (∫ x, ψ x • f x ∂(volume.restrict S)) = ∫ x, ψ x • f x ∂volume := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    rw [image_eq_zero_of_notMem_tsupport (fun h => hx (hS h)), zero_smul]
  exact (integral_eq (hsupp.trans hCW)).trans (integral_eq hsupp).symm

private theorem strong_six_passes_supported_test {C W : Set E4} {ψ : E4 → ℝ}
    {f : ℕ → E4 → Matrix2} {F : E4 → Matrix2}
    (hC : IsCompact C) (hCW : C ⊆ W) (hψ : Continuous ψ)
    (hψc : HasCompactSupport ψ) (hsupp : tsupport ψ ⊆ C)
    (hf : StrongLocalSix W f F) :
    Integrable (fun x => ‖ψ x • F x‖) (volume.restrict W) ∧
      Tendsto (fun n => ∫ x, ψ x • f n x ∂(volume.restrict W)) atTop
        (𝓝 (∫ x, ψ x • F x ∂(volume.restrict W))) := by
  let ν := (volume : Measure E4).restrict C
  let _ : IsFiniteMeasure ν := ⟨by simpa [ν] using hC.measure_lt_top (μ := volume)⟩
  obtain ⟨hMem, hF, hLim⟩ := hf C hC hCW
  change (∀ n, MemLp (f n) 6 ν) at hMem
  change MemLp F 6 ν at hF
  change Tendsto (fun n => eLpNorm (fun x => f n x - F x) 6 ν) atTop (𝓝 0) at hLim
  obtain ⟨M, hM, hψM⟩ := continuous_test_bound hψ hψc
  have hIntegrable (g : E4 → Matrix2) (hg : MemLp g 6 ν) :
      Integrable (fun x => ψ x • g x) ν :=
    (hg.integrable (by norm_num)).bdd_smul M hψ.aestronglyMeasurable (Eventually.of_forall hψM)
  have hIntF := hIntegrable F hF
  constructor
  · have hOn : IntegrableOn (fun x => ‖ψ x • F x‖) C volume := hIntF.norm
    exact (hOn.integrable_of_forall_notMem_eq_zero fun x hx => by
      rw [image_eq_zero_of_notMem_tsupport (fun h => hx (hsupp h)), zero_smul, norm_zero]).integrableOn
  · simp only [restrict_test_integral hCW hsupp]
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    let B := ν univ ^ (1 / (1 : ℝ≥0∞).toReal - 1 / (6 : ℝ≥0∞).toReal)
    have hB : B ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by norm_num) (measure_ne_top ν univ)
    have hSmall : Tendsto (fun n => M * (eLpNorm (fun x => f n x - F x) 6 ν * B).toReal)
        atTop (𝓝 0) := by
      have hScaled := ENNReal.Tendsto.mul_const (b := B) hLim (Or.inr hB)
      rw [zero_mul] at hScaled
      have hReal := (ENNReal.tendsto_toReal (a := 0) (by simp)).comp hScaled
      simpa only [Function.comp_apply, ENNReal.toReal_zero, mul_zero] using hReal.const_mul M
    refine tendsto_const_nhds.squeeze hSmall (fun _ => norm_nonneg _) fun n => ?_
    let g := fun x => f n x - F x
    have hg : MemLp g 6 ν := (hMem n).sub hF
    have hgInt : Integrable g ν := hg.integrable (by norm_num)
    have hProduct : eLpNorm g 6 ν * B ≠ ⊤ := ENNReal.mul_ne_top hg.eLpNorm_lt_top.ne hB
    have hCompare : (eLpNorm g 1 ν).toReal ≤ (eLpNorm g 6 ν * B).toReal :=
      ENNReal.toReal_mono hProduct
        (eLpNorm_le_eLpNorm_mul_rpow_measure_univ (by norm_num : (1 : ℝ≥0∞) ≤ 6)
          hg.aestronglyMeasurable)
    have hNorm : (∫ x, ‖g x‖ ∂ν) = (eLpNorm g 1 ν).toReal := by
      rw [eLpNorm_one_eq_lintegral_enorm hg.aestronglyMeasurable,
        integral_norm_eq_lintegral_enorm hg.aestronglyMeasurable]
    rw [← integral_sub (hIntegrable _ (hMem n)) hIntF]
    simp only [← smul_sub]
    calc
      ‖∫ x, ψ x • g x ∂ν‖ ≤ ∫ x, ‖ψ x • g x‖ ∂ν :=
        norm_integral_le_integral_norm _
      _ ≤ ∫ x, M * ‖g x‖ ∂ν :=
        integral_mono (hIntegrable g hg).norm (hgInt.norm.const_mul M) fun x => by
          rw [norm_smul]
          exact mul_le_mul_of_nonneg_right (hψM x) (norm_nonneg _)
      _ = M * (eLpNorm g 1 ν).toReal := by rw [integral_const_mul, hNorm]
      _ ≤ M * (eLpNorm g 6 ν * B).toReal := mul_le_mul_of_nonneg_left hCompare hM

theorem the_actual_strong_local_matrix_limits_keep_their_weak_overlap_row :
    ExpectedActualStrongLocalMatrixLimitsKeepTheirWeakOverlapRow := by
  intro W h D H DL i _hW hSix dSix hRows φ hφ hφc hsupp
  have hDir : Continuous (direction φ i) :=
    (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hDirC : HasCompactSupport (direction φ i) := hφc.fderiv_apply ℝ
    (S4StereographicMetric.basis i)
  have hDirSupp : tsupport (direction φ i) ⊆ tsupport φ :=
    tsupport_fderiv_apply_subset ℝ
      (S4StereographicMetric.basis i)
  obtain ⟨hD, hDLim⟩ :=
    strong_six_passes_supported_test hφc hsupp hφ.continuous hφc Subset.rfl dSix
  obtain ⟨hH, hHLim⟩ := strong_six_passes_supported_test hφc hsupp hDir hDirC hDirSupp hSix
  refine ⟨hD, hH, tendsto_nhds_unique hDLim ?_⟩
  exact hHLim.neg.congr fun n => ((hRows n φ hφ hφc hsupp).2.2).symm

private theorem tendsto_matrix_mul {f g : ℕ → Matrix2} {F G : Matrix2}
    (hf : Tendsto f atTop (𝓝 F)) (hg : Tendsto g atTop (𝓝 G)) :
    Tendsto (fun n => f n * g n) atTop (𝓝 (F * G)) := by
  refine tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => ?_
  simp only [Matrix.mul_apply]
  exact tendsto_finsetSum _ fun k _ =>
    ((tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hf i) k)).mul
      (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hg k) j)

private theorem continuousOn_matrix_mul {W : Set E4} {f g : E4 → Matrix2}
    (hf : ContinuousOn f W) (hg : ContinuousOn g W) :
    ContinuousOn (fun x => f x * g x) W := by
  intro x hx
  refine tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => ?_
  simp only [Matrix.mul_apply]
  exact tendsto_finsetSum _ fun k _ =>
    (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp (hf x hx) i) k).mul
      (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp (hg x hx) k) j)

private theorem compact_relative_row_ae {W C : Set E4}
    (h : ℕ → E4 → Matrix2) (H P : E4 → Matrix2)
    (a b : ℕ → Fin 4 → E4 → V) (A B : Fin 4 → E4 → V) (i : Fin 4)
    (hC : IsCompact C) (hCW : C ⊆ W)
    (hh : StrongLocalSix W h H)
    (ha : StrongLocalSix W (fun n => a n i) (A i))
    (hb : StrongLocalSix W (fun n => b n i) (B i))
    (hP : StrongLocalSix W (fun n => overlapRelativeRow (h n) (a n) (b n) i) P) :
    P =ᵐ[(volume : Measure E4).restrict C] overlapRelativeRow H A B i := by
  let ν := (volume : Measure E4).restrict C
  have measureLimit {E : Type} [NormedAddCommGroup E] {f : ℕ → E4 → E} {F : E4 → E}
      (hf : StrongLocalSix W f F) : TendstoInMeasure ν f atTop F :=
    tendstoInMeasure_of_tendsto_eLpNorm (p := 6) (by norm_num) (hf C hC hCW).2.2
  obtain ⟨s, hs, hH⟩ := (measureLimit hh).exists_seq_tendsto_ae
  obtain ⟨t, ht, hA⟩ := ((measureLimit ha).comp hs.tendsto_atTop).exists_seq_tendsto_ae
  obtain ⟨r, hr, hB⟩ := ((measureLimit hb).comp
    (hs.tendsto_atTop.comp ht.tendsto_atTop)).exists_seq_tendsto_ae
  obtain ⟨q, hq, hPLim⟩ := ((measureLimit hP).comp
    (hs.tendsto_atTop.comp (ht.tendsto_atTop.comp hr.tendsto_atTop))).exists_seq_tendsto_ae
  obtain ⟨read, _, hRead, _, _, _⟩ := the_actual_adjoint_matrix_read_has_its_skew_trace_projection
  filter_upwards [hH, hA, hB, hPLim] with x hxH hxA hxB hxP
  let l (n : ℕ) := s (t (r (q n)))
  have hlH : Tendsto (fun n => h (l n) x) atTop (𝓝 (H x)) :=
    hxH.comp (ht.tendsto_atTop.comp (hr.tendsto_atTop.comp hq.tendsto_atTop))
  have hlA : Tendsto (fun n => matrixRead (a (l n) i x)) atTop (𝓝 (matrixRead (A i x))) := by
    simp only [← hRead]
    exact read.continuous.continuousAt.tendsto.comp
      (hxA.comp (hr.tendsto_atTop.comp hq.tendsto_atTop))
  have hlB : Tendsto (fun n => matrixRead (b (l n) i x)) atTop (𝓝 (matrixRead (B i x))) := by
    simp only [← hRead]
    exact read.continuous.continuousAt.tendsto.comp (hxB.comp hq.tendsto_atTop)
  exact tendsto_nhds_unique hxP ((tendsto_matrix_mul hlH hlB).sub (tendsto_matrix_mul hlA hlH))

theorem the_actual_original_relative_row_survives_strong_local_six :
    ExpectedActualOriginalRelativeRowSurvivesStrongLocalSix := by
  intro W u v H a b A B P h μ hW hH hCont hh _hTop hAB hP i x hx
  obtain ⟨C, hC, hxC, hCW⟩ :=
    exists_compact_between (K := {x}) isCompact_singleton hW (singleton_subset_iff.mpr hx)
  have hCx : x ∈ interior C := hxC (by simp)
  have hLocal := compact_relative_row_ae h H (P i) a b A B i hC hCW hh
    (hAB i).1 (hAB i).2 (hP i)
  have hRel : ContinuousOn (overlapRelativeRow H A B i) W := by
    obtain ⟨read, _, hRead, _, _, _⟩ := the_actual_adjoint_matrix_read_has_its_skew_trace_projection
    have hA : ContinuousOn (fun y => matrixRead (A i y)) W := by
      have hEq : (fun y => matrixRead (A i y)) = read ∘ A i := funext fun y => (hRead _).symm
      rw [hEq]
      exact read.continuous.comp_continuousOn (hCont i).2.1
    have hB : ContinuousOn (fun y => matrixRead (B i y)) W := by
      have hEq : (fun y => matrixRead (B i y)) = read ∘ B i := funext fun y => (hRead _).symm
      rw [hEq]
      exact read.continuous.comp_continuousOn (hCont i).2.2
    exact (continuousOn_matrix_mul hH hB).sub (continuousOn_matrix_mul hA hH)
  have hIntW := interior_subset.trans hCW
  have hInt : P i =ᵐ[(volume : Measure E4).restrict (interior C)] overlapRelativeRow H A B i :=
    ae_mono (Measure.restrict_mono interior_subset le_rfl) hLocal
  exact the_actual_open_overlap_matrix_values_are_determined_by_their_ae_values
    (interior C) (P i) (overlapRelativeRow H A B i) isOpen_interior
    ((hCont i).1.mono hIntW) (hRel.mono hIntW) hInt hCx

private theorem overlap_weak_row_congr {W : Set E4} {f f' g g' : E4 → Matrix2} {k : Fin 4}
    (hf : f =ᵐ[(volume : Measure E4).restrict W] f')
    (hg : g =ᵐ[(volume : Measure E4).restrict W] g')
    (h : overlapWeakDerivative W f g k) : overlapWeakDerivative W f' g' k := by
  intro φ hφ hφc hsupp
  obtain ⟨hG, hF, hId⟩ := h φ hφ hφc hsupp
  have hG' := hg.mono fun x hx => congrArg (fun z : Matrix2 => φ x • z) hx
  have hF' := hf.mono fun x hx => congrArg (fun z : Matrix2 => direction φ k x • z) hx
  exact ⟨hG.congr (hG'.mono fun _ hx => congrArg norm hx),
    hF.congr (hF'.mono fun _ hx => congrArg norm hx),
    (integral_congr_ae hG').symm.trans
      (hId.trans (congrArg Neg.neg (integral_congr_ae hF')))⟩

theorem the_same_actual_exhausted_overlap_has_its_identical_physical_weak_second_jet :
    ExpectedActualExhaustedOverlapHasItsIdenticalPhysicalWeakSecondJet := by
  intro I W K u v a b A B J K' L H DL h D μ hW hEx hWeak hSU hAB hABSix hJK i
  obtain ⟨hSix, dSix⟩ := the_actual_exhausted_limit_gives_strong_six_on_every_original_compact
    I W K h D L H DL (fun j => ⟨(hW j).1, (hW j).2.2⟩) hEx i
  have hPoint := the_actual_original_relative_row_survives_strong_local_six
    (W i) (u i) (v i) (H i) (a i) (b i) (A i) (B i) (DL i) (hW i).1 (hEx.2.1 i)
    (fun k => ⟨hEx.2.2.1 i k, (hAB i k).1, (hAB i k).2.1⟩) hSix
    (fun k => (hAB i k).2.2) (hABSix i) dSix
  have hAe (k : Fin 4) : DL i k =ᵐ[μ i] overlapRelativeRow (H i) (A i) (B i) k :=
    (ae_restrict_mem (hW i).1.measurableSet).mono fun x hx => hPoint k x hx
  have hHTop : MemLp (H i) ⊤ (μ i) := by
    refine memLp_top_of_bound ((hEx.2.1 i).aestronglyMeasurable (hW i).1.measurableSet) 1 ?_
    filter_upwards [ae_restrict_mem (hW i).1.measurableSet] with x hx
    exact (the_actual_special_unitary_chart_matrices_have_their_uniform_bounds.1
      (⟨H i x, hSU i x hx⟩ : SU2)).1
  have hWeakLim (k : Fin 4) : overlapWeakDerivative (W i) (H i) (DL i k) k :=
    the_actual_strong_local_matrix_limits_keep_their_weak_overlap_row
      (W i) (h i) (fun n => D i n k) (H i) (DL i k) k (hW i).1 hSix (dSix k)
      (fun n => hWeak i n k)
  have hFirst := the_actual_relative_rows_are_its_bounded_weak_first_jet
    (W i) (H i) (A i) (B i) (DL i) (hW i).1 (hW i).2.1 hHTop
    (fun k => (hAB i k).2.2) (fun k => ⟨hWeakLim k, hAe k⟩)
  have hSecond := the_actual_relative_first_row_differentiates_to_its_ordered_second_row
    (W i) (H i) (A i) (B i) (J i) (K' i) (hW i).1 (hW i).2.1 hHTop
    (fun k => (hAB i k).2.2) (fun k => (hFirst.2 k).2) (hJK i)
  refine ⟨hPoint, hSecond, hSecond.1, fun k => ?_, fun l k => ?_⟩
  · exact ⟨(memLp_congr_ae (hAe k).symm).mp (hSecond.2.1 k).1, hWeakLim k⟩
  · exact ⟨(hSecond.2.2 l k).1,
      overlap_weak_row_congr (hAe k).symm EventuallyEq.rfl (hSecond.2.2 l k).2⟩

end KnotHolonomy.ProofExecution20261113.OriginalExhaustedCoulombOverlapKeepsItsActualWeakJet
