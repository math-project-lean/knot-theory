import KnotHolonomy.ProofExecution20261113.OriginalCoulombOverlapHasItsActualRelativeGauge
import KnotHolonomy.ProofExecution20261113.OriginalGoodBallCoulombHasItsSameHolderFields

noncomputable section
open Set Filter MeasureTheory Matrix
open scoped _root_.Topology ENNReal ContDiff BigOperators BoundedContinuousFunction Matrix Matrix.Norms.Elementwise
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false

namespace KnotHolonomy.ProofExecution20261113.OriginalRelativeCoulombOverlapKeepsItsActualLimit
universe u v

open KnotHolonomy.Analysis.SU2AngularConnection (Matrix2)
open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (E4 V)
open OriginalCoulombOverlapHasItsActualRelativeGauge
  (overlapWeakDerivative overlapRelativeW26 overlapRelativeRow overlapRelativeSecondRow literalOverlapLaws)
open OriginalGoodBallCoulombHasItsSameHolderFields (WholeWeakRow)

abbrev MatrixSlot := Fin 2 × Fin 2 × Fin 2

def slotRead (c : MatrixSlot) (A : Matrix2) : ℝ :=
  if c.2.2 = 0 then (A c.1 c.2.1).re else (A c.1 c.2.1).im

def rebuild (z : MatrixSlot → ℝ) : Matrix2 :=
  fun i j => ⟨z (i,j,0), z (i,j,1)⟩

def MatrixOverlapJet (O : Set E4) (f : E4 → Matrix2)
    (P : Fin 4 → E4 → Matrix2) (Q : Fin 4 → Fin 4 → E4 → Matrix2) : Prop :=
  let ν : Measure E4 := volume.restrict O
  MemLp f 6 ν ∧
  (∀ i, MemLp (P i) 6 ν ∧ overlapWeakDerivative O f (P i) i) ∧
  ∀ j i, MemLp (Q j i) 6 ν ∧ overlapWeakDerivative O (P i) (Q j i) j

def MatrixRep (K : Set E4) (f : E4 → Matrix2) (g : K →ᵇ Matrix2) : Prop :=
  ∀ᵐ x ∂(volume : Measure E4).restrict K, ∀ hx : x ∈ K, g ⟨x,hx⟩ = f x

def onAmbient {K : Set E4} (f : K →ᵇ Matrix2) (x : E4) : Matrix2 :=
  @dite Matrix2 (x ∈ K) (Classical.propDecidable _) (fun hx => f ⟨x,hx⟩) (fun _ => 0)

def ExpectedActualMatrixSlotsAreBoundedLinearReads : Prop :=
  ∃ L : ℝ, 0 < L ∧ ∀ c : MatrixSlot, ∃ T : Matrix2 →L[ℝ] ℝ,
    (∀ A, T A = slotRead c A) ∧ T.opNorm ≤ L

def ExpectedActualMatrixSlotsReassembleTheirOriginalValue : Prop :=
  (∀ A : Matrix2, rebuild (fun c => slotRead c A) = A) ∧
  ∀ z : MatrixSlot → ℝ, ∀ c : MatrixSlot, slotRead c (rebuild z) = z c

def ExpectedActualMatrixWeakRowGivesItsScalarOverlaps : Prop :=
  ∀ (O : Set E4), IsOpen O → ∀ (f P : E4 → Matrix2) (i : Fin 4),
    AEStronglyMeasurable f ((volume : Measure E4).restrict O) →
    AEStronglyMeasurable P ((volume : Measure E4).restrict O) →
    overlapWeakDerivative O f P i →
    ∀ c : MatrixSlot, WholeWeakRow O i (fun x => slotRead c (f x)) (fun x => slotRead c (P x))

def ExpectedActualRelativeGaugeIsItsOrderedMatrixOverlapJet : Prop :=
  ∀ (O : Set E4) (h : E4 → Matrix2) (a b : Fin 4 → E4 → V)
    (J K : Fin 4 → Fin 4 → E4 → V), overlapRelativeW26 O h a b J K →
    MatrixOverlapJet O h (overlapRelativeRow h a b) (overlapRelativeSecondRow h a b J K)

def ExpectedActualCompactOverlapHasItsCommonSupportedCutoff : Prop :=
  ∀ (K O : Set E4), IsCompact K → IsOpen O → K ⊆ O →
    ∃ (χ : E4 → ℝ) (W : Set E4), IsOpen W ∧ K ⊆ W ∧ W ⊆ O ∧
      ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧ tsupport χ ⊆ O ∧ ∀ x ∈ W, χ x = 1

def ExpectedActualMatrixOverlapJetsHaveOneUniformSubsequence : Prop :=
  ∀ (ι : Type u) [Fintype ι] (K O : Set E4),
    IsCompact K → IsOpen O → K ⊆ O →
    ∀ (f : ℕ → ι → E4 → Matrix2) (P : ℕ → ι → Fin 4 → E4 → Matrix2)
      (Q : ℕ → ι → Fin 4 → Fin 4 → E4 → Matrix2) (M : ℝ),
      let ν : Measure E4 := volume.restrict O
      0 ≤ M →
      (∀ n a, MatrixOverlapJet O (f n a) (P n a) (Q n a)) →
      (∀ n a, (eLpNorm (f n a) 6 ν).toReal ≤ M) →
      (∀ n a i, (eLpNorm (P n a i) 6 ν).toReal ≤ M) →
      (∀ n a j i, (eLpNorm (Q n a j i) 6 ν).toReal ≤ M) →
      ∃ (h : ℕ → ι → (K →ᵇ Matrix2)) (D : ℕ → ι → Fin 4 → (K →ᵇ Matrix2))
        (s : ℕ → ℕ) (l : ι → (K →ᵇ Matrix2)) (L : ι → Fin 4 → (K →ᵇ Matrix2)),
        StrictMono s ∧
        (∀ n a, MatrixRep K (f n a) (h n a)) ∧
        (∀ n a i, MatrixRep K (P n a i) (D n a i)) ∧
        (∀ a, Tendsto (fun n => h (s n) a) atTop (𝓝 (l a))) ∧
        (∀ a i, Tendsto (fun n => D (s n) a i) atTop (𝓝 (L a i))) ∧
        ∀ (β ε : ℝ), 0 < β → β < (1 / 3 : ℝ) → 0 < ε →
          ∀ᶠ n in atTop, ∀ a (x y : K),
            ‖(h (s n) a x - l a x) - (h (s n) a y - l a y)‖ ≤ ε * (dist x y) ^ β

def ExpectedActualWindowMatrixRepresentativesRestrictToTheSameValues : Prop :=
  ∀ (K U : Set E4) (f : E4 → Matrix2) (g : K →ᵇ Matrix2),
    NullMeasurableSet K (volume : Measure E4) → U ⊆ K →
    MatrixRep K f g → (onAmbient g =ᵐ[(volume : Measure E4).restrict U] f) ∧ ContinuousOn (onAmbient g) U

def ExpectedActualOpenOverlapMatrixValuesAreDeterminedByTheirAEValues : Prop :=
  ∀ (U : Set E4) (f g : E4 → Matrix2), IsOpen U →
    ContinuousOn f U → ContinuousOn g U →
    f =ᵐ[(volume : Measure E4).restrict U] g → EqOn f g U

def ExpectedActualContinuousOverlapTransfersItsLiteralStageLaws : Prop :=
  ∀ (I : Type u) (Γ : Type v) [Group Γ] [MulAction Γ E4] [MulAction Γ I]
    (O : I → Set E4), (∀ i, IsOpen (O i)) →
    (∀ (g : Γ) i x, x ∈ O i → g • x ∈ O (g • i)) →
    (∀ g : Γ, Continuous fun x : E4 => g • x) →
    (∀ g : Γ, MeasurePreserving (fun x : E4 => g • x) volume volume) →
    ∀ (h h' : I → I → E4 → Matrix2) (k k' : Γ → I → E4 → Matrix2),
      literalOverlapLaws O h k →
      (∀ i j, ContinuousOn (h' i j) (O i ∩ O j) ∧ h' i j =ᵐ[(volume : Measure E4).restrict (O i ∩ O j)] h i j) →
      (∀ g i, ContinuousOn (k' g i) (O i) ∧ k' g i =ᵐ[(volume : Measure E4).restrict (O i)] k g i) →
      literalOverlapLaws O h' k'

def ExpectedActualUniformOverlapValuesConvergeInTheirLocalL6 : Prop :=
  ∀ (K : Set E4), IsCompact K →
  ∀ (f : ℕ → E4 → Matrix2) (w : ℕ → (K →ᵇ Matrix2)) (l : K →ᵇ Matrix2),
    (∀ n, MatrixRep K (f n) (w n)) → Tendsto w atTop (𝓝 l) →
    (∀ n, MemLp (f n) 6 ((volume : Measure E4).restrict K)) ∧
    MemLp (onAmbient l) 6 ((volume : Measure E4).restrict K) ∧
    Tendsto (fun n => eLpNorm (fun x => f n x - onAmbient l x) 6
      ((volume : Measure E4).restrict K)) atTop (𝓝 0)

def ExpectedActualRelativeFirstRowKeepsTheLimitingCoulombRelation : Prop :=
  ∀ (K : Set E4) (h : ℕ → (K →ᵇ Matrix2)) (D : ℕ → Fin 4 → (K →ᵇ Matrix2))
    (a b : ℕ → Fin 4 → (K →ᵇ V)) (hLim : K →ᵇ Matrix2) (DLim : Fin 4 → (K →ᵇ Matrix2))
    (aLim bLim : Fin 4 → (K →ᵇ V)),
    Tendsto h atTop (𝓝 hLim) → (∀ i, Tendsto (fun n => D n i) atTop (𝓝 (DLim i))) →
    (∀ i, Tendsto (fun n => a n i) atTop (𝓝 (aLim i)) ∧
      Tendsto (fun n => b n i) atTop (𝓝 (bLim i))) →
    (∀ n i x, D n i x = h n x * OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature.matrixRead (b n i x) -
      OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature.matrixRead (a n i x) * h n x) →
    ∀ i x, DLim i x = hLim x * OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature.matrixRead (bLim i x) -
      OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature.matrixRead (aLim i x) * hLim x

def ExpectedActualFiniteCoulombOverlapKeepsItsSameLimitCocycle : Prop :=
  ∀ (I : Type u) [Fintype I] (Γ : Type v) [Group Γ] [Fintype Γ]
    [MulAction Γ E4] [MulAction Γ I] (Ω : I → Set E4) (K O : Set E4),
    (∀ i, IsOpen (Ω i) ∧ Ω i ⊆ K) → IsCompact K → IsOpen O → K ⊆ O →
    (∀ (g : Γ) i x, x ∈ Ω i → g • x ∈ Ω (g • i)) →
    (∀ g : Γ, Continuous fun x : E4 => g • x) →
    (∀ g : Γ, MeasurePreserving (fun x : E4 => g • x) volume volume) →
    ∀ (f : ℕ → (I × I ⊕ Γ × I) → E4 → Matrix2)
      (P : ℕ → (I × I ⊕ Γ × I) → Fin 4 → E4 → Matrix2)
      (Q : ℕ → (I × I ⊕ Γ × I) → Fin 4 → Fin 4 → E4 → Matrix2) (M : ℝ),
      let ν : Measure E4 := volume.restrict O
      0 ≤ M →
      (∀ n, literalOverlapLaws Ω (fun i j => f n (Sum.inl (i,j))) (fun g i => f n (Sum.inr (g,i)))) →
      (∀ n a, MatrixOverlapJet O (f n a) (P n a) (Q n a)) →
      (∀ n a, (eLpNorm (f n a) 6 ν).toReal ≤ M) →
      (∀ n a i, (eLpNorm (P n a i) 6 ν).toReal ≤ M) →
      (∀ n a j i, (eLpNorm (Q n a j i) 6 ν).toReal ≤ M) →
      ∃ (h : ℕ → (I × I ⊕ Γ × I) → (K →ᵇ Matrix2))
        (D : ℕ → (I × I ⊕ Γ × I) → Fin 4 → (K →ᵇ Matrix2))
        (s : ℕ → ℕ) (l : (I × I ⊕ Γ × I) → (K →ᵇ Matrix2))
        (L : (I × I ⊕ Γ × I) → Fin 4 → (K →ᵇ Matrix2)),
        StrictMono s ∧ (∀ n a, MatrixRep K (f n a) (h n a)) ∧
        (∀ n a i, MatrixRep K (P n a i) (D n a i)) ∧
        (∀ a, Tendsto (fun n => h (s n) a) atTop (𝓝 (l a))) ∧
        (∀ a i, Tendsto (fun n => D (s n) a i) atTop (𝓝 (L a i))) ∧
        (∀ n, literalOverlapLaws Ω (fun i j => onAmbient (h n (Sum.inl (i,j))))
          (fun g i => onAmbient (h n (Sum.inr (g,i))))) ∧
        literalOverlapLaws Ω (fun i j => onAmbient (l (Sum.inl (i,j))))
          (fun g i => onAmbient (l (Sum.inr (g,i))))

open OriginalGoodBallCoulombHasItsSameHolderFields
  (the_actual_local_tests_are_the_same_whole_supported_tests)

private def entryCLM (c : MatrixSlot) : Matrix2 →L[ℝ] ℂ :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℂ) c.2.1).comp
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => Fin 2 → ℂ) c.1)

private def readCLM (c : MatrixSlot) : Matrix2 →L[ℝ] ℝ :=
  (if c.2.2 = 0 then Complex.reCLM else Complex.imCLM).comp (entryCLM c)

private theorem readCLM_apply (c : MatrixSlot) (M : Matrix2) : readCLM c M = slotRead c M := by
  by_cases hc : c.2.2 = 0 <;>
    simp only [readCLM, slotRead, hc, ite_true, ite_false] <;> rfl

set_option backward.isDefEq.respectTransparency false in
theorem the_actual_matrix_weak_row_gives_its_scalar_overlaps :
    ExpectedActualMatrixWeakRowGivesItsScalarOverlaps := by
  intro O hO f P i hf hP hweak c
  let ν : Measure E4 := volume.restrict O
  apply (the_actual_local_tests_are_the_same_whole_supported_tests O hO i _ _).mp
  intro φ hφ hcs hsupp
  let dφ := fun x : E4 => fderiv ℝ φ x (S4StereographicMetric.basis i)
  have hdφ : Continuous dφ :=
    (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
  obtain ⟨hl, hr, hEq⟩ := hweak φ hφ hcs hsupp
  change Integrable (fun x => ‖dφ x • f x‖) ν at hr
  change (∫ x, φ x • P x ∂ν) = -(∫ x, dφ x • f x ∂ν) at hEq
  have hl' : Integrable (fun x => φ x • P x) ν :=
    (integrable_norm_iff (hφ.continuous.aestronglyMeasurable.smul hP)).mp hl
  have hr' : Integrable (fun x => dφ x • f x) ν :=
    (integrable_norm_iff (hdφ.aestronglyMeasurable.smul hf)).mp hr
  have hMap := congrArg (readCLM c) hEq
  rw [map_neg, ← (readCLM c).integral_comp_comm hl',
    ← (readCLM c).integral_comp_comm hr'] at hMap
  have hLmap := (readCLM c).integrable_comp hl'
  have hRmap := (readCLM c).integrable_comp hr'
  simp only [map_smul, readCLM_apply, smul_eq_mul] at hLmap hRmap hMap
  simpa only [mul_comm, dφ, OriginalPhysicalCoulombHasItsSameLocalW16.coordinateDerivative]
    using And.intro hLmap (And.intro hRmap hMap)


private theorem norm_readCLM_le_one (c : MatrixSlot) : (readCLM c).opNorm ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro A
  rw [readCLM_apply, one_mul]
  have hEntry : ‖A c.1 c.2.1‖ ≤ ‖A‖ :=
    (norm_le_pi_norm (A c.1) c.2.1).trans (norm_le_pi_norm A c.1)
  by_cases hc : c.2.2 = 0
  · simpa only [slotRead, hc, ite_true, Real.norm_eq_abs] using
      (Complex.abs_re_le_norm (A c.1 c.2.1)).trans hEntry
  · simpa only [slotRead, hc, ite_false, Real.norm_eq_abs] using
      (Complex.abs_im_le_norm (A c.1 c.2.1)).trans hEntry

theorem the_actual_matrix_slots_are_bounded_linear_reads :
    ExpectedActualMatrixSlotsAreBoundedLinearReads := by
  exact ⟨1, zero_lt_one, fun c => ⟨readCLM c, readCLM_apply c, norm_readCLM_le_one c⟩⟩

theorem the_actual_matrix_slots_reassemble_their_original_value :
    ExpectedActualMatrixSlotsReassembleTheirOriginalValue := by
  constructor
  · intro A
    ext i j; simp [rebuild, slotRead]
  · rintro z ⟨i, j, k⟩
    fin_cases k <;> simp [rebuild, slotRead]

theorem the_same_actual_relative_gauge_is_its_ordered_matrix_overlap_jet :
    ExpectedActualRelativeGaugeIsItsOrderedMatrixOverlapJet := by
  intro O h a b J K hJet
  exact hJet



theorem the_actual_compact_overlap_has_its_common_supported_cutoff :
    ExpectedActualCompactOverlapHasItsCommonSupportedCutoff := by
  intro K O hK hO hKO
  obtain ⟨V, hV, hKV, hVO, hcV⟩ := exists_open_between_and_isCompact_closure hK hO hKO
  obtain ⟨U, hU, hVU, hUO, hcU⟩ := exists_open_between_and_isCompact_closure hcV hO hVO
  obtain ⟨χ, hχ, _, hSupport, hOne⟩ :=
    exists_contDiff_support_eq_eq_one_iff (n := (⊤ : ℕ∞)) hU isClosed_closure hVU
  have hTsupport : tsupport χ = closure U := by
    rw [tsupport, hSupport]
  have hχc : HasCompactSupport χ := by
    change IsCompact (tsupport χ)
    rwa [hTsupport]
  exact ⟨χ, V, hV, hKV, subset_closure.trans hVO, hχ, hχc,
    hTsupport ▸ hUO, fun x hx => (hOne x).mp (subset_closure hx)⟩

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

private theorem rebuildBCF_rep {K : Set E4} [CompactSpace K]
    (f : E4 → Matrix2) (w : MatrixSlot → (K →ᵇ ℝ))
    (h : ∀ c : MatrixSlot, ∀ᵐ x ∂(volume : Measure E4).restrict K,
      ∀ hx : x ∈ K, w c ⟨x,hx⟩ = slotRead c (f x)) :
    MatrixRep K f (rebuildBCF w) := by
  unfold MatrixRep
  filter_upwards [Filter.eventually_all.mpr h] with x hx
  intro hxK
  change rebuild (fun c => w c ⟨x,hxK⟩) = f x
  have hRead : (fun c => w c ⟨x,hxK⟩) = fun c => slotRead c (f x) :=
    funext fun c => hx c hxK
  rw [hRead]
  exact the_actual_matrix_slots_reassemble_their_original_value.1 (f x)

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

private theorem slot_memLp_norm_bound {ν : Measure E4} {f : E4 → Matrix2}
    (hf : MemLp f 6 ν) (c : MatrixSlot) :
    MemLp (fun x => slotRead c (f x)) 6 ν ∧
    (eLpNorm (fun x => slotRead c (f x)) 6 ν).toReal ≤ (eLpNorm f 6 ν).toReal := by
  have hMeas : AEStronglyMeasurable (fun x => slotRead c (f x)) ν := by
    simpa only [Function.comp_apply, readCLM_apply] using
      (readCLM c).continuous.comp_aestronglyMeasurable hf.aestronglyMeasurable
  have hNorm : ∀ x, ‖slotRead c (f x)‖ ≤ ‖f x‖ := by
    intro x
    rw [← readCLM_apply]
    calc
      ‖readCLM c (f x)‖ ≤ (readCLM c).opNorm * ‖f x‖ := (readCLM c).le_opNorm (f x)
      _ ≤ 1 * ‖f x‖ := mul_le_mul_of_nonneg_right (norm_readCLM_le_one c) (norm_nonneg _)
      _ = ‖f x‖ := one_mul _
  have hLp : eLpNorm (fun x => slotRead c (f x)) 6 ν ≤ eLpNorm f 6 ν := by
    simpa only [ENNReal.ofReal_one, one_mul] using
      (eLpNorm_le_mul_eLpNorm_of_ae_le_mul (f := fun x => slotRead c (f x))
        (g := f) (c := 1) hMeas (Eventually.of_forall fun x => by
          simpa only [one_mul] using hNorm x) 6)
  exact ⟨hLp.trans_lt hf.eLpNorm_lt_top,
    ENNReal.toReal_mono hf.eLpNorm_ne_top hLp⟩

theorem the_same_actual_matrix_overlap_jets_have_one_uniform_subsequence :
    ExpectedActualMatrixOverlapJetsHaveOneUniformSubsequence.{u} := by
  classical
  intro ι _ K O hK hO hKO f P Q M ν hM hJet hf hP hQ
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  obtain ⟨χ, W, _, hKW, _, hχ, hχc, hχO, hχ1⟩ :=
    the_actual_compact_overlap_has_its_common_supported_cutoff K O hK hO hKO
  obtain ⟨C, _, extract⟩ :=
    FourCoordinateLocalWeakL6FiniteHolderExtraction.original_local_w16_finite_collection_common_holder_subsequence
      O hO χ hχ hχc hχO
  let A := ι × Option (Fin 4) × MatrixSlot
  let e : A ≃ Fin (Fintype.card A) := Fintype.equivFin A
  let val (n : ℕ) (a : ι) : Option (Fin 4) → E4 → Matrix2
    | none => f n a
    | some i => P n a i
  let jet (n : ℕ) (a : ι) (j : Fin 4) : Option (Fin 4) → E4 → Matrix2
    | none => P n a j
    | some i => Q n a j i
  let F (n : ℕ) (a : A) (x : E4) := slotRead a.2.2 (val n a.1 a.2.1 x)
  let G (n : ℕ) (a : A) (j : Fin 4) (x : E4) := slotRead a.2.2 (jet n a.1 j a.2.1 x)
  have hMatrix (n : ℕ) (a : ι) (b : Option (Fin 4)) (j : Fin 4) :
      MemLp (val n a b) 6 ν ∧ MemLp (jet n a j b) 6 ν ∧
      overlapWeakDerivative O (val n a b) (jet n a j b) j ∧
      (eLpNorm (val n a b) 6 ν).toReal ≤ M ∧ (eLpNorm (jet n a j b) 6 ν).toReal ≤ M := by
    have h := hJet n a
    cases b with
    | none => exact ⟨h.1, (h.2.1 j).1, (h.2.1 j).2, hf n a, hP n a j⟩
    | some i => exact ⟨(h.2.1 i).1, (h.2.2 j i).1, (h.2.2 j i).2, hP n a i, hQ n a j i⟩
  have hScalar (n : ℕ) (a : A) (j : Fin 4) :
      MemLp (F n a) 6 ν ∧ MemLp (G n a j) 6 ν ∧ WholeWeakRow O j (F n a) (G n a j) ∧
      (eLpNorm (F n a) 6 ν).toReal ≤ M ∧ (eLpNorm (G n a j) 6 ν).toReal ≤ M := by
    obtain ⟨hv, hg, hw, hvb, hgb⟩ := hMatrix n a.1 a.2.1 j
    have hfS := slot_memLp_norm_bound hv a.2.2
    have hgS := slot_memLp_norm_bound hg a.2.2
    exact ⟨hfS.1, hgS.1, the_actual_matrix_weak_row_gives_its_scalar_overlaps O hO
      (val n a.1 a.2.1) (jet n a.1 j a.2.1) j hv.aestronglyMeasurable hg.aestronglyMeasurable
      hw a.2.2, hfS.2.trans hvb, hgS.2.trans hgb⟩
  have hBudget (n : ℕ) (a : A) :
      (eLpNorm (F n a) 6 ν).toReal + ∑ j : Fin 4, (eLpNorm (G n a j) 6 ν).toReal ≤ 5 * M := by
    have hsum := Finset.sum_le_sum (fun j (_ : j ∈ (Finset.univ : Finset (Fin 4))) =>
      (hScalar n a j).2.2.2.2)
    have h4 : (∑ _j : Fin 4, M) = 4 * M := by simp
    rw [h4] at hsum
    linarith [(hScalar n a 0).2.2.2.1]
  obtain ⟨w, s, l, hs, hRep, _, _, hLimit, _, _, hHolder⟩ :=
    extract K hK (fun x hx => hχ1 x (hKW hx)) (Fintype.card A)
      (fun n k => F n (e.symm k)) (fun n k j => G n (e.symm k) j) (5 * M)
      (mul_nonneg (by norm_num) hM)
      (fun n k => (hScalar n (e.symm k) 0).1)
      (fun n k j => ⟨(hScalar n (e.symm k) j).2.1, (hScalar n (e.symm k) j).2.2.1⟩)
      (fun n k => hBudget n (e.symm k))
  let wM (n : ℕ) (a : ι) (b : Option (Fin 4)) :=
    rebuildBCF (fun c => w n (e (a,b,c)))
  let lM (a : ι) (b : Option (Fin 4)) := rebuildBCF (fun c => l (e (a,b,c)))
  have hRepM (n : ℕ) (a : ι) (b : Option (Fin 4)) : MatrixRep K (val n a b) (wM n a b) := by
    apply rebuildBCF_rep
    intro c
    simpa only [F, Equiv.symm_apply_apply] using hRep n (e (a,b,c))
  have hLimitM (a : ι) (b : Option (Fin 4)) :
      Tendsto (fun n => wM (s n) a b) atTop (𝓝 (lM a b)) :=
    tendsto_rebuildBCF _ _ (fun c => hLimit (e (a,b,c)))
  refine ⟨fun n a => wM n a none, fun n a i => wM n a (some i), s, fun a => lM a none,
    fun a i => lM a (some i), hs, fun n a => hRepM n a none, fun n a i => hRepM n a (some i),
    fun a => hLimitM a none, fun a i => hLimitM a (some i), ?_⟩
  intro β ε hβ hβ' hε
  have hε2 : 0 < ε / 2 := by positivity
  filter_upwards [hHolder β (ε / 2) hβ hβ' hε2] with n hn a x y
  have hR : 0 ≤ (ε / 2) * dist x y ^ β := mul_nonneg hε2.le (Real.rpow_nonneg dist_nonneg _)
  convert matrix_norm_le_of_slots
    ((wM (s n) a none x - lM a none x) - (wM (s n) a none y - lM a none y)) _ hR ?_ using 1
  · ring
  · intro c
    rw [← readCLM_apply]
    simp only [map_sub, readCLM_apply, wM, lM, slot_rebuildBCF]
    exact hn (e (a,none,c)) x y



private theorem onAmbient_of_mem {K : Set E4} (g : K →ᵇ Matrix2) {x : E4} (hx : x ∈ K) :
    onAmbient g x = g ⟨x,hx⟩ := by
  classical
  simp [onAmbient, hx]

theorem the_actual_window_matrix_representatives_restrict_to_the_same_values :
    ExpectedActualWindowMatrixRepresentativesRestrictToTheSameValues := by
  intro K U f g hK hUK hRep
  constructor
  · apply ae_mono (Measure.restrict_mono hUK le_rfl)
    filter_upwards [hRep, ae_restrict_mem₀ hK] with x hx hxK
    exact (onAmbient_of_mem g hxK).trans (hx hxK)
  · apply ContinuousOn.mono _ hUK
    rw [continuousOn_iff_continuous_domRestrict]
    exact g.continuous.congr fun x => (onAmbient_of_mem g x.property).symm

theorem the_actual_open_overlap_matrix_values_are_determined_by_their_ae_values :
    ExpectedActualOpenOverlapMatrixValuesAreDeterminedByTheirAEValues := by
  intro U f g hU hf hg h
  exact Measure.eqOn_open_of_ae_eq h hU hf hg

private theorem isClosed_SU2 : IsClosed (Matrix.specialUnitaryGroup (Fin 2) ℂ : Set Matrix2) := by
  have hd : Continuous (Matrix.det : Matrix2 → ℂ) := by
    rw [show (Matrix.det : Matrix2 → ℂ) =
      (fun A : Matrix2 => A 0 0 * A 1 1 - A 0 1 * A 1 0) from funext Matrix.det_fin_two]
    fun_prop
  rw [show (Matrix.specialUnitaryGroup (Fin 2) ℂ : Set Matrix2) =
    (unitary Matrix2 : Set Matrix2) ∩ Matrix.det ⁻¹' ({1} : Set ℂ) from by
      ext A
      exact Matrix.mem_specialUnitaryGroup_iff]
  exact isClosed_unitary.inter (isClosed_singleton.preimage hd)

private theorem mem_closed_on_open_of_ae {O : Set E4} (hO : IsOpen O)
    {f : E4 → Matrix2} (hf : ContinuousOn f O) {S : Set Matrix2} (hS : IsClosed S)
    (h : ∀ᵐ x ∂(volume : Measure E4).restrict O, f x ∈ S) :
    ∀ x ∈ O, f x ∈ S := by
  let B : Set E4 := O ∩ f ⁻¹' Sᶜ
  have hB : IsOpen B := by
    refine isOpen_iff_mem_nhds.mpr fun x hx => inter_mem (hO.mem_nhds hx.1) ?_
    exact hf.continuousAt (hO.mem_nhds hx.1) (hS.isOpen_compl.mem_nhds hx.2)
  have hNull : (volume : Measure E4) B = 0 := by
    have hh := ae_imp_of_ae_restrict h
    simp only [ae_iff, Classical.not_imp] at hh
    change (volume : Measure E4) {x | x ∈ O ∧ f x ∉ S} = 0
    exact hh
  have hEmpty := hB.eq_empty_of_measure_zero hNull
  intro x hx
  by_contra hn
  have : x ∈ B := ⟨hx, hn⟩
  simp [hEmpty] at this

private theorem ae_eq_comp_on {U V : Set E4} {T : E4 → E4} (hV : MeasurableSet V)
    (hT : MeasurePreserving T volume volume) (hUV : MapsTo T U V) {f g : E4 → Matrix2}
    (h : f =ᵐ[(volume : Measure E4).restrict V] g) :
    (fun x => f (T x)) =ᵐ[(volume : Measure E4).restrict U] (fun x => g (T x)) :=
  ae_mono (Measure.restrict_mono hUV le_rfl) ((hT.restrict_preimage hV).quasiMeasurePreserving.ae_eq_comp h)

theorem the_same_actual_continuous_overlap_transfers_its_literal_stage_laws :
    ExpectedActualContinuousOverlapTransfersItsLiteralStageLaws.{u, v} := by
  intro I Γ _ _ _ O hO hMove hCont hVol h h' k k' hStage hH hK
  have hHr (i j : I) {U : Set E4} (hU : U ⊆ O i ∩ O j) :
      h' i j =ᵐ[(volume : Measure E4).restrict U] h i j :=
    ae_mono (Measure.restrict_mono hU le_rfl) (hH i j).2
  have hKr (g : Γ) (i : I) {U : Set E4} (hU : U ⊆ O i) :
      k' g i =ᵐ[(volume : Measure E4).restrict U] k g i :=
    ae_mono (Measure.restrict_mono hU le_rfl) (hK g i).2
  have hi' (i : I) : O i ⊆ O i ∩ O i := fun _ hx => ⟨hx, hx⟩
  have hMaps (g : Γ) (i j : I) :
      MapsTo (g • ·) (O i ∩ O j) (O (g • i) ∩ O (g • j)) :=
    fun x hx => ⟨hMove g i x hx.1, hMove g j x hx.2⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j x hi hj
    apply mem_closed_on_open_of_ae ((hO i).inter (hO j)) (hH i j).1 isClosed_SU2 _ x ⟨hi, hj⟩
    filter_upwards [(hH i j).2, ae_restrict_mem ((hO i).inter (hO j)).measurableSet] with y hy hyO
    rw [hy]
    exact hStage.1 i j y hyO.1 hyO.2
  · intro g i x hi
    apply mem_closed_on_open_of_ae (hO i) (hK g i).1 isClosed_SU2 _ x hi
    filter_upwards [(hK g i).2, ae_restrict_mem (hO i).measurableSet] with y hy hyO
    rw [hy]
    exact hStage.2.1 g i y hyO
  · intro i x hi
    apply Measure.eqOn_open_of_ae_eq (μ := (volume : Measure E4)) _ (hO i) ((hH i i).1.mono (hi' i)) continuousOn_const hi
    filter_upwards [hHr i i (hi' i), ae_restrict_mem (hO i).measurableSet] with y hy hyO
    exact hy.trans (hStage.2.2.1 i y hyO)
  · intro i j l x hi hj hl
    let U := (O i ∩ O j) ∩ O l
    have hU : IsOpen U := ((hO i).inter (hO j)).inter (hO l)
    have hij : U ⊆ O i ∩ O j := inter_subset_left
    have hjl : U ⊆ O j ∩ O l := fun _ hy => ⟨hy.1.2, hy.2⟩
    have hil : U ⊆ O i ∩ O l := fun _ hy => ⟨hy.1.1, hy.2⟩
    apply Measure.eqOn_open_of_ae_eq (μ := (volume : Measure E4)) _ hU (((hH i j).1.mono hij).mul ((hH j l).1.mono hjl))
      ((hH i l).1.mono hil) (show x ∈ U from ⟨⟨hi, hj⟩, hl⟩)
    filter_upwards [hHr i j hij, hHr j l hjl, hHr i l hil, ae_restrict_mem hU.measurableSet]
      with y hyij hyjl hyil hy
    change h' i j y * h' j l y = h' i l y
    rw [hyij, hyjl, hyil]
    exact hStage.2.2.2.1 i j l y hy.1.1 hy.1.2 hy.2
  · intro i x hi
    apply Measure.eqOn_open_of_ae_eq (μ := (volume : Measure E4)) _ (hO i) (hK 1 i).1 continuousOn_const hi
    filter_upwards [(hK 1 i).2, ae_restrict_mem (hO i).measurableSet] with y hy hyO
    exact hy.trans (hStage.2.2.2.2.1 i y hyO)
  · intro g d i x hi
    have hShift : MapsTo (d • ·) (O i) (O (d • i)) := fun y hy => hMove d i y hy
    have hc := (hK g (d • i)).1.comp (hCont d).continuousOn hShift
    have hae := ae_eq_comp_on (hO (d • i)).measurableSet (hVol d) hShift (hK g (d • i)).2
    apply Measure.eqOn_open_of_ae_eq (μ := (volume : Measure E4)) _ (hO i) (hK (g * d) i).1 (hc.mul (hK d i).1) hi
    filter_upwards [(hK (g * d) i).2, hae, (hK d i).2, ae_restrict_mem (hO i).measurableSet]
      with y hgd hgi hdi hy
    change k' (g * d) i y = k' g (d • i) (d • y) * k' d i y
    change k' g (d • i) (d • y) = k g (d • i) (d • y) at hgi
    rw [hgd, hgi, hdi]
    exact hStage.2.2.2.2.2.1 g d i y hy
  · intro g i j x hi hj
    let U := O i ∩ O j
    have hU : IsOpen U := (hO i).inter (hO j)
    have hc := (hH (g • i) (g • j)).1.comp (hCont g).continuousOn (hMaps g i j)
    have hae := ae_eq_comp_on ((hO (g • i)).inter (hO (g • j))).measurableSet
      (hVol g) (hMaps g i j) (hH (g • i) (g • j)).2
    apply Measure.eqOn_open_of_ae_eq (μ := (volume : Measure E4)) _ hU
      (((hK g i).1.mono inter_subset_left).mul (hH i j).1)
      (hc.mul ((hK g j).1.mono inter_subset_right)) (show x ∈ U from ⟨hi, hj⟩)
    filter_upwards [hKr g i (U := U) inter_subset_left, (hH i j).2, hae,
      hKr g j (U := U) inter_subset_right, ae_restrict_mem hU.measurableSet]
      with y hyi hyij hyg hyj hy
    change k' g i y * h' i j y = h' (g • i) (g • j) (g • y) * k' g j y
    change h' (g • i) (g • j) (g • y) = h (g • i) (g • j) (g • y) at hyg
    rw [hyi, hyij, hyg, hyj]
    exact hStage.2.2.2.2.2.2 g i j y hy.1 hy.2



private theorem onAmbient_stronglyMeasurable {K : Set E4} (hK : MeasurableSet K)
    (g : K →ᵇ Matrix2) : StronglyMeasurable (onAmbient g) := by
  classical
  let i : K → E4 := Subtype.val
  have hEmb : MeasurableEmbedding i := MeasurableEmbedding.subtype_coe hK
  have hMeas : StronglyMeasurable (Function.extend i g (fun _ => (0 : Matrix2))) :=
    hEmb.stronglyMeasurable_extend g.continuous.stronglyMeasurable stronglyMeasurable_const
  have heq : onAmbient g = Function.extend i g (fun _ => (0 : Matrix2)) := by
    funext x
    by_cases hx : x ∈ K
    · rw [onAmbient_of_mem g hx]
      exact (hEmb.injective.extend_apply g (fun _ => 0) ⟨x,hx⟩).symm
    · rw [Function.extend_apply' _ _ _ (by rintro ⟨y, rfl⟩; exact hx y.property)]
      simp [onAmbient, hx]
  rwa [heq]

private theorem memLp_onAmbient {K : Set E4} (hK : IsCompact K) (g : K →ᵇ Matrix2) :
    MemLp (onAmbient g) 6 ((volume : Measure E4).restrict K) := by
  let : IsFiniteMeasure ((volume : Measure E4).restrict K) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact hK.measure_lt_top⟩
  apply MemLp.of_bound (onAmbient_stronglyMeasurable hK.isClosed.measurableSet g).aestronglyMeasurable ‖g‖
  filter_upwards [ae_restrict_mem hK.isClosed.measurableSet] with x hx
  rw [onAmbient_of_mem g hx]
  exact g.norm_coe_le_norm ⟨x,hx⟩

theorem the_same_actual_uniform_overlap_values_converge_in_their_local_l6 :
    ExpectedActualUniformOverlapValuesConvergeInTheirLocalL6 := by
  intro K hK f w l hRep hlim
  let ν : Measure E4 := volume.restrict K
  have hKmeas := hK.isClosed.measurableSet
  have hAE (n : ℕ) : onAmbient (w n) =ᵐ[ν] f n :=
    (the_actual_window_matrix_representatives_restrict_to_the_same_values
      K K (f n) (w n) hKmeas.nullMeasurableSet Subset.rfl (hRep n)).1
  have hf (n : ℕ) : MemLp (f n) 6 ν := (memLp_onAmbient hK (w n)).ae_eq (hAE n)
  have hl : MemLp (onAmbient l) 6 ν := memLp_onAmbient hK l
  refine ⟨hf, hl, ?_⟩
  let B : ℝ≥0∞ := ν univ ^ ((6 : ℝ≥0∞).toReal)⁻¹
  have hν : ν univ ≠ ⊤ := by
    dsimp [ν]
    rw [Measure.restrict_apply_univ]
    exact hK.measure_lt_top.ne
  have hB : B ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by positivity) hν
  have hBound (n : ℕ) :
      eLpNorm (fun x => f n x - onAmbient l x) 6 ν ≤ B * ENNReal.ofReal ‖w n - l‖ := by
    apply eLpNorm_le_of_ae_bound ((hf n).sub hl).aestronglyMeasurable
    filter_upwards [hAE n, ae_restrict_mem hKmeas] with x hx hxK
    change ‖f n x - onAmbient l x‖ ≤ ‖w n - l‖
    rw [← hx, onAmbient_of_mem (w n) hxK, onAmbient_of_mem l hxK]
    exact (w n - l).norm_coe_le_norm ⟨x,hxK⟩
  have hw : Tendsto (fun n => ‖w n - l‖) atTop (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.mp hlim
  have hUpper : Tendsto (fun n => B * ENNReal.ofReal ‖w n - l‖) atTop (𝓝 0) := by
    simpa using (ENNReal.Tendsto.const_mul (ENNReal.tendsto_ofReal hw) (Or.inr hB))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hUpper (fun _ => zero_le) hBound

private theorem bcf_tendsto_apply {K : Set E4} {F : Type*} [PseudoMetricSpace F]
    {w : ℕ → (K →ᵇ F)} {l : K →ᵇ F} (h : Tendsto w atTop (𝓝 l)) (x : K) :
    Tendsto (fun n => w n x) atTop (𝓝 (l x)) :=
  ((BoundedContinuousFunction.lipschitz_eval_const x).continuous.continuousAt.tendsto).comp h

private theorem continuous_matrixRead :
    Continuous (OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature.matrixRead : V → Matrix2) := by
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  let C := KnotHolonomy.FullContracts20261013.ASDAdjoint.AdjointFiber.endInclusion
    (EuclideanSpace ℂ (Fin 2))
  exact (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℂ) i).comp
    (C.continuous.clm_apply
      (continuous_const : Continuous (fun _ : V => EuclideanSpace.basisFun (Fin 2) ℂ j)))

theorem the_same_actual_relative_first_row_keeps_its_limiting_coulomb_relation :
    ExpectedActualRelativeFirstRowKeepsTheLimitingCoulombRelation := by
  intro K h D a b hLim DLim aLim bLim hh hD hab hEq i x
  have hhx := bcf_tendsto_apply hh x
  have ha := continuous_matrixRead.continuousAt.tendsto.comp (bcf_tendsto_apply (hab i).1 x)
  have hb := continuous_matrixRead.continuousAt.tendsto.comp (bcf_tendsto_apply (hab i).2 x)
  exact tendsto_nhds_unique_of_forall (bcf_tendsto_apply (hD i) x)
    ((hhx.mul hb).sub (ha.mul hhx)) (fun n => hEq n i x)

theorem the_same_actual_finite_coulomb_overlap_keeps_its_limit_cocycle :
    ExpectedActualFiniteCoulombOverlapKeepsItsSameLimitCocycle.{u, v} := by
  intro I _ Γ _ _ _ _ Ω K O hΩ hK hO hKO hMove hCont hVol f P Q M ν hM hStage hJet hf hP hQ
  obtain ⟨h, D, s, l, L, hs, hRep, hDRep, hh, hD, _⟩ :=
    the_same_actual_matrix_overlap_jets_have_one_uniform_subsequence
      (I × I ⊕ Γ × I) K O hK hO hKO f P Q M hM hJet hf hP hQ
  have hKmeas := hK.isClosed.measurableSet.nullMeasurableSet (μ := (volume : Measure E4))
  have hWindow (n : ℕ) (a : I × I ⊕ Γ × I) (U : Set E4) (hUK : U ⊆ K) :
      ContinuousOn (onAmbient (h n a)) U ∧
        onAmbient (h n a) =ᵐ[(volume : Measure E4).restrict U] f n a :=
    (the_actual_window_matrix_representatives_restrict_to_the_same_values
      K U (f n a) (h n a) hKmeas hUK (hRep n a)).symm
  have hLaws (n : ℕ) :
      literalOverlapLaws Ω (fun i j => onAmbient (h n (Sum.inl (i,j))))
        (fun g i => onAmbient (h n (Sum.inr (g,i)))) :=
    the_same_actual_continuous_overlap_transfers_its_literal_stage_laws
      I Γ Ω (fun i => (hΩ i).1) hMove hCont hVol
      (fun i j => f n (Sum.inl (i,j))) (fun i j => onAmbient (h n (Sum.inl (i,j))))
      (fun g i => f n (Sum.inr (g,i))) (fun g i => onAmbient (h n (Sum.inr (g,i))))
      (hStage n)
      (fun i j => hWindow n (Sum.inl (i,j)) (Ω i ∩ Ω j) (inter_subset_left.trans (hΩ i).2))
      (fun g i => hWindow n (Sum.inr (g,i)) (Ω i) (hΩ i).2)
  have hPoint (a : I × I ⊕ Γ × I) (x : E4) (hxK : x ∈ K) :
      Tendsto (fun n => onAmbient (h (s n) a) x) atTop (𝓝 (onAmbient (l a) x)) := by
    simpa only [onAmbient_of_mem _ hxK] using bcf_tendsto_apply (hh a) ⟨x,hxK⟩
  refine ⟨h, D, s, l, L, hs, hRep, hDRep, hh, hD, hLaws, ?_⟩
  exact SameFundamentalCyclicCocycleLimit.same_fundamental_matrix_limit_preserves_cocycle_and_deck_laws
    E4 I Γ Ω
    (fun n i j => onAmbient (h (s n) (Sum.inl (i,j))))
    (fun n g i => onAmbient (h (s n) (Sum.inr (g,i))))
    (fun i j => onAmbient (l (Sum.inl (i,j))))
    (fun g i => onAmbient (l (Sum.inr (g,i))))
    hMove
    (fun i j x hi _ => hPoint (Sum.inl (i,j)) x ((hΩ i).2 hi))
    (fun g i x hi => hPoint (Sum.inr (g,i)) x ((hΩ i).2 hi))
    (fun n => hLaws (s n))


end KnotHolonomy.ProofExecution20261113.OriginalRelativeCoulombOverlapKeepsItsActualLimit
