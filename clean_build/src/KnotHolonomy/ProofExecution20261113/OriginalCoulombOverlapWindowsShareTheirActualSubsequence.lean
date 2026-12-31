import KnotHolonomy.ProofExecution20261113.OriginalRelativeCoulombOverlapKeepsItsActualLimit
import KnotHolonomy.ProofExecution20261113.OriginalAffineCoulombChartsHaveTheirCommonPullbackOverlap

noncomputable section
open Set Filter MeasureTheory Matrix
open scoped _root_.Topology ENNReal ContDiff BigOperators BoundedContinuousFunction Matrix Matrix.Norms.Elementwise
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option maxHeartbeats 16000000

namespace KnotHolonomy.ProofExecution20261113.OriginalCoulombOverlapWindowsShareTheirActualSubsequence

universe u

open KnotHolonomy.Analysis.SU2AngularConnection (Matrix2)
open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (E4)
open OriginalRelativeCoulombOverlapKeepsItsActualLimit (MatrixRep MatrixOverlapJet onAmbient)

structure OverlapWindowLimit (K : Set E4) where
  rep : ℕ → (K →ᵇ Matrix2)
  firstRep : ℕ → Fin 4 → (K →ᵇ Matrix2)
  value : K →ᵇ Matrix2
  firstValue : Fin 4 → (K →ᵇ Matrix2)

def OverlapWindowLimitOf {K : Set E4} (h : ℕ → E4 → Matrix2)
    (D : ℕ → Fin 4 → E4 → Matrix2) (L : OverlapWindowLimit K) : Prop :=
  let ν : Measure E4 := volume.restrict K
  (∀ n, MatrixRep K (h n) (L.rep n)) ∧
  (∀ n i, MatrixRep K (D n i) (L.firstRep n i)) ∧
  Tendsto L.rep atTop (𝓝 L.value) ∧
  (∀ i, Tendsto (fun n => L.firstRep n i) atTop (𝓝 (L.firstValue i))) ∧
  (∀ (β ε : ℝ), 0 < β → β < (1 / 3 : ℝ) → 0 < ε →
    ∀ᶠ n in atTop, ∀ x y : K,
      ‖(L.rep n x - L.value x) - (L.rep n y - L.value y)‖ ≤ ε * (dist x y) ^ β) ∧
  (∀ n, MemLp (h n) 6 ν) ∧
  (∀ n i, MemLp (D n i) 6 ν) ∧
  MemLp (onAmbient L.value) 6 ν ∧
  (∀ i, MemLp (onAmbient (L.firstValue i)) 6 ν) ∧
  Tendsto (fun n => eLpNorm (fun x => h n x - onAmbient L.value x) 6 ν) atTop (𝓝 0) ∧
  ∀ i, Tendsto (fun n => eLpNorm (fun x => D n i x - onAmbient (L.firstValue i) x) 6 ν)
    atTop (𝓝 0)

def ExpectedActualOverlapJetsHaveOneSubsequenceOnTheirSeparateWindows : Prop :=
  ∀ (I : Type u) [Fintype I] (K O : I → Set E4),
    (∀ i, IsCompact (K i) ∧ IsOpen (O i) ∧ K i ⊆ O i) →
    ∀ (h : I → ℕ → E4 → Matrix2)
      (D : I → ℕ → Fin 4 → E4 → Matrix2) (Q : I → ℕ → Fin 4 → Fin 4 → E4 → Matrix2)
      (M : ℝ),
    0 ≤ M →
    (∀ i n, MatrixOverlapJet (O i) (h i n) (D i n) (Q i n)) →
    (∀ i n, (eLpNorm (h i n) 6 ((volume : Measure E4).restrict (O i))).toReal ≤ M) →
    (∀ i n j, (eLpNorm (D i n j) 6 ((volume : Measure E4).restrict (O i))).toReal ≤ M) →
    (∀ i n j k, (eLpNorm (Q i n j k) 6 ((volume : Measure E4).restrict (O i))).toReal ≤ M) →
    ∀ (s : ℕ → ℕ), StrictMono s →
    ∃ (r : ℕ → ℕ) (L : (i : I) → OverlapWindowLimit (K i)), StrictMono r ∧
      ∀ i, OverlapWindowLimitOf (h i ∘ s ∘ r) (D i ∘ s ∘ r) (L i)

def ExpectedActualOverlapWindowLimitsAgreeOnTheirCommonOpenPart : Prop :=
  ∀ (K K' U : Set E4), IsCompact K → IsCompact K' → IsOpen U → U ⊆ K → U ⊆ K' →
    ∀ (h : ℕ → E4 → Matrix2) (D : ℕ → Fin 4 → E4 → Matrix2)
      (L : OverlapWindowLimit K) (L' : OverlapWindowLimit K'),
    OverlapWindowLimitOf h D L → OverlapWindowLimitOf h D L' →
      EqOn (onAmbient L.value) (onAmbient L'.value) U ∧
      ∀ i, EqOn (onAmbient (L.firstValue i)) (onAmbient (L'.firstValue i)) U

def ExpectedActualOverlapWindowLimitKeepsItsSameSpecialUnitaryValues : Prop :=
  ∀ (K U : Set E4), IsCompact K → IsOpen U → U ⊆ K →
    ∀ (h : ℕ → E4 → Matrix2) (D : ℕ → Fin 4 → E4 → Matrix2) (L : OverlapWindowLimit K),
    OverlapWindowLimitOf h D L →
    (∀ n x, x ∈ U → h n x ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) →
    ∀ x ∈ U, onAmbient L.value x ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ

def ExpectedActualOverlapWindowLimitsKeepTheirSameAffineTripleLaw : Prop :=
  ∀ (K₁ K₂ K₃ U : Set E4) (z : E4) (a : ℝ),
    let T := fun x : E4 => z + a • x
    IsCompact K₁ → IsCompact K₂ → IsCompact K₃ → IsOpen U → 0 < a →
    U ⊆ K₁ → T '' U ⊆ K₂ → U ⊆ K₃ →
    ∀ (h₁ h₂ h₃ : ℕ → E4 → Matrix2) (D₁ D₂ D₃ : ℕ → Fin 4 → E4 → Matrix2)
      (L₁ : OverlapWindowLimit K₁) (L₂ : OverlapWindowLimit K₂) (L₃ : OverlapWindowLimit K₃),
    OverlapWindowLimitOf h₁ D₁ L₁ →
    OverlapWindowLimitOf h₂ D₂ L₂ →
    OverlapWindowLimitOf h₃ D₃ L₃ →
    (∀ n x, x ∈ U → h₁ n x * h₂ n (T x) = h₃ n x) →
    (∀ n x, x ∈ U →
      onAmbient (L₁.rep n) x * onAmbient (L₂.rep n) (T x) = onAmbient (L₃.rep n) x) ∧
    ∀ x ∈ U,
      onAmbient L₁.value x * onAmbient L₂.value (T x) = onAmbient L₃.value x


open OriginalRelativeCoulombOverlapKeepsItsActualLimit
  (the_same_actual_matrix_overlap_jets_have_one_uniform_subsequence
   the_same_actual_uniform_overlap_values_converge_in_their_local_l6
   the_actual_window_matrix_representatives_restrict_to_the_same_values
   the_actual_open_overlap_matrix_values_are_determined_by_their_ae_values)
open OriginalAffineCoulombChartsHaveTheirCommonPullbackOverlap
  (the_actual_affine_overlap_measure_has_its_fourth_power_factor)

private theorem overlapWindowLimit_subsequence {K : Set E4}
    {h : ℕ → E4 → Matrix2} {D : ℕ → Fin 4 → E4 → Matrix2}
    {L : OverlapWindowLimit K} {r : ℕ → ℕ}
    (hL : OverlapWindowLimitOf h D L) (hr : StrictMono r) :
    OverlapWindowLimitOf (h ∘ r) (D ∘ r) ⟨L.rep ∘ r, L.firstRep ∘ r, L.value, L.firstValue⟩ := by
  rcases hL with ⟨hRep, hFirstRep, hLim, hFirstLim, hHolder, hMem, hFirstMem, hValueMem,
    hFirstValueMem, hLp, hFirstLp⟩
  have hrTop := hr.tendsto_atTop
  exact ⟨fun n => hRep (r n), fun n i => hFirstRep (r n) i, hLim.comp hrTop,
    fun i => (hFirstLim i).comp hrTop,
    fun β ε hβ hβ' hε => hrTop.eventually (hHolder β ε hβ hβ' hε),
    fun n => hMem (r n), fun n i => hFirstMem (r n) i, hValueMem, hFirstValueMem,
    hLp.comp hrTop, fun i => (hFirstLp i).comp hrTop⟩

private theorem single_overlap_window_limit {K O : Set E4}
    (hK : IsCompact K) (hO : IsOpen O) (hKO : K ⊆ O)
    (h : ℕ → E4 → Matrix2) (D : ℕ → Fin 4 → E4 → Matrix2)
    (Q : ℕ → Fin 4 → Fin 4 → E4 → Matrix2) (M : ℝ) (hM : 0 ≤ M)
    (hJet : ∀ n, MatrixOverlapJet O (h n) (D n) (Q n))
    (hBound : ∀ n, (eLpNorm (h n) 6 ((volume : Measure E4).restrict O)).toReal ≤ M)
    (hFirstBound : ∀ n i, (eLpNorm (D n i) 6 ((volume : Measure E4).restrict O)).toReal ≤ M)
    (hSecondBound : ∀ n i j, (eLpNorm (Q n i j) 6 ((volume : Measure E4).restrict O)).toReal ≤ M) :
    ∃ (q : ℕ → ℕ) (L : OverlapWindowLimit K),
      StrictMono q ∧ OverlapWindowLimitOf (h ∘ q) (D ∘ q) L := by
  obtain ⟨rep, firstRep, q, value, firstValue, hq, hRep, hFirstRep, hLim, hFirstLim, hHolder⟩ :=
    the_same_actual_matrix_overlap_jets_have_one_uniform_subsequence.{0} Unit K O hK hO hKO
      (fun n _ => h n) (fun n _ => D n) (fun n _ => Q n) M hM
      (fun n _ => hJet n) (fun n _ => hBound n)
      (fun n _ i => hFirstBound n i) (fun n _ i j => hSecondBound n i j)
  let L : OverlapWindowLimit K :=
    ⟨fun n => rep (q n) (), fun n => firstRep (q n) (), value (), firstValue ()⟩
  obtain ⟨hMem, hValueMem, hLp⟩ :=
    the_same_actual_uniform_overlap_values_converge_in_their_local_l6 K hK (h ∘ q)
      L.rep L.value (fun n => hRep (q n) ()) (hLim ())
  have hFirstLp (i : Fin 4) :=
    the_same_actual_uniform_overlap_values_converge_in_their_local_l6 K hK (fun n => D (q n) i)
      (fun n => L.firstRep n i) (L.firstValue i) (fun n => hFirstRep (q n) () i) (hFirstLim () i)
  refine ⟨q, L, hq, fun n => hRep (q n) (), fun n i => hFirstRep (q n) () i,
    hLim (), hFirstLim (), ?_, hMem, fun n i => (hFirstLp i).1 n, hValueMem,
    fun i => (hFirstLp i).2.1, hLp, fun i => (hFirstLp i).2.2⟩
  intro β ε hβ hβ' hε
  filter_upwards [hHolder β ε hβ hβ' hε] with n hn x y
  exact hn () x y

theorem the_same_actual_overlap_jets_have_one_subsequence_on_their_separate_windows :
    ExpectedActualOverlapJetsHaveOneSubsequenceOnTheirSeparateWindows.{u} := by
  classical
  intro I _ K O hWindows h D Q M hM hJet hBound hFirstBound hSecondBound s hs
  have hFinite (J : Finset I) :
      ∃ r : ℕ → ℕ, StrictMono r ∧
        ∀ i ∈ J, ∃ L : OverlapWindowLimit (K i), OverlapWindowLimitOf (h i ∘ s ∘ r) (D i ∘ s ∘ r) L := by
    induction J using Finset.induction_on with
    | empty => exact ⟨id, strictMono_id, by simp⟩
    | @insert i J hi ih =>
      obtain ⟨p, hp, hPrevious⟩ := ih
      obtain ⟨hK, hO, hKO⟩ := hWindows i
      obtain ⟨q, L, hq, hL⟩ :=
        single_overlap_window_limit hK hO hKO (h i ∘ s ∘ p) (D i ∘ s ∘ p) (Q i ∘ s ∘ p) M hM
          (fun n => hJet i (s (p n))) (fun n => hBound i (s (p n)))
          (fun n => hFirstBound i (s (p n))) (fun n => hSecondBound i (s (p n)))
      refine ⟨p ∘ q, hp.comp hq, ?_⟩
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact ⟨L, hL⟩
      · obtain ⟨L', hL'⟩ := hPrevious j hj
        exact ⟨⟨L'.rep ∘ q, L'.firstRep ∘ q, L'.value, L'.firstValue⟩,
          overlapWindowLimit_subsequence hL' hq⟩
  obtain ⟨r, hr, hCommon⟩ := hFinite Finset.univ
  choose L hL using fun i => hCommon i (Finset.mem_univ i)
  exact ⟨r, L, hr, hL⟩

private theorem window_rep_restrict {K U : Set E4} (hK : IsCompact K) (hUK : U ⊆ K)
    {f : E4 → Matrix2} {w : K →ᵇ Matrix2} (hRep : MatrixRep K f w) :
    (onAmbient w =ᵐ[(volume : Measure E4).restrict U] f) ∧ ContinuousOn (onAmbient w) U :=
  the_actual_window_matrix_representatives_restrict_to_the_same_values
    K U f w hK.isClosed.measurableSet.nullMeasurableSet hUK hRep

private theorem window_ambient_tendsto {K : Set E4}
    {w : ℕ → (K →ᵇ Matrix2)} {l : K →ᵇ Matrix2} (hLim : Tendsto w atTop (𝓝 l))
    {x : E4} (hx : x ∈ K) :
    Tendsto (fun n => onAmbient (w n) x) atTop (𝓝 (onAmbient l x)) := by
  classical
  have hEval : Tendsto (fun n => w n ⟨x, hx⟩) atTop (𝓝 (l ⟨x, hx⟩)) :=
    ((BoundedContinuousFunction.lipschitz_eval_const (⟨x, hx⟩ : K)).continuous.continuousAt.tendsto).comp hLim
  simpa [onAmbient, hx] using hEval

private theorem overlap_window_limits_agree {K K' U : Set E4}
    (hK : IsCompact K) (hK' : IsCompact K') (hU : IsOpen U) (hUK : U ⊆ K) (hUK' : U ⊆ K')
    {f : ℕ → E4 → Matrix2} {w : ℕ → (K →ᵇ Matrix2)} {w' : ℕ → (K' →ᵇ Matrix2)}
    {l : K →ᵇ Matrix2} {l' : K' →ᵇ Matrix2}
    (hRep : ∀ n, MatrixRep K (f n) (w n)) (hRep' : ∀ n, MatrixRep K' (f n) (w' n))
    (hLim : Tendsto w atTop (𝓝 l)) (hLim' : Tendsto w' atTop (𝓝 l')) :
    EqOn (onAmbient l) (onAmbient l') U := by
  intro x hx
  apply tendsto_nhds_unique_of_forall (window_ambient_tendsto hLim (hUK hx))
    (window_ambient_tendsto hLim' (hUK' hx))
  intro n
  obtain ⟨hAE, hCont⟩ := window_rep_restrict hK hUK (hRep n)
  obtain ⟨hAE', hCont'⟩ := window_rep_restrict hK' hUK' (hRep' n)
  exact the_actual_open_overlap_matrix_values_are_determined_by_their_ae_values
    U _ _ hU hCont hCont' (hAE.trans hAE'.symm) hx

theorem the_same_actual_overlap_window_limits_agree_on_their_common_open_part :
    ExpectedActualOverlapWindowLimitsAgreeOnTheirCommonOpenPart := by
  intro K K' U hK hK' hU hUK hUK' h D L L' hL hL'
  obtain ⟨hRep, hFirstRep, hLim, hFirstLim, _⟩ := hL
  obtain ⟨hRep', hFirstRep', hLim', hFirstLim', _⟩ := hL'
  exact ⟨overlap_window_limits_agree hK hK' hU hUK hUK' hRep hRep' hLim hLim',
    fun i => overlap_window_limits_agree hK hK' hU hUK hUK'
      (fun n => hFirstRep n i) (fun n => hFirstRep' n i) (hFirstLim i) (hFirstLim' i)⟩

private theorem isClosed_overlapSpecialUnitary :
    IsClosed (Matrix.specialUnitaryGroup (Fin 2) ℂ : Set Matrix2) := by
  have hDet : Continuous (Matrix.det : Matrix2 → ℂ) := by
    rw [show (Matrix.det : Matrix2 → ℂ) =
      (fun A : Matrix2 => A 0 0 * A 1 1 - A 0 1 * A 1 0) from funext Matrix.det_fin_two]
    fun_prop
  rw [show (Matrix.specialUnitaryGroup (Fin 2) ℂ : Set Matrix2) =
    (unitary Matrix2 : Set Matrix2) ∩ Matrix.det ⁻¹' ({1} : Set ℂ) from by
      ext A
      exact Matrix.mem_specialUnitaryGroup_iff]
  exact isClosed_unitary.inter (isClosed_singleton.preimage hDet)

private theorem continuous_mem_closed_on_open {U : Set E4} (hU : IsOpen U)
    {f : E4 → Matrix2} (hCont : ContinuousOn f U) {S : Set Matrix2} (hS : IsClosed S)
    (hMem : ∀ᵐ x ∂(volume : Measure E4).restrict U, f x ∈ S) :
    ∀ x ∈ U, f x ∈ S := by
  let bad := U ∩ f ⁻¹' Sᶜ
  have hBad : IsOpen bad := by
    refine isOpen_iff_mem_nhds.mpr fun x hx => inter_mem (hU.mem_nhds hx.1) ?_
    exact hCont.continuousAt (hU.mem_nhds hx.1) (hS.isOpen_compl.mem_nhds hx.2)
  have hNull : (volume : Measure E4) bad = 0 := by
    have h := ae_imp_of_ae_restrict hMem
    simp only [ae_iff, Classical.not_imp] at h
    exact h
  intro x hx
  by_contra hn
  have hxBad : x ∈ bad := ⟨hx, hn⟩
  simp [hBad.eq_empty_of_measure_zero hNull] at hxBad

theorem the_same_actual_overlap_window_limit_keeps_its_same_special_unitary_values :
    ExpectedActualOverlapWindowLimitKeepsItsSameSpecialUnitaryValues := by
  intro K U hK hU hUK h D L hL hStage x hx
  obtain ⟨hRep, _, hLim, _⟩ := hL
  have hStageRep (n : ℕ) :
      ∀ y ∈ U, onAmbient (L.rep n) y ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := by
    obtain ⟨hAE, hCont⟩ := window_rep_restrict hK hUK (hRep n)
    apply continuous_mem_closed_on_open hU hCont isClosed_overlapSpecialUnitary
    filter_upwards [hAE, ae_restrict_mem hU.measurableSet] with y hy hyU
    rw [hy]
    exact hStage n y hyU
  exact isClosed_overlapSpecialUnitary.mem_of_tendsto (window_ambient_tendsto hLim (hUK hx))
    (Eventually.of_forall fun n => hStageRep n x hx)

theorem the_same_actual_overlap_window_limits_keep_their_same_affine_triple_law :
    ExpectedActualOverlapWindowLimitsKeepTheirSameAffineTripleLaw := by
  intro K₁ K₂ K₃ U z a T hK₁ hK₂ hK₃ hU ha hU₁ hU₂ hU₃ h₁ h₂ h₃ D₁ D₂ D₃ L₁ L₂ L₃ hL₁ hL₂ hL₃ hStage
  obtain ⟨hRep₁, _, hLim₁, _⟩ := hL₁
  obtain ⟨hRep₂, _, hLim₂, _⟩ := hL₂
  obtain ⟨hRep₃, _, hLim₃, _⟩ := hL₃
  have hT : Continuous T := by
    dsimp only [T]
    fun_prop
  have hMaps : MapsTo T U (T '' U) := fun x hx => mem_image_of_mem T hx
  obtain ⟨hEmb, _, hMap, _⟩ :=
    the_actual_affine_overlap_measure_has_its_fourth_power_factor z a U ha hU.measurableSet
  have hStageRep (n : ℕ) : ∀ x ∈ U,
      onAmbient (L₁.rep n) x * onAmbient (L₂.rep n) (T x) = onAmbient (L₃.rep n) x := by
    obtain ⟨hAE₁, hCont₁⟩ := window_rep_restrict hK₁ hU₁ (hRep₁ n)
    obtain ⟨hAE₂, hCont₂⟩ := window_rep_restrict hK₂ hU₂ (hRep₂ n)
    obtain ⟨hAE₃, hCont₃⟩ := window_rep_restrict hK₃ hU₃ (hRep₃ n)
    have hPull₂ : ∀ᵐ x ∂(volume : Measure E4).restrict U,
        onAmbient (L₂.rep n) (T x) = h₂ n (T x) := by
      apply (hEmb.ae_map_iff (p := fun y => onAmbient (L₂.rep n) y = h₂ n y)).mp
      rw [hMap]
      exact Measure.ae_smul_measure hAE₂ _
    apply the_actual_open_overlap_matrix_values_are_determined_by_their_ae_values U _ _ hU
      (hCont₁.mul (hCont₂.comp hT.continuousOn hMaps)) hCont₃
    filter_upwards [hAE₁, hPull₂, hAE₃, ae_restrict_mem hU.measurableSet] with x hx₁ hx₂ hx₃ hxU
    change onAmbient (L₁.rep n) x * onAmbient (L₂.rep n) (T x) = onAmbient (L₃.rep n) x
    rw [hx₁, hx₂, hx₃]
    exact hStage n x hxU
  refine ⟨hStageRep, ?_⟩
  intro x hx
  have hAt₁ := window_ambient_tendsto hLim₁ (hU₁ hx)
  have hAt₂ := window_ambient_tendsto hLim₂ (hU₂ (hMaps hx))
  have hAt₃ := window_ambient_tendsto hLim₃ (hU₃ hx)
  exact tendsto_nhds_unique_of_forall (hAt₁.mul hAt₂) hAt₃ (fun n => hStageRep n x hx)

end KnotHolonomy.ProofExecution20261113.OriginalCoulombOverlapWindowsShareTheirActualSubsequence
