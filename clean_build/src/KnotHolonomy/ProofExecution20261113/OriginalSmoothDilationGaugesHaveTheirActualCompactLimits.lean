import KnotHolonomy.ProofExecution20261113.OriginalSmoothDilationGaugeHasItsActualUniformMatrixJets
import KnotHolonomy.ProofExecution20261113.OriginalUnitBallBoundedFirstJetsHaveTheirActualL4Limits
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli

noncomputable section

open Set Filter MeasureTheory Matrix
open scoped _root_.Topology ENNReal ContDiff BigOperators Matrix Matrix.Norms.Elementwise
set_option autoImplicit false
set_option debug.skipKernelTC false

namespace KnotHolonomy.ProofExecution20261113.OriginalSmoothDilationGaugesHaveTheirActualCompactLimits

open KnotHolonomy.Analysis.SU2AngularConnection (Matrix2)
open KnotHolonomy.Analysis.SU2BoundaryPlane (SU2)
open OriginalUnitBallSecondWeakJetsHaveTheirActualSymmetry (E4 μ Jet weak weakJet)
open OriginalUnitBallSecondWeakJetsHaveTheirActualContinuousRepresentative (Closed readClosed)
open OriginalUnitBallWeakGaugeSuppliesItsActualMatrixRows (FirstJet)
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (actualGaugeRows)
open OriginalUnitBallConnectionDilationKeepsItsActualCurvatureAndEnergy (dilatedConnection)
open OriginalSmoothDilationGaugeHasItsActualUniformMatrixJets (V direction)

def ExpectedActualPhysicalCovectorsHaveCommonStrongCriticalLimits : Prop :=
  letI : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
  letI : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩
  ∀ (a : ℕ → Fin 4 → FirstJet) (a₄ : ℕ → Fin 4 → Lp V 4 μ) (N : ℝ),
    (∀ n i k, weak ((a n i).1) ((a n i).2 k) k) →
    (∀ n, ‖a n‖ ≤ N) →
    (∀ n i, (fun x : E4 => a₄ n i x) =ᵐ[μ] fun x => (a n i).1 x) →
    ∃ (v₃ : Fin 4 → Lp V 3 μ) (v₄ : Fin 4 → Lp V 4 μ) (s : ℕ → ℕ),
      StrictMono s ∧
      (∀ i, (fun x : E4 => v₃ i x) =ᵐ[μ] fun x => v₄ i x) ∧
      Tendsto (fun n i => (a (s n) i).1) atTop (𝓝 v₃) ∧
      Tendsto (fun n => a₄ (s n)) atTop (𝓝 v₄)

def ExpectedActualUniformGaugeRepresentativesArePrecompact : Prop :=
  letI : CompactSpace Closed := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : E4) 1)
  ∀ (f : ℕ → C(Closed, Matrix2)) (D : ℝ),
    0 ≤ D →
    (∀ n, ∀ x : Closed, ‖f n x‖ ≤ D) →
    (∀ n, ∀ x y : Closed, ‖f n x - f n y‖ ≤ D * ‖(x : E4) - (y : E4)‖ ^ (2 / 3 : ℝ)) →
    (∀ n x, f n x ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) →
    ∃ (F : C(Closed, Matrix2)) (s : ℕ → ℕ),
      StrictMono s ∧ Tendsto (fun n => f (s n)) atTop (𝓝 F) ∧
      ∀ x, F x ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ

def ExpectedActualClosedGaugeHasItsBorelGroupValuedRead : Prop :=
  ∀ F : C(Closed, Matrix2),
    (∀ x, F x ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) →
    ∃ U : E4 → SU2, Measurable U ∧
      (∀ x : Closed, (U x : Matrix2) = F x) ∧
      (fun x : E4 => (U x : Matrix2)) =ᵐ[μ] readClosed F

def ExpectedActualSmoothDilationGaugeFamilyHasJointStrongLimits : Prop :=
  letI : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
  letI : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩
  letI : Fact (1 ≤ (12 : ℝ≥0∞)) := ⟨by norm_num⟩
  letI : CompactSpace Closed := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : E4) 1)
  ∀ A : Fin 4 → E4 → V, (∀ i, ContDiff ℝ ∞ (A i)) →
    ∃ C M : ℝ, 0 < C ∧ 0 ≤ M ∧
    ∀ (t : ℕ → Icc (0 : ℝ) 1) (G : ℕ → Jet Matrix2) (U : ℕ → E4 → SU2)
      (a : ℕ → Fin 4 → FirstJet) (a₄ : ℕ → Fin 4 → Lp V 4 μ)
      (a₁₂ : ℕ → Fin 4 → Lp V 12 μ) (N : ℝ),
      0 ≤ N → (∀ n, ‖a n‖ ≤ N ∧ ‖a₄ n‖ ≤ N ∧ ‖a₁₂ n‖ ≤ N) →
      (∀ n, weakJet (G n)) → (∀ n i k, weak ((a n i).1) ((a n i).2 k) k) →
      (∀ n, (fun x : E4 => (G n).1 x) =ᵐ[μ] fun x => (U n x : Matrix2)) →
      (∀ n i, (fun x : E4 => a₄ n i x) =ᵐ[μ] fun x => (a n i).1 x) →
      (∀ n i, (fun x : E4 => a₁₂ n i x) =ᵐ[μ] fun x => (a n i).1 x) →
      (∀ n, ∀ᵐ x ∂μ, actualGaugeRows (U n x)
        (fun i => dilatedConnection (t n) A i x)
        (fun k i => direction (dilatedConnection (t n) A i) k x)
        (fun i => (G n).2.1 i x) (fun k i => (G n).2.2 i k x)
        (fun i => (a n i).1 x) (fun k i => (a n i).2 k x)) →
      ∃ (P : ℕ → Fin 4 → Lp Matrix2 12 μ) (f : ℕ → C(Closed, Matrix2))
        (F : C(Closed, Matrix2)) (Ulim : E4 → SU2)
        (v₃ : Fin 4 → Lp V 3 μ) (v₄ : Fin 4 → Lp V 4 μ) (s : ℕ → ℕ),
        StrictMono s ∧
        (∀ n i, (fun x : E4 => P n i x) =ᵐ[μ] fun x => (G n).2.1 i x) ∧
        (∀ n, ‖P n‖ ≤ C * (M + N) ∧ ‖G n‖ ≤ C * (1 + (M + N) * (1 + M + N) + N)) ∧
        (∀ n, readClosed (f n) =ᵐ[μ] fun x => (G n).1 x) ∧
        (∀ n x, f n x ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) ∧
        Tendsto (fun n => f (s n)) atTop (𝓝 F) ∧ Measurable Ulim ∧
        (∀ x : Closed, (Ulim x : Matrix2) = F x) ∧
        ((fun x : E4 => (Ulim x : Matrix2)) =ᵐ[μ] readClosed F) ∧
        (∀ i, (fun x : E4 => v₃ i x) =ᵐ[μ] fun x => v₄ i x) ∧
        Tendsto (fun n i => (a (s n) i).1) atTop (𝓝 v₃) ∧
        Tendsto (fun n => a₄ (s n)) atTop (𝓝 v₄)


open OriginalUnitBallSmoothFieldsHaveTheirActualMorreyControl (ClosedBall)
open OriginalUnitBallBoundedFirstJetsHaveTheirActualL4Limits
  (the_same_bounded_unit_ball_first_jets_have_their_actual_l4_limits)
open OriginalSU2WeakGaugeRowsHaveTheirActualMatrixAlgebra
  (the_actual_su2_matrix_algebra_has_its_real_continuous_maps)
open OriginalSmoothDilationGaugeHasItsActualUniformMatrixJets
  (the_same_dilation_gauge_family_has_its_uniform_second_jets
    the_same_gauge_jets_have_their_uniform_continuous_representatives)

local instance : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
local instance : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩
local instance : Fact (1 ≤ (12 : ℝ≥0∞)) := ⟨by norm_num⟩
local instance : CompactSpace Closed :=
  isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : E4) 1)

private def StrongLimitsAt
    (a : ℕ → Fin 4 → FirstJet) (a₄ : ℕ → Fin 4 → Lp V 4 μ)
    (s : ℕ → ℕ) (i : Fin 4) : Prop :=
  ∃ (v₃ : Lp V 3 μ) (v₄ : Lp V 4 μ),
    (fun x : E4 => v₃ x) =ᵐ[μ] (fun x => v₄ x) ∧
    Tendsto (fun n => (a (s n) i).1) atTop (𝓝 v₃) ∧
    Tendsto (fun n => a₄ (s n) i) atTop (𝓝 v₄)

private theorem strongLimitsAt_reindex
    {a : ℕ → Fin 4 → FirstJet} {a₄ : ℕ → Fin 4 → Lp V 4 μ}
    {s r : ℕ → ℕ} {i : Fin 4} (h : StrongLimitsAt a a₄ s i) (hr : StrictMono r) :
    StrongLimitsAt a a₄ (s ∘ r) i := by
  obtain ⟨v₃, v₄, hRead, h₃, h₄⟩ := h
  exact ⟨v₃, v₄, hRead, h₃.comp hr.tendsto_atTop, h₄.comp hr.tendsto_atTop⟩

private theorem one_physical_covector_has_strong_limits
    (a : ℕ → Fin 4 → FirstJet) (a₄ : ℕ → Fin 4 → Lp V 4 μ) (N : ℝ)
    (hWeak : ∀ n i k, weak ((a n i).1) ((a n i).2 k) k)
    (hNorm : ∀ n, ‖a n‖ ≤ N)
    (hRead : ∀ n i, (fun x : E4 => a₄ n i x) =ᵐ[μ] fun x => (a n i).1 x)
    (s : ℕ → ℕ) (i : Fin 4) :
    ∃ r : ℕ → ℕ, StrictMono r ∧ StrongLimitsAt a a₄ (s ∘ r) i := by
  have hBound (n : ℕ) : ‖(a (s n) i).1‖ + ∑ k : Fin 4, ‖(a (s n) i).2 k‖ ≤ 5 * N := by
    have hComponent : ‖a (s n) i‖ ≤ N := (norm_le_pi_norm (a (s n)) i).trans (hNorm (s n))
    have hValue : ‖(a (s n) i).1‖ ≤ N := (norm_fst_le _).trans hComponent
    have hDeriv (k : Fin 4) : ‖(a (s n) i).2 k‖ ≤ N :=
      (norm_le_pi_norm (a (s n) i).2 k).trans ((norm_snd_le _).trans hComponent)
    calc
      _ ≤ N + ∑ _k : Fin 4, N := add_le_add hValue (Finset.sum_le_sum fun k _ => hDeriv k)
      _ = 5 * N := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  obtain ⟨b₄, v₃, v₄, r, hr, hb₄, hv, h₃, h₄⟩ :=
    the_same_bounded_unit_ball_first_jets_have_their_actual_l4_limits
      (fun n => (a (s n) i).1) (fun n => (a (s n) i).2) (5 * N)
      (fun n k => hWeak (s n) i k) hBound
  have hb (n : ℕ) : b₄ n = a₄ (s n) i :=
    Lp.ext ((hb₄ n).trans (hRead (s n) i).symm)
  exact ⟨r, hr, v₃, v₄, hv, h₃, by simpa only [hb, Function.comp_apply] using h₄⟩

theorem the_same_actual_physical_covectors_have_common_strong_critical_limits :
    ExpectedActualPhysicalCovectorsHaveCommonStrongCriticalLimits := by
  classical
  intro a a₄ N hWeak hNorm hRead
  have hFinite (I : Finset (Fin 4)) :
      ∃ s : ℕ → ℕ, StrictMono s ∧ ∀ i ∈ I, StrongLimitsAt a a₄ s i := by
    induction I using Finset.induction_on with
    | empty =>
        exact ⟨id, fun _ _ h => h, fun i hi => (Finset.notMem_empty i hi).elim⟩
    | @insert i I hi hI =>
        obtain ⟨s, hs, hBefore⟩ := hI
        obtain ⟨r, hr, hNew⟩ := one_physical_covector_has_strong_limits a a₄ N hWeak hNorm hRead s i
        refine ⟨s ∘ r, hs.comp hr, ?_⟩
        intro j hj
        rcases Finset.mem_insert.mp hj with rfl | hj
        · exact hNew
        · exact strongLimitsAt_reindex (hBefore j hj) hr
  obtain ⟨s, hs, hAll⟩ := hFinite Finset.univ
  have hEach (i : Fin 4) := hAll i (Finset.mem_univ i)
  choose v₃ v₄ hAgree h₃ h₄ using hEach
  exact ⟨v₃, v₄, s, hs, hAgree, tendsto_pi_nhds.mpr h₃, tendsto_pi_nhds.mpr h₄⟩

private theorem isClosed_actual_specialUnitary :
    IsClosed (Matrix.specialUnitaryGroup (Fin 2) ℂ : Set Matrix2) := by
  obtain ⟨m, s, d, hm, hs, _, hDiag⟩ := the_actual_su2_matrix_algebra_has_its_real_continuous_maps
  have hUnit : IsClosed {g : Matrix2 | m g (s g) = 1} :=
    isClosed_eq (m.continuous₂.comp (continuous_id.prodMk s.continuous)) continuous_const
  have hDet : IsClosed {g : Matrix2 | d g g = 2} :=
    isClosed_eq (d.continuous₂.comp (continuous_id.prodMk continuous_id)) continuous_const
  have hSet : (Matrix.specialUnitaryGroup (Fin 2) ℂ : Set Matrix2) =
      {g : Matrix2 | m g (s g) = 1} ∩ {g : Matrix2 | d g g = 2} := by
    ext g
    change g ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ ↔ m g (s g) = 1 ∧ d g g = 2
    rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff, hm, hs, hDiag]
    constructor
    · rintro ⟨hu, hd⟩
      exact ⟨hu, by rw [hd, mul_one]⟩
    · rintro ⟨hu, hd⟩
      exact ⟨hu, mul_left_cancel₀ (by norm_num : (2 : ℂ) ≠ 0) (by simpa only [mul_one] using hd)⟩
  rw [hSet]
  exact hUnit.inter hDet

theorem the_same_actual_uniform_gauge_representatives_are_precompact :
    ExpectedActualUniformGaugeRepresentativesArePrecompact := by
  intro f D hD hB hHolder hSU2
  let e := ContinuousMap.isometryEquivBoundedOfCompact Closed Matrix2
  let g (n : ℕ) : BoundedContinuousFunction Closed Matrix2 := e (f n)
  have hRange (u : BoundedContinuousFunction Closed Matrix2) (hu : u ∈ range g) (x : Closed) :
      u x ∈ Metric.closedBall (0 : Matrix2) D := by
    obtain ⟨n, rfl⟩ := hu
    change dist (f n x) 0 ≤ D
    simpa only [dist_zero_right] using hB n x
  have hMod : Tendsto (fun r : ℝ => D * r ^ (2 / 3 : ℝ)) (𝓝 0) (𝓝 0) := by
    have hP : Tendsto (fun r : ℝ => r ^ (2 / 3 : ℝ)) (𝓝 0) (𝓝 0) :=
      (tendsto_id : Tendsto (fun r : ℝ => r) (𝓝 0) (𝓝 0)).rpow_const_nhds_zero (by norm_num)
    simpa only [mul_zero] using hP.const_mul D
  have hEqui : Equicontinuous ((↑) : range g → Closed → Matrix2) := by
    apply Metric.equicontinuous_of_continuity_modulus _ hMod
    intro x y u
    obtain ⟨n, hn⟩ := u.property
    have hxy : dist x y = ‖(x : E4) - (y : E4)‖ := dist_eq_norm (x : E4) (y : E4)
    calc
      dist (u.val x) (u.val y) = dist (g n x) (g n y) := by rw [hn]
      _ ≤ D * dist x y ^ (2 / 3 : ℝ) := by
        rw [hxy]
        change dist (f n x) (f n y) ≤ _
        simpa only [dist_eq_norm] using hHolder n x y
  have hCompact : IsCompact (closure (range g)) :=
    BoundedContinuousFunction.arzela_ascoli (Metric.closedBall (0 : Matrix2) D)
      (isCompact_closedBall _ _) (range g) (fun u x hu => hRange u hu x) hEqui
  obtain ⟨u, _, s, hs, hu⟩ :=
    hCompact.tendsto_subseq (x := g) fun n => subset_closure ⟨n, rfl⟩
  let F := e.symm u
  have hF : Tendsto (fun n => f (s n)) atTop (𝓝 F) := by
    refine (ContinuousMap.isUniformInducing_equivBoundedOfCompact Closed Matrix2).isInducing.tendsto_nhds_iff.mpr ?_
    change Tendsto (g ∘ s) atTop (𝓝 (e F))
    have he : e F = u := e.apply_symm_apply u
    rw [he]
    exact hu
  refine ⟨F, s, hs, hF, ?_⟩
  intro x
  have hEval : Continuous (fun q : C(Closed, Matrix2) => q x) := continuous_eval_const x
  exact isClosed_actual_specialUnitary.mem_of_tendsto ((hEval.tendsto F).comp hF)
    (Eventually.of_forall fun n => hSU2 (s n) x)

theorem the_same_actual_closed_gauge_has_its_borel_group_valued_read :
    ExpectedActualClosedGaugeHasItsBorelGroupValuedRead := by
  classical
  intro F hSU2
  let onClosed (x : Closed) : SU2 := ⟨F x, hSU2 x⟩
  have hOnClosed : Continuous onClosed := F.continuous.subtype_mk hSU2
  let U (x : E4) : SU2 := if hx : x ∈ ClosedBall then onClosed ⟨x, hx⟩ else 1
  have hMu : Measurable U :=
    hOnClosed.measurable.dite measurable_const Metric.isClosed_closedBall.measurableSet
  have hRead (x : Closed) : (U x : Matrix2) = F x := by
    simp only [U, dite_eq_left x.property, onClosed]
  refine ⟨U, hMu, hRead, ?_⟩
  filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with x hx
  have hc : x ∈ ClosedBall := Metric.ball_subset_closedBall hx
  simpa only [readClosed, dite_eq_left hc] using hRead ⟨x, hc⟩

theorem the_same_smooth_dilation_gauge_family_has_its_joint_strong_limits :
    ExpectedActualSmoothDilationGaugeFamilyHasJointStrongLimits := by
  intro A hA
  obtain ⟨C, M, hC, hM, hBound⟩ := the_same_dilation_gauge_family_has_its_uniform_second_jets A hA
  refine ⟨C, M, hC, hM, ?_⟩
  intro t G U a a₄ a₁₂ N hN ha hWeakG hWeakA hU h₄ h₁₂ hRows
  obtain ⟨P, hP, hPG⟩ := hBound t G U a a₄ a₁₂ N hN ha hU h₄ h₁₂ hRows
  have hBoundNonneg : 0 ≤ C * (1 + (M + N) * (1 + M + N) + N) := by positivity
  obtain ⟨f, D, hD, hfRead, hfSU2, hfBound, hfHolder⟩ :=
    the_same_gauge_jets_have_their_uniform_continuous_representatives G U _
      hBoundNonneg (fun n => ⟨hWeakG n, (hPG n).2⟩) hU
  obtain ⟨v₃, v₄, s, hs, hv, hL3, hL4⟩ :=
    the_same_actual_physical_covectors_have_common_strong_critical_limits a a₄ N hWeakA
      (fun n => (ha n).1) h₄
  obtain ⟨F, r, hr, hF, hFSU2⟩ :=
    the_same_actual_uniform_gauge_representatives_are_precompact (fun n => f (s n)) _
      (mul_nonneg hD.le hBoundNonneg) (fun n => hfBound (s n))
      (fun n => hfHolder (s n)) (fun n => hfSU2 (s n))
  obtain ⟨Ulim, hUlim, hUlimRead, hUlimAE⟩ :=
    the_same_actual_closed_gauge_has_its_borel_group_valued_read F hFSU2
  exact ⟨P, f, F, Ulim, v₃, v₄, s ∘ r, hs.comp hr, hP, hPG, hfRead, hfSU2,
    hF, hUlim, hUlimRead, hUlimAE, hv, hL3.comp hr.tendsto_atTop, hL4.comp hr.tendsto_atTop⟩

#print axioms the_same_actual_physical_covectors_have_common_strong_critical_limits
#print axioms the_same_actual_uniform_gauge_representatives_are_precompact
#print axioms the_same_actual_closed_gauge_has_its_borel_group_valued_read
#print axioms the_same_smooth_dilation_gauge_family_has_its_joint_strong_limits

end KnotHolonomy.ProofExecution20261113.OriginalSmoothDilationGaugesHaveTheirActualCompactLimits
