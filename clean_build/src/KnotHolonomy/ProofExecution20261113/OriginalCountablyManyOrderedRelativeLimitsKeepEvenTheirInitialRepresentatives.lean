import KnotHolonomy.ProofExecution20261113.OriginalCoulombOverlapHasItsActualRelativeGauge
import KnotHolonomy.ProofExecution20261113.OriginalRelativeCoulombOverlapKeepsItsActualLimit
import KnotHolonomy.ProofExecution20261113.OriginalCoulombOverlapWindowsShareTheirActualSubsequence
import KnotHolonomy.ProofExecution20261113.OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import KnotHolonomy.ProofExecution20261113.OriginalCountableCoulombOverlapsHaveTheirActualGlobalLimits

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
open OriginalCountableCoulombOverlapsHaveTheirActualGlobalLimits

namespace KnotHolonomy.ProofExecution20261113.OriginalCountablyManyOrderedRelativeLimitsKeepEvenTheirInitialRepresentatives

universe u

open private countable_subsequence_tails from
  KnotHolonomy.ProofExecution20261113.OriginalCountableCoulombOverlapsHaveTheirActualGlobalLimits

/-- A constant input recovers a matched pair of representatives for a single
row, even when that row does not occur on the extracted tail. -/
private theorem constant_row
    {K : Set E4}
    (h : ℕ → E4 → Matrix2) (D : ℕ → Fin 4 → E4 → Matrix2)
    (P : ℕ → (K →ᵇ Matrix2) → (Fin 4 → (K →ᵇ Matrix2)) → Prop)
    (Q : (K →ᵇ Matrix2) → (Fin 4 → (K →ᵇ Matrix2)) → Prop)
    (supply : ∀ s : ℕ → ℕ, (StrictMono s ∨ ∃ k, s = fun _ => k) →
      ∃ (r : ℕ → ℕ) (L : OverlapWindowLimit K),
        StrictMono r ∧ OverlapWindowLimitOf (h ∘ s ∘ r) (D ∘ s ∘ r) L ∧
        (∀ n, P (s (r n)) (L.rep n) (L.firstRep n)) ∧
        (StrictMono s → Q L.value L.firstValue))
    (k : ℕ) :
    ∃ (f : K →ᵇ Matrix2) (g : Fin 4 → (K →ᵇ Matrix2)),
      MatrixRep K (h k) f ∧
      (∀ j, MatrixRep K (D k j) (g j)) ∧
      MemLp (h k) 6 ((volume : Measure E4).restrict K) ∧
      (∀ j, MemLp (D k j) 6 ((volume : Measure E4).restrict K)) ∧
      P k f g := by
  obtain ⟨r, L, _, hL, hP, _⟩ :=
    supply (fun _ => k) (Or.inr ⟨k, rfl⟩)
  rcases hL with ⟨hRep, hFirstRep, _, _, _, hMem, hFirstMem, _⟩
  exact ⟨L.rep 0, L.firstRep 0, hRep 0, hFirstRep 0,
    hMem 0, hFirstMem 0, hP 0⟩

/-- Use the same branch for the matrix and its entire first row. The predicate
can distinguish representatives even when they agree almost everywhere. -/
private theorem fill_initial_rows
    {K : Set E4}
    (h : ℕ → E4 → Matrix2) (D : ℕ → Fin 4 → E4 → Matrix2)
    (P : ℕ → (K →ᵇ Matrix2) → (Fin 4 → (K →ᵇ Matrix2)) → Prop)
    (a b : ℕ → ℕ) (start : ℕ) (τ : ℕ → ℕ)
    (hMatch : ∀ n, start ≤ n → a n = b (τ n))
    (L : OverlapWindowLimit K)
    (hL : OverlapWindowLimitOf (h ∘ b) (D ∘ b) L)
    (hP : ∀ n, P (b n) (L.rep n) (L.firstRep n))
    (row : ∀ k, ∃ (f : K →ᵇ Matrix2) (g : Fin 4 → (K →ᵇ Matrix2)),
      MatrixRep K (h k) f ∧
      (∀ j, MatrixRep K (D k j) (g j)) ∧
      MemLp (h k) 6 ((volume : Measure E4).restrict K) ∧
      (∀ j, MemLp (D k j) 6 ((volume : Measure E4).restrict K)) ∧
      P k f g) :
    ∃ (F : ℕ → (K →ᵇ Matrix2)) (G : ℕ → Fin 4 → (K →ᵇ Matrix2)),
      (∀ n, MatrixRep K (h (a n)) (F n)) ∧
      (∀ n j, MatrixRep K (D (a n) j) (G n j)) ∧
      (∀ n, MemLp (h (a n)) 6 ((volume : Measure E4).restrict K)) ∧
      (∀ n j, MemLp (D (a n) j) 6 ((volume : Measure E4).restrict K)) ∧
      (∀ n, P (a n) (F n) (G n)) ∧
      ∀ᶠ n in atTop, F n = L.rep (τ n) ∧ G n = L.firstRep (τ n) := by
  classical
  choose f g hf hg hm hd hp using row
  rcases hL with ⟨hr, hfr, _, _, _, _, _, _⟩
  let F (n : ℕ) := if start ≤ n then L.rep (τ n) else f (a n)
  let G (n : ℕ) := if start ≤ n then L.firstRep (τ n) else g (a n)
  have pairs (n : ℕ) :
      MatrixRep K (h (a n)) (F n) ∧
      (∀ j, MatrixRep K (D (a n) j) (G n j)) ∧
      P (a n) (F n) (G n) := by
    by_cases hn : start ≤ n
    · dsimp only [F, G]
      rw [if_pos hn, if_pos hn, hMatch n hn]
      exact ⟨hr (τ n), hfr (τ n), hP (τ n)⟩
    · dsimp only [F, G]
      rw [if_neg hn, if_neg hn]
      exact ⟨hf (a n), hg (a n), hp (a n)⟩
  have hRep (n : ℕ) : MatrixRep K (h (a n)) (F n) :=
    (pairs n).1
  have hFirstRep (n : ℕ) (j : Fin 4) : MatrixRep K (D (a n) j) (G n j) :=
    (pairs n).2.1 j
  have hMem (n : ℕ) : MemLp (h (a n)) 6 ((volume : Measure E4).restrict K) :=
    hm (a n)
  have hFirstMem (n : ℕ) (j : Fin 4) :
      MemLp (D (a n) j) 6 ((volume : Measure E4).restrict K) :=
    hd (a n) j
  have hOrdered (n : ℕ) : P (a n) (F n) (G n) :=
    (pairs n).2.2
  refine ⟨F, G, hRep, hFirstRep, hMem, hFirstMem, hOrdered, ?_⟩
  filter_upwards [eventually_ge_atTop start] with n hn
  dsimp only [F, G]
  rw [if_pos hn, if_pos hn]
  exact ⟨rfl, rfl⟩

/-- The ambient L6 error is evaluated on the original measurable fields.
No choice of a representative on a null set is needed in this step. -/
private theorem ambient_error_limit
    {K : Set E4}
    (h : ℕ → E4 → Matrix2)
    (v : K →ᵇ Matrix2)
    (a b τ : ℕ → ℕ)
    (hτ : Tendsto τ atTop atTop)
    (hab : ∀ᶠ n in atTop, a n = b (τ n))
    (hLp : Tendsto
      (fun n => eLpNorm (fun x => h (b n) x - onAmbient v x) 6
        ((volume : Measure E4).restrict K))
      atTop (𝓝 0)) :
    Tendsto
      (fun n => eLpNorm (fun x => h (a n) x - onAmbient v x) 6
        ((volume : Measure E4).restrict K))
      atTop (𝓝 0) := by
  let error (m : ℕ) :=
    eLpNorm (fun x => h m x - onAmbient v x) 6
      ((volume : Measure E4).restrict K)
  have hReindexed :
      Tendsto (fun n => error (b (τ n))) atTop (𝓝 0) :=
    hLp.comp hτ
  have hErrors :
      (fun n => error (b (τ n))) =ᶠ[atTop] (fun n => error (a n)) := by
    filter_upwards [hab] with n hn
    exact congrArg error hn.symm
  exact hReindexed.congr' hErrors

/-- Transport the two uniform convergences and the Hölder estimate along the
representative equalities. The two L6 convergences use the ambient indices. -/
private theorem transport_window
    {K : Set E4}
    (h : ℕ → E4 → Matrix2) (D : ℕ → Fin 4 → E4 → Matrix2)
    (a b τ : ℕ → ℕ)
    (hτ : Tendsto τ atTop atTop)
    (hab : ∀ᶠ n in atTop, a n = b (τ n))
    (L : OverlapWindowLimit K)
    (hL : OverlapWindowLimitOf (h ∘ b) (D ∘ b) L)
    (F : ℕ → (K →ᵇ Matrix2)) (G : ℕ → Fin 4 → (K →ᵇ Matrix2))
    (hF : ∀ n, MatrixRep K (h (a n)) (F n))
    (hG : ∀ n j, MatrixRep K (D (a n) j) (G n j))
    (hm : ∀ n, MemLp (h (a n)) 6 ((volume : Measure E4).restrict K))
    (hd : ∀ n j, MemLp (D (a n) j) 6 ((volume : Measure E4).restrict K))
    (hRows : ∀ᶠ n in atTop, F n = L.rep (τ n) ∧ G n = L.firstRep (τ n)) :
    OverlapWindowLimitOf (h ∘ a) (D ∘ a)
      (⟨F, G, L.value, L.firstValue⟩ : OverlapWindowLimit K) := by
  rcases hL with ⟨_, _, hv, hdv, hHolder, _, _, hvMem, hdvMem, hLp, hdLp⟩
  have hUniform : Tendsto F atTop (𝓝 L.value) := by
    apply (hv.comp hτ).congr'
    filter_upwards [hRows] with n hn
    exact hn.1.symm
  have hFirst (j : Fin 4) :
      Tendsto (fun n => G n j) atTop (𝓝 (L.firstValue j)) := by
    apply ((hdv j).comp hτ).congr'
    filter_upwards [hRows] with n hn
    exact congrFun hn.2.symm j
  have hModulus (β ε : ℝ) (hb : 0 < β) (hu : β < (1 / 3 : ℝ)) (he : 0 < ε) :
      ∀ᶠ n in atTop, ∀ x y : K,
        ‖(F n x - L.value x) - (F n y - L.value y)‖ ≤ ε * (dist x y) ^ β := by
    filter_upwards [hRows, hτ.eventually (hHolder β ε hb hu he)] with n hn hbound
    rw [hn.1]
    exact hbound
  have hAmbient :
      Tendsto (fun n => eLpNorm (fun x => h (a n) x - onAmbient L.value x)
        6 ((volume : Measure E4).restrict K)) atTop (𝓝 0) :=
    ambient_error_limit h L.value a b τ hτ hab hLp
  have hFirstAmbient (j : Fin 4) :
      Tendsto (fun n => eLpNorm
        (fun x => D (a n) j x - onAmbient (L.firstValue j) x)
        6 ((volume : Measure E4).restrict K)) atTop (𝓝 0) :=
    ambient_error_limit (fun m => D m j) (L.firstValue j) a b τ hτ hab (hdLp j)
  exact ⟨hF, hG, hUniform, hFirst, hModulus, hm, hd,
    hvMem, hdvMem, hAmbient, hFirstAmbient⟩

/-- A diagonal factorization starts at a window-dependent offset. Its
cofinal map need not be strictly monotone, so the limit predicate comes
from the original strict extraction before the change of index. -/
private theorem recover_one_window
    {K : Set E4}
    (h : ℕ → E4 → Matrix2) (D : ℕ → Fin 4 → E4 → Matrix2)
    (P : ℕ → (K →ᵇ Matrix2) → (Fin 4 → (K →ᵇ Matrix2)) → Prop)
    (Q : (K →ᵇ Matrix2) → (Fin 4 → (K →ᵇ Matrix2)) → Prop)
    (supply : ∀ s : ℕ → ℕ, (StrictMono s ∨ ∃ k, s = fun _ => k) →
      ∃ (r : ℕ → ℕ) (L : OverlapWindowLimit K),
        StrictMono r ∧ OverlapWindowLimitOf (h ∘ s ∘ r) (D ∘ s ∘ r) L ∧
        (∀ n, P (s (r n)) (L.rep n) (L.firstRep n)) ∧
        (StrictMono s → Q L.value L.firstValue))
    (s r t ρ : ℕ → ℕ) (start : ℕ)
    (hρ : Tendsto ρ atTop atTop)
    (hFactor : ∀ n, r (start + n) = t (ρ n))
    (L : OverlapWindowLimit K)
    (hL : OverlapWindowLimitOf (h ∘ s ∘ t) (D ∘ s ∘ t) L)
    (hP : ∀ n, P (s (t n)) (L.rep n) (L.firstRep n))
    (hQ : Q L.value L.firstValue) :
    ∃ R : OverlapWindowLimit K,
      OverlapWindowLimitOf (h ∘ s ∘ r) (D ∘ s ∘ r) R ∧
      (∀ n, P (s (r n)) (R.rep n) (R.firstRep n)) ∧
      Q R.value R.firstValue := by
  let τ (n : ℕ) := ρ (n - start)
  have hτ : Tendsto τ atTop atTop :=
    hρ.comp (tendsto_sub_atTop_nat start)
  have hMatch (n : ℕ) (hn : start ≤ n) :
      (s ∘ r) n = (s ∘ t) (τ n) := by
    have e := hFactor (n - start)
    rw [Nat.add_sub_of_le hn] at e
    exact congrArg s e
  have hab : ∀ᶠ n in atTop, (s ∘ r) n = (s ∘ t) (τ n) := by
    filter_upwards [eventually_ge_atTop start] with n hn
    exact hMatch n hn
  obtain ⟨F, G, hF, hG, hm, hd, hOrdered, hRows⟩ :=
    fill_initial_rows h D P (s ∘ r) (s ∘ t) start τ hMatch L hL hP
      (constant_row h D P Q supply)
  let R : OverlapWindowLimit K :=
    { rep := F
      firstRep := G
      value := L.value
      firstValue := L.firstValue }
  have hWindow : OverlapWindowLimitOf (h ∘ s ∘ r) (D ∘ s ∘ r) R :=
    transport_window h D (s ∘ r) (s ∘ t) τ hτ hab L hL F G hF hG hm hd hRows
  have hAtEveryIndex (n : ℕ) : P (s (r n)) (R.rep n) (R.firstRep n) :=
    hOrdered n
  have hAtLimit : Q R.value R.firstValue := hQ
  exact ⟨R, hWindow, hAtEveryIndex, hAtLimit⟩

theorem one_common_refinement_keeps_the_literal_relative_rows_at_every_index_and_their_ordered_limits :
  ∀ {I : Type u} [Countable I] (K : I → Set E4)
    (h : I → ℕ → E4 → Matrix2) (D : I → ℕ → Fin 4 → E4 → Matrix2)
    (P : ∀ i, ℕ → (↥(K i) →ᵇ Matrix2) → (Fin 4 → (↥(K i) →ᵇ Matrix2)) → Prop)
    (Q : ∀ i, (↥(K i) →ᵇ Matrix2) → (Fin 4 → (↥(K i) →ᵇ Matrix2)) → Prop),
    (∀ (i : I) (s : ℕ → ℕ), (StrictMono s ∨ ∃ k, s = fun _ => k) →
      ∃ (r : ℕ → ℕ) (L : OverlapWindowLimit (K i)),
        StrictMono r ∧ OverlapWindowLimitOf (h i ∘ s ∘ r) (D i ∘ s ∘ r) L ∧
        (∀ n, P i (s (r n)) (L.rep n) (L.firstRep n)) ∧
        (StrictMono s → Q i L.value L.firstValue)) →
    ∀ s : ℕ → ℕ, StrictMono s →
      ∃ (r : ℕ → ℕ) (L : ∀ i, OverlapWindowLimit (K i)), StrictMono r ∧
        ∀ i, OverlapWindowLimitOf (h i ∘ s ∘ r) (D i ∘ s ∘ r) (L i) ∧
          (∀ n, P i (s (r n)) ((L i).rep n) ((L i).firstRep n)) ∧
          Q i (L i).value (L i).firstValue := by
  classical
  intro I _ K h D P Q supply s hs
  let selected (i : I) (t : ℕ → ℕ) : Prop :=
    ∃ L : OverlapWindowLimit (K i),
      OverlapWindowLimitOf (h i ∘ s ∘ t) (D i ∘ s ∘ t) L ∧
      (∀ n, P i (s (t n)) (L.rep n) (L.firstRep n)) ∧
      Q i L.value L.firstValue
  have step (i : I) (t : ℕ → ℕ) (ht : StrictMono t) :
      ∃ q : ℕ → ℕ, StrictMono q ∧ selected i (t ∘ q) := by
    have hst : StrictMono (s ∘ t) := hs.comp ht
    obtain ⟨q, L, hq, hL, hP, hQ⟩ :=
      supply i (s ∘ t) (Or.inl hst)
    refine ⟨q, hq, L, ?_, ?_, hQ hst⟩
    · exact hL
    · intro n
      exact hP n
  obtain ⟨r, hr, tails⟩ :=
    countable_subsequence_tails I selected step
  have windows (i : I) :
      ∃ R : OverlapWindowLimit (K i),
        OverlapWindowLimitOf (h i ∘ s ∘ r) (D i ∘ s ∘ r) R ∧
        (∀ n, P i (s (r n)) (R.rep n) (R.firstRep n)) ∧
        Q i R.value R.firstValue := by
    obtain ⟨t, ρ, start, hSelected, hρ, hFactor⟩ := tails i
    obtain ⟨L, hL, hP, hQ⟩ := hSelected
    exact recover_one_window (h i) (D i) (P i) (Q i) (supply i)
      s r t ρ start hρ hFactor L hL hP hQ
  choose R hR using windows
  exact ⟨r, R, hr, hR⟩

end KnotHolonomy.ProofExecution20261113.OriginalCountablyManyOrderedRelativeLimitsKeepEvenTheirInitialRepresentatives
