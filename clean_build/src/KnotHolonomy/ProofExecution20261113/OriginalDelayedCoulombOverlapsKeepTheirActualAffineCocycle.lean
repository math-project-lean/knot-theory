import KnotHolonomy.ProofExecution20261113.OriginalCoulombOverlapExhaustionHasItsActualGlobalLimits

noncomputable section
open Set Filter MeasureTheory Matrix
open scoped _root_.Topology ENNReal ContDiff BigOperators BoundedContinuousFunction Matrix Matrix.Norms.Elementwise
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false

namespace KnotHolonomy.ProofExecution20261113.OriginalDelayedCoulombOverlapsKeepTheirActualAffineCocycle

universe u

open KnotHolonomy.Analysis.SU2AngularConnection (Matrix2)
open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (E4)
open OriginalCoulombOverlapWindowsShareTheirActualSubsequence (OverlapWindowLimit)
open OriginalCoulombOverlapExhaustionHasItsActualGlobalLimits
  (IsActualOverlapCompactExhaustion ExhaustedOverlapRowsOf)

def ExpectedActualDelayedOverlapLimitsKeepTheirSameLiteralAffineCocycle : Prop :=
  ∀ (I : Type u) (W : I × I → Set E4) (K : I × I → ℕ → Set E4)
    (z : I → I → E4) (a : I → I → ℝ),
    let T := fun i j (x : E4) => z i j + a i j • x
    (∀ i j, IsOpen (W (i,j)) ∧ IsActualOverlapCompactExhaustion (W (i,j)) (K (i,j))) →
    (∀ i j, 0 < a i j) →
    ∀ (h : (I × I) → ℕ → E4 → Matrix2)
      (D : (I × I) → ℕ → Fin 4 → E4 → Matrix2)
      (t r : ℕ → ℕ) (start : (I × I) → ℕ)
      (L : (ij : I × I) → (n : ℕ) → OverlapWindowLimit (K ij n))
      (hLim : (I × I) → E4 → Matrix2) (DLim : (I × I) → Fin 4 → E4 → Matrix2),
      StrictMono t → StrictMono r →
      ExhaustedOverlapRowsOf W K
        (fun ij n => h ij (t (r (start ij + n))))
        (fun ij n => D ij (t (r (start ij + n)))) L hLim DLim →
      (∀ i j, ∀ᶠ n in atTop,
        ∀ x, x ∈ W (i,j) → h (i,j) n x ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) →
      (∀ i, ∀ᶠ n in atTop, ∀ x, x ∈ W (i,i) → h (i,i) n x = 1) →
      (∀ i j k, ∀ᶠ n in atTop, ∀ x, x ∈ W (i,j) → T i j x ∈ W (j,k) → x ∈ W (i,k) →
        h (i,j) n x * h (j,k) n (T i j x) = h (i,k) n x) →
      (∀ i j x, x ∈ W (i,j) → hLim (i,j) x ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) ∧
      (∀ i x, x ∈ W (i,i) → hLim (i,i) x = 1) ∧
      ∀ i j k x, x ∈ W (i,j) → T i j x ∈ W (j,k) → x ∈ W (i,k) →
        hLim (i,j) x * hLim (j,k) (T i j x) = hLim (i,k) x


open OriginalRelativeCoulombOverlapKeepsItsActualLimit (onAmbient)
open OriginalCoulombOverlapWindowsShareTheirActualSubsequence
  (OverlapWindowLimitOf the_same_actual_overlap_window_limit_keeps_its_same_special_unitary_values
    the_same_actual_overlap_window_limits_keep_their_same_affine_triple_law)
open private overlapWindowLimit_subsequence from
  KnotHolonomy.ProofExecution20261113.OriginalCoulombOverlapWindowsShareTheirActualSubsequence
open private diagonal_window_limit_eq_one from
  KnotHolonomy.ProofExecution20261113.OriginalCoulombOverlapExhaustionHasItsActualGlobalLimits

private def alignedWindowLimit {K : Set E4} (L : OverlapWindowLimit K) (delay N : ℕ) :
    OverlapWindowLimit K :=
  ⟨L.rep ∘ (fun n => N - delay + n), L.firstRep ∘ (fun n => N - delay + n),
    L.value, L.firstValue⟩

private theorem alignedWindowLimit_of {K : Set E4}
    {h : ℕ → E4 → Matrix2} {D : ℕ → Fin 4 → E4 → Matrix2}
    {t r : ℕ → ℕ} {L : OverlapWindowLimit K} {delay N : ℕ} (hDelay : delay ≤ N)
    (hL : OverlapWindowLimitOf (fun n => h (t (r (delay + n))))
      (fun n => D (t (r (delay + n)))) L) :
    OverlapWindowLimitOf (fun n => h (t (r (N + n))))
      (fun n => D (t (r (N + n)))) (alignedWindowLimit L delay N) := by
  have hShift : StrictMono (fun n : ℕ => N - delay + n) :=
    fun _ _ hmn => Nat.add_lt_add_left hmn _
  have hIndex (n : ℕ) : delay + (N - delay + n) = N + n := by omega
  simpa only [Function.comp_def, hIndex, alignedWindowLimit] using
    overlapWindowLimit_subsequence hL hShift

theorem the_actual_delayed_overlap_limits_keep_their_same_literal_affine_cocycle :
    ExpectedActualDelayedOverlapLimitsKeepTheirSameLiteralAffineCocycle.{u} := by
  intro I W K z a T hW ha h D t r start L hLim DLim ht hr hRows hSU hOne hTriple
  obtain ⟨hLocal, _, _, hEq, _⟩ := hRows
  have hSubset (ij : I × I) (n : ℕ) : interior (K ij n) ⊆ W ij :=
    interior_subset.trans (((hW ij.1 ij.2).2.1 n).2.1)
  have hStage (bound N : ℕ) (hBound : bound ≤ N) (n : ℕ) : bound ≤ t (r (N + n)) :=
    hBound.trans ((Nat.le_add_right N n).trans ((hr.id_le _).trans (ht.id_le _)))
  have hAligned (ij : I × I) (window N : ℕ) (hStart : start ij ≤ N) :
      OverlapWindowLimitOf (fun n => h ij (t (r (N + n))))
        (fun n => D ij (t (r (N + n)))) (alignedWindowLimit (L ij window) (start ij) N) :=
    alignedWindowLimit_of hStart (hLocal ij window)
  refine ⟨?_, ?_, ?_⟩
  · intro i j x hx
    obtain ⟨window, hxWindow⟩ := (hW i j).2.2 x hx
    obtain ⟨bound, hBound⟩ := eventually_atTop.1 (hSU i j)
    let N := max bound (start (i, j))
    rw [← hEq (i, j) window hxWindow]
    exact the_same_actual_overlap_window_limit_keeps_its_same_special_unitary_values
      (K (i, j) window) (interior (K (i, j) window)) ((hW i j).2.1 window).1
      isOpen_interior interior_subset (fun n => h (i, j) (t (r (N + n))))
      (fun n => D (i, j) (t (r (N + n)))) (alignedWindowLimit (L (i, j) window) (start (i, j)) N)
      (hAligned (i, j) window N (le_max_right _ _))
      (fun n y hy => hBound _ (hStage bound N (le_max_left _ _) n) y (hSubset (i, j) window hy))
      x hxWindow
  · intro i x hx
    obtain ⟨window, hxWindow⟩ := (hW i i).2.2 x hx
    obtain ⟨bound, hBound⟩ := eventually_atTop.1 (hOne i)
    let N := max bound (start (i, i))
    rw [← hEq (i, i) window hxWindow]
    exact diagonal_window_limit_eq_one ((hW i i).2.1 window).1 isOpen_interior interior_subset
      (hAligned (i, i) window N (le_max_right _ _))
      (fun n y hy => hBound _ (hStage bound N (le_max_left _ _) n) y (hSubset (i, i) window hy))
      hxWindow
  · intro i j k x hx hy hz
    obtain ⟨n₁, hx₁⟩ := (hW i j).2.2 x hx
    obtain ⟨n₂, hx₂⟩ := (hW j k).2.2 (T i j x) hy
    obtain ⟨n₃, hx₃⟩ := (hW i k).2.2 x hz
    obtain ⟨bound, hBound⟩ := eventually_atTop.1 (hTriple i j k)
    -- Choose one index for all three overlap rows before applying the affine stage law.
    let N := max (max bound (start (i, j))) (max (start (j, k)) (start (i, k)))
    have hBoundN : bound ≤ N := (le_max_left _ _).trans (le_max_left _ _)
    have hStart₁ : start (i, j) ≤ N := (le_max_right _ _).trans (le_max_left _ _)
    have hStart₂ : start (j, k) ≤ N := (le_max_left _ _).trans (le_max_right _ _)
    have hStart₃ : start (i, k) ≤ N := (le_max_right _ _).trans (le_max_right _ _)
    let U := (interior (K (i, j) n₁) ∩ (T i j) ⁻¹' interior (K (j, k) n₂)) ∩
      interior (K (i, k) n₃)
    have hT : Continuous (T i j) := by
      dsimp only [T]
      fun_prop
    have hU : IsOpen U :=
      (isOpen_interior.inter (isOpen_interior.preimage hT)).inter isOpen_interior
    have hU₁ : U ⊆ K (i, j) n₁ := fun _ hyU => interior_subset hyU.1.1
    have hU₂ : (T i j) '' U ⊆ K (j, k) n₂ := by
      rintro y ⟨w, hw, rfl⟩
      exact interior_subset hw.1.2
    have hU₃ : U ⊆ K (i, k) n₃ := fun _ hyU => interior_subset hyU.2
    rw [← hEq (i, j) n₁ hx₁, ← hEq (j, k) n₂ hx₂, ← hEq (i, k) n₃ hx₃]
    exact (the_same_actual_overlap_window_limits_keep_their_same_affine_triple_law
      (K (i, j) n₁) (K (j, k) n₂) (K (i, k) n₃) U (z i j) (a i j)
      ((hW i j).2.1 n₁).1 ((hW j k).2.1 n₂).1 ((hW i k).2.1 n₃).1 hU (ha i j)
      hU₁ hU₂ hU₃
      (fun n => h (i, j) (t (r (N + n)))) (fun n => h (j, k) (t (r (N + n))))
      (fun n => h (i, k) (t (r (N + n)))) (fun n => D (i, j) (t (r (N + n))))
      (fun n => D (j, k) (t (r (N + n)))) (fun n => D (i, k) (t (r (N + n))))
      (alignedWindowLimit (L (i, j) n₁) (start (i, j)) N)
      (alignedWindowLimit (L (j, k) n₂) (start (j, k)) N)
      (alignedWindowLimit (L (i, k) n₃) (start (i, k)) N)
      (hAligned (i, j) n₁ N hStart₁) (hAligned (j, k) n₂ N hStart₂) (hAligned (i, k) n₃ N hStart₃)
      (fun n y hyU => hBound _ (hStage bound N hBoundN n) y
        (hSubset (i, j) n₁ hyU.1.1) (hSubset (j, k) n₂ hyU.1.2) (hSubset (i, k) n₃ hyU.2))).2
      x ⟨⟨hx₁, hx₂⟩, hx₃⟩

end KnotHolonomy.ProofExecution20261113.OriginalDelayedCoulombOverlapsKeepTheirActualAffineCocycle
