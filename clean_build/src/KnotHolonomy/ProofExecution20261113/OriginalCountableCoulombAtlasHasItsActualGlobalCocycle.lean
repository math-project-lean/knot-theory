import KnotHolonomy.ProofExecution20261113.OriginalCoulombOverlapExhaustionHasItsActualGlobalLimits
import KnotHolonomy.ProofExecution20261113.OriginalCountableCoulombOverlapsHaveTheirActualGlobalLimits
import KnotHolonomy.ProofExecution20261113.OriginalDelayedCoulombOverlapsKeepTheirActualAffineCocycle

noncomputable section
open Set Filter MeasureTheory Matrix
open scoped _root_.Topology ENNReal ContDiff BigOperators BoundedContinuousFunction Matrix Matrix.Norms.Elementwise
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false

namespace KnotHolonomy.ProofExecution20261113.OriginalCountableCoulombAtlasHasItsActualGlobalCocycle

universe u

open KnotHolonomy.Analysis.SU2AngularConnection (Matrix2)
open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (E4)
open OriginalRelativeCoulombOverlapKeepsItsActualLimit (MatrixOverlapJet)
open OriginalCoulombOverlapWindowsShareTheirActualSubsequence (OverlapWindowLimit)
open OriginalCoulombOverlapExhaustionHasItsActualGlobalLimits
  (IsActualOverlapCompactExhaustion ExhaustedOverlapRowsOf)

def ExpectedActualCountableCoulombAtlasHasItsSameGlobalCocycle : Prop :=
  ∀ (I : Type u) [Countable I] (W : I × I → Set E4) (K : I × I → ℕ → Set E4)
    (z : I → I → E4) (a : I → I → ℝ),
    let T := fun i j (x : E4) => z i j + a i j • x
    (∀ i j, IsOpen (W (i,j)) ∧ IsActualOverlapCompactExhaustion (W (i,j)) (K (i,j))) →
    (∀ i j, 0 < a i j) →
    ∀ (h : (I × I) → ℕ → E4 → Matrix2)
      (D : (I × I) → ℕ → Fin 4 → E4 → Matrix2)
      (Q : (I × I) → ℕ → Fin 4 → Fin 4 → E4 → Matrix2)
      (M : (I × I) → ℝ),
      (∀ ij, 0 ≤ M ij) →
      (∀ ij, ∀ᶠ n in atTop,
        MatrixOverlapJet (W ij) (h ij n) (D ij n) (Q ij n) ∧
        (eLpNorm (h ij n) 6 ((volume : Measure E4).restrict (W ij))).toReal ≤ M ij ∧
        (∀ k, (eLpNorm (D ij n k) 6 ((volume : Measure E4).restrict (W ij))).toReal ≤ M ij) ∧
        (∀ j k, (eLpNorm (Q ij n j k) 6 ((volume : Measure E4).restrict (W ij))).toReal ≤ M ij)) →
      (∀ i j, ∀ᶠ n in atTop,
        ∀ x, x ∈ W (i,j) → h (i,j) n x ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) →
      (∀ i, ∀ᶠ n in atTop, ∀ x, x ∈ W (i,i) → h (i,i) n x = 1) →
      (∀ i j k, ∀ᶠ n in atTop, ∀ x, x ∈ W (i,j) → T i j x ∈ W (j,k) → x ∈ W (i,k) →
        h (i,j) n x * h (j,k) n (T i j x) = h (i,k) n x) →
      ∀ (t : ℕ → ℕ), StrictMono t →
        ∃ (r : ℕ → ℕ) (start : (I × I) → ℕ)
          (L : (ij : I × I) → (n : ℕ) → OverlapWindowLimit (K ij n))
          (hLim : (I × I) → E4 → Matrix2) (DLim : (I × I) → Fin 4 → E4 → Matrix2),
          StrictMono r ∧
          ExhaustedOverlapRowsOf W K
            (fun ij n => h ij (t (r (start ij + n))))
            (fun ij n => D ij (t (r (start ij + n)))) L hLim DLim ∧
          (∀ i j x, x ∈ W (i,j) → hLim (i,j) x ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) ∧
          (∀ i x, x ∈ W (i,i) → hLim (i,i) x = 1) ∧
          ∀ i j k x, x ∈ W (i,j) → T i j x ∈ W (j,k) → x ∈ W (i,k) →
            hLim (i,j) x * hLim (j,k) (T i j x) = hLim (i,k) x

theorem the_actual_countable_coulomb_atlas_has_its_same_global_cocycle :
    ExpectedActualCountableCoulombAtlasHasItsSameGlobalCocycle.{u} := by
  intro I _ W K z a T hWindows hPositive h D Q M hM hBounds hSU hOne hTriple t ht
  obtain ⟨r, start, L, hLim, DLim, hr, hRows⟩ :=
    OriginalCountableCoulombOverlapsHaveTheirActualGlobalLimits.the_actual_countable_coulomb_overlaps_have_their_same_global_limits.{u}
      (I × I) W K (fun ij => hWindows ij.1 ij.2) h D Q M hM hBounds t ht
  have hLaws :=
    OriginalDelayedCoulombOverlapsKeepTheirActualAffineCocycle.the_actual_delayed_overlap_limits_keep_their_same_literal_affine_cocycle.{u}
      I W K z a hWindows hPositive h D t r start L hLim DLim ht hr hRows hSU hOne hTriple
  exact ⟨r, start, L, hLim, DLim, hr, hRows, hLaws⟩

end KnotHolonomy.ProofExecution20261113.OriginalCountableCoulombAtlasHasItsActualGlobalCocycle
