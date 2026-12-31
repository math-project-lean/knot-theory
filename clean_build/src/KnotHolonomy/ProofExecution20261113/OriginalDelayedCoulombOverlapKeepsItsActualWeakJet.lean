import KnotHolonomy.ProofExecution20261113.OriginalNativeAtlasLimitSuppliesItsActualSmallWindowRows
import KnotHolonomy.ProofExecution20261113.OriginalCoulombOverlapExhaustionHasItsActualGlobalLimits
import KnotHolonomy.ProofExecution20261113.OriginalDelayedChartLimitsSupplyTheirActualAffineOverlapRows
import KnotHolonomy.ProofExecution20261113.OriginalDelayedOverlapLimitsKeepTheirActualShiftedRepresentatives

noncomputable section
open Set Filter MeasureTheory Matrix
open scoped _root_.Topology ContDiff ENNReal BigOperators Matrix Matrix.Norms.Elementwise
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false

namespace KnotHolonomy.ProofExecution20261113.OriginalDelayedCoulombOverlapKeepsItsActualWeakJet

universe u

open KnotHolonomy.Analysis.SU2AngularConnection (Matrix2)
open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (E4 V Ball)
open OriginalUnitBallP3FirstJetsDescendToTheirActualP2Trace (Jet)
open OriginalCoulombOverlapHasItsActualRelativeGauge
  (overlapGaugeValue overlapRelativeRow overlapRelativeSecondRow overlapRelativeW26)
open OriginalRelativeCoulombOverlapKeepsItsActualLimit (MatrixOverlapJet)
open OriginalCoulombOverlapWindowsShareTheirActualSubsequence (OverlapWindowLimit)
open OriginalCoulombOverlapExhaustionHasItsActualGlobalLimits
  (IsActualOverlapCompactExhaustion ExhaustedOverlapRowsOf)
open OriginalFiniteCoulombAtlasHasItsCommonNativeLimit
  (NativeCoulombStage NativeCoulombLimit NativeCoulombLimitOf)
open OriginalNativeAtlasLimitSuppliesItsActualSmallWindowRows
  (nativeLimitValue nativeLimitOrderedJet actualStageNativeValue)

def ExpectedActualDelayedCoulombOverlapKeepsItsSameWeakJet : Prop :=
  ∀ (I : Type u) (K O P U : I → Set E4) (z : I → I → E4) (a : I → I → ℝ)
    (Kex : (I × I) → ℕ → Set E4),
    let T := fun i j (x : E4) => z i j + a i j • x
    let W := fun ij : I × I => U ij.1 ∩ T ij.1 ij.2 ⁻¹' U ij.2
    (∀ i, IsCompact (K i) ∧ IsOpen (U i) ∧ U i ⊆ Ball ∧ U i ⊆ O i ∧ O i ⊆ K i) →
    (∀ i j, 0 < a i j) →
    (∀ ij, IsActualOverlapCompactExhaustion (W ij) (Kex ij)) →
    ∀ (m : ℕ) (basis : OrthonormalBasis (Fin m) ℝ V) (X : Submodule ℝ (Jet 2))
      (stage : I → ℕ → NativeCoulombStage X) (L : ∀ i, NativeCoulombLimit (K i) m)
      (g : ℕ → ℕ) (startC : I → ℕ) (startH : (I × I) → ℕ)
      (Lh : ∀ ij n, OverlapWindowLimit (Kex ij n))
      (H : (I × I) → E4 → Matrix2) (DH : (I × I) → Fin 4 → E4 → Matrix2),
      let u := fun i n => (stage i n).aGauge
      let h := fun (ij : I × I) n =>
        overlapGaugeValue (u ij.1 n) (u ij.2 n ∘ T ij.1 ij.2)
      let v := fun i n => actualStageNativeValue (stage i) n
      let jv := fun i n l k (x : E4) => (((stage i n).a k).val.2 l : E4 → V) x
      let b := fun i j n k x => a i j • v j n k (T i j x)
      let jb := fun i j n l k x => (a i j)^2 • jv j n l k (T i j x)
      let D := fun (ij : I × I) n => overlapRelativeRow (h ij n) (v ij.1 n) (b ij.1 ij.2 n)
      let Q := fun (ij : I × I) n =>
        overlapRelativeSecondRow (h ij n) (v ij.1 n) (b ij.1 ij.2 n) (jv ij.1 n) (jb ij.1 ij.2 n)
      let A := fun i => nativeLimitValue basis (L i)
      let J := fun i => nativeLimitOrderedJet basis (L i)
      let B := fun i j k x => a i j • A j k (T i j x)
      let JB := fun i j l k x => (a i j)^2 • J j l k (T i j x)
      StrictMono g →
      (∀ i, NativeCoulombLimitOf (O i) (P i) basis
        (fun n => stage i (g (startC i + n))) (L i)) →
      (∀ ij, ∀ᶠ n in atTop, MatrixOverlapJet (W ij) (h ij n) (D ij n) (Q ij n)) →
      ExhaustedOverlapRowsOf W Kex
        (fun ij n => h ij (g (startH ij + n)))
        (fun ij n => D ij (g (startH ij + n))) Lh H DH →
      (∀ ij x, x ∈ W ij → H ij x ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) →
      ∀ i j,
        (∀ k x, x ∈ W (i,j) → DH (i,j) k x = overlapRelativeRow (H (i,j)) (A i) (B i j) k x) ∧
        overlapRelativeW26 (W (i,j)) (H (i,j)) (A i) (B i j) (J i) (JB i j) ∧
        MatrixOverlapJet (W (i,j)) (H (i,j)) (DH (i,j))
          (overlapRelativeSecondRow (H (i,j)) (A i) (B i j) (J i) (JB i j))

open OriginalExhaustedCoulombOverlapKeepsItsActualWeakJet
  (the_same_actual_exhausted_overlap_has_its_identical_physical_weak_second_jet)

theorem the_actual_delayed_coulomb_overlap_keeps_its_same_weak_jet :
    ExpectedActualDelayedCoulombOverlapKeepsItsSameWeakJet.{u} := by
  intro I K O P U z a Kex T W hDomain hPositive hExhaustion m basis X stage L g startC startH
    Lh H DH u h v jv b jb D Q A J B JB hg hNative hJets hOverlap hSU
  choose cutoff hCutoff using fun ij => eventually_atTop.1 (hJets ij)
  -- Align the two native chart tails, the overlap tail and the eventual weak row.
  let q (ij : I × I) := max (startH ij) (max (max (startC ij.1) (startC ij.2)) (cutoff ij))
  have hOverlapStart (ij : I × I) : startH ij ≤ q ij := le_max_left _ _
  have hReadStart (i j : I) : startC i ≤ q (i, j) ∧ startC j ≤ q (i, j) := by
    have hBoth : max (startC i) (startC j) ≤ q (i, j) :=
      (le_max_left _ _).trans (le_max_right _ _)
    exact ⟨(le_max_left _ _).trans hBoth, (le_max_right _ _).trans hBoth⟩
  have hStageJet (ij : I × I) (n : ℕ) :
      MatrixOverlapJet (W ij) (h ij (g (q ij + n))) (D ij (g (q ij + n))) (Q ij (g (q ij + n))) := by
    have hBefore : cutoff ij ≤ q ij := (le_max_right _ _).trans (le_max_right _ _)
    exact hCutoff ij _ (hBefore.trans ((Nat.le_add_right _ _).trans (hg.id_le _)))
  have hReads :=
    OriginalDelayedChartLimitsSupplyTheirActualAffineOverlapRows.the_actual_delayed_chart_limits_supply_their_same_affine_overlap_rows.{u}
      I K O P U z a hDomain hPositive m basis X stage L g startC q hNative hReadStart
  let Lshift (ij : I × I) (n : ℕ) : OverlapWindowLimit (Kex ij n) :=
    ⟨(Lh ij n).rep ∘ (fun k => q ij - startH ij + k),
      (Lh ij n).firstRep ∘ (fun k => q ij - startH ij + k),
      (Lh ij n).value, (Lh ij n).firstValue⟩
  have hShifted : ExhaustedOverlapRowsOf W Kex
      (fun ij n => h ij (g (q ij + n))) (fun ij n => D ij (g (q ij + n))) Lshift H DH :=
    OriginalDelayedOverlapLimitsKeepTheirActualShiftedRepresentatives.the_actual_delayed_overlap_limits_keep_their_same_shifted_representatives.{u}
      (I × I) W Kex h D Lh H DH g startH q hOverlapStart hOverlap
  have hPhysical := the_same_actual_exhausted_overlap_has_its_identical_physical_weak_second_jet
    (I × I) W Kex
    (fun ij n => u ij.1 (g (q ij + n))) (fun ij n => u ij.2 (g (q ij + n)) ∘ T ij.1 ij.2)
    (fun ij n => v ij.1 (g (q ij + n))) (fun ij n => b ij.1 ij.2 (g (q ij + n)))
    (fun ij => A ij.1) (fun ij => B ij.1 ij.2) (fun ij => J ij.1) (fun ij => JB ij.1 ij.2)
    Lshift H DH
    (fun ij => ⟨(hReads ij.1 ij.2).1, (hReads ij.1 ij.2).2.1, hExhaustion ij⟩)
    hShifted (fun ij n k => ((hStageJet ij n).2.1 k).2) hSU
    (fun ij => (hReads ij.1 ij.2).2.2.1)
    (fun ij => (hReads ij.1 ij.2).2.2.2.1)
    (fun ij => (hReads ij.1 ij.2).2.2.2.2)
  exact fun i j => hPhysical (i, j)

end KnotHolonomy.ProofExecution20261113.OriginalDelayedCoulombOverlapKeepsItsActualWeakJet
