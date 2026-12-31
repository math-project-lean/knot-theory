import KnotHolonomy.ProofExecution20261113.OriginalNativeAtlasLimitSuppliesItsActualSmallWindowRows
import KnotHolonomy.ProofExecution20261113.OriginalCoulombOverlapExhaustionHasItsActualGlobalLimits
import KnotHolonomy.ProofExecution20261113.OriginalPhysicalStageOverlapsKeepTheirActualClassicalConvergence
import KnotHolonomy.ProofExecution20261113.OriginalDelayedCoulombOverlapKeepsItsActualWeakJet
import KnotHolonomy.ProofExecution20261113.OriginalDelayedCoulombAtlasKeepsItsActualSmoothRows

noncomputable section
open Set Filter MeasureTheory Matrix
open scoped _root_.Topology ContDiff ENNReal BigOperators Matrix Matrix.Norms.Elementwise
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false

namespace KnotHolonomy.ProofExecution20261113.OriginalDelayedCoulombAtlasGivesItsActualSmoothOverlapFromTheSameStages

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

open OriginalWeakPolarComparisonCarriesItsActualSobolevJets (derivativeRow)

def ExpectedActualDelayedCoulombAtlasGivesItsSameSmoothOverlapFromTheSameStages : Prop :=
  ∀ (I : Type u) (K O P U : I → Set E4) (z : I → I → E4) (a : I → I → ℝ)
    (Kex : (I × I) → ℕ → Set E4),
    let T := fun i j (x : E4) => z i j + a i j • x
    let W := fun ij : I × I => U ij.1 ∩ T ij.1 ij.2 ⁻¹' U ij.2
    (∀ i, IsCompact (K i) ∧ IsOpen (O i) ∧ O i ⊆ K i ∧ O i ⊆ Ball ∧
      IsOpen (U i) ∧ U i ⊆ O i) →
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
      let B := fun i j k x => a i j • A j k (T i j x)
      StrictMono g →
      (∀ i, NativeCoulombLimitOf (O i) (P i) basis
        (fun n => stage i (g (startC i + n))) (L i)) →
      (∀ ij, ∀ᶠ n in atTop, MatrixOverlapJet (W ij) (h ij n) (D ij n) (Q ij n)) →
      ExhaustedOverlapRowsOf W Kex
        (fun ij n => h ij (g (startH ij + n)))
        (fun ij n => D ij (g (startH ij + n))) Lh H DH →
      (∀ ij x, x ∈ W ij → H ij x ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) →
      (∀ i k, ContDiffOn ℝ ∞ (A i k) (O i)) ∧
      ∀ i j, ContDiffOn ℝ ∞ (H (i,j)) (W (i,j)) ∧
        (∀ k, ContDiffOn ℝ ∞ (DH (i,j) k) (W (i,j))) ∧
        ∀ k x, x ∈ W (i,j) →
          derivativeRow (H (i,j)) k x = DH (i,j) k x ∧
          derivativeRow (H (i,j)) k x = overlapRelativeRow (H (i,j)) (A i) (B i j) k x

set_option maxHeartbeats 2500000

open OriginalDelayedCoulombOverlapKeepsItsActualWeakJet
  (the_actual_delayed_coulomb_overlap_keeps_its_same_weak_jet)
open OriginalDelayedCoulombAtlasKeepsItsActualSmoothRows
  (the_actual_delayed_coulomb_atlas_keeps_its_same_smooth_rows)

/-- Smooth the overlap rows supplied by the original native and overlap stage tails. -/
theorem the_actual_delayed_coulomb_atlas_gives_its_same_smooth_overlap_from_the_same_stages :
    ExpectedActualDelayedCoulombAtlasGivesItsSameSmoothOverlapFromTheSameStages.{u} := by
  intro I K O P U z a Kex T W hDomain hPositive hExhaustion m basis X stage L g startC startH
    Lh H DH u h v jv b jb D Q A B hg hNative hJets hOverlap hSU
  have hWeakDomain (i : I) :
      IsCompact (K i) ∧ IsOpen (U i) ∧ U i ⊆ Ball ∧ U i ⊆ O i ∧ O i ⊆ K i := by
    obtain ⟨hK, _, hOK, hOBall, hU, hUO⟩ := hDomain i
    exact ⟨hK, hU, hUO.trans hOBall, hUO, hOK⟩
  have hWeak := the_actual_delayed_coulomb_overlap_keeps_its_same_weak_jet.{u}
    I K O P U z a Kex hWeakDomain hPositive hExhaustion m basis X stage L g startC startH
    Lh H DH hg hNative hJets hOverlap hSU
  exact the_actual_delayed_coulomb_atlas_keeps_its_same_smooth_rows.{u}
    I K O P U z a hDomain m basis X stage L g startC H DH hNative
    (fun ij => ⟨hOverlap.2.1 ij, hSU ij⟩)
    (fun i j => ⟨(hWeak i j).1, (hWeak i j).2.2⟩)

end KnotHolonomy.ProofExecution20261113.OriginalDelayedCoulombAtlasGivesItsActualSmoothOverlapFromTheSameStages
