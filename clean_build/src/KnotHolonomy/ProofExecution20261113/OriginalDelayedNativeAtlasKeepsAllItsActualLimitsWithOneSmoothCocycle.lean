import KnotHolonomy.ProofExecution20261113.OriginalFiniteCoulombAtlasHasItsCommonNativeLimit
import KnotHolonomy.ProofExecution20261113.OriginalNativeAtlasLimitSuppliesItsActualSmallWindowRows
import KnotHolonomy.ProofExecution20261113.OriginalCoulombOverlapExhaustionHasItsActualGlobalLimits
import KnotHolonomy.ProofExecution20261113.OriginalPhysicalStageOverlapsKeepTheirActualClassicalConvergence
import KnotHolonomy.ProofExecution20261113.OriginalCountableCoulombAtlasHasItsActualGlobalCocycle
import KnotHolonomy.ProofExecution20261113.OriginalDelayedCoulombAtlasGivesItsActualSmoothOverlapFromTheSameStages

noncomputable section
open Set Filter MeasureTheory Matrix
open scoped _root_.Topology ContDiff ENNReal BigOperators InnerProductSpace Matrix Matrix.Norms.Elementwise
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false

namespace KnotHolonomy.ProofExecution20261113.OriginalDelayedNativeAtlasKeepsAllItsActualLimitsWithOneSmoothCocycle

universe u
open KnotHolonomy.Analysis.SU2AngularConnection (Matrix2)
open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (E4 V Ball)
open OriginalUnitBallP3FirstJetsDescendToTheirActualP2Trace (Jet)
open OriginalCoulombOverlapHasItsActualRelativeGauge
  (overlapGaugeValue overlapRelativeRow overlapRelativeSecondRow)
open OriginalRelativeCoulombOverlapKeepsItsActualLimit (MatrixOverlapJet)
open OriginalCoulombOverlapWindowsShareTheirActualSubsequence (OverlapWindowLimit)
open OriginalCoulombOverlapExhaustionHasItsActualGlobalLimits
  (IsActualOverlapCompactExhaustion ExhaustedOverlapRowsOf)
open OriginalFiniteCoulombAtlasHasItsCommonNativeLimit
  (NativeCoulombStage NativeCoulombLimit NativeCoulombLimitOf)
open OriginalNativeAtlasLimitSuppliesItsActualSmallWindowRows
  (nativeLimitValue actualStageNativeValue)
open OriginalWeakPolarComparisonCarriesItsActualSobolevJets (derivativeRow)

def ExpectedActualDelayedNativeAtlasKeepsItsSameLimitsWithOneSmoothCocycle : Prop :=
  ∀ (I : Type u) [Countable I] (K O P U : I → Set E4) (z : I → I → E4) (a : I → I → ℝ)
    (Kex : (I × I) → ℕ → Set E4),
    let T := fun i j (x : E4) => z i j + a i j • x
    let W := fun ij : I × I => U ij.1 ∩ T ij.1 ij.2 ⁻¹' U ij.2
    (∀ i, IsCompact (K i) ∧ IsOpen (O i) ∧ O i ⊆ K i ∧ O i ⊆ Ball ∧
      IsOpen (U i) ∧ U i ⊆ O i) →
    (∀ i j, 0 < a i j) →
    (∀ ij, IsOpen (W ij) ∧ IsActualOverlapCompactExhaustion (W ij) (Kex ij)) →
    ∀ (m : ℕ) (basis : OrthonormalBasis (Fin m) ℝ V) (X : Submodule ℝ (Jet 2))
      (stage : I → ℕ → NativeCoulombStage X) (L : ∀ i, NativeCoulombLimit (K i) m)
      (start : I → ℕ) (C : (I × I) → ℝ),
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
      (∀ i, NativeCoulombLimitOf (O i) (P i) basis (fun n => stage i (start i + n)) (L i)) →
      (∀ ij, 0 ≤ C ij) →
      (∀ ij, ∀ᶠ n in atTop,
        let ν := (volume : Measure E4).restrict (W ij)
        MatrixOverlapJet (W ij) (h ij n) (D ij n) (Q ij n) ∧
        (eLpNorm (h ij n) 6 ν).toReal ≤ C ij ∧
        (∀ k, (eLpNorm (D ij n k) 6 ν).toReal ≤ C ij) ∧
        ∀ l k, (eLpNorm (Q ij n l k) 6 ν).toReal ≤ C ij) →
      (∀ ij n x, x ∈ W ij → h ij n x ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) →
      (∀ i n x, x ∈ W (i,i) → h (i,i) n x = 1) →
      (∀ i j k n x, x ∈ W (i,j) → T i j x ∈ W (j,k) → x ∈ W (i,k) →
        h (i,j) n x * h (j,k) n (T i j x) = h (i,k) n x) →
      ∃ (r : ℕ → ℕ) (startH : (I × I) → ℕ) (Lh : ∀ ij n, OverlapWindowLimit (Kex ij n))
        (H : (I × I) → E4 → Matrix2) (DH : (I × I) → Fin 4 → E4 → Matrix2),
        let Lr (i : I) : NativeCoulombLimit (K i) m :=
          ⟨(L i).reps ∘ (fun n => r (start i + n) - start i), (L i).value, (L i).jet⟩
        StrictMono r ∧
        (∀ i, NativeCoulombLimitOf (O i) (P i) basis
          (fun n => stage i (r (start i + n))) (Lr i)) ∧
        ExhaustedOverlapRowsOf W Kex
          (fun ij n => h ij (r (startH ij + n))) (fun ij n => D ij (r (startH ij + n))) Lh H DH ∧
        (∀ ij x, x ∈ W ij → H ij x ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) ∧
        (∀ i x, x ∈ W (i,i) → H (i,i) x = 1) ∧
        (∀ i j k x, x ∈ W (i,j) → T i j x ∈ W (j,k) → x ∈ W (i,k) →
          H (i,j) x * H (j,k) (T i j x) = H (i,k) x) ∧
        (∀ i k, ContDiffOn ℝ ∞ (A i k) (O i)) ∧
        ∀ i j, ContDiffOn ℝ ∞ (H (i,j)) (W (i,j)) ∧
          (∀ k, ContDiffOn ℝ ∞ (DH (i,j) k) (W (i,j))) ∧
          ∀ k x, x ∈ W (i,j) →
            derivativeRow (H (i,j)) k x = DH (i,j) k x ∧
            derivativeRow (H (i,j)) k x = overlapRelativeRow (H (i,j)) (A i) (B i j) k x

open OriginalCountableCoulombAtlasHasItsActualGlobalCocycle
  (the_actual_countable_coulomb_atlas_has_its_same_global_cocycle)
open OriginalDelayedCoulombAtlasGivesItsActualSmoothOverlapFromTheSameStages
  (the_actual_delayed_coulomb_atlas_gives_its_same_smooth_overlap_from_the_same_stages)
open private nativeLimit_subsequence from
  KnotHolonomy.ProofExecution20261113.OriginalFiniteCoulombAtlasHasItsCommonNativeLimit

set_option maxRecDepth 4096
set_option maxHeartbeats 5000000 in
/-- Use one overlap refinement for all delayed charts, keeping their original value and jet. -/
theorem the_actual_delayed_native_atlas_keeps_its_same_limits_with_one_smooth_cocycle :
    ExpectedActualDelayedNativeAtlasKeepsItsSameLimitsWithOneSmoothCocycle.{u} := by
  intro I _ K O P U z a Kex T W hDomain hPositive hWindows m basis X stage L start C
    gauges h v jv b jb D Q A B hNative hC hJets hSU hSelf hTriple
  obtain ⟨r, startH, Lh, H, DH, hr, hRows, hHUnitary, hHSelf, hHTriple⟩ :=
    the_actual_countable_coulomb_atlas_has_its_same_global_cocycle.{u}
      I W Kex z a (fun i j => hWindows (i,j)) hPositive h D Q C hC hJets
      (fun i j => Eventually.of_forall (hSU (i,j)))
      (fun i => Eventually.of_forall (hSelf i))
      (fun i j k => Eventually.of_forall (hTriple i j k)) id strictMono_id
  have hHUnitaryPair (ij : I × I) (x : E4) (hx : x ∈ W ij) :
      H ij x ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := by
    obtain ⟨i, j⟩ := ij
    exact hHUnitary i j x hx
  let shift (i : I) (n : ℕ) := r (start i + n) - start i
  have hStartLe (i : I) (n : ℕ) : start i ≤ r (start i + n) :=
    (Nat.le_add_right (start i) n).trans (hr.id_le _)
  have hShiftIndex (i : I) (n : ℕ) : start i + shift i n = r (start i + n) :=
    Nat.add_sub_of_le (hStartLe i n)
  let Lr (i : I) : NativeCoulombLimit (K i) m :=
    ⟨(L i).reps ∘ shift i, (L i).value, (L i).jet⟩
  have hRefined (i : I) :
      NativeCoulombLimitOf (O i) (P i) basis (fun n => stage i (r (start i + n))) (Lr i) := by
    have hShiftMono : StrictMono (shift i) := by
      intro n n' hn
      have hLt := hr (Nat.add_lt_add_left hn (start i))
      have hLe := hStartLe i n
      change r (start i + n) - start i < r (start i + n') - start i
      omega
    have hSameStage : (fun n => stage i (start i + n)) ∘ shift i =
        (fun n => stage i (r (start i + n))) := by
      funext n
      change stage i (start i + shift i n) = stage i (r (start i + n))
      rw [hShiftIndex i n]
    rw [← hSameStage]
    exact nativeLimit_subsequence (hNative i) hShiftMono
  have hSmooth := the_actual_delayed_coulomb_atlas_gives_its_same_smooth_overlap_from_the_same_stages.{u}
    I K O P U z a Kex hDomain hPositive (fun ij => (hWindows ij).2)
    m basis X stage Lr r start startH Lh H DH hr hRefined
    (fun ij => (hJets ij).mono (fun _ hn => hn.1)) hRows hHUnitaryPair
  exact ⟨r, startH, Lh, H, DH, hr, hRefined, hRows, hHUnitaryPair, hHSelf, hHTriple,
    hSmooth.1, hSmooth.2⟩

end KnotHolonomy.ProofExecution20261113.OriginalDelayedNativeAtlasKeepsAllItsActualLimitsWithOneSmoothCocycle

