import KnotHolonomy.ProofExecution20261113.OriginalNativeAtlasLimitSuppliesItsActualSmallWindowRows
import KnotHolonomy.ProofExecution20261113.OriginalOrbitNativeStrongLimitsKeepTheirActualOverlapReads
import KnotHolonomy.ProofExecution20261113.OriginalObservedAxisChartsSupplyTheirActualLocalGaugeRows
import KnotHolonomy.ProofExecution20261113.OriginalAffineCoulombChartsHaveTheirCommonPullbackOverlap

noncomputable section
open Set Filter MeasureTheory Matrix
open scoped _root_.Topology ContDiff ENNReal BigOperators Matrix Matrix.Norms.Elementwise
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false

namespace KnotHolonomy.ProofExecution20261113.OriginalDelayedChartLimitsSupplyTheirActualAffineOverlapRows

universe u

open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (E4 V Ball)
open OriginalUnitBallP3FirstJetsDescendToTheirActualP2Trace (Jet)
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (matrixRead)
open OriginalCoulombOverlapHasItsActualRelativeGauge (overlapWeakDerivative)
open OriginalExhaustedCoulombOverlapKeepsItsActualWeakJet (StrongLocalSix)
open OriginalFiniteCoulombAtlasHasItsCommonNativeLimit
  (NativeCoulombStage NativeCoulombLimit NativeCoulombLimitOf)
open OriginalNativeAtlasLimitSuppliesItsActualSmallWindowRows
  (nativeLimitValue nativeLimitOrderedJet actualStageNativeValue)

def ExpectedActualDelayedChartLimitsSupplyTheirSameAffineOverlapRows : Prop :=
  ∀ (I : Type u) (K O P U : I → Set E4) (z : I → I → E4) (a : I → I → ℝ),
    let T := fun i j (x : E4) => z i j + a i j • x
    let W := fun ij : I × I => U ij.1 ∩ T ij.1 ij.2 ⁻¹' U ij.2
    (∀ i, IsCompact (K i) ∧ IsOpen (U i) ∧ U i ⊆ Ball ∧ U i ⊆ O i ∧ O i ⊆ K i) →
    (∀ i j, 0 < a i j) →
    ∀ (m : ℕ) (basis : OrthonormalBasis (Fin m) ℝ V) (X : Submodule ℝ (Jet 2))
      (stage : I → ℕ → NativeCoulombStage X) (L : ∀ i, NativeCoulombLimit (K i) m)
      (g : ℕ → ℕ) (startC : I → ℕ) (q : (I × I) → ℕ),
      let A := fun i => nativeLimitValue basis (L i)
      let J := fun i => nativeLimitOrderedJet basis (L i)
      let B := fun i j k x => a i j • A j k (T i j x)
      let JB := fun i j l k x => (a i j) ^ 2 • J j l k (T i j x)
      (∀ i, NativeCoulombLimitOf (O i) (P i) basis
        (fun n => stage i (g (startC i + n))) (L i)) →
      (∀ i j, startC i ≤ q (i,j) ∧ startC j ≤ q (i,j)) →
      ∀ i j, let μW : Measure E4 := volume.restrict (W (i,j))
        IsOpen (W (i,j)) ∧ W (i,j) ⊆ Ball ∧
        (∀ k, ContinuousOn (A i k) (W (i,j)) ∧ ContinuousOn (B i j k) (W (i,j)) ∧
          MemLp (A i k) ⊤ μW ∧ MemLp (B i j k) ⊤ μW) ∧
        (∀ k,
          StrongLocalSix (W (i,j)) (fun n => actualStageNativeValue (stage i) (g (q (i,j) + n)) k) (A i k) ∧
          StrongLocalSix (W (i,j)) (fun n x =>
            a i j • actualStageNativeValue (stage j) (g (q (i,j) + n)) k (T i j x)) (B i j k)) ∧
        ∀ l k, MemLp (J i l k) 6 μW ∧ MemLp (JB i j l k) 6 μW ∧
          overlapWeakDerivative (W (i,j))
            (fun x => matrixRead (A i k x)) (fun x => matrixRead (J i l k x)) l ∧
          overlapWeakDerivative (W (i,j))
            (fun x => matrixRead (B i j k x)) (fun x => matrixRead (JB i j l k x)) l

set_option maxHeartbeats 2500000

open OriginalNativeAtlasLimitSuppliesItsActualSmallWindowRows
  (the_same_actual_atlas_limit_has_its_native_strong_six_read
    the_same_actual_atlas_limit_keeps_its_weak_ordered_rows_on_its_window)
open OriginalObservedAxisChartsSupplyTheirActualLocalGaugeRows
  (the_actual_native_weak_rows_supply_their_same_small_window_gauge_read)
open OriginalOrbitCoulombGaugesHaveTheirActualCrossOverlap (LocalNativeRowsOn)
open OriginalOrbitNativeStrongLimitsKeepTheirActualOverlapReads
  (the_actual_strong_six_reads_keep_the_same_affine_pullback)
open OriginalAffineCoulombChartsHaveTheirCommonPullbackOverlap
  (the_actual_affine_overlap_keeps_its_matrix_and_vector_lp_reads
    the_actual_affine_overlap_pulls_its_original_weak_matrix_derivative)
open private overlapWeakDerivative_restrict from
  KnotHolonomy.ProofExecution20261113.OriginalCoulombOverlapHasItsActualRelativeGauge
open private weak_matrix_const_smul scaled_matrix_read from
  KnotHolonomy.ProofExecution20261113.OriginalAffineCoulombChartsHaveTheirCommonPullbackOverlap

/-- Read both native limits at the same absolute stages and transport the right ordered jet. -/
theorem the_actual_delayed_chart_limits_supply_their_same_affine_overlap_rows :
    ExpectedActualDelayedChartLimitsSupplyTheirSameAffineOverlapRows.{u} := by
  intro I K O P U z a T W hWindows ha m basis X stage L g startC q A J B JB
    hLimits hLate i j μW
  have hNative (c : I) :=
    (the_same_actual_atlas_limit_has_its_native_strong_six_read
      (K c) (O c) (P c) (U c) m basis X (fun n => stage c (g (startC c + n))) (L c)
      (hWindows c).1 (hWindows c).2.1.measurableSet
      ((hWindows c).2.2.2.1.trans (hWindows c).2.2.2.2) (hLimits c)).1
  have hRows (c : I) : LocalNativeRowsOn (U c) (A c) (J c) := by
    obtain ⟨hK, hU, hUBall, hUO, hOK⟩ := hWindows c
    obtain ⟨hWeak, hSix, _⟩ :=
      the_same_actual_atlas_limit_keeps_its_weak_ordered_rows_on_its_window
        (K c) (O c) (P c) (U c) m basis X (fun n => stage c (g (startC c + n))) (L c)
        hK hU hUO hOK (hLimits c)
    exact the_actual_native_weak_rows_supply_their_same_small_window_gauge_read
      (U c) (U c) (A c) (J c) hU hU Subset.rfl hUBall hWeak (fun k => (hNative c k).2.1) hSix
  have hT : Continuous (T i j) := by
    change Continuous (fun x : E4 => z i j + a i j • x)
    fun_prop
  have hW : IsOpen (W (i,j)) :=
    (hWindows i).2.1.inter ((hWindows j).2.1.preimage hT)
  have hLeft : W (i,j) ⊆ U i := inter_subset_left
  have hRight : MapsTo (T i j) (W (i,j)) (U j) := fun _ hx => hx.2
  have hRestrict : μW ≤ volume.restrict (U i) := Measure.restrict_mono hLeft le_rfl
  have hPullLp {p : ℝ≥0∞} {f : E4 → V} (hf : MemLp f p (volume.restrict (U j))) :
      MemLp (f ∘ T i j) p μW := by
    have hOnImage : MemLp f p (volume.restrict (T i j '' W (i,j))) :=
      hf.mono_measure (Measure.restrict_mono hRight.image_subset le_rfl)
    exact (the_actual_affine_overlap_keeps_its_matrix_and_vector_lp_reads
      (z i j) (a i j) (W (i,j)) (ha i j) hW.measurableSet).2.1 p f hOnImage
  -- At index n of either tail, use the sample at absolute index q (i,j) + n.
  let tail (c : I) (n : ℕ) := q (i,j) - startC c + n
  have hTail (c : I) : Tendsto (tail c) atTop atTop :=
    (show StrictMono (tail c) from fun _ _ hab => Nat.add_lt_add_left hab _).tendsto_atTop
  have hTailIndex (c : I) (hc : startC c ≤ q (i,j)) (n : ℕ) :
      startC c + tail c n = q (i,j) + n := by
    change startC c + (q (i,j) - startC c + n) = q (i,j) + n
    omega
  refine ⟨hW, hLeft.trans (hWindows i).2.2.1, ?_, ?_, ?_⟩
  · intro k
    exact ⟨(hNative i k).1.mono hLeft,
      ((hNative j k).1.comp hT.continuousOn hRight).const_smul (a i j),
      ((hRows i).1 k).mono_measure hRestrict,
      (hPullLp ((hRows j).1 k)).const_smul (a i j)⟩
  · intro k
    have hLeftMap : MapsTo (fun x : E4 => (0 : E4) + (1 : ℝ) • x) (W (i,j)) (U i) := by
      intro x hx
      simpa only [one_smul, zero_add] using hLeft hx
    have hLeftStrong :=
      the_actual_strong_six_reads_keep_the_same_affine_pullback
        V 0 1 1 (W (i,j)) (U i) (tail i)
        (fun n => actualStageNativeValue (stage i) (g (startC i + n)) k) (A i k)
        zero_lt_one hLeftMap (hTail i) (hNative i k).2.2
    have hRightStrong :=
      the_actual_strong_six_reads_keep_the_same_affine_pullback
        V (z i j) (a i j) (a i j) (W (i,j)) (U j) (tail j)
        (fun n => actualStageNativeValue (stage j) (g (startC j + n)) k) (A j k)
        (ha i j) hRight (hTail j) (hNative j k).2.2
    exact ⟨by simpa only [one_smul, zero_add, hTailIndex i (hLate i j).1] using hLeftStrong,
      by simpa only [hTailIndex j (hLate i j).2] using hRightStrong⟩
  · intro l k
    obtain ⟨hLeftSix, hLeftWeak⟩ := (hRows i).2 l k
    obtain ⟨hRightSix, hRightWeak⟩ := (hRows j).2 l k
    refine ⟨hLeftSix.mono_measure hRestrict, (hPullLp hRightSix).const_smul ((a i j)^2),
      overlapWeakDerivative_restrict hLeft hLeftWeak, ?_⟩
    have hOnImage := overlapWeakDerivative_restrict hRight.image_subset hRightWeak
    have hPull := the_actual_affine_overlap_pulls_its_original_weak_matrix_derivative
      (z i j) (a i j) (W (i,j)) (fun x => matrixRead (A j k x)) (fun x => matrixRead (J j l k x)) l
      (ha i j) hW hOnImage
    change overlapWeakDerivative (W (i,j))
      (fun x => matrixRead (a i j • A j k (T i j x)))
      (fun x => matrixRead ((a i j)^2 • J j l k (T i j x))) l
    simpa only [Function.comp_apply, scaled_matrix_read, smul_smul, pow_two] using
      weak_matrix_const_smul (a i j) hPull

end KnotHolonomy.ProofExecution20261113.OriginalDelayedChartLimitsSupplyTheirActualAffineOverlapRows
