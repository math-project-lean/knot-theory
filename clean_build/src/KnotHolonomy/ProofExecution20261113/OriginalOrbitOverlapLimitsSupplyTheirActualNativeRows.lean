import KnotHolonomy.ProofExecution20261113.OriginalNativeAtlasLimitSuppliesItsActualSmallWindowRows
import KnotHolonomy.ProofExecution20261113.OriginalOrbitNativeStrongLimitsKeepTheirActualOverlapReads
import KnotHolonomy.ProofExecution20261113.OriginalObservedAxisChartsSupplyTheirActualLocalGaugeRows
import KnotHolonomy.ProofExecution20261113.OriginalOrbitOverlapWeakJetsReturnToTheirActualBaseGauge

noncomputable section
open Set Filter MeasureTheory Matrix
open scoped _root_.Topology ContDiff ENNReal BigOperators InnerProductSpace Matrix Matrix.Norms.Elementwise
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option maxHeartbeats 20000000

namespace KnotHolonomy.ProofExecution20261113.OriginalOrbitOverlapLimitsSupplyTheirActualNativeRows

universe u

open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (E4 V Ball)
open OriginalUnitBallP3FirstJetsDescendToTheirActualP2Trace (Jet)
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (matrixRead)
open OriginalFiniteDeckKeepsItsActualSpatialAndAdjointActions (DeckGroup actualFiniteDeckLift)
open OriginalFiniteCoulombAtlasHasItsCommonNativeLimit
  (NativeCoulombStage NativeCoulombLimit NativeCoulombLimitOf)
open OriginalExpandedOrbitOverlapLimitsKeepTheirActualDeckCocycle
  (OrbitIndex orbitStageChart orbitStageBack orbitStageOverlap)
open OriginalRelativeGaugeKeepsItsActualOrthogonalJets (rotatedNativeForm rotatedNativeOrderedJet)
open OriginalCoulombOverlapHasItsActualRelativeGauge (overlapWeakDerivative)
open OriginalExhaustedCoulombOverlapKeepsItsActualWeakJet (StrongLocalSix)
open OriginalNativeAtlasLimitSuppliesItsActualSmallWindowRows
  (nativeLimitValue nativeLimitOrderedJet actualStageNativeValue)

def ExpectedActualAtlasOverlapLimitsSupplyBothNativeReadsAndOrderedRows : Prop :=
  ∀ (ν ell : ℕ) [NeZero ν] (I : Type u)
    (O : DeckGroup ν → E4 ≃ₗᵢ[ℝ] E4) (c : I → E4) (r : I → ℝ)
    (K W₀ P : Set E4) (m : ℕ) (basis : OrthonormalBasis (Fin m) ℝ V)
    (X : Submodule ℝ (Jet 2)) (stage : I → ℕ → NativeCoulombStage X)
    (L : I → NativeCoulombLimit K m) (σ : ℕ → ℕ),
    let U := Metric.ball (0 : E4) (1 / 8)
    let τ := actualFiniteDeckLift ν ell
    let T := fun i j => orbitStageBack O c r j ∘ orbitStageChart O c r i
    let a := fun n (i : OrbitIndex ν I) =>
      rotatedNativeForm 0 (O i.1).symm (τ i.1) (actualStageNativeValue (stage i.2) (σ n))
    let A := fun i : OrbitIndex ν I =>
      rotatedNativeForm 0 (O i.1).symm (τ i.1) (nativeLimitValue basis (L i.2))
    let J := fun i : OrbitIndex ν I =>
      rotatedNativeOrderedJet 0 (O i.1).symm (τ i.1) (nativeLimitOrderedJet basis (L i.2))
    let b := fun n (i j : OrbitIndex ν I) k x => (r i.2 / r j.2) • a n j k (T i j x)
    let B := fun (i j : OrbitIndex ν I) k x => (r i.2 / r j.2) • A j k (T i j x)
    let JB := fun (i j : OrbitIndex ν I) l k x => (r i.2 / r j.2)^2 • J j l k (T i j x)
    IsCompact K → IsOpen W₀ → U ⊆ W₀ → W₀ ⊆ K →
    (∀ i, NativeCoulombLimitOf W₀ P basis (stage i) (L i)) →
    (∀ i, 0 < r i) → StrictMono σ →
    ∀ i j, let W := orbitStageOverlap O c r i j
      let μW : Measure E4 := volume.restrict W
      IsOpen W ∧ W ⊆ Ball ∧
      (∀ k, ContinuousOn (A i k) W ∧ ContinuousOn (B i j k) W ∧
        MemLp (A i k) ⊤ μW ∧ MemLp (B i j k) ⊤ μW) ∧
      (∀ k, StrongLocalSix W (fun n => a n i k) (A i k) ∧
        StrongLocalSix W (fun n => b n i j k) (B i j k)) ∧
      ∀ l k, MemLp (J i l k) 6 μW ∧ MemLp (JB i j l k) 6 μW ∧
        overlapWeakDerivative W (fun x => matrixRead (A i k x)) (fun x => matrixRead (J i l k x)) l ∧
        overlapWeakDerivative W (fun x => matrixRead (B i j k x)) (fun x => matrixRead (JB i j l k x)) l

open OriginalNativeAtlasLimitSuppliesItsActualSmallWindowRows
  (the_same_actual_atlas_limit_has_its_native_strong_six_read
    the_same_actual_atlas_limit_keeps_its_weak_ordered_rows_on_its_window)
open OriginalObservedAxisChartsSupplyTheirActualLocalGaugeRows
  (the_actual_native_weak_rows_supply_their_same_small_window_gauge_read)
open OriginalOrbitCoulombGaugesHaveTheirActualCrossOverlap
  (LocalNativeRowsOn the_actual_rotated_gauge_keeps_its_own_native_l6_jet)
open OriginalOrbitNativeStrongLimitsKeepTheirActualOverlapReads
  (the_actual_native_strong_limits_supply_both_ordered_orbit_overlap_reads)
open OriginalOrbitOverlapWeakJetsReturnToTheirActualBaseGauge
  (the_actual_orbit_overlap_and_base_domains_are_the_same_affine_windows)
open OriginalRelativeGaugeKeepsItsActualOrthogonalJets (actualOrthogonalAffine)
open OriginalOrthogonalPullbackKeepsItsActualWeakJets (rotationEntry)
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (actualAd)
open OriginalAffineCoulombChartsHaveTheirCommonPullbackOverlap
  (the_actual_affine_charts_identify_their_common_point
    the_actual_affine_overlap_keeps_its_matrix_and_vector_lp_reads
    the_actual_affine_overlap_pulls_its_original_weak_matrix_derivative)
open private overlapWeakDerivative_restrict from
  KnotHolonomy.ProofExecution20261113.OriginalCoulombOverlapHasItsActualRelativeGauge
open private weak_matrix_const_smul scaled_matrix_read from
  KnotHolonomy.ProofExecution20261113.OriginalAffineCoulombChartsHaveTheirCommonPullbackOverlap

set_option Elab.async false

theorem the_same_actual_atlas_overlap_limits_supply_both_native_reads_and_ordered_rows :
    ExpectedActualAtlasOverlapLimitsSupplyBothNativeReadsAndOrderedRows.{u} := by
  intro ν ell _ I O c r K W₀ P m basis X stage L σ U τ T a A J b B JB
    hK hW₀ hUW₀ hW₀K hL hr hσ
  have hU : IsOpen U := Metric.isOpen_ball
  have hUBall : U ⊆ Ball := Metric.ball_subset_ball (by norm_num)
  have hNative i :=
    (the_same_actual_atlas_limit_has_its_native_strong_six_read K W₀ P U m basis X
      (stage i) (L i) hK hU.measurableSet (hUW₀.trans hW₀K) (hL i)).1
  have hRotRows (i : OrbitIndex ν I) : LocalNativeRowsOn U (A i) (J i) := by
    obtain ⟨hWeak, hSix, _⟩ :=
      the_same_actual_atlas_limit_keeps_its_weak_ordered_rows_on_its_window
        K W₀ P U m basis X (stage i.2) (L i.2) hK hU hUW₀ hW₀K (hL i.2)
    have hRows := the_actual_native_weak_rows_supply_their_same_small_window_gauge_read
      U U (nativeLimitValue basis (L i.2)) (nativeLimitOrderedJet basis (L i.2))
      hU hU Subset.rfl hUBall hWeak (fun k => (hNative i.2 k).2.1) hSix
    have hBall : (O i.1).symm ⁻¹' U = U := by
      ext x
      simp [U, Metric.mem_ball, dist_zero_right]
    simpa only [hBall] using
      the_actual_rotated_gauge_keeps_its_own_native_l6_jet (O i.1).symm (τ i.1) U
        (nativeLimitValue basis (L i.2)) (nativeLimitOrderedJet basis (L i.2))
        hU hUBall hRows
  have hRotCont (i : OrbitIndex ν I) (k : Fin 4) : ContinuousOn (A i k) U := by
    let R := (O i.1).symm
    let D := actualOrthogonalAffine 0 R
    have hD : Continuous D := continuous_const.add R.continuous
    have hDU : MapsTo D U U := by
      intro x hx
      simpa [D, R, actualOrthogonalAffine, U, Metric.mem_ball, dist_zero_right] using hx
    change ContinuousOn (fun x => ∑ j : Fin 4, rotationEntry R j k •
      actualAd (τ i.1) (nativeLimitValue basis (L i.2) j (D x))) U
    exact continuousOn_finsetSum Finset.univ fun j _ =>
      ((actualAd (τ i.1)).continuous.comp_continuousOn
        ((hNative i.2 j).1.comp hD.continuousOn hDU)).const_smul (rotationEntry R j k)
  have hStrong := the_actual_native_strong_limits_supply_both_ordered_orbit_overlap_reads
    ν ell I O c r (fun n i => actualStageNativeValue (stage i) n)
    (fun i => nativeLimitValue basis (L i)) σ hr hσ (fun i k => (hNative i k).2.2)
  intro i j W μW
  have hW : IsOpen W :=
    (the_actual_orbit_overlap_and_base_domains_are_the_same_affine_windows ν I O c r i j hr).1
  have hLeft : W ⊆ U := inter_subset_left
  have hRight : MapsTo (T i j) W U := fun _ hx => hx.2
  have hRestrict : μW ≤ volume.restrict U := Measure.restrict_mono hLeft le_rfl
  let z := (r j.2)⁻¹ • (O i.1 (c i.2) - O j.1 (c j.2))
  let s := r i.2 / r j.2
  have hs : 0 < s := div_pos (hr i.2) (hr j.2)
  have hAffine : T i j = fun x => z + s • x := by
    funext x
    exact ((the_actual_affine_charts_identify_their_common_point
      (O i.1 (c i.2)) (O j.1 (c j.2)) (r i.2) (r j.2) (hr i.2) (hr j.2)).2.2.1 x).2
  have hT : Continuous (T i j) := by
    rw [hAffine]
    have hScale : Continuous (fun x : E4 => s • x) :=
      (continuous_id : Continuous (fun x : E4 => x)).const_smul s
    exact (continuous_const : Continuous (fun _ : E4 => z)).add hScale
  have hPullLp {p : ℝ≥0∞} {f : E4 → V} (hf : MemLp f p (volume.restrict U)) :
      MemLp (f ∘ T i j) p μW := by
    have hOnImage := hf.mono_measure (Measure.restrict_mono hRight.image_subset le_rfl)
    change MemLp f p (volume.restrict (T i j '' W)) at hOnImage
    rw [hAffine] at hOnImage ⊢
    exact (the_actual_affine_overlap_keeps_its_matrix_and_vector_lp_reads z s W hs
      hW.measurableSet).2.1 p f hOnImage
  refine ⟨hW, hLeft.trans hUBall, ?_, hStrong i j, ?_⟩
  · intro k
    exact ⟨(hRotCont i k).mono hLeft,
      ((hRotCont j k).comp hT.continuousOn hRight).const_smul s,
      ((hRotRows i).1 k).mono_measure hRestrict,
      (hPullLp ((hRotRows j).1 k)).const_smul s⟩
  · intro l k
    obtain ⟨hLeftSix, hLeftWeak⟩ := (hRotRows i).2 l k
    obtain ⟨hRightSix, hRightWeak⟩ := (hRotRows j).2 l k
    refine ⟨hLeftSix.mono_measure hRestrict, (hPullLp hRightSix).const_smul (s^2),
      overlapWeakDerivative_restrict hLeft hLeftWeak, ?_⟩
    -- The test and its directional derivative are supported in the smaller window.
    have hOnImage := overlapWeakDerivative_restrict hRight.image_subset hRightWeak
    change overlapWeakDerivative (T i j '' W)
      (fun x => matrixRead (A j k x)) (fun x => matrixRead (J j l k x)) l at hOnImage
    change overlapWeakDerivative W
      (fun x => matrixRead (s • A j k (T i j x)))
      (fun x => matrixRead (s^2 • J j l k (T i j x))) l
    rw [hAffine] at hOnImage ⊢
    have hPull := the_actual_affine_overlap_pulls_its_original_weak_matrix_derivative
      z s W (fun x => matrixRead (A j k x)) (fun x => matrixRead (J j l k x)) l
      hs hW hOnImage
    simpa only [Function.comp_apply, scaled_matrix_read, smul_smul, pow_two] using
      weak_matrix_const_smul s hPull


end KnotHolonomy.ProofExecution20261113.OriginalOrbitOverlapLimitsSupplyTheirActualNativeRows
