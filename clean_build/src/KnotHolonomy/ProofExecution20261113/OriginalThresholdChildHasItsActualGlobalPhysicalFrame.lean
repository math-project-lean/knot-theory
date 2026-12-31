import KnotHolonomy.ProofExecution20261113.OriginalThresholdChildHasOneFinitePositivePhysicalEnergyMeasure
import KnotHolonomy.ProofExecution20261113.OriginalThresholdChildReadsItsSameNormalizedSignedChernMeasure
import KnotHolonomy.ProofExecution20261113.OriginalStoredFlatCoulombLimitIsActuallySmoothOnItsPhysicalWindow
import KnotHolonomy.ProofExecution20261113.OriginalNativeCoulombLimitHasItsSameClassicalASD
import KnotHolonomy.ProofExecution20261113.OriginalObservedCountableConnectionHasItsSameGlobalPhysicalFrame
import KnotHolonomy.ProofExecution20261113.OriginalCountableAffineCoulombAtlasBuildsItsActualNativeConnection
import KnotHolonomy.ProofExecution20261113.OriginalNativeMatrixConnectionsReadTheirActualAdjointRows
import KnotHolonomy.ProofExecution20261113.OriginalInfinityPullbackKeepsItsActualClassicalCurvature
import KnotHolonomy.ProofExecution20261113.OriginalAffineCoulombChartsHaveTheirCommonPullbackOverlap
import Mathlib.MeasureTheory.Function.AEEqOfLIntegral
import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import KnotHolonomy.ProofExecution20261113.OriginalAtlasRadialTransportGivesItsSameGlobalSU2Frame
import KnotHolonomy.ProofExecution20261113.OriginalThresholdChildHasItsActualCovariantCurvatureOverlap
import KnotHolonomy.ProofExecution20261113.OriginalRetainedPhysicalChildHasItsActualProtectedClassicalASD
import KnotHolonomy.ProofExecution20261113.OriginalRetainedThresholdChildSuppliesItsActualCompactCoulombAtlas

noncomputable section
open Set Filter MeasureTheory Matrix
open scoped _root_.Topology ENNReal ContDiff BigOperators Matrix Matrix.Norms.Elementwise
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000

namespace KnotHolonomy.ProofExecution20261113.OriginalThresholdChildHasItsActualGlobalPhysicalFrame

open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (E4 V Ball)
open OriginalUnitBallP3FirstJetsDescendToTheirActualP2Trace (Jet)
open OriginalCountableThresholdChildHasItsActualPositiveNativeChart
  (B2904Index B2904K B2904O B2904P B2904LimitMass)
open OriginalFiniteCoulombAtlasHasItsCommonNativeLimit
  (NativeCoulombStage NativeCoulombLimit NativeCoulombLimitOf stageCurvature)
open OriginalNativeAtlasLimitSuppliesItsActualSmallWindowRows (nativeLimitValue nativeLimitOrderedJet)
open OriginalObservedBubbleAtlasHasItsSamePositiveNativeLimit (actualCommonLimitCurvature)
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature
  (curvatureRow matrixRead the_original_adjoint_rows_read_the_same_unitary_matrix)
open OriginalWeakPolarComparisonCarriesItsActualSobolevJets (derivativeRow)
open OriginalWeakPolarFramesCarryTheirActualNativeCurvature (nativeMatrixCurvature)
open OriginalUnitBallDilationPreservesItsActualFormFiberNorms (coordinateTwoSquare)
open OriginalThresholdChildHasItsActualNativeOverlap (B2907Transition B2907Overlap)
open OriginalThresholdChildHasOneFinitePositivePhysicalEnergyMeasure
  (B2916NormalizedProtectedChart the_actual_normalized_protected_chart_has_its_true_cover_ball)
open OriginalThresholdChildReadsItsSameNormalizedSignedChernMeasure
  (the_actual_native_weak_curvature_row_is_alternating_without_a_smooth_derivative)
open KnotHolonomy.Analysis.SU2AngularConnection (Matrix2)
open KnotHolonomy.FullContracts20261013.ASDGeometry (pairFirst pairSecond complementaryPair)

abbrev B2924W : Set E4 := Metric.ball 0 (1/8)
abbrev B2924μP : Measure E4 := (volume : Measure E4).restrict B2904P

def B2924ClassicalChildCurvature {m : ℕ} (b : OrthonormalBasis (Fin m) ℝ V)
    (L : NativeCoulombLimit B2904K m) (x : E4) : Fin 4 → Fin 4 → V :=
  curvatureRow (fun i => nativeLimitValue b L i x)
    (fun j i => derivativeRow (nativeLimitValue b L i) j x)

def B2924ClassicalChildMatrix {m : ℕ} (b : OrthonormalBasis (Fin m) ℝ V)
    (L : NativeCoulombLimit B2904K m) : Fin 4 → Fin 4 → E4 → Matrix2 :=
  nativeMatrixCurvature (fun k x => matrixRead (nativeLimitValue b L k x))
    (fun d k => derivativeRow (fun x => matrixRead (nativeLimitValue b L k x)) d)


/-- The original selected row is smoothed at 3/16 and read without replacement on
the actual 1/8 protected window, including its classical curvature. -/
theorem the_same_protected_native_chart_reads_its_original_classical_curvature :
∀ {m : ℕ} (b : OrthonormalBasis (Fin m) ℝ V) {X : Submodule ℝ (Jet 2)}
    (s : ℕ → NativeCoulombStage X) (L : NativeCoulombLimit B2904K m),
  NativeCoulombLimitOf B2904O B2904P b s L →
  (∀ i, ContDiffOn ℝ ∞ (nativeLimitValue b L i) B2904O) ∧
  (∀ᵐ x ∂B2924μP, ∀ j i, derivativeRow (nativeLimitValue b L i) j x =
      nativeLimitOrderedJet b L j i x) ∧
  (∀ᵐ x ∂B2924μP, ∀ i j, B2924ClassicalChildCurvature b L x i j =
      actualCommonLimitCurvature b L x i j) ∧
  (∀ x ∈ B2904O, ∀ i j, B2924ClassicalChildMatrix b L i j x =
      matrixRead (B2924ClassicalChildCurvature b L x i j)) ∧
  (∀ i j, ContDiffOn ℝ ∞ (B2924ClassicalChildMatrix b L i j) B2904O) ∧
  (∀ x i j, B2924ClassicalChildCurvature b L x i j =
      -B2924ClassicalChildCurvature b L x j i) ∧
  (∀ x ∈ B2924W, ∀ q : Fin 6,
    B2924ClassicalChildCurvature b L x (pairFirst q) (pairSecond q) +
      B2924ClassicalChildCurvature b L x
        (pairFirst (complementaryPair q)) (pairSecond (complementaryPair q)) = 0) ∧
  (∀ i j, Tendsto (fun n =>
    eLpNorm (fun x => stageCurvature (s n) x i j - B2924ClassicalChildCurvature b L x i j)
      2 B2924μP) atTop (𝓝 0)) ∧
  (∫ x in B2924W, coordinateTwoSquare (B2924ClassicalChildCurvature b L x)) =
      B2904LimitMass b L ∧
  (0 < B2904LimitMass b L → ∃ x ∈ B2924W, ∃ i j, B2924ClassicalChildMatrix b L i j x ≠ 0) := by
  intro m b X s L h
  have hs : ∀ i, ContDiffOn ℝ ∞ (nativeLimitValue b L i) B2904O :=
    OriginalStoredFlatCoulombLimitIsActuallySmoothOnItsPhysicalWindow.the_same_actual_stored_flat_coulomb_limit_is_smooth_on_its_physical_window
      b s L (isCompact_closedBall _ _) Metric.isOpen_ball Metric.ball_subset_closedBall
        (Metric.ball_subset_ball (by norm_num)) h
  obtain ⟨_,hj,hf,hm,hsm,hASD,hStrong,hMass,hNonflat⟩ :=
    OriginalNativeCoulombLimitHasItsSameClassicalASD.the_actual_native_coulomb_limit_has_its_same_classical_asd m b X s L h hs
  refine ⟨hs,hj,hf,hm,fun i j => (hsm i j).1,?_,?_,hStrong,hMass,?_⟩
  · intro x i j
    exact (the_actual_native_weak_curvature_row_is_alternating_without_a_smooth_derivative
      (fun k => nativeLimitValue b L k x)
      (fun d k => derivativeRow (nativeLimitValue b L k) d x)).1 j i
  · intro x hx q
    let F := B2924ClassicalChildCurvature b L x
    have ho : x ∈ B2904O := Metric.ball_subset_ball (by norm_num : (1:ℝ)/8 ≤ 3/16) hx
    have hRead (i j : Fin 4) : matrixRead (F i j) = B2924ClassicalChildMatrix b L i j x :=
      (hm x ho i j).symm
    have hz : matrixRead (0 : V) = (0 : Matrix2) := by
      have hzero := the_original_adjoint_rows_read_the_same_unitary_matrix.2.2.1 (0 : V) (0 : V)
      have he0 : matrixRead (0 : V) = matrixRead (0 : V) + matrixRead (0 : V) := by
        simpa only [add_zero] using hzero
      have he : matrixRead (0 : V) + matrixRead (0 : V) = matrixRead (0 : V) + 0 :=
        he0.symm.trans (add_zero _).symm
      exact add_left_cancel he
    apply the_original_adjoint_rows_read_the_same_unitary_matrix.1
    change matrixRead (F (pairFirst q) (pairSecond q) +
      F (pairFirst (complementaryPair q)) (pairSecond (complementaryPair q))) = matrixRead (0 : V)
    simp only [the_original_adjoint_rows_read_the_same_unitary_matrix.2.2.1, hRead, hz]
    exact hASD x hx q
  · intro hpos
    apply hNonflat
    intro hzero
    have hInt : B2904LimitMass b L = 0 := by
      unfold B2904LimitMass
      apply integral_eq_zero_of_ae
      filter_upwards [hzero] with x hx
      change coordinateTwoSquare (actualCommonLimitCurvature b L x) = (0 : ℝ)
      simp only [coordinateTwoSquare, hx, norm_zero, zero_pow (by decide : (2:ℕ) ≠ 0),
        Finset.sum_const_zero, mul_zero]
    rw [hInt] at hpos
    exact (lt_irrefl 0) hpos

def B2924PhysicalInverse (z y : E4) : E4 := (8 : ℝ) • (y-z)


/-- One fixed physical width `1/8`, with the old native translation read literally. -/
theorem the_actual_protected_chart_and_its_inverse_read_the_literal_transition :
∀ (z : B2904Index → E4) (i j : B2904Index) (x : E4),
  B2924PhysicalInverse (z i) (B2916NormalizedProtectedChart (z i) x) = x ∧
  B2916NormalizedProtectedChart (z i) (B2924PhysicalInverse (z i) x) = x ∧
  B2924PhysicalInverse (z j) (B2916NormalizedProtectedChart (z i) x) =
    B2907Transition z i j x ∧
  ContDiff ℝ ∞ (B2924PhysicalInverse (z i)) ∧
  HasFDerivAt (B2924PhysicalInverse (z i))
    ((8 : ℝ) • ContinuousLinearMap.id ℝ E4) x ∧
  (x ∈ B2916NormalizedProtectedChart (z i) '' B2924W ↔ B2924PhysicalInverse (z i) x ∈ B2924W) := by
  intro z i j x
  have left (u : E4) :
      B2924PhysicalInverse (z i) (B2916NormalizedProtectedChart (z i) u) = u := by
    unfold B2924PhysicalInverse B2916NormalizedProtectedChart
    rw [add_sub_cancel_left, smul_smul, show (8 : ℝ)*(1/8) = 1 by norm_num, one_smul]
  have right (y : E4) :
      B2916NormalizedProtectedChart (z i) (B2924PhysicalInverse (z i) y) = y := by
    unfold B2924PhysicalInverse B2916NormalizedProtectedChart
    rw [smul_smul, show (1/8 : ℝ)*8 = 1 by norm_num, one_smul]
    abel
  refine ⟨left x,right x,?_,?_,?_,?_⟩
  · unfold B2924PhysicalInverse B2916NormalizedProtectedChart B2907Transition
    rw [show z i + (1/8 : ℝ) • x - z j = (z i - z j) + (1/8 : ℝ) • x by abel,
      smul_add, smul_smul, show (8 : ℝ)*(1/8) = 1 by norm_num, one_smul]
  · exact (contDiff_id.sub contDiff_const).const_smul (8 : ℝ)
  · exact ((hasFDerivAt_id x).sub_const (z i)).const_smul (8 : ℝ)
  · constructor
    · rintro ⟨u,hu,rfl⟩
      simpa only [left] using hu
    · intro hx
      exact ⟨B2924PhysicalInverse (z i) x,hx,right x⟩


open OriginalCoulombOverlapHasItsActualRelativeGauge (overlapRelativeRow)
open OriginalCountableAffineCoulombAtlasBuildsItsActualNativeConnection
  (the_actual_countable_affine_curvature_has_its_same_physical_scaling
    the_actual_countable_affine_overlap_keeps_its_same_physical_derivative_row
    the_actual_countable_overlap_reads_its_same_derivative_on_every_tangent_vector)
open OriginalNativeMatrixConnectionsReadTheirActualAdjointRows
  (the_actual_native_adjoint_matrix_read_has_its_same_linear_lift)
open KnotHolonomy.Analysis.SU2AngularConnection (su2)
open KnotHolonomy.Analysis.SU2BoundaryPlane (SU2)
open KnotHolonomy.Dots.Development.BoundaryTransport
  (boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology)
attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology
open private coordinateForm coordinateForm_apply from
  KnotHolonomy.ProofExecution20261113.OriginalObservedCountableConnectionHasItsSameGlobalPhysicalFrame
open private colorRead from
  KnotHolonomy.ProofExecution20261113.OriginalCountableAffineCoulombAtlasBuildsItsActualNativeConnection
open private scaled_matrix_read from
  KnotHolonomy.ProofExecution20261113.OriginalAffineCoulombChartsHaveTheirCommonPullbackOverlap
open private entriesOfElementwise operatorOfEntries from
  KnotHolonomy.ProofExecution20261113.OriginalInfinityPullbackKeepsItsActualClassicalCurvature

/-- The coordinate one-form used by the original radial-frame assembler. -/
def B2924OriginalCoordinateForm (B : Fin 4 → E4 → Matrix2) (x : E4) : E4 →L[ℝ] Matrix2 :=
  coordinateForm B x

def B2924PhysicalDomain (z : B2904Index → E4) (i : B2904Index) : Set E4 :=
  B2916NormalizedProtectedChart (z i) '' B2924W

def B2924PhysicalPotential {m : ℕ} (b : OrthonormalBasis (Fin m) ℝ V)
    (z : B2904Index → E4) (L : B2904Index → NativeCoulombLimit B2904K m)
    (i : B2904Index) (k : Fin 4) (y : E4) : Matrix2 :=
  matrixRead ((8 : ℝ) • nativeLimitValue b (L i) k (B2924PhysicalInverse (z i) y))

def B2924PhysicalCurvature {m : ℕ} (b : OrthonormalBasis (Fin m) ℝ V)
    (z : B2904Index → E4) (L : B2904Index → NativeCoulombLimit B2904K m)
    (i : B2904Index) (y : E4) (k l : Fin 4) : V :=
  (64 : ℝ) • B2924ClassicalChildCurvature b (L i) (B2924PhysicalInverse (z i) y) k l

def B2924PhysicalTransition (z : B2904Index → E4)
    (H : B2904Index × B2904Index → E4 → Matrix2)
    (i j : B2904Index) (y : E4) : Matrix2 := H (i,j) (B2924PhysicalInverse (z i) y)

private theorem inv_eighth_eq_eight : ((1/8 : ℝ)⁻¹) = 8 := by norm_num
private theorem inv_eighth_sq_eq_sixtyfour : ((1/8 : ℝ)⁻¹)^2 = 64 := by norm_num
private theorem overlap_native_inverse (z : B2904Index → E4) (i j : B2904Index) (y : E4) :
    B2907Transition z i j (B2924PhysicalInverse (z i) y) = B2924PhysicalInverse (z j) y := by
  rw [← (the_actual_protected_chart_and_its_inverse_read_the_literal_transition z i j
    (B2924PhysicalInverse (z i) y)).2.2.1,
    (the_actual_protected_chart_and_its_inverse_read_the_literal_transition z i i y).2.1]

private theorem overlap_original_set (z : B2904Index → E4) (i j : B2904Index) :
    B2924W ∩ B2916NormalizedProtectedChart (z i) ⁻¹' B2924PhysicalDomain z j =
      B2907Overlap z i j := by
  ext x
  change (x ∈ B2924W ∧ B2916NormalizedProtectedChart (z i) x ∈
    B2916NormalizedProtectedChart (z j) '' B2924W) ↔
      (x ∈ B2924W ∧ B2907Transition z i j x ∈ B2924W)
  rw [(the_actual_protected_chart_and_its_inverse_read_the_literal_transition z j j
    (B2916NormalizedProtectedChart (z i) x)).2.2.2.2.2,
    (the_actual_protected_chart_and_its_inverse_read_the_literal_transition z i j x).2.2.1]

private theorem original_open_physical_domain (z : B2904Index → E4) (i : B2904Index) :
    IsOpen (B2924PhysicalDomain z i) := by
  unfold B2924PhysicalDomain
  rw [the_actual_normalized_protected_chart_has_its_true_cover_ball]
  exact Metric.isOpen_ball

private theorem same_real_overlap_native_mem (z : B2904Index → E4)
    {i j : B2904Index} {y : E4}
    (hi : y ∈ B2924PhysicalDomain z i) (hj : y ∈ B2924PhysicalDomain z j) :
    B2924PhysicalInverse (z i) y ∈ B2907Overlap z i j := by
  refine ⟨(the_actual_protected_chart_and_its_inverse_read_the_literal_transition z i i y).2.2.2.2.2.mp hi,?_⟩
  change B2907Transition z i j (B2924PhysicalInverse (z i) y) ∈ B2924W
  rw [overlap_native_inverse]
  exact (the_actual_protected_chart_and_its_inverse_read_the_literal_transition z j j y).2.2.2.2.2.mp hj

/-- Transport the very same smooth relative witness, with its unchanged
product law and actual first jet, to the normalized physical cover. -/
theorem the_same_relative_smooth_gauges_keep_their_exact_physical_tangent_equation :
∀ {m : ℕ} (b : OrthonormalBasis (Fin m) ℝ V)
    (z : B2904Index → E4) (L : B2904Index → NativeCoulombLimit B2904K m)
    (H : B2904Index × B2904Index → E4 → Matrix2)
    (DH : B2904Index × B2904Index → Fin 4 → E4 → Matrix2),
  (∀ i k, ContDiffOn ℝ ∞ (nativeLimitValue b (L i) k) B2904O) →
  (∀ i j, ContDiffOn ℝ ∞ (H (i,j)) (B2907Overlap z i j)) →
  (∀ i j k x, x ∈ B2907Overlap z i j → derivativeRow (H (i,j)) k x = DH (i,j) k x) →
  (∀ i j k x, x ∈ B2907Overlap z i j →
    derivativeRow (H (i,j)) k x = overlapRelativeRow (H (i,j))
      (nativeLimitValue b (L i))
      (fun k => nativeLimitValue b (L j) k ∘ B2907Transition z i j) k x) →
  (∀ i j x, x ∈ B2907Overlap z i j → H (i,j) x ∈ SU2) →
  (∀ i x, x ∈ B2907Overlap z i i → H (i,i) x = 1) →
  (∀ i j k x, x ∈ B2907Overlap z i j →
    B2907Transition z i j x ∈ B2907Overlap z j k → x ∈ B2907Overlap z i k →
    H (i,j) x * H (j,k) (B2907Transition z i j x) = H (i,k) x) →
  let U := B2924PhysicalDomain z
  let h := B2924PhysicalTransition z H
  let B := B2924PhysicalPotential b z L
  (∀ i, IsOpen (U i)) ∧
  (∀ i k, ContDiffOn ℝ ∞ (B i k) (U i)) ∧
  (∀ i k y, B i k y ∈ su2) ∧
  (∀ i j, ContDiffOn ℝ ∞ (h i j) (U i ∩ U j)) ∧
  (∀ i j y, y ∈ U i → y ∈ U j → h i j y ∈ SU2) ∧
  (∀ i y, y ∈ U i → h i i y = 1) ∧
  (∀ i j k y, y ∈ U i → y ∈ U j → y ∈ U k → h i j y * h j k y = h i k y) ∧
  (∀ i j y, y ∈ U i → y ∈ U j → ∀ v : E4,
    fderiv ℝ (h i j) y v = h i j y * B2924OriginalCoordinateForm (B j) y v -
      B2924OriginalCoordinateForm (B i) y v * h i j y) := by
  intro m b z L H DH hs hh hread heq hSU hId hLaw U h B
  let C := fun i => nativeLimitValue b (L i)
  let p := fun i => B2924PhysicalInverse (z i)
  have hp (i : B2904Index) : ContDiff ℝ ∞ (p i) :=
    (the_actual_protected_chart_and_its_inverse_read_the_literal_transition z i i 0).2.2.2.1
  have hU (i : B2904Index) : IsOpen (U i) := original_open_physical_domain z i
  have hMem (i : B2904Index) {y : E4} (hy : y ∈ U i) : p i y ∈ B2924W :=
    (the_actual_protected_chart_and_its_inverse_read_the_literal_transition z i i y).2.2.2.2.2.mp hy
  have hs' (i : B2904Index) (k : Fin 4) : ContDiffOn ℝ ∞ (C i k) B2924W :=
    (hs i k).mono (Metric.ball_subset_ball (by norm_num))
  have hB (i : B2904Index) (k : Fin 4) : ContDiffOn ℝ ∞ (B i k) (U i) :=
    colorRead.contDiff.comp_contDiffOn (((hs' i k).comp (hp i).contDiffOn
      (fun _ hy => hMem i hy)).const_smul (8 : ℝ))
  obtain ⟨Lift⟩ := the_actual_native_adjoint_matrix_read_has_its_same_linear_lift
  have hColor (i : B2904Index) (k : Fin 4) (y : E4) : B i k y ∈ su2 := by
    change matrixRead ((8 : ℝ) • C i k (p i y)) ∈ su2
    rw [← Lift.read_exact]
    exact Lift.read_mem _
  have hh' (i j : B2904Index) : ContDiffOn ℝ ∞ (h i j) (U i ∩ U j) :=
    (hh i j).comp (hp i).contDiffOn (fun _ hy => same_real_overlap_native_mem z hy.1 hy.2)
  refine ⟨hU,hB,hColor,hh',?_,?_,?_,?_⟩
  · intro i j y hi hj
    exact hSU i j (p i y) (same_real_overlap_native_mem z hi hj)
  · intro i y hy
    exact hId i (p i y) (same_real_overlap_native_mem z hy hy)
  · intro i j k y hi hj hk
    change H (i,j) (p i y) * H (j,k) (p j y) = H (i,k) (p i y)
    have ht : B2907Transition z i j (p i y) = p j y := overlap_native_inverse z i j y
    rw [← ht]
    exact hLaw i j k (p i y) (same_real_overlap_native_mem z hi hj)
      (ht.symm ▸ same_real_overlap_native_mem z hj hk)
      (same_real_overlap_native_mem z hi hk)
  · intro i j y hi hj v
    let a : B2904Index → ℝ := fun _ => 1/8
    let W := fun i j : B2904Index =>
      B2924W ∩ B2916NormalizedProtectedChart (z i) ⁻¹' B2924PhysicalDomain z j
    have ha : ∀ i, 0 < a i := fun _ => by norm_num [a]
    have hQ : ∀ _ : B2904Index, IsOpen B2924W := fun _ => Metric.isOpen_ball
    have hSmooth (i j : B2904Index) : ContDiffOn ℝ ∞ (H (i,j)) (W i j) := by
      simpa only [W, overlap_original_set] using hh i j
    have hR (i j : B2904Index) (k : Fin 4) (x : E4) (hx : x ∈ W i j) :
        derivativeRow (H (i,j)) k x = DH (i,j) k x :=
      hread i j k x (overlap_original_set z i j ▸ hx)
    have hE (i j : B2904Index) (k : Fin 4) (x : E4) (hx : x ∈ W i j) :
        DH (i,j) k x = H (i,j) x * ((a i / a j) • matrixRead
          (C j k ((a j)⁻¹ • (B2916NormalizedProtectedChart (z i) x - z j)))) -
          matrixRead (C i k x) * H (i,j) x := by
      have hxx : x ∈ B2907Overlap z i j := overlap_original_set z i j ▸ hx
      rw [← hread i j k x hxx, heq i j k x hxx]
      have ht := (the_actual_protected_chart_and_its_inverse_read_the_literal_transition z i j x).2.2.1
      change B2924PhysicalInverse (z j) (B2916NormalizedProtectedChart (z i) x) =
        B2907Transition z i j x at ht
      have ht' : (8 : ℝ) • (B2916NormalizedProtectedChart (z i) x - z j) =
          B2907Transition z i j x := ht
      simp only [a, div_self (by norm_num : (1/8 : ℝ) ≠ 0), one_smul, inv_eighth_eq_eight,
        overlapRelativeRow, C, Function.comp_apply, ht']
    have hSum : fderiv ℝ (h i j) y v = ∑ k : Fin 4, v k • ((8:ℝ) • DH (i,j) k (p i y)) := by
      have hT : Continuous (B2907Transition z i j) := continuous_const.add continuous_id
      have hWO : IsOpen (B2907Overlap z i j) :=
        Metric.isOpen_ball.inter (Metric.isOpen_ball.preimage hT)
      have hx : p i y ∈ B2907Overlap z i j := same_real_overlap_native_mem z hi hj
      have hd : DifferentiableAt ℝ (H (i,j)) (p i y) :=
        (((hh i j).contDiffAt (hWO.mem_nhds hx)).differentiableAt (by simp))
      have hp' : HasFDerivAt (p i) ((8 : ℝ) • ContinuousLinearMap.id ℝ E4) y :=
        (the_actual_protected_chart_and_its_inverse_read_the_literal_transition z i i y).2.2.2.2.1
      let D : E4 →L[ℝ] Matrix2 := fderiv ℝ (H (i,j)) (p i y)
      have he : fderiv ℝ (h i j) y v = (8 : ℝ) • D v := by
        change fderiv ℝ (H (i,j) ∘ p i) y v = (8 : ℝ) • D v
        rw [(hd.hasFDerivAt.comp y hp').fderiv]
        change D ((8 : ℝ) • v) = (8 : ℝ) • D v
        exact D.map_smul (8 : ℝ) v
      let basis := S4StereographicMetric.basis
      have hv : (∑ k : Fin 4, v k • basis k) = v := by
        simpa only [basis, EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply,
          S4StereographicMetric.basis] using (EuclideanSpace.basisFun (Fin 4) ℝ).sum_repr v
      calc
        _ = (8 : ℝ) • D v := he
        _ = (8 : ℝ) • D (∑ k : Fin 4, v k • basis k) :=
          congrArg (fun w : E4 => (8 : ℝ) • D w) hv.symm
        _ = ∑ k : Fin 4, v k • ((8 : ℝ) • DH (i,j) k (p i y)) := by
          rw [map_sum,Finset.smul_sum]
          apply Finset.sum_congr rfl
          intro k _
          have hFixed : D (basis k) = DH (i,j) k (p i y) := hread i j k (p i y) hx
          rw [D.map_smul,hFixed,smul_comm (8 : ℝ) (v k)]
    have hRow (k : Fin 4) : (8 : ℝ) • DH (i,j) k (p i y) =
        h i j y * B j k y - B i k y * h i j y := by
      have hD := the_actual_countable_affine_overlap_keeps_its_same_physical_derivative_row
        B2904Index z a (fun _ => B2924W) (fun i j => H (i,j)) C ha hQ hSmooth hs'
          (fun i j => DH (i,j)) hR hE i j k y hi hj
      simpa only [a, p, C, h, B, B2924PhysicalTransition, B2924PhysicalPotential,
          B2924PhysicalInverse, inv_eighth_eq_eight] using hD.1.symm.trans hD.2
    unfold B2924OriginalCoordinateForm
    rw [hSum]
    simp only [coordinateForm_apply, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro k _
    rw [hRow k,smul_sub,Matrix.mul_smul,Matrix.smul_mul]

/-- The original classical row is already native and rescaled by the curvature
factor `8²`; its actual flat ASD equation holds in the physical window. -/
theorem the_same_protected_classical_rows_have_their_actual_physical_curvature_and_ASD :
∀ {m : ℕ} (b : OrthonormalBasis (Fin m) ℝ V) {X : Submodule ℝ (Jet 2)}
    (z : B2904Index → E4) (s : B2904Index → ℕ → NativeCoulombStage X)
    (L : B2904Index → NativeCoulombLimit B2904K m),
  (∀ i, NativeCoulombLimitOf B2904O B2904P b (s i) (L i)) →
  (∀ i k l, ContDiffOn ℝ ∞ (fun x => B2924ClassicalChildCurvature b (L i) x k l) B2904O) ∧
  (∀ i y, y ∈ B2924PhysicalDomain z i →
    (∀ k l, matrixRead (B2924PhysicalCurvature b z L i y k l) =
      nativeMatrixCurvature (B2924PhysicalPotential b z L i)
        (fun d j => derivativeRow (B2924PhysicalPotential b z L i j) d) k l y ∧
      B2924PhysicalCurvature b z L i y k l = -B2924PhysicalCurvature b z L i y l k) ∧
    ∀ q : Fin 6, B2924PhysicalCurvature b z L i y (pairFirst q) (pairSecond q) +
      B2924PhysicalCurvature b z L i y
        (pairFirst (complementaryPair q)) (pairSecond (complementaryPair q)) = 0) := by
  intro m b X z s L h
  let a : B2904Index → ℝ := fun _ => 1/8
  let C := fun i => nativeLimitValue b (L i)
  have hC i := the_same_protected_native_chart_reads_its_original_classical_curvature b (s i) (L i) (h i)
  have ha : ∀ i, 0 < a i := fun _ => by norm_num [a]
  have hQ : ∀ _ : B2904Index, IsOpen B2924W := fun _ => Metric.isOpen_ball
  have hCW (i : B2904Index) (k : Fin 4) : ContDiffOn ℝ ∞ (C i k) B2924W :=
    ((hC i).1 k).mono (Metric.ball_subset_ball (by norm_num))
  obtain ⟨Lift⟩ := the_actual_native_adjoint_matrix_read_has_its_same_linear_lift
  refine ⟨?_,?_⟩
  · intro i k l
    have hMat := (hC i).2.2.2.2.1 k l
    have hs := ((Lift.lift.comp operatorOfEntries).comp entriesOfElementwise).contDiff.comp_contDiffOn hMat
    refine hs.congr (fun x hx => ?_)
    have he := (hC i).2.2.2.1 x hx k l
    change B2924ClassicalChildCurvature b (L i) x k l =
      Lift.lift (B2924ClassicalChildMatrix b (L i) k l x)
    rw [he, ← Lift.read_exact, Lift.lift_read]
  · intro i y hy
    let p := B2924PhysicalInverse (z i) y
    have hp : p ∈ B2924W :=
      (the_actual_protected_chart_and_its_inverse_read_the_literal_transition z i i y).2.2.2.2.2.mp hy
    have hpo : p ∈ B2904O := Metric.ball_subset_ball (by norm_num : (1:ℝ)/8 ≤ 3/16) hp
    refine ⟨?_,?_⟩
    · intro k l
      refine ⟨?_,?_⟩
      · have he := the_actual_countable_affine_curvature_has_its_same_physical_scaling
          B2904Index z a (fun _ => B2924W) C ha hQ hCW i y hy k l
        have hf := (hC i).2.2.2.1 p hpo k l
        have hScaled : nativeMatrixCurvature (B2924PhysicalPotential b z L i)
            (fun d j => derivativeRow (B2924PhysicalPotential b z L i j) d) k l y =
              (64 : ℝ) • B2924ClassicalChildMatrix b (L i) k l p := by
          change nativeMatrixCurvature
              (fun k yy => matrixRead ((8 : ℝ) • C i k ((8 : ℝ) • (yy - z i))))
              (fun d j => derivativeRow (fun yy => matrixRead ((8 : ℝ) • C i j
                ((8 : ℝ) • (yy - z i)))) d) k l y =
            (64 : ℝ) • nativeMatrixCurvature (fun k x => matrixRead (C i k x))
              (fun d j => derivativeRow (fun x => matrixRead (C i j x)) d) k l
                ((8 : ℝ) • (y - z i))
          simpa only [a, inv_eighth_eq_eight, inv_eighth_sq_eq_sixtyfour,
            show (8:ℝ)^2 = 64 by norm_num] using he
        rw [hScaled, hf]
        exact scaled_matrix_read _ _
      · unfold B2924PhysicalCurvature
        rw [(hC i).2.2.2.2.2.1 p k l, smul_neg]
    · intro q
      unfold B2924PhysicalCurvature
      rw [← smul_add, (hC i).2.2.2.2.2.2.1 p hp q, smul_zero]

open OriginalThresholdChildHasOneFinitePositivePhysicalEnergyMeasure
  (B2916ChartPhysicalSquare B2916ActualLimitChartMeasure B2916ProtectedBaseSet
    the_actual_closed_native_test_chart_has_its_protected_base_ball)
open OriginalAffineCoulombChartsHaveTheirCommonPullbackOverlap
  (the_actual_affine_overlap_measure_has_its_fourth_power_factor)

def B2924PhysicalEnergyDensity {m : ℕ} (b : OrthonormalBasis (Fin m) ℝ V)
    (z : B2904Index → E4) (L : B2904Index → NativeCoulombLimit B2904K m)
    (i : B2904Index) (y : E4) : ℝ :=
  coordinateTwoSquare (B2924PhysicalCurvature b z L i y)

private theorem physical_energy_nonnegative {m : ℕ} (b : OrthonormalBasis (Fin m) ℝ V)
    (z : B2904Index → E4) (L : B2904Index → NativeCoulombLimit B2904K m)
    (i : B2904Index) (y : E4) : 0 ≤ B2924PhysicalEnergyDensity b z L i y := by
  unfold B2924PhysicalEnergyDensity coordinateTwoSquare
  exact mul_nonneg (by norm_num) (Finset.sum_nonneg (fun k _ =>
    Finset.sum_nonneg (fun l _ => sq_nonneg _)))

private theorem physical_energy_uses_literal_fourth_factor {m : ℕ}
    (b : OrthonormalBasis (Fin m) ℝ V) (z : B2904Index → E4)
    (L : B2904Index → NativeCoulombLimit B2904K m) (i : B2904Index) (x : E4) :
    B2924PhysicalEnergyDensity b z L i (B2916NormalizedProtectedChart (z i) x) =
      4096 * coordinateTwoSquare (B2924ClassicalChildCurvature b (L i) x) := by
  unfold B2924PhysicalEnergyDensity B2924PhysicalCurvature
  rw [(the_actual_protected_chart_and_its_inverse_read_the_literal_transition z i i x).1]
  unfold coordinateTwoSquare
  simp only [norm_smul, Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 64), mul_pow]
  simp only [← Finset.mul_sum, show (64 : ℝ)^2 = 4096 by norm_num]
  let S : ℝ := ∑ k : Fin 4, ∑ l : Fin 4, ‖B2924ClassicalChildCurvature b (L i) x k l‖ ^ 2
  change (1/2 : ℝ) * (4096 * S) = 4096 * ((1/2 : ℝ) * S)
  rw [← mul_assoc, mul_comm (1/2 : ℝ) 4096, mul_assoc]

private theorem true_embedding_pushes_its_same_density {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] (f : X → Y)
    (hf : MeasurableEmbedding f) (ν : Measure X) (g : Y → ℝ≥0∞) :
    Measure.map f (ν.withDensity (g ∘ f)) = (Measure.map f ν).withDensity g := by
  ext S hS
  calc
    (Measure.map f (ν.withDensity (g ∘ f))) S = (ν.withDensity (g ∘ f)) (f ⁻¹' S) :=
      hf.map_apply (ν.withDensity (g ∘ f)) S
    _ = ∫⁻ x in f ⁻¹' S, g (f x) ∂ν := withDensity_apply _ (hf.measurable hS)
    _ = ∫⁻ x in S, g x ∂Measure.map f ν := by rw [hf.restrict_map, hf.lintegral_map]
    _ = ((Measure.map f ν).withDensity g) S := (withDensity_apply _ hS).symm

/-- The original closed test is retained: curvature contributes `8²` and
the squared curvature factor is exactly the normalized fourth-power volume Jacobian. -/
theorem the_same_classical_curvature_pushes_the_actual_closed_native_energy_measure :
∀ {m : ℕ} (b : OrthonormalBasis (Fin m) ℝ V) {X : Submodule ℝ (Jet 2)}
    (z : B2904Index → E4) (S : B2904Index → ℕ → NativeCoulombStage X)
    (L : B2904Index → NativeCoulombLimit B2904K m),
  (∀ i, NativeCoulombLimitOf B2904O B2904P b (S i) (L i)) →
  ∀ i : B2904Index,
  B2916ActualLimitChartMeasure b (z i) (L i) =
    ((volume : Measure E4).restrict (B2916ProtectedBaseSet (z i))).withDensity
      (fun y => ENNReal.ofReal (B2924PhysicalEnergyDensity b z L i y)) := by
  intro m b X z S L hL i
  let φ := B2916NormalizedProtectedChart (z i)
  let μ : Measure E4 := (volume : Measure E4).restrict B2904P
  let ν : Measure E4 := (volume : Measure E4).restrict (B2916ProtectedBaseSet (z i))
  let f := fun y => ENNReal.ofReal (B2924PhysicalEnergyDensity b z L i y)
  let c : ℝ≥0∞ := ENNReal.ofReal (4096 : ℝ)
  obtain ⟨hφ,_,hmap,_⟩ := the_actual_affine_overlap_measure_has_its_fourth_power_factor
    (z i) (1/8) B2904P (by norm_num) Metric.isClosed_closedBall.measurableSet
  have hν : Measure.map φ μ = c • ν := by
    change Measure.map (fun x : E4 => z i + (1/8 : ℝ) • x)
      ((volume : Measure E4).restrict B2904P) =
      ENNReal.ofReal (4096 : ℝ) • ((volume : Measure E4).restrict
        ((fun x : E4 => z i + (1/8 : ℝ) • x) '' B2904P))
    simpa only [show (((1/8 : ℝ)^4)⁻¹) = 4096 by norm_num] using hmap
  have hF := (the_same_protected_native_chart_reads_its_original_classical_curvature
    b (S i) (L i) (hL i)).2.2.1
  have he : (fun x => c * ENNReal.ofReal (B2916ChartPhysicalSquare b (L i) x)) =ᵐ[μ] f ∘ φ := by
    filter_upwards [hF] with x hx
    have hf : B2924ClassicalChildCurvature b (L i) x = actualCommonLimitCurvature b (L i) x :=
      funext fun k => funext (hx k)
    change ENNReal.ofReal (4096 : ℝ) * ENNReal.ofReal (B2916ChartPhysicalSquare b (L i) x) =
      ENNReal.ofReal (B2924PhysicalEnergyDensity b z L i (B2916NormalizedProtectedChart (z i) x))
    rw [physical_energy_uses_literal_fourth_factor, hf, B2916ChartPhysicalSquare,
      ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 4096)]
  let ρ := B2916ActualLimitChartMeasure b (z i) (L i)
  have hc0 : c ≠ 0 := ne_of_gt (ENNReal.ofReal_pos.mpr (by norm_num : (0:ℝ) < 4096))
  have hcTop : c ≠ ⊤ := ENNReal.ofReal_ne_top
  have hScale : c • ρ = c • ν.withDensity f := by
    change c • Measure.map φ (μ.withDensity
      (fun x => ENNReal.ofReal (B2916ChartPhysicalSquare b (L i) x))) = c • ν.withDensity f
    rw [← Measure.map_smul, ← withDensity_smul' c _ hcTop]
    change Measure.map φ (μ.withDensity (fun x => c * ENNReal.ofReal
      (B2916ChartPhysicalSquare b (L i) x))) = c • ν.withDensity f
    rw [withDensity_congr_ae he, true_embedding_pushes_its_same_density φ hφ,
      hν, withDensity_smul_measure]
    exact hφ.measurable.aemeasurable
  have hRec : c⁻¹ * c = 1 := ENNReal.inv_mul_cancel hc0 hcTop
  have h := congrArg (fun ψ : Measure E4 => c⁻¹ • ψ) hScale
  simpa only [smul_smul, hRec, one_smul, ρ, ν, f] using h


open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (MetricField)
open OriginalThresholdChildHasItsActualNativeOverlap (B2907OriginalChildChartData B2907AbsoluteStage)
open OriginalThresholdChildHasOneFinitePositivePhysicalEnergyMeasure
  (B2916OriginalRescaledPhysicalMeasure the_original_rescaled_physical_measure_keeps_its_energy_cap
    every_actual_native_chart_reads_the_same_original_measure_on_its_closed_tests
    the_countable_same_read_measure_keeps_its_actual_local_values_and_budget)

private theorem every_original_index_recovered (i : B2904Index) : ((i.1,1) : B2904Index) = i :=
  Prod.ext rfl (Subsingleton.elim _ _)

private theorem literal_protected_window_in_closed (z : B2904Index → E4) (i : B2904Index) :
    B2924PhysicalDomain z i ⊆ B2916ProtectedBaseSet (z i) :=
  Set.image_mono Metric.ball_subset_closedBall

private theorem unique_measures_on_the_actual_countable_cover (B : ℕ → Set E4)
    (hB : ∀ n, MeasurableSet (B n)) (hCover : (⋃ n, B n) = Set.univ)
    (μ ν : Measure E4) (hRead : ∀ n, μ.restrict (B n) = ν.restrict (B n)) : μ = ν := by
  let W := disjointed B
  have hW (n : ℕ) : MeasurableSet (W n) := MeasurableSet.disjointed hB _
  have hS (n : ℕ) : W n ⊆ B n := disjointed_subset B n
  have hD : Pairwise (Function.onFun Disjoint W) := disjoint_disjointed B
  have hU : (⋃ n, W n) = Set.univ := (iUnion_disjointed (f := B)).trans hCover
  ext D hDmeas
  have hSet : (⋃ n, D ∩ W n) = D := by rw [← Set.inter_iUnion,hU,Set.inter_univ]
  have hDis : Pairwise (Function.onFun Disjoint (fun n => D ∩ W n)) :=
    fun a b hab => (hD hab).mono Set.inter_subset_right Set.inter_subset_right
  have hEq (n : ℕ) : μ (D ∩ W n) = ν (D ∩ W n) := by
    have h := congrArg (fun q : Measure E4 => q (D ∩ W n)) (hRead n)
    simpa only [Measure.restrict_apply (hDmeas.inter (hW n)),
      Set.inter_eq_left.mpr (Set.inter_subset_right.trans (hS n))] using h
  calc
    μ D = μ (⋃ n, D ∩ W n) := congrArg μ hSet.symm
    _ = ∑' n, μ (D ∩ W n) := measure_iUnion hDis (fun n => hDmeas.inter (hW n))
    _ = ∑' n, ν (D ∩ W n) := tsum_congr hEq
    _ = ν (⋃ n, D ∩ W n) := (measure_iUnion hDis (fun n => hDmeas.inter (hW n))).symm
    _ = ν D := congrArg ν hSet

/-- Reuse the actual measured closed-test and disjoint-cover donors on the
specified subsequence; no new choice of relative gauge or native limit is made. -/
theorem the_fixed_original_common_child_rows_keep_their_same_closed_energy_measure :
∀ {m : ℕ} (b : OrthonormalBasis (Fin m) ℝ V) {X : Submodule ℝ (Jet 2)}
    (δ E Q C₃ C₆ Csec M cap : ℝ) (U : Set E4) (g : MetricField)
    (A : ℕ → Fin 4 → E4 → V) (J : ℕ → Fin 4 → Fin 4 → E4 → V)
    (e : ℕ → E4 → ℝ) (row : ℕ → ℕ) (y : ℕ → E4) (ρ : ℕ → ℝ)
    (d : B2907OriginalChildChartData b X δ E Q C₃ C₆ Csec M U g A J e row y ρ)
    (absolute r : ℕ → ℕ) (startC : B2904Index → ℕ)
    (L : B2904Index → NativeCoulombLimit B2904K m),
  (∀ i n, d.N i ≤ absolute (r (startC i+n))) →
  (∀ i, NativeCoulombLimitOf B2904O B2904P b
    (fun n => B2907AbsoluteStage d.N absolute d.stage i (r (startC i+n))) (L i)) →
  (∀ n, 0 < ρ n) → (∀ n, Integrable (e (row n)) (volume : Measure E4)) →
  (∀ n p, 0 ≤ e (row n) p) → (∀ n, (∫ p, e (row n) p) ≤ cap) →
  ∃ μ : Measure E4, μ Set.univ ≤ ENNReal.ofReal cap ∧ μ Set.univ < ⊤ ∧
  (∀ i, μ (B2916ProtectedBaseSet (d.z i)) = ENNReal.ofReal (B2904LimitMass b (L i))) ∧
  (∀ i, μ.restrict (B2916ProtectedBaseSet (d.z i)) =
    (B2916ActualLimitChartMeasure b (d.z i) (L i)).restrict (B2916ProtectedBaseSet (d.z i))) ∧
  (∀ i D, MeasurableSet D → D ⊆ B2916ProtectedBaseSet (d.z i) →
    Tendsto (fun n => B2916OriginalRescaledPhysicalMeasure e row y ρ (absolute (r n)) D)
      atTop (𝓝 (μ D))) := by
  intro m b X δ E Q C₃ C₆ Csec M cap U g A J e row y ρ d absolute r startC L hN hL hρ hI hNN hCap
  let ix : ℕ → B2904Index := fun n => (n,1)
  let Ptest := fun i => B2916ProtectedBaseSet (d.z i)
  let pre := fun n => B2916OriginalRescaledPhysicalMeasure e row y ρ (absolute (r n))
  let loc := fun i => B2916ActualLimitChartMeasure b (d.z i) (L i)
  have hRead := every_actual_native_chart_reads_the_same_original_measure_on_its_closed_tests
    b δ E Q C₃ C₆ Csec M U g A J e row y ρ d absolute r startC L hN hL hρ hI hNN
  have hP (i : B2904Index) : MeasurableSet (Ptest i) := by
    change MeasurableSet (B2916ProtectedBaseSet (d.z i))
    rw [the_actual_closed_native_test_chart_has_its_protected_base_ball]
    exact Metric.isClosed_closedBall.measurableSet
  have hCover : (⋃ n, Ptest (ix n)) = Set.univ := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    obtain ⟨i,hi⟩ := d.cover x
    refine ⟨i.1,?_⟩
    have hix : ix i.1 = i := every_original_index_recovered i
    rw [hix]
    change x ∈ B2916ProtectedBaseSet (d.z i)
    rw [the_actual_closed_native_test_chart_has_its_protected_base_ball]
    exact Metric.ball_subset_closedBall hi
  have hCap' (n : ℕ) : pre n Set.univ ≤ ENNReal.ofReal cap :=
    the_original_rescaled_physical_measure_keeps_its_energy_cap e row y ρ (absolute (r n))
      cap (hI _) (hNN _) (hCap _)
  obtain ⟨μ,hLe,hLocal⟩ := the_countable_same_read_measure_keeps_its_actual_local_values_and_budget
    (fun n => Ptest (ix n)) (fun n => loc (ix n)) pre (ENNReal.ofReal cap)
    (fun n => hP (ix n)) hCover hCap' (fun n => (hRead (ix n)).2)
  have hLocal' (i : B2904Index) : μ.restrict (Ptest i) = (loc i).restrict (Ptest i) := by
    have hix : ix i.1 = i := every_original_index_recovered i
    simpa only [hix] using hLocal i.1
  have hTest (i : B2904Index) (D : Set E4) (hD : MeasurableSet D) (hSub : D ⊆ Ptest i) :
      μ D = loc i D := by
    have h := congrArg (fun ν : Measure E4 => ν D) (hLocal' i)
    simpa only [Measure.restrict_apply hD, Set.inter_eq_left.mpr hSub] using h
  refine ⟨μ,hLe,hLe.trans_lt ENNReal.ofReal_lt_top,?_,hLocal',?_⟩
  · intro i
    exact (hTest i (Ptest i) (hP i) Subset.rfl).trans (hRead i).1
  · intro i D hD hSub
    rw [hTest i D hD hSub]
    exact (hRead i).2 D hD hSub

/-- Descent of the scalar energy from its genuine measured representatives:
the chart densities agree on every open overlap by uniqueness of density and
continuity. A countable cover is not summed with overlapping multiplicity. -/
theorem the_same_native_closed_measure_has_its_actual_continuous_classical_energy :
∀ {m : ℕ} (b : OrthonormalBasis (Fin m) ℝ V) {X : Submodule ℝ (Jet 2)}
    (z : B2904Index → E4) (S : B2904Index → ℕ → NativeCoulombStage X)
    (L : B2904Index → NativeCoulombLimit B2904K m) (μ : Measure E4)
    (indexAt : E4 → B2904Index),
  (∀ i, NativeCoulombLimitOf B2904O B2904P b (S i) (L i)) →
  (∀ y, y ∈ B2924PhysicalDomain z (indexAt y)) →
  (∀ i, μ.restrict (B2916ProtectedBaseSet (z i)) =
      (B2916ActualLimitChartMeasure b (z i) (L i)).restrict (B2916ProtectedBaseSet (z i))) →
  μ Set.univ < ⊤ →
  let f := fun y => B2924PhysicalEnergyDensity b z L (indexAt y) y
  (∀ i y, y ∈ B2924PhysicalDomain z i → f y = B2924PhysicalEnergyDensity b z L i y) ∧
  Continuous f ∧ Integrable f (volume : Measure E4) ∧
  μ = (volume : Measure E4).withDensity (fun y => ENNReal.ofReal (f y)) ∧
  (∫ y, f y) = (μ Set.univ).toReal := by
  classical
  intro m b X z S L μ indexAt hL hAt hRead hFinite f
  let U := B2924PhysicalDomain z
  let P := fun i => B2916ProtectedBaseSet (z i)
  let e := B2924PhysicalEnergyDensity b z L
  let vol : Measure E4 := volume
  have hU (i) : IsOpen (U i) := original_open_physical_domain z i
  have hs := (the_same_protected_classical_rows_have_their_actual_physical_curvature_and_ASD b z S L hL).1
  have hCont (i) : ContinuousOn (e i) (U i) := by
    let p := B2924PhysicalInverse (z i)
    have hp : Continuous p :=
      (the_actual_protected_chart_and_its_inverse_read_the_literal_transition z i i 0).2.2.2.1.continuous
    have hIn (y : E4) (hy : y ∈ U i) : p y ∈ B2904O :=
      Metric.ball_subset_ball (by norm_num : (1:ℝ)/8 ≤ 3/16)
        ((the_actual_protected_chart_and_its_inverse_read_the_literal_transition z i i y).2.2.2.2.2.mp hy)
    have hF (k l : Fin 4) : ContinuousOn (fun y => B2924PhysicalCurvature b z L i y k l) (U i) :=
      (((hs i k l).continuousOn.comp hp.continuousOn hIn).const_smul (64 : ℝ))
    change ContinuousOn (fun y =>
      (1/2 : ℝ) * ∑ k : Fin 4, ∑ l : Fin 4, ‖B2924PhysicalCurvature b z L i y k l‖ ^ 2) (U i)
    exact continuousOn_const.mul (continuousOn_finset_sum _ fun k _ =>
      continuousOn_finset_sum _ fun l _ => (hF k l).norm.pow 2)
  have hOpenMeasure (i) : μ.restrict (U i) =
      (vol.restrict (U i)).withDensity (fun x => ENNReal.ofReal (e i x)) := by
    have h := congrArg (fun ν : Measure E4 => ν.restrict (U i)) (hRead i)
    have hp : U i ⊆ P i := literal_protected_window_in_closed z i
    rw [Measure.restrict_restrict_of_subset hp, Measure.restrict_restrict_of_subset hp,
      the_same_classical_curvature_pushes_the_actual_closed_native_energy_measure b z S L hL i,
      restrict_withDensity (hU i).measurableSet, Measure.restrict_restrict_of_subset hp] at h
    exact h
  have hEqual (i j) (x : E4) (hi : x ∈ U i) (hj : x ∈ U j) : e i x = e j x := by
    let D := U i ∩ U j
    have ho : IsOpen D := (hU i).inter (hU j)
    let ν := vol.restrict D
    have hSub₁ : D ⊆ U i := Set.inter_subset_left
    have hSub₂ : D ⊆ U j := Set.inter_subset_right
    have hμ (k : B2904Index) (hk : D ⊆ U k) : μ.restrict D =
        ν.withDensity (fun x => ENNReal.ofReal (e k x)) := by
      have h := congrArg (fun η : Measure E4 => η.restrict D) (hOpenMeasure k)
      rw [Measure.restrict_restrict_of_subset hk, restrict_withDensity ho.measurableSet,
        Measure.restrict_restrict_of_subset hk] at h
      exact h
    have hAE (k : B2904Index) (hk : D ⊆ U k) :
        AEMeasurable (fun y => ENNReal.ofReal (e k y)) ν :=
      (ENNReal.continuous_ofReal.comp_continuousOn ((hCont k).mono hk)).aemeasurable ho.measurableSet
    have hh := (withDensity_eq_iff_of_sigmaFinite (hAE i hSub₁) (hAE j hSub₂)).mp
      ((hμ i hSub₁).symm.trans (hμ j hSub₂))
    have hReal : e i =ᵐ[ν] e j := by
      filter_upwards [hh] with y hy
      have he := congrArg ENNReal.toReal hy
      have hEi : 0 ≤ e i y := physical_energy_nonnegative b z L i y
      have hEj : 0 ≤ e j y := physical_energy_nonnegative b z L j y
      exact (ENNReal.toReal_ofReal hEi).symm.trans (he.trans (ENNReal.toReal_ofReal hEj))
    exact Measure.eqOn_open_of_ae_eq hReal ho ((hCont i).mono hSub₁) ((hCont j).mono hSub₂) ⟨hi,hj⟩
  have hGlue (i) (x : E4) (hx : x ∈ U i) : f x = e i x :=
    hEqual (indexAt x) i x (hAt x) hx
  have hContinuous : Continuous f := by
    apply continuous_iff_continuousAt.mpr
    intro x
    let i := indexAt x
    have hn : ∀ᶠ y in 𝓝 x, y ∈ U i := (hU i).mem_nhds (hAt x)
    exact ((hCont i).continuousAt hn).congr_of_eventuallyEq
      (hn.mono (fun y hy => hGlue i y hy))
  let ix : ℕ → B2904Index := fun n => (n,1)
  have hCover : (⋃ n, U (ix n)) = Set.univ := by
    ext y
    simp only [Set.mem_iUnion,Set.mem_univ,iff_true]
    exact ⟨(indexAt y).1, (every_original_index_recovered (indexAt y)).symm ▸ hAt y⟩
  let η := vol.withDensity (fun y => ENNReal.ofReal (f y))
  have hη : μ = η := by
    apply unique_measures_on_the_actual_countable_cover (fun n => U (ix n))
      (fun n => (hU (ix n)).measurableSet) hCover
    intro n
    rw [hOpenMeasure, show η.restrict (U (ix n)) =
      (vol.restrict (U (ix n))).withDensity (fun y => ENNReal.ofReal (f y)) from
      restrict_withDensity (hU (ix n)).measurableSet _]
    apply withDensity_congr_ae
    filter_upwards [ae_restrict_mem (μ := vol) (hU (ix n)).measurableSet] with p hp
    exact congrArg ENNReal.ofReal (hGlue (ix n) p hp).symm
  have hLin : (∫⁻ y, ENNReal.ofReal (f y) ∂vol) = μ Set.univ := by
    rw [hη]
    symm
    simpa only [Measure.restrict_univ] using (withDensity_apply
      (μ := vol) (fun y => ENNReal.ofReal (f y)) MeasurableSet.univ)
  have hI : Integrable f vol := by
    refine ⟨hContinuous.aestronglyMeasurable,?_⟩
    change (∫⁻ y, ‖f y‖ₑ ∂vol) < ⊤
    have hNN (y : E4) : ‖f y‖ₑ = ENNReal.ofReal (f y) := by
      rw [← ofReal_norm_eq_enorm, Real.norm_of_nonneg (physical_energy_nonnegative b z L (indexAt y) y)]
    rw [show (fun y => ‖f y‖ₑ) = (fun y => ENNReal.ofReal (f y)) from funext hNN,hLin]
    exact hFinite
  have hMass : (∫ y, f y ∂vol) = (μ Set.univ).toReal := by
    rw [← hLin]
    exact integral_eq_lintegral_of_nonneg_ae
      (Eventually.of_forall (fun y => physical_energy_nonnegative b z L (indexAt y) y))
      hI.aestronglyMeasurable
  exact ⟨hGlue,hContinuous,hI,hη,hMass⟩


open OriginalThresholdChildHasItsActualCovariantCurvatureOverlap
  (B2909SameNativeRelativeCurvatureLimit B2909CurvatureDescent B2909SamePositiveChildCurvatureOverlap)
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (actualAd)
open OriginalAtlasRadialTransportGivesItsSameGlobalSU2Frame
  (the_actual_atlas_radial_transport_gives_its_same_global_su2_frame)
open private assemble_global_physical_frame from
  KnotHolonomy.ProofExecution20261113.OriginalObservedCountableConnectionHasItsSameGlobalPhysicalFrame

def B2924SameGlobalClassicalFrame {m : ℕ} (b : OrthonormalBasis (Fin m) ℝ V)
    (z : B2904Index → E4) (L : B2904Index → NativeCoulombLimit B2904K m)
    (H : B2904Index × B2904Index → E4 → Matrix2) (μ : Measure E4)
    (anchor : B2904Index) (cap : ℝ) : Prop :=
  let U := B2924PhysicalDomain z
  let h := B2924PhysicalTransition z H
  let B := B2924PhysicalPotential b z L
  let F := B2924PhysicalCurvature b z L
  ∃ (indexAt : E4 → B2904Index) (Gu : B2904Index → E4 → SU2)
    (Av : Fin 4 → E4 → V) (Fglobal : E4 → Fin 4 → Fin 4 → V),
  let Am := fun k x => matrixRead (Av k x)
  let Fm := nativeMatrixCurvature Am (fun j k => derivativeRow (Am k) j)
  let e := fun y => coordinateTwoSquare (Fglobal y)
  (∀ y, y ∈ U (indexAt y)) ∧ Gu (indexAt 0) 0 = 1 ∧
  (∀ i, ContDiffOn ℝ ∞ (fun x => (Gu i x : Matrix2)) (U i)) ∧
  (∀ i j x, x ∈ U i → x ∈ U j →
    (Gu i x : Matrix2) = h i j x * (Gu j x : Matrix2)) ∧
  (∀ k, ContDiff ℝ ∞ (Av k)) ∧
  (∀ i y, y ∈ U i → ∀ k,
    Am k y = (↑((Gu i y)⁻¹ : SU2) : Matrix2) *
      (B i k y * (Gu i y : Matrix2) + derivativeRow (fun x => (Gu i x : Matrix2)) k y)) ∧
  (∀ i y, y ∈ U i → ∀ k l, Fglobal y k l = actualAd ((Gu i y)⁻¹) (F i y k l)) ∧
  (∀ y, (∀ k l, matrixRead (Fglobal y k l) = Fm k l y ∧ Fglobal y k l = -Fglobal y l k) ∧
    ∀ q : Fin 6, Fglobal y (pairFirst q) (pairSecond q) +
      Fglobal y (pairFirst (complementaryPair q)) (pairSecond (complementaryPair q)) = 0) ∧
  (∀ i y, y ∈ U i → e y = B2924PhysicalEnergyDensity b z L i y) ∧
  Continuous e ∧ Integrable e (volume : Measure E4) ∧
  μ = (volume : Measure E4).withDensity (fun y => ENNReal.ofReal (e y)) ∧
  (∫ y, e y) = (μ Set.univ).toReal ∧
  0 < (∫ y, e y) ∧ (∫ y, e y) ≤ cap ∧
  ∃ y ∈ U anchor, ∃ k l, Fm k l y ≠ 0

def B2924SameRetainedChildGlobalRead
    {m : ℕ} (b : OrthonormalBasis (Fin m) ℝ V) {X : Submodule ℝ (Jet 2)}
    (δ E Q C₃ C₆ Csec M cap : ℝ) (U : Set E4) (g : MetricField)
    (A : ℕ → Fin 4 → E4 → V) (J : ℕ → Fin 4 → Fin 4 → E4 → V)
    (e : ℕ → E4 → ℝ) (row : ℕ → ℕ) (y : ℕ → E4) (ρ : ℕ → ℝ)
    (d : B2907OriginalChildChartData b X δ E Q C₃ C₆ Csec M U g A J e row y ρ)
    (absolute : ℕ → ℕ) (startC : B2904Index → ℕ)
    (G : B2904Index → NativeCoulombLimit B2904K m) (anchor : B2904Index) : Prop :=
  ∃ (r : ℕ → ℕ) (L : B2904Index → NativeCoulombLimit B2904K m)
    (H : B2904Index × B2904Index → E4 → Matrix2)
    (DH : B2904Index × B2904Index → Fin 4 → E4 → Matrix2) (μ : Measure E4),
  StrictMono r ∧
  (∀ i, (L i).value = (G i).value ∧ (L i).jet = (G i).jet) ∧
  (∀ i n, d.N i ≤ absolute (r (startC i+n))) ∧
  (∀ i, NativeCoulombLimitOf B2904O B2904P b
    (fun n => B2907AbsoluteStage d.N absolute d.stage i (r (startC i+n))) (L i)) ∧
  (∀ i x, actualCommonLimitCurvature b (L i) x = actualCommonLimitCurvature b (G i) x) ∧
  (∀ i j k x, x ∈ B2907Overlap d.z i j → derivativeRow (H (i,j)) k x = DH (i,j) k x) ∧
  B2909CurvatureDescent b d.z G H ∧
  μ Set.univ ≤ ENNReal.ofReal cap ∧ μ Set.univ < ⊤ ∧
  μ (B2916ProtectedBaseSet (d.z anchor)) = ENNReal.ofReal (B2904LimitMass b (G anchor)) ∧
  0 < μ (B2916ProtectedBaseSet (d.z anchor)) ∧
  (∀ i, μ.restrict (B2916ProtectedBaseSet (d.z i)) =
    (B2916ActualLimitChartMeasure b (d.z i) (G i)).restrict (B2916ProtectedBaseSet (d.z i))) ∧
  (∀ i D, MeasurableSet D → D ⊆ B2916ProtectedBaseSet (d.z i) →
    Tendsto (fun n => B2916OriginalRescaledPhysicalMeasure e row y ρ (absolute (r n)) D)
      atTop (𝓝 (μ D))) ∧
  B2924SameGlobalClassicalFrame b d.z L H μ anchor cap


/-- Extract once. All subsequent smoothing, integration, and the actual
radial frame use these same native stages, relative gauges and chart fields. -/
theorem the_exact_retained_child_has_its_same_global_classical_frame_and_energy :
∀ {m : ℕ} (b : OrthonormalBasis (Fin m) ℝ V) {X : Submodule ℝ (Jet 2)}
    (δ E Q C₃ C₆ Csec M cap : ℝ) (U : Set E4) (g : MetricField)
    (A : ℕ → Fin 4 → E4 → V) (J : ℕ → Fin 4 → Fin 4 → E4 → V)
    (e : ℕ → E4 → ℝ) (row : ℕ → ℕ) (y : ℕ → E4) (ρ : ℕ → ℝ)
    (d : B2907OriginalChildChartData b X δ E Q C₃ C₆ Csec M U g A J e row y ρ)
    (absolute : ℕ → ℕ) (startC : B2904Index → ℕ)
    (G : B2904Index → NativeCoulombLimit B2904K m) (anchor : B2904Index),
  B2909SameNativeRelativeCurvatureLimit b d.z d.N absolute d.stage startC G →
  0 < B2904LimitMass b (G anchor) →
  (∀ n, 0 < ρ n) → (∀ n, Integrable (e (row n)) (volume : Measure E4)) →
  (∀ n p, 0 ≤ e (row n) p) → (∀ n, (∫ p, e (row n) p) ≤ cap) →
  B2924SameRetainedChildGlobalRead b δ E Q C₃ C₆ Csec M cap U g A J e row y ρ
    d absolute startC G anchor := by
  classical
  intro m b X δ E Q C₃ C₆ Csec M cap U g A J e row y ρ d absolute startC G anchor hNative hPos hρ hI hNN hCap
  obtain ⟨r,startH,Kex,Lh,H,DH,L,hr,hLG,hN,hL,hEx,hBounds,hRows,hSU,hId,hLaw,hDiff,hOpp,hSame,hCov⟩ := hNative
  let s : B2904Index → ℕ → NativeCoulombStage X :=
    fun i n => B2907AbsoluteStage d.N absolute d.stage i (r (startC i+n))
  let Uphys := B2924PhysicalDomain d.z
  let B := B2924PhysicalPotential b d.z L
  let Hphys := B2924PhysicalTransition d.z H
  let F := B2924PhysicalCurvature b d.z L
  have hCover (p : E4) : ∃ i, p ∈ Uphys i := by
    obtain ⟨i,hi⟩ := d.cover p
    refine ⟨i,?_⟩
    change p ∈ B2916NormalizedProtectedChart (d.z i) '' B2924W
    rwa [the_actual_normalized_protected_chart_has_its_true_cover_ball]
  choose indexAt hAt using hCover
  have hClass (i : B2904Index) :=
    the_same_protected_native_chart_reads_its_original_classical_curvature b (s i) (L i) (hL i)
  have hD (i j : B2904Index) (k : Fin 4) (x : E4) (hx : x ∈ B2907Overlap d.z i j) :
      derivativeRow (H (i,j)) k x = DH (i,j) k x := ((hDiff i j).2.2 k x hx).1
  obtain ⟨hOpen,hB,hColor,hH,hUnit,hSelf,hTriple,hTransition⟩ :=
    the_same_relative_smooth_gauges_keep_their_exact_physical_tangent_equation
      b d.z L H DH (fun i => (hClass i).1) (fun i j => (hDiff i j).1) hD
      (fun i j k x hx => ((hDiff i j).2.2 k x hx).2) (fun i j => hSU (i,j)) hId hLaw
  have hFrows :=
    (the_same_protected_classical_rows_have_their_actual_physical_curvature_and_ASD b d.z s L hL).2
  obtain ⟨μ,hCap',hFinite,hClosedMass,hClosed,hTest⟩ :=
    the_fixed_original_common_child_rows_keep_their_same_closed_energy_measure
      b δ E Q C₃ C₆ Csec M cap U g A J e row y ρ d absolute r startC L hN hL hρ hI hNN hCap
  let fEnergy := fun p => B2924PhysicalEnergyDensity b d.z L (indexAt p) p
  obtain ⟨hGlue,hEC,hEI,hMeasure,hMass⟩ :=
    the_same_native_closed_measure_has_its_actual_continuous_classical_energy
      b d.z s L μ indexAt hL hAt hClosed hFinite
  obtain ⟨Gu,Av,hAt0,hG,hGlued,hAv,hAm,hF,hASD,hEnergy,hFin⟩ :=
    assemble_global_physical_frame the_actual_atlas_radial_transport_gives_its_same_global_su2_frame
      Uphys indexAt Hphys B F fEnergy hOpen hAt hB hColor hH hUnit hSelf hTriple
      hTransition hFrows hGlue hEI
  let Fglobal := fun p k l => actualAd ((Gu (indexAt p) p)⁻¹) (F (indexAt p) p k l)
  let Am := fun k p => matrixRead (Av k p)
  let Fm := nativeMatrixCurvature Am (fun j k => derivativeRow (Am k) j)
  have hMassSame (i : B2904Index) : B2904LimitMass b (L i) = B2904LimitMass b (G i) := by
    simp only [B2904LimitMass,hSame]
  have hAnchorMass : μ (B2916ProtectedBaseSet (d.z anchor)) =
      ENNReal.ofReal (B2904LimitMass b (G anchor)) :=
    (hClosedMass anchor).trans (congrArg ENNReal.ofReal (hMassSame anchor))
  have hPositive : 0 < μ (B2916ProtectedBaseSet (d.z anchor)) :=
    hAnchorMass.symm ▸ ENNReal.ofReal_pos.mpr hPos
  have hPos' : 0 < μ Set.univ := hPositive.trans_le (measure_mono (Set.subset_univ _))
  have hncap : 0 ≤ cap := by
    have hp : 0 < ENNReal.ofReal cap := hPos'.trans_le hCap'
    exact (ENNReal.ofReal_pos.mp hp).le
  have hFinCap := ENNReal.toReal_mono ENNReal.ofReal_ne_top hCap'
  have hFCap : (μ Set.univ).toReal ≤ cap := by
    simpa only [ENNReal.toReal_ofReal hncap] using hFinCap
  have hEq (p : E4) : coordinateTwoSquare (Fglobal p) = fEnergy p := hEnergy p
  have hEqF : (fun p => coordinateTwoSquare (Fglobal p)) = fEnergy := funext hEq
  have hClasses (i : B2904Index) : B2916ActualLimitChartMeasure b (d.z i) (L i) =
      B2916ActualLimitChartMeasure b (d.z i) (G i) := by
    simp only [B2916ActualLimitChartMeasure,B2916ChartPhysicalSquare,hSame]
  have hClosedG (i : B2904Index) : μ.restrict (B2916ProtectedBaseSet (d.z i)) =
      (B2916ActualLimitChartMeasure b (d.z i) (G i)).restrict (B2916ProtectedBaseSet (d.z i)) :=
    (hClosed i).trans (congrArg (fun ν : Measure E4 => ν.restrict (B2916ProtectedBaseSet (d.z i)))
      (hClasses i))
  refine ⟨r,L,H,DH,μ,hr,hLG,hN,hL,hSame,hD,hCov,hCap',hFinite,hAnchorMass,hPositive,hClosedG,hTest,?_⟩
  refine ⟨indexAt,Gu,Av,Fglobal,hAt,hAt0,hG,hGlued,hAv,hAm,hF,hASD,?_,?_,hFin,?_,?_,?_,?_,?_⟩
  · intro i p hp
    exact (hEq p).trans (hGlue i p hp)
  · rw [hEqF]
    exact hEC
  · rw [hEqF]
    exact hMeasure
  · rw [hEqF]
    exact hMass
  · rw [hEqF,hMass]
    exact ENNReal.toReal_pos (ne_of_gt hPos') hFinite.ne
  · rw [hEqF,hMass]
    exact hFCap
  · have hLpos : 0 < B2904LimitMass b (L anchor) := (hMassSame anchor).symm ▸ hPos
    have hRead := hClass anchor
    obtain ⟨x,hx,k,l,hNe⟩ := hRead.2.2.2.2.2.2.2.2.2 hLpos
    let p := B2916NormalizedProtectedChart (d.z anchor) x
    have hp : p ∈ Uphys anchor := ⟨x,hx,rfl⟩
    refine ⟨p,hp,k,l,?_⟩
    intro hz
    obtain ⟨Lift⟩ := the_actual_native_adjoint_matrix_read_has_its_same_linear_lift
    have hReadZero : matrixRead (0 : V) = (0 : Matrix2) := by rw [← Lift.read_exact,map_zero]
    have hZ : Fglobal p k l = 0 := the_original_adjoint_rows_read_the_same_unitary_matrix.1
      (((hASD p).1 k l).1.trans (hz.trans hReadZero.symm))
    have hLocal : F anchor p k l = 0 := by
      apply (actualAd ((Gu anchor p)⁻¹)).injective
      exact (hF anchor p hp k l).symm.trans
        (hZ.trans ((map_zero (actualAd ((Gu anchor p)⁻¹))).symm))
    have hBack :=
      (the_actual_protected_chart_and_its_inverse_read_the_literal_transition d.z anchor anchor x).1
    change (64 : ℝ) • B2924ClassicalChildCurvature b (L anchor)
      (B2924PhysicalInverse (d.z anchor) (B2916NormalizedProtectedChart (d.z anchor) x)) k l = 0 at hLocal
    rw [hBack] at hLocal
    have hZeroF : B2924ClassicalChildCurvature b (L anchor) x k l = 0 :=
      (smul_eq_zero.mp hLocal).resolve_left (by norm_num)
    apply hNe
    have hxo : x ∈ B2904O := Metric.ball_subset_ball (by norm_num : (1:ℝ)/8 ≤ 3/16) hx
    exact ((hClass anchor).2.2.2.1 x hxo k l).trans
      ((congrArg matrixRead hZeroF).trans hReadZero)

def B2924SamePositiveChildGlobalFrame
    {m : ℕ} (b : OrthonormalBasis (Fin m) ℝ V) (X : Submodule ℝ (Jet 2))
    (δ E Q C₃ C₆ Csec M α cap : ℝ) (U : Set E4) (g : MetricField)
    (A : ℕ → Fin 4 → E4 → V) (J : ℕ → Fin 4 → Fin 4 → E4 → V)
    (e : ℕ → E4 → ℝ) (row : ℕ → ℕ) (y : ℕ → E4) (ρ : ℕ → ℝ) : Prop :=
  ∃ d : B2907OriginalChildChartData b X δ E Q C₃ C₆ Csec M U g A J e row y ρ,
    ∃ C : Finset B2904Index, C.Nonempty ∧
      B2904P ⊆ ⋃ i ∈ C, Metric.ball (d.z i) (1/64) ∧
      ∀ (t : ℕ → ℕ), StrictMono t →
        ∃ (i j : B2904Index) (x : E4) (η : ℝ)
          (r q : ℕ → ℕ) (startC : B2904Index → ℕ)
          (G : B2904Index → NativeCoulombLimit B2904K m),
          let absolute := fun n => t (r (q n)) + C.sup d.N
          i ∈ C ∧ j ≠ i ∧ d.z j ≠ d.z i ∧ 0 < η ∧
          Metric.closedBall x η ⊆ B2907Overlap d.z i j ∧
          StrictMono r ∧ StrictMono q ∧ startC i = 0 ∧
          α / (C.card : ℝ) ≤ B2904LimitMass b (G i) ∧ 0 < B2904LimitMass b (G i) ∧
          B2924SameRetainedChildGlobalRead b δ E Q C₃ C₆ Csec M cap U g A J e row y ρ
            d absolute startC G i

theorem the_original_selected_positive_child_keeps_its_global_classical_frame :
∀ {m : ℕ} (b : OrthonormalBasis (Fin m) ℝ V) (X : Submodule ℝ (Jet 2))
    (δ E Q C₃ C₆ Csec M α cap : ℝ) (U : Set E4) (g : MetricField)
    (A : ℕ → Fin 4 → E4 → V) (J : ℕ → Fin 4 → Fin 4 → E4 → V)
    (e : ℕ → E4 → ℝ) (row : ℕ → ℕ) (y : ℕ → E4) (ρ : ℕ → ℝ),
  B2909SamePositiveChildCurvatureOverlap b X δ E Q C₃ C₆ Csec M α U g A J e row y ρ →
  (∀ n, 0 < ρ n) → (∀ n, Integrable (e (row n)) (volume : Measure E4)) →
  (∀ n p, 0 ≤ e (row n) p) → (∀ n, (∫ p, e (row n) p) ≤ cap) →
  B2924SamePositiveChildGlobalFrame b X δ E Q C₃ C₆ Csec M α cap U g A J e row y ρ := by
  intro m b X δ E Q C₃ C₆ Csec M α cap U g A J e row y ρ hOld hρ hI hNN hCap
  obtain ⟨d,C,hC,hCover,hChoice⟩ := hOld
  refine ⟨d,C,hC,hCover,?_⟩
  intro t ht
  obtain ⟨i,j,x,η,r,q,startC,G,hi,hij,hz,hη,hBall,hr,hq,h0,hLower,hPos,hNative,_⟩ := hChoice t ht
  refine ⟨i,j,x,η,r,q,startC,G,hi,hij,hz,hη,hBall,hr,hq,h0,hLower,hPos,?_⟩
  exact the_exact_retained_child_has_its_same_global_classical_frame_and_energy
    b δ E Q C₃ C₆ Csec M cap U g A J e row y ρ d (fun n => t (r (q n)) + C.sup d.N)
    startC G i hNative hPos hρ hI hNN hCap

open OriginalUnitBallP3FirstJetsDescendToTheirActualP2Trace (actualTraceGraph)
open OriginalBallMetricsShareTheSameNormalGraphsAndCriticalValues (BoundaryTrace)
open OriginalRetainedPhysicalChildHasItsActualProtectedClassicalASD
  (B2895NativeRetainedChildRead actualOriginalSampledNativeCutoffReadsItsOwnProtectedCurvature)
open OriginalRetainedThresholdChildSuppliesItsActualCompactCoulombAtlas (B2903ActualCountableChildStages)
open OriginalAffineWeakConnectionEntersItsActualCoulombGraph (OriginalNativeAffineWeakRows)
open OriginalNativeCurvatureObservationsFeedTheirActualInnerPlateau
  (nativeObservedEnergyDensity nativeCutoffEnergyDensity)
open OriginalSelectedPhysicalLogNeckHasItsNativeProjectedForcingBound (ActualB2150NativeProjectedEnvelope)
open OriginalLargeWeakPhysicalLogCellHasItsActualPositiveSignedRescaledLimit (actualLargeWeakLogInverseDilation)
open OriginalThresholdChildHasItsActualCovariantCurvatureOverlap
  (the_original_threshold_atom_has_its_same_covariant_curvature_on_native_child_overlaps)

/-- No new shell, chart sequence, or smallness parameter is selected:
the genuine retained threshold child now carries the global native flat ASD
frame. This is not a no-neck, infinity, or compactification theorem. -/
theorem the_original_threshold_child_has_its_smooth_nonflat_finite_action_global_frame :
∀
    (m : ℕ) (b : OrthonormalBasis (Fin m) ℝ V),
    ∃ (X : Submodule ℝ (Jet 2)) (tr : BoundaryTrace 2 X)
      (εg δg E Q C₃ C₆ Csec : ℝ),
      actualTraceGraph X tr ∧ IsClosed (X : Set (Jet 2)) ∧ CompleteSpace X ∧
      0 < εg ∧ 0 < δg ∧ 0 < E ∧ 0 ≤ Q ∧ 0 < C₃ ∧ 0 < C₆ ∧ 0 < Csec ∧
      ∀ (x₀ p : E4) (K₀ O U Kwin : Set E4) (θ : E4 → ℝ) (g : MetricField)
        (A : ℕ → Fin 4 → E4 → V) (J : ℕ → Fin 4 → Fin 4 → E4 → V)
        (M E₀ d : ℝ) (source j : ℕ → ℕ) (Y : ℕ → E4) (s : ℕ → ℝ)
        (physical : ℕ → Measure E4) (pad : ℕ → FiniteMeasure E4) (Lpad : FiniteMeasure E4),
      let raw := fun n => nativeObservedEnergyDensity g (A (source n)) (J (source n))
      let e := fun n => nativeCutoffEnergyDensity K₀ θ g (A n) (J n)
      IsCompact K₀ → IsOpen O → IsOpen U → U ⊆ O → O ⊆ K₀ → x₀ ∈ U →
      Continuous θ → (∀ x ∈ K₀, 0 ≤ θ x ∧ θ x ≤ 1) → (∀ x ∈ U, θ x = 1) →
      g x₀ = 1 → Measurable g →
      (∀ i j : Fin 4, ContinuousOn (fun x => g x i j) K₀) →
      (∀ i j : Fin 4, ContDiffOn ℝ ∞ (fun x => g x i j) U) →
      (∀ x ∈ K₀, (g x).PosDef) →
      (∀ n, OriginalNativeAffineWeakRows K₀ O (A n) (J n)) →
      (∀ n i, MemLp (A n i) 4 ((volume : Measure E4).restrict K₀)) →
      0 ≤ M → ActualB2150NativeProjectedEnvelope g U A J M →
      IsCompact Kwin → 0 < d → Metric.closedBall p d ⊆ interior Kwin →
      0 ≤ E₀ → (∀ n, (∫ x, e (source n) x) ≤ E₀) →
      StrictMono j → Tendsto Y atTop (𝓝 x₀) → Tendsto s atTop (𝓝 0) → (∀ n, 0 < s n) →
      ENNReal.ofReal (εg^2/2) ≤ (Lpad : Measure E4) {p} → Tendsto pad atTop (𝓝 Lpad) →
      (∀ n, physical n = (volume : Measure E4).withDensity
        (fun x => ENNReal.ofReal (e (source (j n)) x))) →
      (∀ n, (pad n : Measure E4) =
        (Measure.map (actualLargeWeakLogInverseDilation (Y n) (s n)) (physical n)).restrict Kwin) →
      (∀ᶠ n in atTop, (fun x : E4 => Y n + s n • x) '' Kwin ⊆ U ∧
        ∀ B : Set E4, MeasurableSet B → B ⊆ Kwin →
          (pad n : Measure E4) B = ENNReal.ofReal
            (∫ x in (fun x : E4 => Y n + s n • x) '' B, raw (j n) x)) →
      ∃ w : B2895NativeRetainedChildRead x₀ p Kwin U (εg^2/2) j Y s raw pad Lpad,
        let c := w.parameter
        let row := source ∘ c.physicalRow j
        let y := c.center Y s
        let ρ := c.scale s
        0 < c.retainedMass ∧ c.retainedMass < εg^2/2 ∧
        (∀ n, (∫ x in Metric.closedBall (0 : E4) (1/8),
          (ρ n)^4 * e (row n) (c.chart Y s n x)) = c.retainedMass) ∧
        B2903ActualCountableChildStages b X εg δg E Q C₃ C₆ Csec M x₀ U g A J e row y ρ ∧
        B2924SamePositiveChildGlobalFrame b X δg E Q C₃ C₆ Csec M c.retainedMass E₀ U g A J e row y ρ := by
  intro m b
  obtain ⟨X,tr,εg,δg,E,Q,C₃,C₆,Csec,hGraph,hClosed,hComplete,hε,hδ,hE,hQ,hC₃,hC₆,hCsec,hAtlas⟩ :=
    the_original_threshold_atom_has_its_same_covariant_curvature_on_native_child_overlaps m b
  refine ⟨X,tr,εg,δg,E,Q,C₃,C₆,Csec,hGraph,hClosed,hComplete,hε,hδ,hE,hQ,hC₃,hC₆,hCsec,?_⟩
  intro x₀ p K₀ O U Kwin θ g A J M E₀ d source j Y s physical pad Lpad raw e
    hK₀ hO hU hUO hOK hx₀ hθ hθBounds hθOne hgAt hgMeas hgCont hgSmooth hgPos
    hWeak hLp hM hForce hKwin hd hDisk hE₀ hCap hj hY hs hsPos hAtom hPadWeak hPhys hPad hRead
  obtain ⟨w,hα,hαδ,hInner,hCount,hOld⟩ :=
    hAtlas x₀ p K₀ O U Kwin θ g A J M E₀ d source j Y s physical pad Lpad
      hK₀ hO hU hUO hOK hx₀ hθ hθBounds hθOne hgAt hgMeas hgCont hgSmooth hgPos
      hWeak hLp hM hForce hKwin hd hDisk hE₀ hCap hj hY hs hsPos hAtom hPadWeak hPhys hPad hRead
  refine ⟨w,hα,hαδ,hInner,hCount,?_⟩
  let α := w.parameter.retainedMass
  let row := source ∘ w.parameter.physicalRow j
  let y := w.parameter.center Y s
  let ρ := w.parameter.scale s
  obtain ⟨hEI,_,hNN,_⟩ := actualOriginalSampledNativeCutoffReadsItsOwnProtectedCurvature
    K₀ O U θ g A J row hK₀ hU (hUO.trans hOK) hθ hθBounds hθOne hgCont hgPos hWeak hLp
  have hI (n : ℕ) : Integrable (e (row n)) (volume : Measure E4) := (hEI n).1
  have hPositiveScale (n : ℕ) : 0 < ρ n := (w.exact_scale_chart n).2.1
  have hRowCap (n : ℕ) : (∫ x, e (row n) x) ≤ E₀ := hCap (w.parameter.physicalRow j n)
  exact the_original_selected_positive_child_keeps_its_global_classical_frame
    b X δg E Q C₃ C₆ Csec M α E₀ U g A J e row y ρ hOld hPositiveScale hI hNN hRowCap

end KnotHolonomy.ProofExecution20261113.OriginalThresholdChildHasItsActualGlobalPhysicalFrame
