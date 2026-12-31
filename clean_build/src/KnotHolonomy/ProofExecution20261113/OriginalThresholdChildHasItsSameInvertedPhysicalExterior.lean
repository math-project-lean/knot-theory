import KnotHolonomy.ProofExecution20261113.OriginalThresholdChildHasItsActualGlobalPhysicalFrame
import KnotHolonomy.ProofExecution20261113.OriginalObservedCountableConnectionHasItsSameInvertedExterior
import KnotHolonomy.ProofExecution20261113.OriginalThresholdChildHasItsActualCovariantCurvatureOverlap
import KnotHolonomy.ProofExecution20261113.OriginalNativeMatrixConnectionsReadTheirActualAdjointRows

noncomputable section
open Set Filter MeasureTheory Matrix
open scoped _root_.Topology ENNReal ContDiff BigOperators Matrix Matrix.Norms.Elementwise
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 4096
set_option maxHeartbeats 900000

namespace KnotHolonomy.ProofExecution20261113.OriginalThresholdChildHasItsSameInvertedPhysicalExterior
open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (E4 V)
open OriginalCountableThresholdChildHasItsActualPositiveNativeChart (B2904Index B2904K)
open OriginalFiniteCoulombAtlasHasItsCommonNativeLimit (NativeCoulombLimit)
open OriginalThresholdChildHasItsActualGlobalPhysicalFrame
  (B2924PhysicalDomain B2924PhysicalPotential B2924PhysicalCurvature B2924PhysicalTransition)
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature
  (matrixRead actualAd the_original_adjoint_rows_read_the_same_unitary_matrix)
open OriginalUnitBallDilationPreservesItsActualFormFiberNorms (coordinateTwoSquare)
open KnotHolonomy.Analysis.SU2AngularConnection (Matrix2)
open KnotHolonomy.Analysis.SU2BoundaryPlane (SU2)
open private nativeReadAdjointMultiply from
  KnotHolonomy.ProofExecution20261113.OriginalThresholdChildHasItsActualCovariantCurvatureOverlap

/-- The extra chart is the fixed B2924 global gauge, not a fresh choice of gauge. -/
def B2929AtlasDomain (z : B2904Index → E4) : Option B2904Index → Set E4
  | none => Set.univ
  | some i => B2924PhysicalDomain z i

def B2929AtlasGauge (Gu : B2904Index → E4 → SU2) : Option B2904Index → E4 → SU2
  | none => fun _ => 1
  | some i => Gu i

def B2929AtlasCurvature {m : ℕ} (b : OrthonormalBasis (Fin m) ℝ V)
    (z : B2904Index → E4) (L : B2904Index → NativeCoulombLimit B2904K m)
    (Fglobal : E4 → Fin 4 → Fin 4 → V) : Option B2904Index → E4 → Fin 4 → Fin 4 → V
  | none => Fglobal
  | some i => B2924PhysicalCurvature b z L i

def B2929AtlasPotential {m : ℕ} (b : OrthonormalBasis (Fin m) ℝ V)
    (z : B2904Index → E4) (L : B2904Index → NativeCoulombLimit B2904K m)
    (Av : Fin 4 → E4 → V) : Option B2904Index → Fin 4 → E4 → Matrix2
  | none => fun k y => matrixRead (Av k y)
  | some i => B2924PhysicalPotential b z L i

def B2929AtlasTransition (Gu : B2904Index → E4 → SU2)
    (i j : Option B2904Index) (y : E4) : Matrix2 :=
  ((B2929AtlasGauge Gu i y * (B2929AtlasGauge Gu j y)⁻¹ : SU2) : Matrix2)

private theorem actual_matrix_left_inverse (u : SU2) :
    (↑(u⁻¹ : SU2) : Matrix2) * (u : Matrix2) = 1 := by
  change ((u⁻¹ * u : SU2) : Matrix2) = 1
  simp

private theorem actual_matrix_right_inverse (u : SU2) :
    (u : Matrix2) * (↑(u⁻¹ : SU2) : Matrix2) = 1 := by
  change ((u * u⁻¹ : SU2) : Matrix2) = 1
  simp

private theorem actual_matrix_inverse_is_adjoint (u : SU2) :
    (↑(u⁻¹ : SU2) : Matrix2) = (u : Matrix2)ᴴ := by
  have hu : (u : Matrix2) ∈ unitary Matrix2 := u.property.1
  have hprod : (u : Matrix2) * (u : Matrix2)ᴴ = 1 :=
    Unitary.mul_star_self_of_mem hu
  calc
    _ = (↑(u⁻¹ : SU2) : Matrix2) * 1 := (mul_one _).symm
    _ = (↑(u⁻¹ : SU2) : Matrix2) * ((u : Matrix2) * (u : Matrix2)ᴴ) :=
      congrArg (fun a : Matrix2 => (↑(u⁻¹ : SU2) : Matrix2) * a) hprod.symm
    _ = _ := by rw [← mul_assoc, actual_matrix_left_inverse, one_mul]

private theorem actual_ad_of_identity (x : V) : actualAd (1 : SU2) x = x := by
  have h := the_original_adjoint_rows_read_the_same_unitary_matrix
  apply h.1
  rw [h.2.2.2.2]
  simp


theorem the_original_global_frame_and_its_actual_charts_keep_their_relative_adjoint_and_energy :
∀ {m : ℕ} (b : OrthonormalBasis (Fin m) ℝ V)
    (z : B2904Index → E4) (L : B2904Index → NativeCoulombLimit B2904K m)
    (H : B2904Index × B2904Index → E4 → Matrix2)
    (Gu : B2904Index → E4 → SU2) (Fglobal : E4 → Fin 4 → Fin 4 → V),
  (∀ i j y, y ∈ B2924PhysicalDomain z i → y ∈ B2924PhysicalDomain z j →
    (Gu i y : Matrix2) = B2924PhysicalTransition z H i j y * (Gu j y : Matrix2)) →
  (∀ i y, y ∈ B2924PhysicalDomain z i → ∀ k l,
    Fglobal y k l = actualAd ((Gu i y)⁻¹) (B2924PhysicalCurvature b z L i y k l)) →
  (∀ i j y, y ∈ B2924PhysicalDomain z i → y ∈ B2924PhysicalDomain z j →
    B2929AtlasTransition Gu (some i) (some j) y = B2924PhysicalTransition z H i j y) ∧
  (∀ i j y, y ∈ B2929AtlasDomain z i → y ∈ B2929AtlasDomain z j → ∀ k l,
    matrixRead (B2929AtlasCurvature b z L Fglobal i y k l) =
      B2929AtlasTransition Gu i j y * matrixRead (B2929AtlasCurvature b z L Fglobal j y k l) *
        (B2929AtlasTransition Gu i j y)ᴴ) ∧
  (∀ i y, y ∈ B2929AtlasDomain z i →
    coordinateTwoSquare (Fglobal y) = coordinateTwoSquare (B2929AtlasCurvature b z L Fglobal i y)) := by
  intro m b z L H Gu Fglobal hGlued hF
  have fg (i : Option B2904Index) (y : E4) (hy : y ∈ B2929AtlasDomain z i) (k l : Fin 4) :
      actualAd (B2929AtlasGauge Gu i y) (Fglobal y k l) =
        B2929AtlasCurvature b z L Fglobal i y k l := by
    cases i with
    | none => exact actual_ad_of_identity _
    | some i =>
      have hn := hF i y hy k l
      change actualAd (Gu i y) (Fglobal y k l) = B2924PhysicalCurvature b z L i y k l
      calc
        _ = actualAd (Gu i y) (actualAd ((Gu i y)⁻¹)
              (B2924PhysicalCurvature b z L i y k l)) := congrArg (actualAd (Gu i y)) hn
        _ = actualAd (Gu i y * (Gu i y)⁻¹) (B2924PhysicalCurvature b z L i y k l) :=
          (nativeReadAdjointMultiply _ _ _).symm
        _ = _ := by simp only [mul_inv_cancel, actual_ad_of_identity]
  have fgBack (i : Option B2904Index) (y : E4) (hy : y ∈ B2929AtlasDomain z i) (k l : Fin 4) :
      actualAd ((B2929AtlasGauge Gu i y)⁻¹) (B2929AtlasCurvature b z L Fglobal i y k l) =
        Fglobal y k l := by
    rw [← fg i y hy k l, ← nativeReadAdjointMultiply]
    simp only [inv_mul_cancel, actual_ad_of_identity]
  refine ⟨?_,?_,?_⟩
  · intro i j y hi hj
    change (Gu i y : Matrix2) * (↑((Gu j y)⁻¹ : SU2) : Matrix2) =
      B2924PhysicalTransition z H i j y
    calc
      _ = (B2924PhysicalTransition z H i j y * (Gu j y : Matrix2)) *
          (↑((Gu j y)⁻¹ : SU2) : Matrix2) :=
        congrArg (fun a : Matrix2 => a * (↑((Gu j y)⁻¹ : SU2) : Matrix2)) (hGlued i j y hi hj)
      _ = _ := by rw [mul_assoc, actual_matrix_right_inverse, mul_one]
  · intro i j y hi hj k l
    let u : SU2 := B2929AtlasGauge Gu i y * (B2929AtlasGauge Gu j y)⁻¹
    have hc : B2929AtlasCurvature b z L Fglobal i y k l =
        actualAd u (B2929AtlasCurvature b z L Fglobal j y k l) := by
      change _ = actualAd (B2929AtlasGauge Gu i y * (B2929AtlasGauge Gu j y)⁻¹) _
      calc
        _ = actualAd (B2929AtlasGauge Gu i y) (Fglobal y k l) := (fg i y hi k l).symm
        _ = actualAd (B2929AtlasGauge Gu i y) (actualAd ((B2929AtlasGauge Gu j y)⁻¹)
              (B2929AtlasCurvature b z L Fglobal j y k l)) :=
          congrArg (actualAd (B2929AtlasGauge Gu i y)) (fgBack j y hj k l).symm
        _ = _ := (nativeReadAdjointMultiply _ _ _).symm
    change matrixRead _ = (u : Matrix2) * matrixRead _ * (u : Matrix2)ᴴ
    calc
      _ = matrixRead (actualAd u (B2929AtlasCurvature b z L Fglobal j y k l)) := congrArg matrixRead hc
      _ = (u : Matrix2) * matrixRead (B2929AtlasCurvature b z L Fglobal j y k l) *
          (↑(u⁻¹ : SU2) : Matrix2) :=
        the_original_adjoint_rows_read_the_same_unitary_matrix.2.2.2.2 u _
      _ = _ := by rw [actual_matrix_inverse_is_adjoint]
  · intro i y hy
    have h : B2929AtlasCurvature b z L Fglobal i y =
        (fun k l => actualAd (B2929AtlasGauge Gu i y) (Fglobal y k l)) :=
      funext fun k => funext fun l => (fg i y hy k l).symm
    calc
      _ = coordinateTwoSquare (fun k l => actualAd (B2929AtlasGauge Gu i y) (Fglobal y k l)) := by
        simp only [coordinateTwoSquare, LinearIsometryEquiv.norm_map]
      _ = _ := congrArg coordinateTwoSquare h.symm

example :
∀ {m : ℕ} (b : OrthonormalBasis (Fin m) ℝ V)
    (z : B2904Index → E4) (L : B2904Index → NativeCoulombLimit B2904K m)
    (H : B2904Index × B2904Index → E4 → Matrix2)
    (Gu : B2904Index → E4 → SU2) (Fglobal : E4 → Fin 4 → Fin 4 → V),
  (∀ i j y, y ∈ B2924PhysicalDomain z i → y ∈ B2924PhysicalDomain z j →
    (Gu i y : Matrix2) = B2924PhysicalTransition z H i j y * (Gu j y : Matrix2)) →
  (∀ i y, y ∈ B2924PhysicalDomain z i → ∀ k l,
    Fglobal y k l = actualAd ((Gu i y)⁻¹) (B2924PhysicalCurvature b z L i y k l)) →
  (∀ i j y, y ∈ B2924PhysicalDomain z i → y ∈ B2924PhysicalDomain z j →
    B2929AtlasTransition Gu (some i) (some j) y = B2924PhysicalTransition z H i j y) ∧
  (∀ i j y, y ∈ B2929AtlasDomain z i → y ∈ B2929AtlasDomain z j → ∀ k l,
    matrixRead (B2929AtlasCurvature b z L Fglobal i y k l) =
      B2929AtlasTransition Gu i j y * matrixRead (B2929AtlasCurvature b z L Fglobal j y k l) *
        (B2929AtlasTransition Gu i j y)ᴴ) ∧
  (∀ i y, y ∈ B2929AtlasDomain z i →
    coordinateTwoSquare (Fglobal y) = coordinateTwoSquare (B2929AtlasCurvature b z L Fglobal i y)) := @the_original_global_frame_and_its_actual_charts_keep_their_relative_adjoint_and_energy

#print axioms the_original_global_frame_and_its_actual_charts_keep_their_relative_adjoint_and_energy


open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (MetricField)
open OriginalUnitBallP3FirstJetsDescendToTheirActualP2Trace (Jet)
open OriginalCountableThresholdChildHasItsActualPositiveNativeChart (B2904O B2904P)
open OriginalNativeAtlasLimitSuppliesItsActualSmallWindowRows (nativeLimitValue)
open OriginalFiniteCoulombAtlasHasItsCommonNativeLimit (NativeCoulombStage NativeCoulombLimitOf)
open OriginalThresholdChildHasOneFinitePositivePhysicalEnergyMeasure
  (B2916NormalizedProtectedChart the_actual_normalized_protected_chart_has_its_true_cover_ball)
open OriginalThresholdChildHasItsActualGlobalPhysicalFrame
  (B2924W B2924PhysicalInverse the_actual_protected_chart_and_its_inverse_read_the_literal_transition
   the_same_protected_native_chart_reads_its_original_classical_curvature
   the_same_protected_classical_rows_have_their_actual_physical_curvature_and_ASD)
open OriginalWeakPolarComparisonCarriesItsActualSobolevJets (derivativeRow)
open OriginalWeakPolarFramesCarryTheirActualNativeCurvature (nativeMatrixCurvature)
open KnotHolonomy.FullContracts20261013.ASDGeometry (pairFirst pairSecond complementaryPair)
open OriginalInfinityTransitionHasItsActualConformalJacobian
  (the_actual_infinity_transition_has_its_same_conformal_jacobian)
open OriginalObservedCountableConnectionHasItsSameInvertedExterior
  (the_same_physical_connection_has_its_actual_inverted_rows)
open KnotHolonomy.ProofExecution20261113.S4StereographicTransitionPositive (transition jacobian)
open private colorRead from
  KnotHolonomy.ProofExecution20261113.OriginalCountableAffineCoulombAtlasBuildsItsActualNativeConnection

abbrev B2929Pstar : Set E4 := {x : E4 | x ≠ 0}

def B2929InverseDomain (z : B2904Index → E4) (i : Option B2904Index) : Set E4 :=
  B2929Pstar ∩ transition ⁻¹' B2929AtlasDomain z i

def B2929InversePotential (B : Option B2904Index → Fin 4 → E4 → Matrix2)
    (i : Option B2904Index) (k : Fin 4) (x : E4) : Matrix2 :=
  ∑ a : Fin 4, jacobian x a k • B i a (transition x)

def B2929InverseCurvature (F : Option B2904Index → E4 → Fin 4 → Fin 4 → V)
    (i : Option B2904Index) (x : E4) (k l : Fin 4) : V :=
  ∑ a : Fin 4, ∑ b : Fin 4, (jacobian x a k * jacobian x b l) • F i (transition x) a b

def B2929InverseEnergy (f : E4 → ℝ) (x : E4) : ℝ :=
  ((‖x‖ ^ 2)⁻¹) ^ 4 * f (transition x)

def B2929OriginalExterior (t : ℝ) : Set E4 := {y : E4 | t < ‖y‖}
def B2929PuncturedBall (t : ℝ) : Set E4 := {x : E4 | x ≠ 0 ∧ ‖x‖ < t}

def B2929ActualFixedInvertedFrame {m : ℕ} (b : OrthonormalBasis (Fin m) ℝ V)
    (z : B2904Index → E4) (L : B2904Index → NativeCoulombLimit B2904K m)
    (H : B2904Index × B2904Index → E4 → Matrix2)
    (Gu : B2904Index → E4 → SU2) (Av : Fin 4 → E4 → V)
    (Fglobal : E4 → Fin 4 → Fin 4 → V) (indexAt : E4 → B2904Index)
    (μ : Measure E4) (cap : ℝ) : Prop :=
  let UI := B2929InverseDomain z
  let AI := B2929InversePotential (B2929AtlasPotential b z L Av)
  let FI := B2929InverseCurvature (B2929AtlasCurvature b z L Fglobal)
  let TI := fun i j x => B2929AtlasTransition Gu i j (transition x)
  let E := fun y => coordinateTwoSquare (Fglobal y)
  let EI := B2929InverseEnergy E
  Function.Involutive transition ∧
  UI none = B2929Pstar ∧
  (∀ i : Option B2904Index, IsOpen (UI i)) ∧
  (∀ x ∈ B2929Pstar, x ∈ UI (some (indexAt (transition x)))) ∧
  (∀ i k, ContDiffOn ℝ ∞ (AI i k) (UI i)) ∧
  (∀ i x, x ∈ UI i →
    (∀ k l, matrixRead (FI i x k l) =
        nativeMatrixCurvature (AI i) (fun j k => derivativeRow (AI i k) j) k l x ∧
      FI i x k l = -FI i x l k) ∧
    (∀ q : Fin 6, FI i x (pairFirst q) (pairSecond q) +
      FI i x (pairFirst (complementaryPair q)) (pairSecond (complementaryPair q)) = 0) ∧
    coordinateTwoSquare (FI i x) = EI x) ∧
  (∀ i j x, x ∈ UI i → x ∈ UI j → ∀ k l,
    matrixRead (FI i x k l) = TI i j x * matrixRead (FI j x k l) * (TI i j x)ᴴ) ∧
  (∀ i j x, x ∈ UI (some i) → x ∈ UI (some j) →
    TI (some i) (some j) x = B2924PhysicalTransition z H i j (transition x)) ∧
  (∀ Q : Set E4, MeasurableSet Q → Q ⊆ B2929Pstar →
    IntegrableOn EI Q (volume : Measure E4) ∧
    (∫ x in Q, EI x ∂(volume : Measure E4)) =
    ∫ y in transition '' Q, E y ∂(volume : Measure E4)) ∧
  (∀ t : ℝ, 0 < t → transition '' B2929PuncturedBall t⁻¹ = B2929OriginalExterior t ∧
    (∫ x in B2929PuncturedBall t⁻¹, EI x ∂(volume : Measure E4)) =
      ∫ y in B2929OriginalExterior t, E y ∂(volume : Measure E4)) ∧
  (∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
    ∀ Q : Set E4, MeasurableSet Q → Q ⊆ B2929PuncturedBall δ →
      0 ≤ (∫ x in Q, EI x ∂(volume : Measure E4)) ∧
      (∫ x in Q, EI x ∂(volume : Measure E4)) < ε) ∧
  IntegrableOn EI B2929Pstar (volume : Measure E4) ∧
  (∫ x in B2929Pstar, EI x ∂(volume : Measure E4)) = (∫ y, E y ∂(volume : Measure E4)) ∧
  (∫ x in B2929Pstar, EI x ∂(volume : Measure E4)) = (μ Set.univ).toReal ∧
  0 < (∫ x in B2929Pstar, EI x ∂(volume : Measure E4)) ∧
  (∫ x in B2929Pstar, EI x ∂(volume : Measure E4)) ≤ cap

private theorem original_volume_null_center :
    ((volume : Measure E4).restrict B2929Pstar) = volume := by
  have hn : ∀ᵐ x ∂(volume : Measure E4), x ≠ 0 := by
    apply ae_iff.mpr
    rw [show {x : E4 | ¬ x ≠ 0} = ({0} : Set E4) from by ext x; simp]
    exact measure_singleton _
  ext s hs
  rw [Measure.restrict_apply hs]
  apply measure_congr
  filter_upwards [hn] with x hx
  change (x ∈ s ∩ {y : E4 | y ≠ 0}) = (x ∈ s)
  apply propext
  constructor
  · exact fun h => h.1
  · exact fun h => ⟨h,hx⟩

private theorem original_transition_keeps_its_whole_punctured_chart :
    transition '' B2929Pstar = B2929Pstar := by
  obtain ⟨hI,_,_,hR,_⟩ := the_actual_infinity_transition_has_its_same_conformal_jacobian
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩
    exact (hR y hy).1
  · intro hx
    exact ⟨transition x,(hR x hx).1,hI x⟩

private theorem original_coordinate_energy_nonnegative (F : Fin 4 → Fin 4 → V) :
    0 ≤ coordinateTwoSquare F := by
  unfold coordinateTwoSquare
  exact mul_nonneg (by norm_num)
    (Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ => sq_nonneg ‖F i j‖)))

/-- The ordinary chart at infinity is built from the fixed physical frame,
not from a fresh gauge, subsequence, energy measure, or choice of windows. -/
theorem the_same_actually_fixed_native_frame_has_its_oriented_inverted_exterior :
∀ {m : ℕ} (b : OrthonormalBasis (Fin m) ℝ V) {X : Submodule ℝ (Jet 2)}
    (z : B2904Index → E4) (s : B2904Index → ℕ → NativeCoulombStage X)
    (L : B2904Index → NativeCoulombLimit B2904K m)
    (H : B2904Index × B2904Index → E4 → Matrix2)
    (Gu : B2904Index → E4 → SU2) (Av : Fin 4 → E4 → V)
    (Fglobal : E4 → Fin 4 → Fin 4 → V) (indexAt : E4 → B2904Index)
    (μ : Measure E4) (cap : ℝ),
  let E := fun y => coordinateTwoSquare (Fglobal y)
  let Am := fun k y => matrixRead (Av k y)
  (∀ i, NativeCoulombLimitOf B2904O B2904P b (s i) (L i)) →
  (∀ y, y ∈ B2924PhysicalDomain z (indexAt y)) →
  (∀ i j y, y ∈ B2924PhysicalDomain z i → y ∈ B2924PhysicalDomain z j →
    (Gu i y : Matrix2) = B2924PhysicalTransition z H i j y * (Gu j y : Matrix2)) →
  (∀ k, ContDiff ℝ ∞ (Av k)) →
  (∀ i y, y ∈ B2924PhysicalDomain z i → ∀ k l,
    Fglobal y k l = actualAd ((Gu i y)⁻¹) (B2924PhysicalCurvature b z L i y k l)) →
  (∀ y, (∀ k l, matrixRead (Fglobal y k l) =
      nativeMatrixCurvature Am (fun j k => derivativeRow (Am k) j) k l y ∧
      Fglobal y k l = -Fglobal y l k) ∧
    ∀ q : Fin 6, Fglobal y (pairFirst q) (pairSecond q) +
      Fglobal y (pairFirst (complementaryPair q)) (pairSecond (complementaryPair q)) = 0) →
  Integrable E (volume : Measure E4) →
  (∫ y, E y) = (μ Set.univ).toReal →
  0 < (∫ y, E y) → (∫ y, E y) ≤ cap →
  B2929ActualFixedInvertedFrame b z L H Gu Av Fglobal indexAt μ cap := by
  intro m b X z s L H Gu Av Fglobal indexAt μ cap E Am hLim hAt hGlued hAv hF hASD
    hInt hMu hPos hCap
  let U := B2929AtlasDomain z
  let B := B2929AtlasPotential b z L Av
  let F := B2929AtlasCurvature b z L Fglobal
  let h := B2929AtlasTransition Gu
  obtain ⟨hOldH,hCov,hE⟩ :=
    the_original_global_frame_and_its_actual_charts_keep_their_relative_adjoint_and_energy
      b z L H Gu Fglobal hGlued hF
  have hOpen (i : Option B2904Index) : IsOpen (U i) := by
    cases i with
    | none => exact isOpen_univ
    | some i =>
      change IsOpen (B2916NormalizedProtectedChart (z i) '' B2924W)
      rw [the_actual_normalized_protected_chart_has_its_true_cover_ball]
      exact Metric.isOpen_ball
  have hB (i : Option B2904Index) (k : Fin 4) : ContDiffOn ℝ ∞ (B i k) (U i) := by
    cases i with
    | none => exact (colorRead.contDiff.comp (hAv k)).contDiffOn
    | some i =>
      have hSmooth := (the_same_protected_native_chart_reads_its_original_classical_curvature
        b (s i) (L i) (hLim i)).1 k
      have hSmoothW : ContDiffOn ℝ ∞ (nativeLimitValue b (L i) k) B2924W :=
        hSmooth.mono (Metric.ball_subset_ball (by norm_num))
      have hInverse : ContDiff ℝ ∞ (B2924PhysicalInverse (z i)) :=
        (the_actual_protected_chart_and_its_inverse_read_the_literal_transition z i i 0).2.2.2.1
      have hMem (y : E4) (hy : y ∈ B2924PhysicalDomain z i) :
          B2924PhysicalInverse (z i) y ∈ B2924W :=
        (the_actual_protected_chart_and_its_inverse_read_the_literal_transition z i i y).2.2.2.2.2.mp hy
      exact colorRead.contDiff.comp_contDiffOn
        (((hSmoothW.comp hInverse.contDiffOn hMem).const_smul (8 : ℝ)))
  have hRows (i : Option B2904Index) (y : E4) (hy : y ∈ U i) :
      (∀ k l, matrixRead (F i y k l) =
        nativeMatrixCurvature (B i) (fun j k => derivativeRow (B i k) j) k l y ∧
        F i y k l = -F i y l k) ∧
      ∀ q : Fin 6, F i y (pairFirst q) (pairSecond q) +
        F i y (pairFirst (complementaryPair q)) (pairSecond (complementaryPair q)) = 0 := by
    cases i with
    | none => exact hASD y
    | some i =>
      exact (the_same_protected_classical_rows_have_their_actual_physical_curvature_and_ASD
        b z s L hLim).2 i y hy
  obtain ⟨hInv,hUI,hCover,hAI,hFI,hCovI,hChange,hExt,hTail⟩ :=
    the_same_physical_connection_has_its_actual_inverted_rows U
      (fun y => some (indexAt y)) h B F E hOpen (fun y => hAt y) hB hRows hCov hE
      (fun y => original_coordinate_energy_nonnegative (Fglobal y)) hInt
  have hPmeas : MeasurableSet B2929Pstar := isOpen_ne.measurableSet
  have hTotal := hChange B2929Pstar hPmeas subset_rfl
  have hWhole : (∫ x in B2929Pstar, B2929InverseEnergy E x ∂(volume : Measure E4)) =
      ∫ y, E y ∂(volume : Measure E4) := by
    calc
      _ = ∫ y in transition '' B2929Pstar, E y ∂(volume : Measure E4) := hTotal.2
      _ = _ := congrArg (fun ν : Measure E4 => ∫ y, E y ∂ν)
        ((congrArg ((volume : Measure E4).restrict)
          original_transition_keeps_its_whole_punctured_chart).trans original_volume_null_center)
  refine ⟨hInv,(by change B2929Pstar ∩ transition ⁻¹' (Set.univ : Set E4) = B2929Pstar; simp),hUI,hCover,hAI,hFI,hCovI,?_,hChange,hExt,hTail,
    hTotal.1,hWhole,hWhole.trans hMu,?_,?_⟩
  · intro i j x hi hj
    exact hOldH i j (transition x) hi.2 hj.2
  · exact hWhole.symm ▸ hPos
  · exact hWhole.symm ▸ hCap

open OriginalThresholdChildHasItsActualGlobalPhysicalFrame
  (B2924SameRetainedChildGlobalRead B2924SameGlobalClassicalFrame B2924PhysicalEnergyDensity
   the_exact_retained_child_has_its_same_global_classical_frame_and_energy)
open OriginalThresholdChildHasItsActualNativeOverlap
  (B2907OriginalChildChartData B2907AbsoluteStage B2907Overlap)
open OriginalThresholdChildHasItsActualCovariantCurvatureOverlap
  (B2909SameNativeRelativeCurvatureLimit B2909CurvatureDescent)
open OriginalCountableThresholdChildHasItsActualPositiveNativeChart
  (B2904LimitMass)
open OriginalObservedBubbleAtlasHasItsSamePositiveNativeLimit (actualCommonLimitCurvature)
open OriginalThresholdChildHasOneFinitePositivePhysicalEnergyMeasure
  (B2916ProtectedBaseSet B2916ActualLimitChartMeasure B2916OriginalRescaledPhysicalMeasure)

/-- Retains the original common chart fields and measure, now with their one actual
inversion and quantitative end-integral comparison. No new subsequence is chosen. -/
def B2929SameRetainedChildInversion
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
  ∃ (indexAt : E4 → B2904Index) (Gu : B2904Index → E4 → SU2)
    (Av : Fin 4 → E4 → V) (Fglobal : E4 → Fin 4 → Fin 4 → V),
  let Uphys := B2924PhysicalDomain d.z
  let B := B2924PhysicalPotential b d.z L
  let F := B2924PhysicalCurvature b d.z L
  let Am := fun k x => matrixRead (Av k x)
  let Fm := nativeMatrixCurvature Am (fun j k => derivativeRow (Am k) j)
  let fE := fun p => coordinateTwoSquare (Fglobal p)
  (∀ p, p ∈ Uphys (indexAt p)) ∧ Gu (indexAt 0) 0 = 1 ∧
  (∀ i, ContDiffOn ℝ ∞ (fun p => (Gu i p : Matrix2)) (Uphys i)) ∧
  (∀ i j p, p ∈ Uphys i → p ∈ Uphys j →
    (Gu i p : Matrix2) = B2924PhysicalTransition d.z H i j p * (Gu j p : Matrix2)) ∧
  (∀ k, ContDiff ℝ ∞ (Av k)) ∧
  (∀ i p, p ∈ Uphys i → ∀ k,
    Am k p = (↑((Gu i p)⁻¹ : SU2) : Matrix2) *
      (B i k p * (Gu i p : Matrix2) + derivativeRow (fun q => (Gu i q : Matrix2)) k p)) ∧
  (∀ i p, p ∈ Uphys i → ∀ k l, Fglobal p k l = actualAd ((Gu i p)⁻¹) (F i p k l)) ∧
  (∀ p, (∀ k l, matrixRead (Fglobal p k l) = Fm k l p ∧ Fglobal p k l = -Fglobal p l k) ∧
    ∀ q : Fin 6, Fglobal p (pairFirst q) (pairSecond q) +
      Fglobal p (pairFirst (complementaryPair q)) (pairSecond (complementaryPair q)) = 0) ∧
  (∀ i p, p ∈ Uphys i → fE p = B2924PhysicalEnergyDensity b d.z L i p) ∧
  Continuous fE ∧ Integrable fE (volume : Measure E4) ∧
  μ = (volume : Measure E4).withDensity (fun p => ENNReal.ofReal (fE p)) ∧
  (∫ p, fE p) = (μ Set.univ).toReal ∧
  0 < (∫ p, fE p) ∧ (∫ p, fE p) ≤ cap ∧
  (∃ p ∈ Uphys anchor, ∃ k l, Fm k l p ≠ 0) ∧
  B2929ActualFixedInvertedFrame b d.z L H Gu Av Fglobal indexAt μ cap

theorem the_exact_retained_native_child_has_its_same_oriented_inverted_exterior :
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
  B2929SameRetainedChildInversion b δ E Q C₃ C₆ Csec M cap U g A J e row y ρ
    d absolute startC G anchor := by
  intro m b X δ E Q C₃ C₆ Csec M cap U g A J e row y ρ d absolute startC G anchor
    hNative hPositive hρ hI hNN hCap
  have hOriginal : B2924SameRetainedChildGlobalRead b δ E Q C₃ C₆ Csec M cap U g A J e row y ρ
      d absolute startC G anchor :=
    the_exact_retained_child_has_its_same_global_classical_frame_and_energy
      b δ E Q C₃ C₆ Csec M cap U g A J e row y ρ d absolute startC G anchor
      hNative hPositive hρ hI hNN hCap
  obtain ⟨r,L,H,DH,μ,hr,hLG,hN,hL,hFweak,hDH,hDesc,hMassCap,hFinite,
    hAnchor,hAnchorPos,hRestrict,hTest,hFrame⟩ := hOriginal
  obtain ⟨idx,Gu,Av,Fg,hAt,hAt0,hGu,hGlued,hAv,hAm,hF,hASD,hGlue,hEcont,hEint,
    hMeasure,hIntegral,hPos,hBound,hNonflat⟩ := hFrame
  have hinf :=
    the_same_actually_fixed_native_frame_has_its_oriented_inverted_exterior
      b d.z (fun i n => B2907AbsoluteStage d.N absolute d.stage i (r (startC i+n)))
      L H Gu Av Fg idx μ cap hL hAt hGlued hAv hF hASD hEint hIntegral hPos hBound
  exact ⟨r,L,H,DH,μ,hr,hLG,hN,hL,hFweak,hDH,hDesc,hMassCap,hFinite,
    hAnchor,hAnchorPos,hRestrict,hTest,idx,Gu,Av,Fg,hAt,hAt0,hGu,hGlued,hAv,hAm,hF,hASD,
    hGlue,hEcont,hEint,hMeasure,hIntegral,hPos,hBound,hNonflat,hinf⟩

example :
∀ {m : ℕ} (b : OrthonormalBasis (Fin m) ℝ V) {X : Submodule ℝ (Jet 2)}
    (z : B2904Index → E4) (s : B2904Index → ℕ → NativeCoulombStage X)
    (L : B2904Index → NativeCoulombLimit B2904K m)
    (H : B2904Index × B2904Index → E4 → Matrix2)
    (Gu : B2904Index → E4 → SU2) (Av : Fin 4 → E4 → V)
    (Fglobal : E4 → Fin 4 → Fin 4 → V) (indexAt : E4 → B2904Index)
    (μ : Measure E4) (cap : ℝ),
  let E := fun y => coordinateTwoSquare (Fglobal y)
  let Am := fun k y => matrixRead (Av k y)
  (∀ i, NativeCoulombLimitOf B2904O B2904P b (s i) (L i)) →
  (∀ y, y ∈ B2924PhysicalDomain z (indexAt y)) →
  (∀ i j y, y ∈ B2924PhysicalDomain z i → y ∈ B2924PhysicalDomain z j →
    (Gu i y : Matrix2) = B2924PhysicalTransition z H i j y * (Gu j y : Matrix2)) →
  (∀ k, ContDiff ℝ ∞ (Av k)) →
  (∀ i y, y ∈ B2924PhysicalDomain z i → ∀ k l,
    Fglobal y k l = actualAd ((Gu i y)⁻¹) (B2924PhysicalCurvature b z L i y k l)) →
  (∀ y, (∀ k l, matrixRead (Fglobal y k l) =
      nativeMatrixCurvature Am (fun j k => derivativeRow (Am k) j) k l y ∧
      Fglobal y k l = -Fglobal y l k) ∧
    ∀ q : Fin 6, Fglobal y (pairFirst q) (pairSecond q) +
      Fglobal y (pairFirst (complementaryPair q)) (pairSecond (complementaryPair q)) = 0) →
  Integrable E (volume : Measure E4) →
  (∫ y, E y) = (μ Set.univ).toReal →
  0 < (∫ y, E y) → (∫ y, E y) ≤ cap →
  B2929ActualFixedInvertedFrame b z L H Gu Av Fglobal indexAt μ cap := @the_same_actually_fixed_native_frame_has_its_oriented_inverted_exterior

#print axioms the_same_actually_fixed_native_frame_has_its_oriented_inverted_exterior

example :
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
  B2929SameRetainedChildInversion b δ E Q C₃ C₆ Csec M cap U g A J e row y ρ
    d absolute startC G anchor := @the_exact_retained_native_child_has_its_same_oriented_inverted_exterior

#print axioms the_exact_retained_native_child_has_its_same_oriented_inverted_exterior

end KnotHolonomy.ProofExecution20261113.OriginalThresholdChildHasItsSameInvertedPhysicalExterior
