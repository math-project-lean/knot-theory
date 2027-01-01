import P046OriginalDistribution
import P046SymbolFinite

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

open MeasureTheory Filter Set Function FourierTransform
open scoped Topology ContDiff ENNReal InnerProductSpace
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open NativeEuclideanL2 NativeFiniteFourier
open P038.FourierWeightedReal P038.SignedFourier

namespace P046.CutoffHighpass
open I07FourierCore SymbolOperator CutoffGeometry

/-- The equal-order realization stays within the original E18 allowance
of two extra spatial derivatives beyond the selected E22 budget. -/
theorem gainZero_jet_budget (d : ℕ) (s : ℤ) :
    2 * FourierWeights.jetHalfOrder d (s-1) ≤ 2 * FourierWeights.jetHalfOrder d s + 2 := by
  have h := Int.natAbs_sub_le s 1
  simp only [Int.natAbs_one] at h
  unfold FourierWeights.jetHalfOrder
  rw [sub_add_cancel]
  omega

/-- The data already produced by the original E16 cutoff construction. -/
structure SpatialCutoff (d : ℕ) where
  value : Point d → ℝ
  carrier : Set (Point d)
  compact : IsCompact carrier
  smooth : ContDiff ℝ ∞ value
  support : tsupport value ⊆ carrier
  range : ∀ x, 0 ≤ value x ∧ value x ≤ 1

def ofNativeCutoff {M : Type*} [TopologicalSpace M] [T2Space M]
    {A : NativeAtlasData M} {i : A.Chart} {K : Set A.Model}
    (c : P038.Cutoffs.NativeCutoff A i K) : SpatialCutoff A.dimension where
  value := c.value
  carrier := c.carrier
  compact := c.compact_carrier
  smooth := c.smooth
  support := c.support_subset
  range := c.range

namespace SpatialCutoff
variable {d : ℕ} (c : SpatialCutoff d)

def profile (r : ℕ) (x : Point d) : ComplexCoefficient r →L[ℂ] ComplexCoefficient r :=
  c.value x • ContinuousLinearMap.id ℂ (ComplexCoefficient r)

def symbol (r : ℕ) : Symbol d r r := fun x η => highFrequency d η • c.profile r x

/-- Dividing by the input bracket allows the proved order-minus-one E22
kernel to realize the original order-zero multiplier at equal signed orders. -/
def normalizedSymbol (r : ℕ) : Symbol d r r :=
  fun x η => FourierWeights.weight (-1) η • c.symbol r x η

theorem profile_smooth (r : ℕ) : ContDiff ℝ ∞ (c.profile r) :=
  c.smooth.smul_const _

theorem profile_support (r : ℕ) : tsupport (c.profile r) ⊆ c.carrier := by
  apply closure_minimal _ c.compact.isClosed
  intro x hx
  by_contra hn
  have hz : c.value x = 0 := image_eq_zero_of_notMem_tsupport
    (fun h => hn (c.support h))
  apply hx
  apply ContinuousLinearMap.ext
  intro v
  change c.value x • v = 0
  rw [hz]
  exact zero_smul ℝ v

theorem profile_compact (r : ℕ) : HasCompactSupport (c.profile r) :=
  c.compact.of_isClosed_subset (isClosed_tsupport _) (c.profile_support r)

theorem profile_jet_bound (r M : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ n ≤ M, ∀ x ∈ c.carrier,
      ‖iteratedFDeriv ℝ n (c.profile r) x‖ ≤ B := by
  classical
  have hb (j : Fin (M+1)) : ∃ B : ℝ, ∀ x ∈ c.carrier,
      ‖iteratedFDeriv ℝ j.val (c.profile r) x‖ ≤ B :=
    c.compact.exists_bound_of_continuousOn
      ((c.profile_smooth r).continuous_iteratedFDeriv (SymbolFinite.finiteOrder_le_infty _)).continuousOn
  choose B hB using hb
  refine ⟨∑ j : Fin (M+1), max (B j) 0, Finset.sum_nonneg (fun _ _ => le_max_right _ _), ?_⟩
  intro n hn x hx
  let j : Fin (M+1) := ⟨n,Nat.lt_succ_of_le hn⟩
  exact (hB j x hx).trans ((le_max_left _ _).trans
    (Finset.single_le_sum (fun k _ => le_max_right (B k) 0) (Finset.mem_univ j)))

theorem symbol_continuous (r : ℕ) :
    Continuous (fun p : Point d × Point d => c.symbol r p.1 p.2) :=
  ((highFrequency_smooth d).continuous.comp continuous_snd).smul
    ((c.profile_smooth r).continuous.comp continuous_fst)

theorem symbol_support (r : ℕ) (η : Point d) :
    tsupport (fun x => c.symbol r x η) ⊆ c.carrier := by
  apply closure_minimal _ c.compact.isClosed
  intro x hx
  by_contra hn
  have hz := image_eq_zero_of_notMem_tsupport
    (fun h => hn (c.profile_support r h))
  apply hx
  ext v
  simp only [symbol, hz, ContinuousLinearMap.smul_apply, ContinuousLinearMap.zero_apply, smul_zero]

theorem normalized_support (r : ℕ) (η : Point d) :
    tsupport (fun x => c.normalizedSymbol r x η) ⊆ c.carrier := by
  apply closure_minimal _ c.compact.isClosed
  intro x hx
  by_contra hn
  have hz := image_eq_zero_of_notMem_tsupport
    (fun h => hn (c.symbol_support r η h))
  apply hx
  ext v
  simp only [normalizedSymbol, hz, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.zero_apply, smul_zero]

def finiteSymbol (r : ℕ) (s : ℤ) : FiniteSymbol d r r (s-1) where
  value := c.normalizedSymbol r
  carrier := c.carrier
  compact := c.compact
  continuous := ((weight_continuous d (-1)).comp continuous_snd).smul (c.symbol_continuous r)
  smooth η :=
    (((c.profile_smooth r).of_le (SymbolFinite.finiteOrder_le_infty
      (2*FourierWeights.jetHalfOrder d (s-1)))).const_smul (highFrequency d η)).const_smul
      (FourierWeights.weight (-1) η)
  support := c.normalized_support r
  bound := (c.profile_jet_bound r (2*FourierWeights.jetHalfOrder d (s-1))).choose
  nonneg := (c.profile_jet_bound r (2*FourierWeights.jetHalfOrder d (s-1))).choose_spec.1
  jets η n hn x hx := by
    let B := (c.profile_jet_bound r (2*FourierWeights.jetHalfOrder d (s-1))).choose
    have hB : 0 ≤ B := (c.profile_jet_bound r (2*FourierWeights.jetHalfOrder d (s-1))).choose_spec.1
    have hj : ‖iteratedFDeriv ℝ n (c.profile r) x‖ ≤ B :=
      (c.profile_jet_bound r (2*FourierWeights.jetHalfOrder d (s-1))).choose_spec.2 n hn x hx
    have hs : ContDiffAt ℝ n (c.profile r) x :=
      ((c.profile_smooth r).of_le (SymbolFinite.finiteOrder_le_infty n)).contDiffAt
    change ‖iteratedFDeriv ℝ n
      (fun y => FourierWeights.weight (-1) η • (highFrequency d η • c.profile r y)) x‖ ≤ _
    rw [iteratedFDeriv_const_smul_apply' (hs.const_smul _),
      iteratedFDeriv_const_smul_apply' hs, norm_smul, norm_smul,
      Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos (FourierWeights.weight_pos _ _), abs_of_nonneg (highFrequency_range d η).1]
    change FourierWeights.weight (-1) η *
      (highFrequency d η * ‖iteratedFDeriv ℝ n (c.profile r) x‖) ≤ B * FourierWeights.weight (-1) η
    calc
      _ ≤ FourierWeights.weight (-1) η * (1*B) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul (highFrequency_range d η).2 hj (norm_nonneg _) (by norm_num))
          (FourierWeights.weight_pos _ _).le
      _ = _ := by ring
  reality x η v := by
    simp only [normalizedSymbol, symbol, profile, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.id_apply, SymbolOperator.weight_even, highFrequency_even, map_smul]

theorem finiteSymbol_value (r : ℕ) (s : ℤ) (x η : Point d) :
    (c.finiteSymbol r s).value x η = c.normalizedSymbol r x η := rfl

theorem fourier_real_smul {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [CompleteSpace F] (b : ℝ) (f : Point d → F) (ξ : Point d) :
    𝓕 (fun x => b • f x) ξ = b • 𝓕 f ξ := by
  rw [Real.fourier_eq, Real.fourier_eq, ← integral_smul]
  apply integral_congr_ae
  exact Eventually.of_forall fun x => smul_comm _ _ _

theorem spatialKernel_normalized (r : ℕ) (ξ η : Point d) :
    spatialKernel (c.normalizedSymbol r) ξ η =
      FourierWeights.weight (-1) η • spatialKernel (c.symbol r) ξ η :=
  fourier_real_smul _ _ _

theorem spatialKernel_symbol (r : ℕ) (ξ η : Point d) :
    spatialKernel (c.symbol r) ξ η = highFrequency d η • 𝓕 (c.profile r) (ξ-η) :=
  fourier_real_smul _ _ _

/-- The bracket introduced solely for E22 cancels exactly. -/
theorem normalized_weightedKernel (r : ℕ) (s : ℤ) (ξ η : Point d) :
    weightedKernel (s-1) (c.normalizedSymbol r) ξ η =
      (FourierWeights.weight s ξ * FourierWeights.weight (-s) η) •
        spatialKernel (c.symbol r) ξ η := by
  unfold weightedKernel
  rw [spatialKernel_normalized, smul_smul, sub_add_cancel]
  congr 1
  unfold FourierWeights.weight
  rw [mul_assoc, ← zpow_add₀ (FourierWeights.bracket_pos η).ne']
  congr 2
  ring

theorem symbol_norm_le (r : ℕ) (x η : Point d) : ‖c.symbol r x η‖ ≤ 1 := by
  simp only [symbol, profile, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (highFrequency_range d η).1, abs_of_nonneg (c.range x).1]
  calc
    _ ≤ 1 * (1*1) := mul_le_mul (highFrequency_range d η).2
      (mul_le_mul (c.range x).2 ContinuousLinearMap.norm_id_le (norm_nonneg _) (by norm_num))
      (mul_nonneg (c.range x).1 (norm_nonneg _)) (by norm_num)
    _ = 1 := by norm_num

theorem symbol_spatial_integrable (r : ℕ) (η : Point d) :
    Integrable (fun x => c.symbol r x η) :=
  FourierKernel.spatial_integrable _ (c.symbol_continuous r) _ c.compact (c.symbol_support r) η

theorem symbol_spatialKernel_continuous (r : ℕ) :
    Continuous (fun p : Point d × Point d => spatialKernel (c.symbol r) p.1 p.2) :=
  FourierKernel.continuous_fourierKernel _ (c.symbol_continuous r) _ c.compact (c.symbol_support r)

theorem symbol_spatialKernel_bound (r : ℕ) (ξ η : Point d) :
    ‖spatialKernel (c.symbol r) ξ η‖ ≤ ∫ x, ‖c.profile r x‖ := by
  rw [spatialKernel_symbol, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (highFrequency_range d η).1]
  apply (mul_le_of_le_one_left (norm_nonneg _) (highFrequency_range d η).2).trans
  exact VectorFourier.norm_fourierIntegral_le_integral_norm _ _ _ _ _

/-- The original order-zero χ₁ r(D) on every signed Sobolev presentation.
It uses precisely the proved E22 kernel, with equal endpoint coordinates. -/
def operator (r : ℕ) (s : ℤ) : Chart d r s →L[ℝ] Chart d r s :=
  (coordinates d r s).symm.toContinuousLinearMap.comp
    ((c.finiteSymbol r s).spectrumOperator.comp (coordinates d r s).toContinuousLinearMap)

theorem operator_coordinates (r : ℕ) (s : ℤ) (u : Chart d r s) :
    coordinates d r s (c.operator r s u) =
      (c.finiteSymbol r s).spectrumOperator (coordinates d r s u) :=
  (coordinates d r s).apply_symm_apply _

def normBound (r : ℕ) (s : ℤ) : ℝ :=
  inverseBound s *
    (∫ ζ, kernelMajorant d (s-1) (c.finiteSymbol r s).fourierBound ζ) * forwardBound s

theorem spectrumOperator_norm (r : ℕ) (s : ℤ) :
    ‖(c.finiteSymbol r s).spectrumOperator‖ ≤
      ∫ ζ, kernelMajorant d (s-1) (c.finiteSymbol r s).fourierBound ζ := by
  let a := c.finiteSymbol r s
  exact FourierReality.realKernelCLM_norm_le d r r (weightedKernel (s-1) a.value)
    a.kernel_continuous (kernelMajorant d (s-1) a.fourierBound)
    (kernelMajorant_nonneg d (s-1) a.fourierBound a.fourierBound_nonneg)
    (kernelMajorant_integrable d (s-1) a.fourierBound) a.kernel_bound a.kernel_covariance

theorem normBound_nonneg (r : ℕ) (s : ℤ) : 0 ≤ c.normBound r s :=
  mul_nonneg (mul_nonneg (inverseBound_nonneg _)
    (integral_nonneg (kernelMajorant_nonneg d (s-1) _ (c.finiteSymbol r s).fourierBound_nonneg)))
    (forwardBound_nonneg _)

theorem operator_bound (r : ℕ) (s : ℤ) (u : Chart d r s) :
    ‖c.operator r s u‖ ≤ c.normBound r s * ‖u‖ := by
  let a := c.finiteSymbol r s
  have hB : 0 ≤ (∫ ζ : Point d, kernelMajorant d (s-1) a.fourierBound ζ) :=
    integral_nonneg fun ζ => kernelMajorant_nonneg d (s-1) a.fourierBound a.fourierBound_nonneg ζ
  calc
    _ ≤ inverseBound s * ‖a.spectrumOperator (coordinates d r s u)‖ := by
      simpa only [operator_coordinates] using (coordinate_bounds d r s (c.operator r s u)).2
    _ ≤ inverseBound s * ((∫ ζ, kernelMajorant d (s-1) a.fourierBound ζ) *
        ‖coordinates d r s u‖) :=
      mul_le_mul_of_nonneg_left ((a.spectrumOperator.le_opNorm _).trans
        (mul_le_mul_of_nonneg_right (c.spectrumOperator_norm r s) (norm_nonneg _)))
        (inverseBound_nonneg _)
    _ ≤ inverseBound s * ((∫ ζ, kernelMajorant d (s-1) a.fourierBound ζ) *
        (forwardBound s * ‖u‖)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (coordinate_bounds d r s u).1 hB) (inverseBound_nonneg _)
    _ = c.normBound r s * ‖u‖ := by dsimp [normBound, a]; ring

theorem operator_coordinate_ae (r : ℕ) (s : ℤ) (u : Chart d r s) :
    (fun ξ => (coordinates d r s (c.operator r s u)).val ξ) =ᵐ[volume]
      (fun ξ => ∫ η, weightedKernel (s-1) (c.normalizedSymbol r) ξ η
        ((coordinates d r s u).val η)) := by
  let a := c.finiteSymbol r s
  simp only [operator_coordinates, FiniteSymbol.spectrumOperator, FourierReality.realKernelCLM_apply]
  exact FourierYoung.kernelCLM_apply_ae (weightedKernel (s-1) a.value) a.kernel_continuous
    (kernelMajorant d (s-1) a.fourierBound)
    (kernelMajorant_nonneg d (s-1) a.fourierBound a.fourierBound_nonneg)
    (kernelMajorant_integrable d (s-1) a.fourierBound) a.kernel_bound _

theorem weightedKernel_test_integral (r : ℕ) (s : ℤ) (f : SignedTests.Test d r) (ξ : Point d) :
    (∫ η, weightedKernel (s-1) (c.normalizedSymbol r) ξ η
      ((SignedTests.testCoordinates d r s f).val η)) =
      FourierWeights.weight s ξ • frequencyOp (c.symbol r) f ξ := by
  rw [frequencyOp, ← integral_smul]
  apply integral_congr_ae
  filter_upwards [SignedTests.testCoordinates_ae d r s f] with η hη
  rw [c.normalized_weightedKernel, hη]
  change ((FourierWeights.weight s ξ * FourierWeights.weight (-s) η) •
    spatialKernel (c.symbol r) ξ η) (FourierWeights.weight s η • testFourier d r f η) = _
  simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.map_smul_of_tower, smul_smul]
  rw [mul_assoc, mul_comm (FourierWeights.weight (-s) η), weight_mul_neg, mul_one]

theorem operator_test_coordinate_ae (r : ℕ) (s : ℤ) (f : SignedTests.Test d r) :
    (fun ξ => (coordinates d r s (c.operator r s (SignedTests.insertion d r s f))).val ξ)
      =ᵐ[volume] (fun ξ => FourierWeights.weight s ξ • frequencyOp (c.symbol r) f ξ) := by
  have h := c.operator_coordinate_ae r s (SignedTests.insertion d r s f)
  simp only [SignedTests.insertion_coordinates] at h
  exact h.trans (Eventually.of_forall fun ξ => c.weightedKernel_test_integral r s f ξ)

local instance (d r : ℕ) : InnerProductSpace ℝ (Spectrum d r) :=
  InnerProductSpace.complexToReal
local instance (d r : ℕ) : InnerProductSpace ℝ (realSpectrum d r) :=
  @Submodule.innerProductSpace ℝ (Spectrum d r) _ _ _ (realSpectrum d r)

theorem operator_distribution_frequency (r : ℕ) (s : ℤ)
    (f g : SignedTests.Test d r) :
    SignedTests.distribution d r s (c.operator r s (SignedTests.insertion d r s f)) g =
      (∫ ξ, inner ℂ (frequencyOp (c.symbol r) f ξ) (testFourier d r g ξ)).re := by
  rw [SignedTests.distribution_apply, sector_inner_complex, L2.inner_def]
  congr 1
  apply integral_congr_ae
  filter_upwards [c.operator_test_coordinate_ae r s f,
    SignedTests.testCoordinates_ae d r (-s) g] with ξ hF hG
  rw [hF,hG]
  change inner ℂ (FourierWeights.weight s ξ • frequencyOp (c.symbol r) f ξ)
    (FourierWeights.weight (-s) ξ • testFourier d r g ξ) = _
  rw [RCLike.real_smul_eq_coe_smul (K := ℂ), RCLike.real_smul_eq_coe_smul (K := ℂ),
    inner_smul_real_left, inner_smul_real_right, smul_smul, weight_mul_neg, one_smul]

theorem operator_distribution_original (r : ℕ) (s : ℤ)
    (f g : SignedTests.Test d r) :
    SignedTests.distribution d r s (c.operator r s (SignedTests.insertion d r s f)) g =
      (∫ x, inner ℂ (originalOp (c.symbol r) f x) (complexTest d r g x)).re := by
  rw [c.operator_distribution_frequency]
  exact congrArg Complex.re (originalOp_pairing _ (c.symbol_continuous r)
    (c.symbol_spatial_integrable r) (c.symbol_spatialKernel_continuous r) 1
    (∫ x, ‖c.profile r x‖) (c.symbol_norm_le r) (c.symbol_spatialKernel_bound r) f g)

def matrix (r : ℕ) (x η : Point d) : Mat r :=
  ((c.value x * highFrequency d η : ℝ) : ℂ) • (1 : Mat r)

theorem complex_real_smul (r : ℕ) (a : ℝ) (v : ComplexCoefficient r) :
    (a : ℂ) • v = a • v :=
  (RCLike.real_smul_eq_coe_smul (K := ℂ) a v).symm

theorem symbol_matrix (r : ℕ) :
    c.symbol r = fun x η => Composition.action r (c.matrix r x η) := by
  funext x η
  apply ContinuousLinearMap.ext
  intro v
  simp only [symbol, profile, matrix, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.id_apply, map_smul, Composition.action_one]
  rw [complex_real_smul, smul_smul, mul_comm]

/-- The bounded signed realization is the literal original I07 matrix
Fourier operator on the original real tests. -/
theorem operator_distribution_I07 (r : ℕ) (s : ℤ)
    (f g : SignedTests.Test d r) :
    SignedTests.distribution d r s (c.operator r s (SignedTests.insertion d r s f)) g =
      (∫ x, inner ℂ (I07FourierCore.Op (c.matrix r) (complexTest d r f) x)
        (complexTest d r g x)).re := by
  rw [c.operator_distribution_original, c.symbol_matrix]
  simp only [originalOp_matrix]

/-- The spatial multiplier remains on the left of the original high-pass
Fourier operator. -/
theorem originalOp_eq_mul_highpass (r : ℕ) (f : SignedTests.Test d r) (x : Point d) :
    originalOp (c.symbol r) f x = c.value x •
      I07FourierCore.Op (fun (_ : Point d) η => (highFrequency d η : ℂ) • (1 : Mat r))
        (complexTest d r f) x := by
  rw [← originalOp_matrix]
  unfold originalOp
  rw [← integral_smul]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro η
  simp only [symbol, profile, ContinuousLinearMap.smul_apply, ContinuousLinearMap.id_apply,
    map_smul, Composition.action_one]
  rw [complex_real_smul]
  rw [smul_comm (highFrequency d η) (c.value x),
    smul_comm (Composition.phase x η) (c.value x)]

theorem operator_distribution_mul_highpass (r : ℕ) (s : ℤ)
    (f g : SignedTests.Test d r) :
    SignedTests.distribution d r s (c.operator r s (SignedTests.insertion d r s f)) g =
      (∫ x, inner ℂ
        (c.value x • I07FourierCore.Op
          (fun (_ : Point d) η => (highFrequency d η : ℂ) • (1 : Mat r))
            (complexTest d r f) x) (complexTest d r g x)).re := by
  rw [c.operator_distribution_original]
  simp only [c.originalOp_eq_mul_highpass]

end SpatialCutoff
end P046.CutoffHighpass
