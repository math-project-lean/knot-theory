import SignedFourier

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
open scoped Topology ENNReal InnerProductSpace SchwartzMap
open MeasureTheory Filter FourierTransform
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open NativeEuclideanL2 NativeFiniteFourier NativeCompactMultipliers NativeWeakJetFaithfulness
open P038.FourierWeightedReal P038.NegativeFourierDual P038.SignedFourier

namespace P046.SignedTests

local instance (d r : ℕ) : InnerProductSpace ℝ (Spectrum d r) :=
  InnerProductSpace.complexToReal
local instance (d r : ℕ) : InnerProductSpace ℝ (realSpectrum d r) :=
  @Submodule.innerProductSpace ℝ (Spectrum d r) _ _ _ (realSpectrum d r)

abbrev Test (d r : ℕ) := SchwartzMap (NativeE d) (NativeE r)

/-- The weighted Fourier transform of a literal original real Schwartz test.
Positive and negative weights use the already proved E10/E11 constructions. -/
def testCoordinates (d r : ℕ) : ℤ → Test d r → realSpectrum d r
  | .ofNat m, f => weightedCore d r m f
  | .negSucc m, f =>
      ⟨inverseWeight d r (m+1) (realSpectrumFourier d r (f.toLp 2 volume)).val,
        inverseWeight_sector d r (m+1) (realSpectrumFourier d r (f.toLp 2 volume))⟩

theorem testCoordinates_ae (d r : ℕ) (s : ℤ) (f : Test d r) :
    (fun ξ : NativeE d => (testCoordinates d r s f).val ξ) =ᵐ[volume]
      (fun ξ => P038.SignedFourier.weight s ξ •
        (𝓕 (complexifySchwartz d r f) : SchwartzMap (NativeE d) (ComplexCoefficient r)) ξ) := by
  cases s with
  | ofNat m =>
      have h := weightedSchwartzLp_ae m f
      change (fun ξ : NativeE d => weightedSchwartzLp m f ξ) =ᵐ[volume]
        weightedSchwartz m f
      exact h
  | negSucc m =>
      let z := realSpectrumFourier d r (f.toLp 2 volume)
      have hz : z.val =
          (𝓕 (complexifySchwartz d r f) : SchwartzMap (NativeE d) (ComplexCoefficient r)).toLp 2 volume :=
        realCoefficientFourier_schwartz d r f
      have hF := (𝓕 (complexifySchwartz d r f) :
        SchwartzMap (NativeE d) (ComplexCoefficient r)).coeFn_toLp 2 volume
      filter_upwards [inverseWeight_ae d r (m+1) z.val,hF] with ξ hξ hFξ
      change inverseWeight d r (m+1) z.val ξ = _
      rw [hξ,hz,hFξ]
      rfl

theorem testCoordinates_add (d r : ℕ) (s : ℤ) (f g : Test d r) :
    testCoordinates d r s (f+g) = testCoordinates d r s f + testCoordinates d r s g := by
  apply Subtype.ext
  apply Lp.ext
  filter_upwards [testCoordinates_ae d r s (f+g),testCoordinates_ae d r s f,
    testCoordinates_ae d r s g,Lp.coeFn_add (testCoordinates d r s f).val
      (testCoordinates d r s g).val] with ξ hfg hf hg hadd
  change (testCoordinates d r s (f+g)).val ξ =
    ((testCoordinates d r s f).val+(testCoordinates d r s g).val) ξ
  rw [hfg,hadd]
  simp only [Pi.add_apply]
  rw [hf,hg]
  simp only [map_add,FourierTransform.fourier_add,SchwartzMap.add_apply,smul_add]

theorem testCoordinates_smul (d r : ℕ) (s : ℤ) (c : ℝ) (f : Test d r) :
    testCoordinates d r s (c • f) = c • testCoordinates d r s f := by
  apply Subtype.ext
  apply Lp.ext
  filter_upwards [testCoordinates_ae d r s (c • f),testCoordinates_ae d r s f,
    Lp.coeFn_smul c (testCoordinates d r s f).val] with ξ hcf hf hsmul
  change (testCoordinates d r s (c • f)).val ξ = (c • (testCoordinates d r s f).val) ξ
  rw [hcf,hsmul]
  simp only [Pi.smul_apply]
  rw [hf]
  simp only [map_smul,FourierTransform.fourier_smul,SchwartzMap.smul_apply]
  exact smul_comm _ _ _

def testCoordinatesLinear (d r : ℕ) (s : ℤ) : Test d r →ₗ[ℝ] realSpectrum d r where
  toFun := testCoordinates d r s
  map_add' := testCoordinates_add d r s
  map_smul' := testCoordinates_smul d r s

theorem testCoordinates_dense (d r : ℕ) (s : ℤ) : DenseRange (testCoordinates d r s) := by
  apply Metric.denseRange_iff.mpr
  intro z ε hε
  obtain ⟨f,hU,_,hSector,hClose⟩ :=
    KnotHolonomy.ContractRevision20261125.P004.P033OriginalP004SignedWeightedSchwartzDensity.originalP004SignedWeightedRealSchwartz_dense
      d r s z ε hε
  have he : hU.toLp _ = (testCoordinates d r s f).val := by
    apply Lp.ext
    filter_upwards [hU.coeFn_toLp,testCoordinates_ae d r s f] with ξ hξ htξ
    exact hξ.trans htξ.symm
  refine ⟨f,?_⟩
  rw [dist_comm,dist_eq_norm]
  change ‖(testCoordinates d r s f).val-z.val‖ < ε
  simpa only [he] using hClose

/-- The same Schwartz test in every signed graph/dual space. -/
def insertion (d r : ℕ) (s : ℤ) : Test d r →ₗ[ℝ] Chart d r s :=
  (coordinates d r s).symm.toLinearMap.comp (testCoordinatesLinear d r s)

@[simp] theorem insertion_coordinates (d r : ℕ) (s : ℤ) (f : Test d r) :
    coordinates d r s (insertion d r s f) = testCoordinates d r s f := by
  exact (coordinates d r s).apply_symm_apply _

theorem insertion_positive (d r m : ℕ) (f : SchwartzGraphCore d r m) :
    insertion d r (m : ℤ) f = (f : SchwartzGraphCompletion d r m) := by
  apply (realSpectrumEquiv d r m).injective
  change coordinates d r (m : ℤ) (insertion d r (m : ℤ) f) = _
  rw [insertion_coordinates,realSpectrumEquiv_apply,weightedCompletion_core]
  rfl

theorem insertion_field (d r : ℕ) (s : ℤ) (f : Test d r) :
    field d r s (insertion d r s f) =ᵐ[volume]
      (fun ξ => (𝓕 (complexifySchwartz d r f) :
        SchwartzMap (NativeE d) (ComplexCoefficient r)) ξ) := by
  filter_upwards [testCoordinates_ae d r s f] with ξ hξ
  unfold field
  rw [insertion_coordinates,hξ,smul_smul]
  change ((Real.sqrt (1+‖ξ‖^2))^(-s) * (Real.sqrt (1+‖ξ‖^2))^s) • _ = _
  rw [← zpow_add₀ (P038.WeightedLowFrequency.radius_pos ξ).ne',neg_add_cancel,zpow_zero,one_smul]

theorem insertion_dense (d r : ℕ) (s : ℤ) : DenseRange (insertion d r s) :=
  (coordinates d r s).symm.surjective.denseRange.comp (testCoordinates_dense d r s)
    (coordinates d r s).symm.continuous

/-- Distribution evaluation is on the literal original real Schwartz tests,
using the opposite Fourier weight. -/
def distribution (d r : ℕ) (s : ℤ) (u : Chart d r s) : Test d r →ₗ[ℝ] ℝ :=
  (InnerProductSpace.toDual ℝ (realSpectrum d r) (coordinates d r s u)).toLinearMap.comp
    (testCoordinatesLinear d r (-s))

@[simp] theorem distribution_apply (d r : ℕ) (s : ℤ) (u : Chart d r s) (f : Test d r) :
    distribution d r s u f = inner ℝ (coordinates d r s u) (testCoordinates d r (-s) f) := rfl

theorem negative_distribution_original (d r m : ℕ) (T : Chart d r (.negSucc m))
    (f : SchwartzGraphCore d r (m+1)) :
    distribution d r (.negSucc m) T f = (show Negative d r (m+1) from T)
      (f : SchwartzGraphCompletion d r (m+1)) := by
  rw [distribution_apply]
  change inner ℝ (realDualEquiv d r (m+1) T) (weightedCore d r (m+1) f) = _
  exact (originalSchwartz_distribution_readback d r (m+1) T f).symm

theorem distribution_injective (d r : ℕ) (s : ℤ) :
    Function.Injective (distribution d r s) := by
  intro u v huv
  apply (coordinates d r s).injective
  apply ext_inner_right ℝ
  intro z
  have he := (testCoordinates_dense d r (-s)).equalizer
    (continuous_const.inner continuous_id : Continuous (fun z : realSpectrum d r => inner ℝ (coordinates d r s u) z))
    (continuous_const.inner continuous_id : Continuous (fun z : realSpectrum d r => inner ℝ (coordinates d r s v) z))
    (funext fun f => congrArg (fun T : Test d r →ₗ[ℝ] ℝ => T f) huv)
  exact congrFun he z

theorem inverseWeight_inner (d r m : ℕ) (z w : Spectrum d r) :
    inner ℝ z (inverseWeight d r m w) = inner ℝ (inverseWeight d r m z) w := by
  rw [L2.inner_def,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [inverseWeight_ae d r m z,inverseWeight_ae d r m w] with ξ hz hw
  rw [hz,hw,real_inner_smul_right,real_inner_smul_left]

/-- The restricted complex L2 inner product and the native real L2 inner
product agree. Polarization avoids choosing a different conjugation convention. -/
theorem sector_inner_eq (d r : ℕ) (z w : realSpectrum d r) :
    inner ℝ z w = inner ℝ z.val w.val := by
  rw [real_inner_eq_norm_mul_self_add_norm_mul_self_sub_norm_sub_mul_self_div_two]
  letI : InnerProductSpace ℝ (Spectrum d r) := L2.innerProductSpace
  rw [real_inner_eq_norm_mul_self_add_norm_mul_self_sub_norm_sub_mul_self_div_two]
  rfl

theorem testCoordinates_neg_nat (d r m : ℕ) (f : Test d r) :
    (testCoordinates d r (-(m : ℤ)) f).val =
      inverseWeight d r m (realCoefficientFourier d r (f.toLp 2 volume)) := by
  apply Lp.ext
  have hF : realCoefficientFourier d r (f.toLp 2 volume) =
      (𝓕 (complexifySchwartz d r f) : SchwartzMap (NativeE d) (ComplexCoefficient r)).toLp 2 volume :=
    realCoefficientFourier_schwartz d r f
  filter_upwards [testCoordinates_ae d r (-(m : ℤ)) f,
    inverseWeight_ae d r m (realCoefficientFourier d r (f.toLp 2 volume)),
    (𝓕 (complexifySchwartz d r f) :
      SchwartzMap (NativeE d) (ComplexCoefficient r)).coeFn_toLp 2 volume] with ξ ht hi hφ
  rw [ht,hi,hF,hφ]
  simp only [P038.SignedFourier.weight,P038.WeightedLowFrequency.weight,
    P038.FourierWeightedReal.weight,zpow_neg,zpow_natCast]

/-- Nonnegative orders evaluate by the original unweighted physical real L2
pairing of their zero derivative. No altered conjugation or normalization enters. -/
theorem positive_distribution_original (d r m : ℕ) (u : SchwartzGraphCompletion d r m)
    (f : Test d r) :
    distribution d r (m : ℤ) u f =
      inner ℝ (completedWeakSlot d r m (zeroJetIndex d m) u) (f.toLp 2 volume) := by
  rw [distribution_apply]
  rw [sector_inner_eq]
  change inner ℝ (realSpectrumEquiv d r m u).val (testCoordinates d r (-(m : ℤ)) f).val = _
  rw [realSpectrumEquiv_apply]
  rw [testCoordinates_neg_nat,inverseWeight_inner,inverseWeight_completed]
  exact realCoefficientFourier_inner d r _ _

theorem test_opposite_inner (d r : ℕ) (s : ℤ) (f g : Test d r) :
    inner ℝ (testCoordinates d r s f) (testCoordinates d r (-s) g) =
      inner ℝ (f.toLp 2 volume) (g.toLp 2 volume) := by
  have hFf := realCoefficientFourier_schwartz d r f
  have hFg := realCoefficientFourier_schwartz d r g
  rw [← realCoefficientFourier_inner d r,hFf,hFg]
  rw [sector_inner_eq]
  rw [L2.inner_def,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [testCoordinates_ae d r s f,testCoordinates_ae d r (-s) g,
    (𝓕 (complexifySchwartz d r f) :
      SchwartzMap (NativeE d) (ComplexCoefficient r)).coeFn_toLp 2 volume,
    (𝓕 (complexifySchwartz d r g) :
      SchwartzMap (NativeE d) (ComplexCoefficient r)).coeFn_toLp 2 volume]
      with ξ hf hg hff hfg
  rw [hf,hg,hff,hfg,real_inner_smul_left,real_inner_smul_right,← mul_assoc]
  change ((Real.sqrt (1+‖ξ‖^2))^s * (Real.sqrt (1+‖ξ‖^2))^(-s)) * _ = _
  rw [← zpow_add₀ (P038.WeightedLowFrequency.radius_pos ξ).ne',add_neg_cancel,zpow_zero,one_mul]

theorem insertion_distribution_original (d r : ℕ) (s : ℤ) (f g : Test d r) :
    distribution d r s (insertion d r s f) g =
      inner ℝ (f.toLp 2 volume) (g.toLp 2 volume) := by
  rw [distribution_apply,insertion_coordinates]
  exact test_opposite_inner d r s f g

end P046.SignedTests
