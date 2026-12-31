import KnotHolonomy.FullContracts20261013.ASDSetup
import KnotHolonomy.ProofExecution20261113.EndGaugeClosureSequences
import KnotHolonomy.ProofExecution20261113.OriginalASDWeightedScalarGaugeQuotient
import KnotHolonomy.ProofExecution20261113.OriginalASDCompactAnchorScalarCoulomb
import KnotHolonomy.ProofExecution20261113.OriginalASDParametrixGlobalGluing
import KnotHolonomy.ProofExecution20261113.OriginalASDHigherFredholmPhysicalCokernel
import KnotHolonomy.ProofExecution20261113.OriginalASDEndHigherGraphAndPhysicalDecay
import KnotHolonomy.ProofExecution20261113.OriginalSobolevGaugeActionAndOrbit
import KnotHolonomy.ProofExecution20261113.OriginalASDEndHessianCylinderParametrix
import Mathlib.Analysis.Fourier.LpSpace
import Mathlib.Topology.Constructions
import KnotHolonomy.ProofExecution20261113.AdjointZeroJetFaithfulness
import KnotHolonomy.ProofExecution20261113.AdjointCoreSubspace

noncomputable section
open Set Filter Function MeasureTheory Bundle Manifold Module _root_.Topology KnotHolonomy.FullContracts20261013 KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType KnotHolonomy.ProofContracts20261013.ModuliFourGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open scoped _root_.Topology ContDiff Manifold MeasureTheory BigOperators InnerProductSpace ENNReal Matrix Pointwise
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option maxHeartbeats 4500000
set_option debug.skipKernelTC false

namespace KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient

universe u v

section FourierModes
variable {V : Type v} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]

run_cmd Lean.logInfo "AGY30:ACTUAL_FOURIER_MODES_BEGIN_NOT_PASS"

/-- Actual Fourier coefficients in the supplied compact scalar Hilbert basis.
These are the coordinate slices of the eventual joint frequency representation. -/
def fourierMode (b : HilbertBasis ℕ ℂ V) (j : ℕ) :
    Lp (α := ℝ) V 2 volume →L[ℂ] Lp (α := ℝ) ℂ 2 volume :=
  ((innerSL ℂ (b j)).compLpL 2 volume).comp
    (Lp.fourierTransformₗᵢ ℝ V).toContinuousLinearEquiv.toContinuousLinearMap

theorem fourierMode_ae (b : HilbertBasis ℕ ℂ V) (j : ℕ)
    (f : Lp (α := ℝ) V 2 volume) :
    (fun t => fourierMode b j f t) =ᵐ[(volume : Measure ℝ)]
      fun t => b.repr (Lp.fourierTransformₗᵢ ℝ V f t) j := by
  simpa [fourierMode, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
    HilbertBasis.repr_apply_apply] using
    (innerSL ℂ (b j)).coeFn_compLpL (p := 2) (Lp.fourierTransformₗᵢ ℝ V f)

/-- A countable common full-measure set supports every modal readout at once. -/
theorem fourierModes_ae_all (b : HilbertBasis ℕ ℂ V)
    (f : Lp (α := ℝ) V 2 volume) :
    ∀ᵐ t : ℝ, ∀ j : ℕ,
      fourierMode b j f t = b.repr (Lp.fourierTransformₗᵢ ℝ V f t) j :=
  ae_all_iff.mpr fun j => fourierMode_ae b j f

theorem fourierModes_reconstruct (b : HilbertBasis ℕ ℂ V)
    (f : Lp (α := ℝ) V 2 volume) :
    ∀ᵐ t : ℝ, HasSum (fun j : ℕ => fourierMode b j f t • b j)
      (Lp.fourierTransformₗᵢ ℝ V f t) := by
  filter_upwards [fourierModes_ae_all b f] with t ht
  simpa only [ht] using b.hasSum_repr (Lp.fourierTransformₗᵢ ℝ V f t)

theorem fourierModes_determine_input (b : HilbertBasis ℕ ℂ V)
    (f g : Lp (α := ℝ) V 2 volume)
    (h : ∀ j : ℕ, fourierMode b j f = fourierMode b j g) : f = g := by
  apply (Lp.fourierTransformₗᵢ ℝ V).injective
  apply Lp.ext
  filter_upwards [fourierModes_ae_all b f, fourierModes_ae_all b g] with t hf hg
  apply b.repr.injective
  ext j
  rw [← hf j, ← hg j, h j]

theorem hilbertMode_parseval (b : HilbertBasis ℕ ℂ V) (x : V) :
    ∑' j : ℕ, ‖b.repr x j‖ ^ 2 = ‖x‖ ^ 2 := by
  have hn := lp.norm_rpow_eq_tsum (p := (2 : ℝ≥0∞)) (by norm_num) (b.repr x)
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two, b.repr.norm_map] using hn.symm

theorem fourierModes_parseval_ae (b : HilbertBasis ℕ ℂ V)
    (f : Lp (α := ℝ) V 2 volume) :
    ∀ᵐ t : ℝ, ∑' j : ℕ, ‖fourierMode b j f t‖ ^ 2 =
      ‖Lp.fourierTransformₗᵢ ℝ V f t‖ ^ 2 := by
  filter_upwards [fourierModes_ae_all b f] with t ht
  simpa only [ht] using hilbertMode_parseval b (Lp.fourierTransformₗᵢ ℝ V f t)

abbrev ScalarModeMeasure : Measure (ℝ × ℕ) :=
  (volume : Measure ℝ).prod Measure.count

/-- The product coefficient function before the time Fourier transform. -/
def jointModeRead (b : HilbertBasis ℕ ℂ V) (f : Lp (α := ℝ) V 2 volume)
    (q : ℝ × ℕ) : ℂ := b.repr (f q.1) q.2

theorem jointModeRead_measurable (b : HilbertBasis ℕ ℂ V)
    (f : Lp (α := ℝ) V 2 volume) : Measurable (jointModeRead b f) := by
  apply measurable_from_prod_countable_left
  intro j
  simpa only [jointModeRead, HilbertBasis.repr_apply_apply, innerSL_apply_apply] using
    ((innerSL ℂ (b j)).continuous.comp_stronglyMeasurable (Lp.stronglyMeasurable f)).measurable

theorem hilbertMode_parseval_enorm (b : HilbertBasis ℕ ℂ V) (x : V) :
    ∑' j : ℕ, ‖b.repr x j‖ₑ ^ 2 = ‖x‖ₑ ^ 2 := by
  have hs : Summable (fun j : ℕ => ‖b.repr x j‖ ^ 2) := by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
      (lp.memℓp (b.repr x)).summable (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
  calc
    ∑' j : ℕ, ‖b.repr x j‖ₑ ^ 2 = ∑' j : ℕ, ENNReal.ofReal (‖b.repr x j‖ ^ 2) := by
      simp [ENNReal.ofReal_pow, ofReal_norm]
    _ = ENNReal.ofReal (∑' j : ℕ, ‖b.repr x j‖ ^ 2) :=
      (ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) hs).symm
    _ = ‖x‖ₑ ^ 2 := by
      rw [hilbertMode_parseval b x]
      simp [ENNReal.ofReal_pow, ofReal_norm]

theorem jointModeRead_lintegral_sq (b : HilbertBasis ℕ ℂ V)
    (f : Lp (α := ℝ) V 2 volume) :
    (∫⁻ q : ℝ × ℕ, ‖jointModeRead b f q‖ₑ ^ 2 ∂ScalarModeMeasure) =
      ∫⁻ t : ℝ, ‖f t‖ₑ ^ 2 := by
  rw [ScalarModeMeasure, lintegral_prod _
    ((jointModeRead_measurable b f).enorm.pow_const 2).aemeasurable]
  apply lintegral_congr
  intro t
  rw [lintegral_count]
  exact hilbertMode_parseval_enorm b (f t)

theorem jointModeRead_eLpNorm (b : HilbertBasis ℕ ℂ V)
    (f : Lp (α := ℝ) V 2 volume) :
    eLpNorm (jointModeRead b f) 2 ScalarModeMeasure = eLpNorm f 2 volume := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)
      (jointModeRead_measurable b f).aestronglyMeasurable,
    eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)
      (Lp.aestronglyMeasurable f)]
  simp only [ENNReal.toReal_ofNat, ENNReal.rpow_two]
  rw [jointModeRead_lintegral_sq]

theorem jointModeRead_memLp (b : HilbertBasis ℕ ℂ V)
    (f : Lp (α := ℝ) V 2 volume) : MemLp (jointModeRead b f) 2 ScalarModeMeasure := by
  rw [memLp_iff, jointModeRead_eLpNorm]
  exact (Lp.memLp f).eLpNorm_lt_top

def jointModeLift (b : HilbertBasis ℕ ℂ V) (f : Lp (α := ℝ) V 2 volume) :
    Lp ℂ 2 ScalarModeMeasure :=
  (jointModeRead_memLp b f).toLp (jointModeRead b f)

theorem jointModeLift_ae (b : HilbertBasis ℕ ℂ V)
    (f : Lp (α := ℝ) V 2 volume) :
    (fun q => jointModeLift b f q) =ᵐ[ScalarModeMeasure] jointModeRead b f :=
  MemLp.coeFn_toLp (jointModeRead_memLp b f)

theorem jointModeLift_norm (b : HilbertBasis ℕ ℂ V)
    (f : Lp (α := ℝ) V 2 volume) : ‖jointModeLift b f‖ = ‖f‖ := by
  rw [jointModeLift, Lp.norm_toLp, jointModeRead_eLpNorm, Lp.norm_def]

/-- Plancherel's spatial decomposition on the actual product measure. -/
def jointModeIsometry (b : HilbertBasis ℕ ℂ V) :
    Lp (α := ℝ) V 2 volume →ₗᵢ[ℂ] Lp ℂ 2 ScalarModeMeasure where
  toFun := jointModeLift b
  map_add' f g := by
    apply Lp.ext
    have ha : (fun q : ℝ × ℕ => (f + g) q.1) =ᵐ[ScalarModeMeasure]
        fun q => f q.1 + g q.1 :=
      Measure.quasiMeasurePreserving_fst.ae_eq_comp (Lp.coeFn_add f g)
    filter_upwards [jointModeLift_ae b (f + g), jointModeLift_ae b f,
      jointModeLift_ae b g, Lp.coeFn_add (jointModeLift b f) (jointModeLift b g), ha]
      with q hfg hf hg hadd hq
    rw [hfg, hadd]
    simp only [Pi.add_apply]
    rw [hf, hg]
    simp only [jointModeRead, hq, map_add, lp.coeFn_add, Pi.add_apply]
  map_smul' c f := by
    apply Lp.ext
    have ha : (fun q : ℝ × ℕ => (c • f) q.1) =ᵐ[ScalarModeMeasure]
        fun q => c • f q.1 :=
      Measure.quasiMeasurePreserving_fst.ae_eq_comp (Lp.coeFn_smul c f)
    filter_upwards [jointModeLift_ae b (c • f), jointModeLift_ae b f,
      Lp.coeFn_smul c (jointModeLift b f), ha] with q hcf hf hsmul hq
    simp only [RingHom.id_apply]
    rw [hcf, hsmul]
    simp only [Pi.smul_apply]
    rw [hf]
    simp only [jointModeRead, hq, map_smul, lp.coeFn_smul, Pi.smul_apply,
      RingHom.id_apply]
  norm_map' := jointModeLift_norm b

run_cmd Lean.logInfo "AGY30:JOINT_MODES_SURJECTIVITY_BEGIN_NOT_PASS"

/-- Reconstruct a vector-valued function from its actual countable spatial modes. -/
def jointModeSum (b : HilbertBasis ℕ ℂ V) (g : Lp ℂ 2 ScalarModeMeasure) (t : ℝ) : V :=
  ∑' j : ℕ, g (t,j) • b j

theorem jointModeSum_stronglyMeasurable (b : HilbertBasis ℕ ℂ V)
    (g : Lp ℂ 2 ScalarModeMeasure) : StronglyMeasurable (jointModeSum b g) := by
  apply StronglyMeasurable.tsum
  intro j
  exact ((Lp.stronglyMeasurable g).comp_measurable measurable_prodMk_right).smul_const (b j)

theorem productModes_memℓp_ae (g : Lp ℂ 2 ScalarModeMeasure) :
    ∀ᵐ t : ℝ, Memℓp (fun j : ℕ => g (t,j)) 2 := by
  have hint : Integrable (fun q : ℝ × ℕ => ‖g q‖ ^ 2) ScalarModeMeasure :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable g)).mp (Lp.memLp g)
  filter_upwards [hint.prod_right_ae] with t ht
  rw [memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two]
  change Integrable (fun j : ℕ => ‖g (t,j)‖ ^ 2) (Measure.sum fun j : ℕ => Measure.dirac j) at ht
  simpa using ht.summable_integral

theorem jointModeSum_coefficients_ae (b : HilbertBasis ℕ ℂ V)
    (g : Lp ℂ 2 ScalarModeMeasure) :
    (fun t : ℝ => fun j : ℕ => b.repr (jointModeSum b g t) j) =ᵐ[(volume : Measure ℝ)]
      fun t j => g (t,j) := by
  filter_upwards [productModes_memℓp_ae g] with t ht
  let z : lp (fun _ : ℕ => ℂ) 2 := ⟨fun j => g (t,j), ht⟩
  have hsum : jointModeSum b g t = b.repr.symm z := (b.hasSum_repr_symm z).tsum_eq
  funext j
  rw [hsum, b.repr.apply_symm_apply]

theorem jointModeSum_eLpNorm (b : HilbertBasis ℕ ℂ V)
    (g : Lp ℂ 2 ScalarModeMeasure) :
    eLpNorm (jointModeSum b g) 2 volume = eLpNorm g 2 ScalarModeMeasure := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)
      (jointModeSum_stronglyMeasurable b g).aestronglyMeasurable,
    eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)
      (Lp.aestronglyMeasurable g)]
  simp only [ENNReal.toReal_ofNat, ENNReal.rpow_two]
  congr 1
  rw [lintegral_prod _ ((Lp.stronglyMeasurable g).enorm.pow_const 2).aemeasurable]
  apply lintegral_congr_ae
  filter_upwards [jointModeSum_coefficients_ae b g] with t ht
  rw [lintegral_count]
  have hp := hilbertMode_parseval_enorm b (jointModeSum b g t)
  simpa only [congrFun ht] using hp.symm

theorem jointModeSum_memLp (b : HilbertBasis ℕ ℂ V)
    (g : Lp ℂ 2 ScalarModeMeasure) : MemLp (jointModeSum b g) 2 volume := by
  rw [memLp_iff, jointModeSum_eLpNorm]
  exact (Lp.memLp g).eLpNorm_lt_top

theorem jointModeIsometry_surjective (b : HilbertBasis ℕ ℂ V) :
    Surjective (jointModeIsometry b) := by
  intro g
  let f : Lp (α := ℝ) V 2 volume := (jointModeSum_memLp b g).toLp (jointModeSum b g)
  refine ⟨f, ?_⟩
  apply Lp.ext
  have hrep : (fun q : ℝ × ℕ => f q.1) =ᵐ[ScalarModeMeasure]
      fun q => jointModeSum b g q.1 :=
    Measure.quasiMeasurePreserving_fst.ae_eq_comp (MemLp.coeFn_toLp (jointModeSum_memLp b g))
  have hcoeff : (fun q : ℝ × ℕ => fun j : ℕ => b.repr (jointModeSum b g q.1) j)
      =ᵐ[ScalarModeMeasure] fun q j => g (q.1,j) :=
    Measure.quasiMeasurePreserving_fst.ae_eq_comp (jointModeSum_coefficients_ae b g)
  filter_upwards [jointModeLift_ae b f, hrep, hcoeff] with q hq hr hc
  change jointModeLift b f q = g q
  rw [hq]
  simp only [jointModeRead, hr, congrFun hc]

/-- The actual spatial Hilbert decomposition is onto, with the same L² norm. -/
def jointModeEquiv (b : HilbertBasis ℕ ℂ V) :
    Lp (α := ℝ) V 2 volume ≃ₗᵢ[ℂ] Lp ℂ 2 ScalarModeMeasure :=
  LinearIsometryEquiv.ofSurjective (jointModeIsometry b) (jointModeIsometry_surjective b)

/-- Joint time Fourier transform and compact spatial mode decomposition. -/
def scalarFourierModes (b : HilbertBasis ℕ ℂ V) :
    Lp (α := ℝ) V 2 volume ≃L[ℂ] Lp ℂ 2 ScalarModeMeasure :=
  ((Lp.fourierTransformₗᵢ ℝ V).trans (jointModeEquiv b)).toContinuousLinearEquiv

theorem scalarFourierModes_ae (b : HilbertBasis ℕ ℂ V)
    (f : Lp (α := ℝ) V 2 volume) (j : ℕ) :
    (fun t : ℝ => scalarFourierModes b f (t,j)) =ᵐ[(volume : Measure ℝ)]
      fun t => b.repr (Lp.fourierTransformₗᵢ ℝ V f t) j := by
  have ha := Measure.ae_ae_of_ae_prod (jointModeLift_ae b (Lp.fourierTransformₗᵢ ℝ V f))
  filter_upwards [ha] with t ht
  have hj := Measure.ae_count_iff.mp ht j
  simpa [scalarFourierModes, jointModeEquiv, jointModeIsometry, jointModeRead] using hj

#print axioms scalarFourierModes
#print axioms scalarFourierModes_ae
run_cmd Lean.logInfo "AGY30:ACTUAL_FOURIER_MODES_END_NOT_PASS"
end FourierModes

section ScalarNormalMultipliers
run_cmd Lean.logInfo "AGY30:SCALAR_NORMAL_MULTIPLIERS_BEGIN_NOT_PASS"

def normalTimeFrequency (q : ℝ × ℕ) : ℝ := (2 * Real.pi) * q.1
def normalWeight (freq : Bool → ℕ → ℝ) (e : Bool) (q : ℝ × ℕ) : ℝ :=
  1 + normalTimeFrequency q ^ 2 + freq e q.2 ^ 2
def normalShift (δ : ℝ) (e : Bool) : ℝ := if e then 0 else -δ
def normalSymbol (δ : ℝ) (freq : Bool → ℕ → ℝ) (e : Bool) (q : ℝ × ℕ) : ℂ :=
  (freq e q.2 : ℂ)^2 - ((normalShift δ e : ℂ) + Complex.I * (normalTimeFrequency q : ℂ))^2

theorem normalWeight_one_le (freq : Bool → ℕ → ℝ) (e : Bool) (q : ℝ × ℕ) :
    1 ≤ normalWeight freq e q := by
  dsimp [normalWeight]
  nlinarith [sq_nonneg (normalTimeFrequency q), sq_nonneg (freq e q.2)]

theorem normalWeight_pos (freq : Bool → ℕ → ℝ) (e : Bool) (q : ℝ × ℕ) :
    0 < normalWeight freq e q := lt_of_lt_of_le zero_lt_one (normalWeight_one_le freq e q)

theorem normalWeight_measurable (freq : Bool → ℕ → ℝ) (e : Bool) :
    Measurable (normalWeight freq e) := by
  apply measurable_from_prod_countable_left
  intro j
  dsimp [normalWeight, normalTimeFrequency]
  fun_prop

theorem normalSymbol_measurable (δ : ℝ) (freq : Bool → ℕ → ℝ) (e : Bool) :
    Measurable (normalSymbol δ freq e) := by
  apply measurable_from_prod_countable_left
  intro j
  dsimp [normalSymbol, normalTimeFrequency]
  fun_prop

theorem scalar_symbol_upper_bound (k t o : ℝ) :
    ‖(o : ℂ)^2 - ((k : ℂ) + Complex.I * (t : ℂ))^2‖ ≤ o^2 + k^2 + t^2 := by
  have ho : ‖(o : ℂ)^2‖ = o^2 := by simp [norm_pow, Complex.norm_real, Real.norm_eq_abs]
  have hz : ‖(k : ℂ) + Complex.I * (t : ℂ)‖^2 = k^2+t^2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp
    <;> ring
  calc
    ‖(o : ℂ)^2 - ((k : ℂ) + Complex.I * (t : ℂ))^2‖ ≤
        ‖(o : ℂ)^2‖ + ‖((k : ℂ) + Complex.I * (t : ℂ))^2‖ := norm_sub_le _ _
    _ = o^2+k^2+t^2 := by rw [ho, norm_pow, hz]; ring

theorem normalSymbol_ratio_bound (δ : ℝ) (freq : Bool → ℕ → ℝ)
    (e : Bool) (q : ℝ × ℕ) :
    ‖normalSymbol δ freq e q / (normalWeight freq e q : ℂ)‖ ≤ 1+δ^2 := by
  have hk : normalShift δ e ^ 2 ≤ δ^2 := by cases e <;> simp [normalShift] <;> positivity
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (normalWeight_pos freq e q)]
  apply (div_le_iff₀ (normalWeight_pos freq e q)).mpr
  have hn := scalar_symbol_upper_bound (normalShift δ e) (normalTimeFrequency q) (freq e q.2)
  change ‖normalSymbol δ freq e q‖ ≤ _ at hn
  dsimp [normalWeight]
  nlinarith [sq_nonneg δ, sq_nonneg (normalTimeFrequency q), sq_nonneg (freq e q.2)]

theorem normalWeight_reciprocal_bound (freq : Bool → ℕ → ℝ)
    (e : Bool) (q : ℝ × ℕ) : ‖(1 : ℂ) / (normalWeight freq e q : ℂ)‖ ≤ 1 := by
  rw [norm_div, norm_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (normalWeight_pos freq e q)]
  apply (div_le_iff₀ (normalWeight_pos freq e q)).mpr
  simpa using normalWeight_one_le freq e q

/-- Construct the actual bounded multiplier on the fixed joint mode measure.
The local proof reuses the Lp construction of AGY28's private multiplier helper. -/
private theorem boundedScalarMultiplier (m : ℝ × ℕ → ℂ) (hm : Measurable m)
    (C : ℝ) (hC : 0 ≤ C) (hb : ∀ q, ‖m q‖ ≤ C) :
    ∃ T : Lp ℂ 2 ScalarModeMeasure →L[ℂ] Lp ℂ 2 ScalarModeMeasure,
      ‖T‖ ≤ C ∧ ∀ x, (fun q => T x q) =ᵐ[ScalarModeMeasure] fun q => m q * x q := by
  have hx (x : Lp ℂ 2 ScalarModeMeasure) : MemLp (fun q => m q * x q) 2 ScalarModeMeasure :=
    (Lp.memLp x).of_le_mul (hm.aestronglyMeasurable.mul (Lp.aestronglyMeasurable x))
      (Eventually.of_forall fun q => by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right (hb q) (norm_nonneg _))
  let T : Lp ℂ 2 ScalarModeMeasure → Lp ℂ 2 ScalarModeMeasure := fun x => (hx x).toLp _
  have hv (x : Lp ℂ 2 ScalarModeMeasure) :
      (fun q => T x q) =ᵐ[ScalarModeMeasure] fun q => m q * x q := (hx x).coeFn_toLp
  let L : Lp ℂ 2 ScalarModeMeasure →ₗ[ℂ] Lp ℂ 2 ScalarModeMeasure := {
    toFun := T
    map_add' := by
      intro x y
      apply Lp.ext
      filter_upwards [hv (x+y), hv x, hv y, Lp.coeFn_add x y,
        Lp.coeFn_add (T x) (T y)] with q hxy hx hy ha hb
      simp only [Pi.add_apply] at ha hb
      rw [hxy, hb, ha, mul_add, hx, hy]
    map_smul' := by
      intro c x
      apply Lp.ext
      filter_upwards [hv (c • x), hv x, Lp.coeFn_smul c x, Lp.coeFn_smul c (T x)]
        with q hcx hx ha hb
      change T (c • x) q = (c • T x) q
      simp only [Pi.smul_apply, smul_eq_mul] at ha hb
      rw [hcx, hb, ha, hx]
      ring }
  have hn (x : Lp ℂ 2 ScalarModeMeasure) : ‖L x‖ ≤ C * ‖x‖ := by
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [hv x] with q hq
    rw [show L x q = T x q from rfl, hq, norm_mul]
    exact mul_le_mul_of_nonneg_right (hb q) (norm_nonneg _)
  exact ⟨L.mkContinuous C hn, L.mkContinuous_norm_le hC hn, hv⟩

/-- Actual scalar normal graph maps, with their two-sided inverses, from the
joint Fourier coordinates already constructed above. The domain uses weighted
coordinates of the same L² carrier; `read` realizes its physical zeroth jet. -/
theorem normalizedScalarNormalFactors
    {E : Type v} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (F : Bool → E ≃L[ℂ] Lp ℂ 2 ScalarModeMeasure)
    (δ γ : ℝ) (hδ : 0 < δ) (hδγ : δ < γ)
    (freq : Bool → ℕ → ℝ)
    (hgap : ∀ e j, γ ≤ freq e j ∨ e = false ∧ freq e j = 0) :
    ∃ read B R : Bool → E →L[ℂ] E,
      (∀ e x, (fun q => F e x q) =ᵐ[ScalarModeMeasure]
        fun q => (normalWeight freq e q : ℂ) * F e (read e x) q) ∧
      (∀ e x, (fun q => F e (B e x) q) =ᵐ[ScalarModeMeasure]
        fun q => (normalSymbol δ freq e q / (normalWeight freq e q : ℂ)) * F e x q) ∧
      (∀ e, (R e).comp (B e) = ContinuousLinearMap.id ℂ E ∧
        (B e).comp (R e) = ContinuousLinearMap.id ℂ E) ∧
      (∀ e f, (fun q => F e (R e f) q) =ᵐ[ScalarModeMeasure]
        fun q => ((normalWeight freq e q : ℂ) / normalSymbol δ freq e q) * F e f q) ∧
      (∃ C > (0 : ℝ), ∀ e q, normalWeight freq e q ≤ C * ‖normalSymbol δ freq e q‖) := by
  have hb (e : Bool) := boundedScalarMultiplier
    (fun q => normalSymbol δ freq e q / (normalWeight freq e q : ℂ))
    ((normalSymbol_measurable δ freq e).div (normalWeight_measurable freq e).complex_ofReal)
    (1+δ^2) (by positivity) (normalSymbol_ratio_bound δ freq e)
  choose MB hMB hMBv using hb
  have hr (e : Bool) := boundedScalarMultiplier
    (fun q => (1 : ℂ) / (normalWeight freq e q : ℂ))
    (measurable_const.div (normalWeight_measurable freq e).complex_ofReal)
    1 zero_le_one (normalWeight_reciprocal_bound freq e)
  choose MR hMR hMRv using hr
  let B : Bool → E →L[ℂ] E := fun e =>
    (F e).symm.toContinuousLinearMap.comp ((MB e).comp (F e).toContinuousLinearMap)
  let read : Bool → E →L[ℂ] E := fun e =>
    (F e).symm.toContinuousLinearMap.comp ((MR e).comp (F e).toContinuousLinearMap)
  have hB (e : Bool) (x : E) : (fun q => F e (B e x) q) =ᵐ[ScalarModeMeasure]
      fun q => (normalSymbol δ freq e q / (normalWeight freq e q : ℂ)) * F e x q := by
    simpa [B] using hMBv e (F e x)
  have hread (e : Bool) (x : E) : (fun q => F e x q) =ᵐ[ScalarModeMeasure]
      fun q => (normalWeight freq e q : ℂ) * F e (read e x) q := by
    have hv : (fun q => F e (read e x) q) =ᵐ[ScalarModeMeasure]
        fun q => ((1 : ℂ) / (normalWeight freq e q : ℂ)) * F e x q := by
      simpa [read] using hMRv e (F e x)
    filter_upwards [hv] with q hq
    rw [hq]
    have hn : (normalWeight freq e q : ℂ) ≠ 0 := by
      exact_mod_cast (normalWeight_pos freq e q).ne'
    field_simp
  have hinv (e : Bool) : ∃ C > (0 : ℝ),
      (∀ q, normalWeight freq e q ≤ C * ‖normalSymbol δ freq e q‖) ∧
      ∃ R : E →L[ℂ] E,
        R.comp (B e) = ContinuousLinearMap.id ℂ E ∧
        (B e).comp R = ContinuousLinearMap.id ℂ E ∧
        (∀ f, (fun q => F e (R f) q) =ᵐ[ScalarModeMeasure]
          fun q => ((normalWeight freq e q : ℂ) / normalSymbol δ freq e q) * F e f q) ∧
        ‖R‖ ≤ ‖(F e).symm.toContinuousLinearMap‖ * C * ‖(F e).toContinuousLinearMap‖ := by
    have ht : Measurable normalTimeFrequency := by unfold normalTimeFrequency; fun_prop
    have hf : Measurable (fun q : ℝ × ℕ => freq e q.2) :=
      (measurable_of_countable (freq e)).comp measurable_snd
    have h := OriginalASDWeightedScalarGaugeQuotient.original_rc_shifted_scalar_symbol_gives_the_literal_two_sided_normal_inverse
      (ℝ × ℕ) ScalarModeMeasure E E e normalTimeFrequency (fun q => freq e q.2) γ δ
      ht hf hδ hδγ (fun q => hgap e q.2) (F e) (F e) (B e) (hB e)
    exact h.2
  choose C hC hrest using hinv
  choose R hR using fun e => (hrest e).2
  refine ⟨read, B, R, hread, hB, fun e => ⟨(hR e).1, (hR e).2.1⟩,
    fun e => (hR e).2.2.1, max (C false) (C true), ?_, ?_⟩
  · exact lt_of_lt_of_le (hC false) (le_max_left _ _)
  · intro e q
    exact ((hrest e).1 q).trans (mul_le_mul_of_nonneg_right
      (by cases e <;> simp) (norm_nonneg _))

#print axioms normalizedScalarNormalFactors
run_cmd Lean.logInfo "AGY30:SCALAR_NORMAL_MULTIPLIERS_END_NOT_PASS"
end ScalarNormalMultipliers

section FourierNaturality
open scoped FourierTransform
universe w
variable {V : Type v} {W : Type w}
  [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]

run_cmd Lean.logInfo "AGY30:WEAK_NORMAL_FOURIER_INTERFACE_BEGIN_NOT_PASS"

set_option maxHeartbeats 300000 in
theorem schwartz_fourier_postcomp (L : V →L[ℂ] W) (s : SchwartzMap ℝ V) :
    𝓕 (SchwartzMap.postcompCLM L s) = SchwartzMap.postcompCLM L (𝓕 s) := by
  ext w
  change 𝓕 (fun t : ℝ => L (s t)) w = L (𝓕 (s : ℝ → V) w)
  rw [Real.fourier_eq, Real.fourier_eq,
    ← L.integral_comp_comm ((Real.fourierIntegral_convergent_iff w).mpr s.integrable)]
  apply integral_congr_ae
  filter_upwards [] with t
  simp [Circle.smul_def]

set_option maxHeartbeats 300000 in
theorem schwartz_postcomp_toLp (L : V →L[ℂ] W) (s : SchwartzMap ℝ V) :
    L.compLpL 2 volume (s.toLp 2) = (SchwartzMap.postcompCLM L s).toLp 2 := by
  apply Lp.ext
  filter_upwards [L.coeFn_compLpL (s.toLp 2), s.coeFn_toLp 2 volume,
    (SchwartzMap.postcompCLM L s).coeFn_toLp 2 volume] with t hL hs hp
  rw [hL, hs, hp]
  rfl

set_option maxHeartbeats 300000 in
/-- Continuous scalar readouts commute with the actual L² Fourier transform. -/
theorem lp_fourier_postcomp (L : V →L[ℂ] W) (f : Lp (α := ℝ) V 2 volume) :
    (Lp.fourierTransformₗᵢ ℝ W) (L.compLpL 2 volume f) =
      L.compLpL 2 volume ((Lp.fourierTransformₗᵢ ℝ V) f) := by
  let p : Lp (α := ℝ) V 2 volume → Prop := fun f =>
    (Lp.fourierTransformₗᵢ ℝ W) (L.compLpL 2 volume f) =
      L.compLpL 2 volume ((Lp.fourierTransformₗᵢ ℝ V) f)
  change p f
  apply DenseRange.induction_on (p := p)
    (SchwartzMap.denseRange_toLpCLM (E := ℝ) (F := V) (p := 2) (μ := volume) ENNReal.ofNat_ne_top) f
  · apply isClosed_eq
    · exact ((Lp.fourierTransformₗᵢ ℝ W).continuous.comp (L.compLpL 2 volume).continuous)
    · exact (L.compLpL 2 volume).continuous.comp (Lp.fourierTransformₗᵢ ℝ V).continuous
  · intro s
    change 𝓕 (L.compLpL 2 volume (s.toLp 2)) = L.compLpL 2 volume (𝓕 (s.toLp 2))
    rw [schwartz_postcomp_toLp, SchwartzMap.toLp_fourier_eq,
      schwartz_fourier_postcomp, SchwartzMap.toLp_fourier_eq, schwartz_postcomp_toLp]

theorem fourierMode_equals_scalar_fourier (b : HilbertBasis ℕ ℂ V) (j : ℕ)
    (f : Lp (α := ℝ) V 2 volume) :
    fourierMode b j f = (Lp.fourierTransformₗᵢ ℝ ℂ) ((innerSL ℂ (b j)).compLpL 2 volume f) := by
  simpa [fourierMode] using
    (lp_fourier_postcomp (innerSL ℂ (b j)) f).symm

run_cmd Lean.logInfo "AGY30:WEAK_NORMAL_FOURIER_INTERFACE_END_NOT_PASS"
end FourierNaturality

section ScalarWeakNormalTests
open scoped FourierTransform LineDeriv
set_option maxHeartbeats 300000

def scalarTimeSymbol (o k t : ℝ) : ℂ :=
  (o : ℂ)^2 - ((k : ℂ) + Complex.I * ((2 * Real.pi * t : ℝ) : ℂ))^2

/-- The formal adjoint test operator from the literal weak normal equation. -/
def adjointNormalTest (o k : ℝ) (s : SchwartzMap ℝ ℂ) : SchwartzMap ℝ ℂ :=
  (((o^2-k^2 : ℝ) : ℂ) • s) +
    (((2*k : ℝ) : ℂ) • SchwartzMap.derivCLM ℂ ℂ s) -
    SchwartzMap.derivCLM ℂ ℂ (SchwartzMap.derivCLM ℂ ℂ s)

theorem adjointNormalTest_apply (o k : ℝ) (s : SchwartzMap ℝ ℂ) (t : ℝ) :
    adjointNormalTest o k s t = ((o^2-k^2 : ℝ) : ℂ) * s t +
      (2*k : ℝ) • deriv s t - deriv (deriv s) t := by
  simp only [adjointNormalTest, SchwartzMap.smul_apply, SchwartzMap.add_apply,
    SchwartzMap.sub_apply, SchwartzMap.derivCLM_apply, smul_eq_mul]
  rw [show ((SchwartzMap.derivCLM ℂ ℂ s) : ℝ → ℂ) = deriv (s : ℝ → ℂ) from rfl,
    Complex.real_smul]

theorem schwartz_fourier_deriv_apply (s : SchwartzMap ℝ ℂ) (t : ℝ) :
    𝓕 (SchwartzMap.derivCLM ℂ ℂ s) t =
      (2 * (Real.pi : ℂ) * Complex.I) * (t : ℂ) * 𝓕 s t := by
  have hd : SchwartzMap.derivCLM ℂ ℂ s = ∂_{(1 : ℝ)} s := by
    ext x
    simp [SchwartzMap.derivCLM_apply, SchwartzMap.lineDerivOp_apply_eq_fderiv,
      fderiv_apply_one_eq_deriv]
  have hg : (fun x : ℝ => x).HasTemperateGrowth := by
    have he : ((ContinuousLinearMap.id ℝ ℝ) : ℝ → ℝ) = (fun x => x) := by
      funext x
      exact ContinuousLinearMap.id_apply x
    exact he ▸ (ContinuousLinearMap.id ℝ ℝ).hasTemperateGrowth
  rw [hd, SchwartzMap.fourier_lineDerivOp_eq]
  simp [SchwartzMap.smulLeftCLM_apply_apply hg, Real.inner_apply,
    SchwartzMap.smul_apply, smul_eq_mul, Complex.real_smul]
  <;> ring

theorem fourier_adjointNormalTest (o k : ℝ) (s : SchwartzMap ℝ ℂ) (t : ℝ) :
    𝓕 (adjointNormalTest o k s) t =
      (starRingEnd ℂ) (scalarTimeSymbol o k t) * 𝓕 s t := by
  simp [adjointNormalTest, sub_eq_add_neg,
    schwartz_fourier_deriv_apply, scalarTimeSymbol]
  push_cast
  ring_nf
  have hc2 : (starRingEnd ℂ) (2 : ℂ) = 2 := by
    simpa only [one_add_one_eq_two, map_one] using
      (map_add (starRingEnd ℂ) (1 : ℂ) 1)
  norm_num [Complex.I_sq, hc2] <;> ring

def scalarSchwartzPair (u : Lp (α := ℝ) ℂ 2 volume) (s : SchwartzMap ℝ ℂ) : ℂ :=
  ∫ t : ℝ, u t * (starRingEnd ℂ) (s t)

theorem scalarSchwartzPair_eq_inner (u : Lp (α := ℝ) ℂ 2 volume)
    (s : SchwartzMap ℝ ℂ) : scalarSchwartzPair u s = inner ℂ (s.toLp 2) u := by
  rw [scalarSchwartzPair, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [s.coeFn_toLp 2 volume] with t ht
  simp only [RCLike.inner_apply, ht]

theorem scalarSchwartzPair_plancherel (u : Lp (α := ℝ) ℂ 2 volume)
    (s : SchwartzMap ℝ ℂ) :
    scalarSchwartzPair u s = scalarSchwartzPair ((Lp.fourierTransformₗᵢ ℝ ℂ) u) (𝓕 s) := by
  rw [scalarSchwartzPair_eq_inner, scalarSchwartzPair_eq_inner,
    ← SchwartzMap.toLp_fourier_eq]
  exact ((Lp.fourierTransformₗᵢ ℝ ℂ).inner_map_map (s.toLp 2) u).symm

/-- A Fourier graph identity gives the exact compact-test weak equation.
No regularity or distributional equation is supplied as an extra assumption. -/
theorem scalarFourierGraph_implies_compactWeakNormal (o k : ℝ)
    (u y : Lp (α := ℝ) ℂ 2 volume)
    (hF : (fun t : ℝ => (Lp.fourierTransformₗᵢ ℝ ℂ) y t) =ᵐ[(volume : Measure ℝ)]
      fun t => scalarTimeSymbol o k t * (Lp.fourierTransformₗᵢ ℝ ℂ) u t) :
    ∀ (ψ : ℝ → ℂ), ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      (∫ t : ℝ, y t * (starRingEnd ℂ) (ψ t)) =
      ∫ t : ℝ, u t * (starRingEnd ℂ)
        (((o^2-k^2 : ℝ) : ℂ) * ψ t + (2*k : ℝ) • deriv ψ t - deriv (deriv ψ) t) := by
  intro ψ hψ hsupp
  let s : SchwartzMap ℝ ℂ := hsupp.toSchwartzMap hψ
  change scalarSchwartzPair y s = scalarSchwartzPair u (adjointNormalTest o k s)
  rw [scalarSchwartzPair_plancherel y s, scalarSchwartzPair_plancherel u (adjointNormalTest o k s)]
  unfold scalarSchwartzPair
  apply integral_congr_ae
  filter_upwards [hF] with t ht
  rw [ht, fourier_adjointNormalTest]
  simp only [map_mul, starRingEnd_self_apply]
  ring

end ScalarWeakNormalTests

section NormalFactorWeakGraph
open scoped FourierTransform
variable {V : Type v} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]

theorem scalarFourierModes_slice_scalar (b : HilbertBasis ℕ ℂ V)
    (f : Lp (α := ℝ) V 2 volume) (j : ℕ) :
    (fun t => scalarFourierModes b f (t,j)) =ᵐ[(volume : Measure ℝ)]
      fun t => (Lp.fourierTransformₗᵢ ℝ ℂ) ((innerSL ℂ (b j)).compLpL 2 volume f) t := by
  filter_upwards [scalarFourierModes_ae b f j, fourierMode_ae b j f] with t hF hM
  rw [← hM, fourierMode_equals_scalar_fourier] at hF
  exact hF

/-- Connect the actual normalized maps to the literal compact-test equation,
using their constructed joint Fourier coordinates and no PDE supplier. -/
theorem normalFactors_compactWeakNormal_forward
    (b : Bool → HilbertBasis ℕ ℂ V) (δ : ℝ) (freq : Bool → ℕ → ℝ)
    (read B : Bool → Lp (α := ℝ) V 2 volume →L[ℂ] Lp (α := ℝ) V 2 volume)
    (hread : ∀ e x, (fun q => scalarFourierModes (b e) x q) =ᵐ[ScalarModeMeasure]
      fun q => (normalWeight freq e q : ℂ) * scalarFourierModes (b e) (read e x) q)
    (hB : ∀ e x, (fun q => scalarFourierModes (b e) (B e x) q) =ᵐ[ScalarModeMeasure]
      fun q => (normalSymbol δ freq e q / (normalWeight freq e q : ℂ)) *
        scalarFourierModes (b e) x q) :
    ∀ e x j (ψ : ℝ → ℂ), ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      (∫ t : ℝ, (b e).repr (B e x t) j * (starRingEnd ℂ) (ψ t)) =
      ∫ t : ℝ, (b e).repr (read e x t) j * (starRingEnd ℂ)
        (((freq e j ^ 2 - normalShift δ e ^ 2 : ℝ) : ℂ) * ψ t +
          (2 * normalShift δ e : ℝ) • deriv ψ t - deriv (deriv ψ) t) := by
  intro e x j ψ hψ hcompact
  let u : Lp (α := ℝ) ℂ 2 volume := (innerSL ℂ (b e j)).compLpL 2 volume (read e x)
  let y : Lp (α := ℝ) ℂ 2 volume := (innerSL ℂ (b e j)).compLpL 2 volume (B e x)
  have hJ : (fun q => scalarFourierModes (b e) (B e x) q) =ᵐ[ScalarModeMeasure]
      fun q => normalSymbol δ freq e q * scalarFourierModes (b e) (read e x) q := by
    filter_upwards [hB e x, hread e x] with q hb hr
    rw [hb, hr]
    have hn : (normalWeight freq e q : ℂ) ≠ 0 := by
      exact_mod_cast (normalWeight_pos freq e q).ne'
    field_simp
  have hscalar : (fun t => (Lp.fourierTransformₗᵢ ℝ ℂ) y t) =ᵐ[(volume : Measure ℝ)]
      fun t => scalarTimeSymbol (freq e j) (normalShift δ e) t *
        (Lp.fourierTransformₗᵢ ℝ ℂ) u t := by
    filter_upwards [Measure.ae_ae_of_ae_prod hJ,
      scalarFourierModes_slice_scalar (b e) (B e x) j,
      scalarFourierModes_slice_scalar (b e) (read e x) j] with t ht hy hu
    have hj := Measure.ae_count_iff.mp ht j
    rw [hy, hu] at hj
    simpa only [u, y, normalSymbol, scalarTimeSymbol, normalTimeFrequency] using hj
  have hw := scalarFourierGraph_implies_compactWeakNormal
    (freq e j) (normalShift δ e) u y hscalar ψ hψ hcompact
  have hu := (innerSL ℂ (b e j)).coeFn_compLpL (p := 2) (read e x)
  have hy := (innerSL ℂ (b e j)).coeFn_compLpL (p := 2) (B e x)
  calc
    (∫ t : ℝ, (b e).repr (B e x t) j * (starRingEnd ℂ) (ψ t)) =
        ∫ t : ℝ, y t * (starRingEnd ℂ) (ψ t) := by
      apply integral_congr_ae
      filter_upwards [hy] with t ht
      simp only [y, ht, innerSL_apply_apply, HilbertBasis.repr_apply_apply]
    _ = ∫ t : ℝ, u t * (starRingEnd ℂ)
        (((freq e j ^ 2 - normalShift δ e ^ 2 : ℝ) : ℂ) * ψ t +
          (2 * normalShift δ e : ℝ) • deriv ψ t - deriv (deriv ψ) t) := hw
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [hu] with t ht
      simp only [u, ht, innerSL_apply_apply, HilbertBasis.repr_apply_apply]

#print axioms scalarFourierGraph_implies_compactWeakNormal
#print axioms normalFactors_compactWeakNormal_forward
end NormalFactorWeakGraph

section CompactNormalTests

def scalarTestBump : ContDiffBump (0 : ℝ) := ⟨1, 2, by norm_num, by norm_num⟩

def scalarTestCutoff : ℝ → ℂ := fun t => (scalarTestBump t : ℂ)

theorem scalarTestCutoff_smooth : ContDiff ℝ ∞ scalarTestCutoff := by
  exact Complex.ofRealCLM.contDiff.comp scalarTestBump.contDiff

theorem scalarTestCutoff_compact : HasCompactSupport scalarTestCutoff :=
  scalarTestBump.hasCompactSupport.comp_left (by simp)

theorem scalarTestCutoff_one {t : ℝ} (ht : |t| < 1) : scalarTestCutoff t = 1 := by
  have hb : t ∈ Metric.closedBall (0 : ℝ) scalarTestBump.rIn := by
    simpa [scalarTestBump, Real.dist_eq] using ht.le
  simp [scalarTestCutoff, scalarTestBump.one_of_mem_closedBall hb]

def compactNormalTest (a : ℝ) (s : SchwartzMap ℝ ℂ) : ℝ → ℂ :=
  fun t => scalarTestCutoff (a*t) * s t

theorem compactNormalTest_smooth (a : ℝ) (s : SchwartzMap ℝ ℂ) :
    ContDiff ℝ ∞ (compactNormalTest a s) := by
  exact (scalarTestCutoff_smooth.comp (contDiff_const.mul contDiff_id)).mul (s.smooth ⊤)

theorem compactNormalTest_compact (a : ℝ) (ha : a ≠ 0) (s : SchwartzMap ℝ ℂ) :
    HasCompactSupport (compactNormalTest a s) := by
  exact (scalarTestCutoff_compact.comp_homeomorph (Homeomorph.mulLeft₀ a ha)).mul_right

theorem compactNormalTest_deriv (a : ℝ) (s : SchwartzMap ℝ ℂ) (t : ℝ) :
    deriv (compactNormalTest a s) t =
      (a : ℂ) * deriv scalarTestCutoff (a*t) * s t + scalarTestCutoff (a*t) * deriv s t := by
  unfold compactNormalTest
  have hc := ((scalarTestCutoff_smooth.differentiable (by simp)) (a*t)).hasDerivAt
  have ha : HasDerivAt (fun t : ℝ => a*t) a t := by
    simpa using (hasDerivAt_id t).const_mul a
  simpa only [compactNormalTest, Pi.mul_def, Function.comp_def, Complex.real_smul] using
    ((hc.scomp t ha).mul (s.hasDerivAt t)).deriv

theorem compactNormalTest_deriv_two (a : ℝ) (s : SchwartzMap ℝ ℂ) (t : ℝ) :
    deriv (deriv (compactNormalTest a s)) t =
      (a : ℂ)^2 * deriv (deriv scalarTestCutoff) (a*t) * s t +
      (2*a : ℝ) • (deriv scalarTestCutoff (a*t) * deriv s t) +
      scalarTestCutoff (a*t) * deriv (deriv s) t := by
  have hs := (contDiff_infty_iff_deriv.mp (s.smooth ⊤)).2
  have hc := scalarTestCutoff_smooth
  have hc' := (contDiff_infty_iff_deriv.mp hc).2
  have ha : HasDerivAt (fun t : ℝ => a*t) a t := by
    simpa using (hasDerivAt_id t).const_mul a
  have h1 := ((hc.differentiable (by simp)) (a*t)).hasDerivAt.scomp t ha
  have h2 := ((hc'.differentiable (by simp)) (a*t)).hasDerivAt.scomp t ha
  have hd := ((h2.const_mul (a : ℂ)).mul (s.hasDerivAt t)).add
    (h1.mul (((hs.differentiable (by simp)) t).hasDerivAt))
  have he : deriv (compactNormalTest a s) =
      fun t => (a : ℂ) * deriv scalarTestCutoff (a*t) * s t +
        scalarTestCutoff (a*t) * deriv s t := funext (compactNormalTest_deriv a s)
  rw [he]
  convert hd.deriv using 1 <;> simp [Complex.real_smul, Pi.mul_def, Pi.add_def,
    Function.comp_def] <;> ring

theorem compactNormalTest_eventuallyEq (a : ℝ) (s : SchwartzMap ℝ ℂ) (t : ℝ)
    (ht : |a*t| < 1) : compactNormalTest a s =ᶠ[𝓝 t] s := by
  have hlocal : ∀ᶠ x : ℝ in 𝓝 t, |a*x| < 1 :=
    (isOpen_lt (by fun_prop) continuous_const).mem_nhds ht
  filter_upwards [hlocal] with x hx
  simp [compactNormalTest, scalarTestCutoff_one hx]

theorem compactNormalTest_jet_bounds : ∃ C : ℝ, 0 < C ∧
    ∀ (a : ℝ), |a| ≤ 1 → ∀ (s : SchwartzMap ℝ ℂ) (t : ℝ),
      ‖compactNormalTest a s t‖ ≤ C * ‖s t‖ ∧
      ‖deriv (compactNormalTest a s) t‖ ≤ C * (‖s t‖ + ‖deriv s t‖) ∧
      ‖deriv (deriv (compactNormalTest a s)) t‖ ≤
        C * (‖s t‖ + 2*‖deriv s t‖ + ‖deriv (deriv s) t‖) := by
  have hc := scalarTestCutoff_smooth
  have hc' := (contDiff_infty_iff_deriv.mp hc).2
  have hc'' := (contDiff_infty_iff_deriv.mp hc').2
  obtain ⟨C0, h0⟩ := hc.continuous.bounded_above_of_compact_support scalarTestCutoff_compact
  obtain ⟨C1, h1⟩ := hc'.continuous.bounded_above_of_compact_support scalarTestCutoff_compact.deriv
  obtain ⟨C2, h2⟩ := hc''.continuous.bounded_above_of_compact_support
    scalarTestCutoff_compact.deriv.deriv
  let C := max 1 (max C0 (max C1 C2))
  have hC : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have h0C : ∀ x, ‖scalarTestCutoff x‖ ≤ C := fun x => (h0 x).trans
    ((le_max_left _ _).trans (le_max_right _ _))
  have h1C : ∀ x, ‖deriv scalarTestCutoff x‖ ≤ C := fun x => (h1 x).trans
    ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  have h2C : ∀ x, ‖deriv (deriv scalarTestCutoff) x‖ ≤ C := fun x => (h2 x).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  refine ⟨C, hC, fun a ha s t => ?_⟩
  have haC : ‖(a : ℂ)‖ ≤ 1 := by simpa using ha
  have hsq : ‖(a : ℂ)^2‖ ≤ 1 := by simpa using (pow_le_one₀ (norm_nonneg (a : ℂ)) haC (n := 2))
  have h2a : ‖(2*a : ℝ)‖ ≤ 2 := by simpa [norm_mul] using mul_le_mul_of_nonneg_left ha (by norm_num : (0:ℝ) ≤ 2)
  refine ⟨?_, ?_, ?_⟩
  · simpa only [compactNormalTest, norm_mul] using
      mul_le_mul_of_nonneg_right (h0C (a*t)) (norm_nonneg (s t))
  · rw [compactNormalTest_deriv]
    calc
      _ ≤ ‖(a:ℂ)‖ * ‖deriv scalarTestCutoff (a*t)‖ * ‖s t‖ +
          ‖scalarTestCutoff (a*t)‖ * ‖deriv s t‖ := by
        simpa only [norm_mul] using norm_add_le
          ((a:ℂ) * deriv scalarTestCutoff (a*t) * s t) (scalarTestCutoff (a*t) * deriv s t)
      _ ≤ (1*C)*‖s t‖ + C*‖deriv s t‖ :=
        add_le_add (mul_le_mul_of_nonneg_right (mul_le_mul haC (h1C _) (norm_nonneg _) (by positivity)) (norm_nonneg _))
          (mul_le_mul_of_nonneg_right (h0C _) (norm_nonneg _))
      _ = _ := by ring
  · rw [compactNormalTest_deriv_two]
    calc
      _ ≤ ‖(a:ℂ)^2 * deriv (deriv scalarTestCutoff) (a*t) * s t‖ +
          ‖(2*a:ℝ) • (deriv scalarTestCutoff (a*t) * deriv s t)‖ +
          ‖scalarTestCutoff (a*t) * deriv (deriv s) t‖ := (norm_add_le _ _).trans
        (add_le_add (norm_add_le _ _) le_rfl)
      _ ≤ C*‖s t‖ + 2*C*‖deriv s t‖ + C*‖deriv (deriv s) t‖ := by
        simp only [norm_mul, norm_smul]
        apply add_le_add
        · apply add_le_add
          · exact (mul_le_mul_of_nonneg_right (mul_le_mul hsq (h2C _) (norm_nonneg _) (by positivity)) (norm_nonneg _)).trans_eq (by ring)
          · have hb := mul_le_mul h2a
              (mul_le_mul_of_nonneg_right (h1C (a*t)) (norm_nonneg (deriv s t)))
              (by positivity : 0 ≤ ‖deriv scalarTestCutoff (a*t)‖ * ‖deriv s t‖)
              (by norm_num : (0:ℝ) ≤ 2)
            simpa only [norm_mul, mul_assoc] using hb
        · exact mul_le_mul_of_nonneg_right (h0C _) (norm_nonneg _)
      _ = _ := by ring

def normalTestScale (n : ℕ) : ℝ := ((n:ℝ)+1)⁻¹

theorem normalTestScale_pos (n : ℕ) : 0 < normalTestScale n := by
  unfold normalTestScale
  positivity

theorem normalTestScale_le_one (n : ℕ) : |normalTestScale n| ≤ 1 := by
  rw [abs_of_pos (normalTestScale_pos n)]
  unfold normalTestScale
  have hpos : (0:ℝ) < (n:ℝ)+1 := by positivity
  rw [inv_eq_one_div, div_le_iff₀ hpos]
  simp

theorem normalTestScale_tendsto : Tendsto normalTestScale atTop (𝓝 0) := by
  unfold normalTestScale
  simpa [Function.comp_def] using
    (tendsto_mul_add_inv_atTop_nhds_zero 1 1 (by norm_num)).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))

def scalarTestJet (j : Fin 3) (f : ℝ → ℂ) : ℝ → ℂ :=
  if j = 0 then f else if j = 1 then deriv f else deriv (deriv f)

def scalarTestJetEnvelope (s : SchwartzMap ℝ ℂ) (t : ℝ) : ℝ :=
  ‖s t‖ + 2*‖deriv s t‖ + ‖deriv (deriv s) t‖

theorem scalarTestJetEnvelope_memLp (s : SchwartzMap ℝ ℂ) :
    MemLp (scalarTestJetEnvelope s) 2 (volume : Measure ℝ) := by
  exact ((s.memLp 2 volume).norm.add
    (((SchwartzMap.derivCLM ℂ ℂ s).memLp 2 volume).norm.const_mul 2)).add
      ((SchwartzMap.derivCLM ℂ ℂ (SchwartzMap.derivCLM ℂ ℂ s)).memLp 2 volume).norm

theorem scalarTestJet_bound (s : SchwartzMap ℝ ℂ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (j : Fin 3) (t : ℝ),
      ‖scalarTestJet j (compactNormalTest (normalTestScale n) s) t‖ ≤
        C * scalarTestJetEnvelope s t := by
  obtain ⟨C,hC,h⟩ := compactNormalTest_jet_bounds
  refine ⟨C,hC,fun n j t => ?_⟩
  have ht := h (normalTestScale n) (normalTestScale_le_one n) s t
  fin_cases j <;> simp [scalarTestJet] <;>
    dsimp only [scalarTestJetEnvelope] <;>
    nlinarith [norm_nonneg (s t), norm_nonneg (deriv s t), norm_nonneg (deriv (deriv s) t)]

theorem scalarTestJet_tendsto (s : SchwartzMap ℝ ℂ) (j : Fin 3) (t : ℝ) :
    Tendsto (fun n => scalarTestJet j (compactNormalTest (normalTestScale n) s) t)
      atTop (𝓝 (scalarTestJet j s t)) := by
  have hsmall : ∀ᶠ n : ℕ in atTop, |normalTestScale n * t| < 1 := by
    have hh := (normalTestScale_tendsto.mul_const t).abs
    simpa using (tendsto_order.mp hh).2 1 (by norm_num)
  apply tendsto_const_nhds.congr'
  filter_upwards [hsmall] with n hn
  have heq := compactNormalTest_eventuallyEq (normalTestScale n) s t hn
  fin_cases j <;> simp [scalarTestJet]
  · exact (heq.self_of_nhds).symm
  · exact heq.deriv_eq.symm
  · exact heq.deriv.deriv_eq.symm

theorem scalarPair_tendsto_dominated (u : Lp (α := ℝ) ℂ 2 volume)
    (F : ℕ → ℝ → ℂ) (f : ℝ → ℂ) (bound : ℝ → ℝ)
    (hF : ∀ n, AEStronglyMeasurable (F n) volume)
    (hb : MemLp bound 2 volume)
    (hbound : ∀ n t, ‖F n t‖ ≤ bound t)
    (hlim : ∀ t, Tendsto (fun n => F n t) atTop (𝓝 (f t))) :
    Tendsto (fun n => ∫ t : ℝ, u t * (starRingEnd ℂ) (F n t)) atTop
      (𝓝 (∫ t : ℝ, u t * (starRingEnd ℂ) (f t))) := by
  apply tendsto_integral_of_dominated_convergence (fun t => ‖u t‖ * bound t)
  · intro n
    exact (Lp.stronglyMeasurable u).aestronglyMeasurable.mul
      (Complex.continuous_conj.comp_aestronglyMeasurable (hF n))
  · exact (Lp.memLp u).norm.integrable_mul hb
  · intro n
    exact Eventually.of_forall fun t => by
      simpa only [norm_mul, Complex.norm_conj] using
        mul_le_mul_of_nonneg_left (hbound n t) (norm_nonneg (u t))
  · exact Eventually.of_forall fun t =>
      tendsto_const_nhds.mul (Complex.continuous_conj.continuousAt.tendsto.comp (hlim t))

def scalarNormalAdjoint (o k : ℝ) (ψ : ℝ → ℂ) (t : ℝ) : ℂ :=
  (((o^2-k^2 : ℝ) : ℂ) * ψ t + (2*k : ℝ) • deriv ψ t - deriv (deriv ψ) t)

theorem scalarNormalAdjoint_norm_bound (A B M : ℝ) (z0 z1 z2 : ℂ)
    (h0 : ‖z0‖ ≤ M) (h1 : ‖z1‖ ≤ M) (h2 : ‖z2‖ ≤ M) :
    ‖(A : ℂ)*z0 + B • z1 - z2‖ ≤ (|A|+|B|+1)*M := by
  calc
    _ ≤ ‖(A:ℂ)*z0 + B • z1‖ + ‖z2‖ := norm_sub_le _ _
    _ ≤ (‖(A:ℂ)*z0‖ + ‖B • z1‖) + ‖z2‖ :=
      add_le_add (norm_add_le _ _) le_rfl
    _ ≤ (|A| * M + |B| * M) + M := by
      simp only [norm_mul, norm_smul, Complex.norm_real, Real.norm_eq_abs]
      exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left h0 (abs_nonneg A))
        (mul_le_mul_of_nonneg_left h1 (abs_nonneg B))) h2
    _ = _ := by ring

theorem scalarTestJet_pair_tendsto (u : Lp (α := ℝ) ℂ 2 volume)
    (s : SchwartzMap ℝ ℂ) (j : Fin 3) :
    Tendsto (fun n => ∫ t : ℝ, u t * (starRingEnd ℂ)
      (scalarTestJet j (compactNormalTest (normalTestScale n) s) t)) atTop
      (𝓝 (∫ t : ℝ, u t * (starRingEnd ℂ) (scalarTestJet j s t))) := by
  obtain ⟨C,hC,hb⟩ := scalarTestJet_bound s
  apply scalarPair_tendsto_dominated u _ _ (fun t => C * scalarTestJetEnvelope s t)
  · intro n
    have hf := compactNormalTest_smooth (normalTestScale n) s
    have hf' := (contDiff_infty_iff_deriv.mp hf).2
    have hf'' := (contDiff_infty_iff_deriv.mp hf').2
    fin_cases j <;> simp [scalarTestJet]
    · exact hf.continuous.aestronglyMeasurable
    · exact hf'.continuous.aestronglyMeasurable
    · exact hf''.continuous.aestronglyMeasurable
  · exact (scalarTestJetEnvelope_memLp s).const_mul C
  · exact fun n t => hb n j t
  · exact scalarTestJet_tendsto s j

theorem scalarNormalAdjoint_pair_tendsto (u : Lp (α := ℝ) ℂ 2 volume)
    (s : SchwartzMap ℝ ℂ) (o k : ℝ) :
    Tendsto (fun n => ∫ t : ℝ, u t * (starRingEnd ℂ)
      (scalarNormalAdjoint o k (compactNormalTest (normalTestScale n) s) t)) atTop
      (𝓝 (∫ t : ℝ, u t * (starRingEnd ℂ) (scalarNormalAdjoint o k s t))) := by
  obtain ⟨C,hC,hb⟩ := scalarTestJet_bound s
  let D := |o^2-k^2| + |2*k| + 1
  apply scalarPair_tendsto_dominated u _ _ (fun t => D * (C * scalarTestJetEnvelope s t))
  · intro n
    have hf := compactNormalTest_smooth (normalTestScale n) s
    have hf' := (contDiff_infty_iff_deriv.mp hf).2
    have hf'' := (contDiff_infty_iff_deriv.mp hf').2
    have he : Continuous (scalarNormalAdjoint o k (compactNormalTest (normalTestScale n) s)) :=
      ((continuous_const.mul hf.continuous).add (hf'.continuous.const_smul (2*k))).sub hf''.continuous
    exact he.aestronglyMeasurable
  · exact ((scalarTestJetEnvelope_memLp s).const_mul C).const_mul D
  · intro n t
    exact scalarNormalAdjoint_norm_bound _ _ _ _ _ _
      (by simpa [scalarTestJet] using hb n 0 t)
      (by simpa [scalarTestJet] using hb n 1 t)
      (by simpa [scalarTestJet] using hb n 2 t)
  · intro t
    have hs : ∀ᶠ n : ℕ in atTop, |normalTestScale n*t| < 1 := by
      simpa using (tendsto_order.mp (normalTestScale_tendsto.mul_const t).abs).2 1 (by norm_num)
    apply tendsto_const_nhds.congr'
    filter_upwards [hs] with n hn
    have he := compactNormalTest_eventuallyEq (normalTestScale n) s t hn
    simp only [scalarNormalAdjoint, he.self_of_nhds, he.deriv_eq, he.deriv.deriv_eq]

/-- Compactly supported tests suffice for the full Schwartz weak equation. -/
theorem compactWeakNormal_to_Schwartz (o k : ℝ) (u y : Lp (α := ℝ) ℂ 2 volume)
    (hw : ∀ ψ : ℝ → ℂ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      (∫ t : ℝ, y t * (starRingEnd ℂ) (ψ t)) =
        ∫ t : ℝ, u t * (starRingEnd ℂ) (scalarNormalAdjoint o k ψ t)) :
    ∀ s : SchwartzMap ℝ ℂ, scalarSchwartzPair y s =
      scalarSchwartzPair u (adjointNormalTest o k s) := by
  intro s
  have hy := scalarTestJet_pair_tendsto y s 0
  simp only [scalarTestJet, ite_true] at hy
  have hu := scalarNormalAdjoint_pair_tendsto u s o k
  have he : (fun n => ∫ t : ℝ, y t * (starRingEnd ℂ)
      (compactNormalTest (normalTestScale n) s t)) =
      fun n => ∫ t : ℝ, u t * (starRingEnd ℂ)
        (scalarNormalAdjoint o k (compactNormalTest (normalTestScale n) s) t) := by
    funext n
    exact hw _ (compactNormalTest_smooth _ _) (compactNormalTest_compact _
      (normalTestScale_pos n).ne' _)
  rw [he] at hy
  exact tendsto_nhds_unique hy hu

end CompactNormalTests

section ReverseScalarWeakGraph
open scoped FourierTransform

set_option maxHeartbeats 300000 in
/-- The Schwartz weak equation determines the actual L² Fourier multiplier graph. -/
theorem SchwartzWeakNormal_implies_scalarFourierGraph (o k : ℝ)
    (u y : Lp (α := ℝ) ℂ 2 volume)
    (hw : ∀ s : SchwartzMap ℝ ℂ, scalarSchwartzPair y s =
      scalarSchwartzPair u (adjointNormalTest o k s)) :
    (fun t => (Lp.fourierTransformₗᵢ ℝ ℂ) y t) =ᵐ[(volume : Measure ℝ)]
      fun t => scalarTimeSymbol o k t * (Lp.fourierTransformₗᵢ ℝ ℂ) u t := by
  have hcont : Continuous (scalarTimeSymbol o k) := by
    unfold scalarTimeSymbol
    fun_prop
  apply ae_eq_of_integral_contDiff_smul_eq
    ((Lp.memLp ((Lp.fourierTransformₗᵢ ℝ ℂ) y)).locallyIntegrable (by norm_num))
    (LocallyIntegrable.continuous_mul hcont
      ((Lp.memLp ((Lp.fourierTransformₗᵢ ℝ ℂ) u)).locallyIntegrable (by norm_num)))
  intro g hg hgc
  have hgcC : HasCompactSupport (fun t : ℝ => (g t : ℂ)) :=
    hgc.comp_left (g := fun x : ℝ => (x : ℂ)) (by simp)
  have hgC : ContDiff ℝ ∞ (fun t : ℝ => (g t : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp hg
  let sg : SchwartzMap ℝ ℂ := hgcC.toSchwartzMap hgC
  let s : SchwartzMap ℝ ℂ := 𝓕⁻ sg
  have hs : 𝓕 s = sg := by
    exact FourierTransform.fourier_fourierInv_eq sg
  have hh := hw s
  rw [scalarSchwartzPair_plancherel y s,
    scalarSchwartzPair_plancherel u (adjointNormalTest o k s)] at hh
  unfold scalarSchwartzPair at hh
  calc
    (∫ t : ℝ, g t • ((Lp.fourierTransformₗᵢ ℝ ℂ) y t)) =
        ∫ t : ℝ, (Lp.fourierTransformₗᵢ ℝ ℂ) y t * (starRingEnd ℂ) ((𝓕 s) t) := by
      apply integral_congr_ae
      exact Eventually.of_forall fun t => by
        rw [hs]
        change g t • ((Lp.fourierTransformₗᵢ ℝ ℂ) y t) =
          (Lp.fourierTransformₗᵢ ℝ ℂ) y t * (starRingEnd ℂ) (g t : ℂ)
        simp [Complex.real_smul, mul_comm]
    _ = ∫ t : ℝ, (Lp.fourierTransformₗᵢ ℝ ℂ) u t * (starRingEnd ℂ)
        ((𝓕 (adjointNormalTest o k s)) t) := hh
    _ = ∫ t : ℝ, g t • (scalarTimeSymbol o k t * (Lp.fourierTransformₗᵢ ℝ ℂ) u t) := by
      apply integral_congr_ae
      exact Eventually.of_forall fun t => by
        dsimp only
        rw [fourier_adjointNormalTest, hs]
        change (Lp.fourierTransformₗᵢ ℝ ℂ) u t * (starRingEnd ℂ)
          ((starRingEnd ℂ) (scalarTimeSymbol o k t) * (g t : ℂ)) =
            g t • (scalarTimeSymbol o k t * (Lp.fourierTransformₗᵢ ℝ ℂ) u t)
        simp only [map_mul, starRingEnd_self_apply, Complex.conj_ofReal, Complex.real_smul]
        ring

theorem compactWeakNormal_iff_scalarFourierGraph (o k : ℝ)
    (u y : Lp (α := ℝ) ℂ 2 volume) :
    (∀ ψ : ℝ → ℂ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      (∫ t : ℝ, y t * (starRingEnd ℂ) (ψ t)) =
        ∫ t : ℝ, u t * (starRingEnd ℂ) (scalarNormalAdjoint o k ψ t)) ↔
    (fun t => (Lp.fourierTransformₗᵢ ℝ ℂ) y t) =ᵐ[(volume : Measure ℝ)]
      fun t => scalarTimeSymbol o k t * (Lp.fourierTransformₗᵢ ℝ ℂ) u t := by
  constructor
  · intro hw
    exact SchwartzWeakNormal_implies_scalarFourierGraph o k u y
      (compactWeakNormal_to_Schwartz o k u y hw)
  · exact scalarFourierGraph_implies_compactWeakNormal o k u y

#print axioms compactWeakNormal_to_Schwartz
#print axioms compactWeakNormal_iff_scalarFourierGraph
end ReverseScalarWeakGraph

section ModalWeakGraph
variable {V : Type v} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]

def modalCompactWeakNormal (b : HilbertBasis ℕ ℂ V) (freq : ℕ → ℝ) (k : ℝ)
    (u y : Lp (α := ℝ) V 2 volume) : Prop :=
  ∀ (j : ℕ) (ψ : ℝ → ℂ), ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
    (∫ t : ℝ, b.repr (y t) j * (starRingEnd ℂ) (ψ t)) =
      ∫ t : ℝ, b.repr (u t) j * (starRingEnd ℂ) (scalarNormalAdjoint (freq j) k ψ t)

set_option maxHeartbeats 300000 in
theorem modalWeakNormal_implies_jointFourierGraph
    (b : HilbertBasis ℕ ℂ V) (δ : ℝ) (freq : Bool → ℕ → ℝ) (e : Bool)
    (u y : Lp (α := ℝ) V 2 volume)
    (hw : modalCompactWeakNormal b (freq e) (normalShift δ e) u y) :
    (fun q => scalarFourierModes b y q) =ᵐ[ScalarModeMeasure]
      fun q => normalSymbol δ freq e q * scalarFourierModes b u q := by
  have hj (j : ℕ) : (fun t => scalarFourierModes b y (t,j)) =ᵐ[(volume : Measure ℝ)]
      fun t => normalSymbol δ freq e (t,j) * scalarFourierModes b u (t,j) := by
    let uj := (innerSL ℂ (b j)).compLpL 2 volume u
    let yj := (innerSL ℂ (b j)).compLpL 2 volume y
    have huw := (innerSL ℂ (b j)).coeFn_compLpL (p := 2) u
    have hyw := (innerSL ℂ (b j)).coeFn_compLpL (p := 2) y
    have hscalar : ∀ ψ : ℝ → ℂ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
        (∫ t : ℝ, yj t * (starRingEnd ℂ) (ψ t)) =
          ∫ t : ℝ, uj t * (starRingEnd ℂ)
            (scalarNormalAdjoint (freq e j) (normalShift δ e) ψ t) := by
      intro ψ hψ hc
      calc
        _ = ∫ t : ℝ, b.repr (y t) j * (starRingEnd ℂ) (ψ t) := by
          apply integral_congr_ae
          filter_upwards [hyw] with t ht
          simp only [yj, ht, innerSL_apply_apply, HilbertBasis.repr_apply_apply]
        _ = ∫ t : ℝ, b.repr (u t) j * (starRingEnd ℂ)
            (scalarNormalAdjoint (freq e j) (normalShift δ e) ψ t) := hw j ψ hψ hc
        _ = _ := by
          apply integral_congr_ae
          filter_upwards [huw] with t ht
          simp only [uj, ht, innerSL_apply_apply, HilbertBasis.repr_apply_apply]
    have hF := (compactWeakNormal_iff_scalarFourierGraph
      (freq e j) (normalShift δ e) uj yj).mp hscalar
    filter_upwards [hF, scalarFourierModes_slice_scalar b y j,
      scalarFourierModes_slice_scalar b u j] with t ht hy hu
    rw [hy, hu]
    simpa only [uj, yj, normalSymbol, scalarTimeSymbol, normalTimeFrequency] using ht
  have hmeas : MeasurableSet {q : ℝ × ℕ | scalarFourierModes b y q =
      normalSymbol δ freq e q * scalarFourierModes b u q} :=
    measurableSet_eq_fun (Lp.stronglyMeasurable _).measurable
      ((normalSymbol_measurable δ freq e).mul (Lp.stronglyMeasurable _).measurable)
  apply (Measure.ae_prod_iff_ae_ae hmeas).mpr
  filter_upwards [ae_all_iff.mpr hj] with t ht
  exact Measure.ae_count_iff.mpr ht

set_option maxHeartbeats 300000 in
theorem normalFactors_modalWeakGraph
    (b : Bool → HilbertBasis ℕ ℂ V) (δ : ℝ) (freq : Bool → ℕ → ℝ)
    (read B R : Bool → Lp (α := ℝ) V 2 volume →L[ℂ] Lp (α := ℝ) V 2 volume)
    (hread : ∀ e x, (fun q => scalarFourierModes (b e) x q) =ᵐ[ScalarModeMeasure]
      fun q => (normalWeight freq e q : ℂ) * scalarFourierModes (b e) (read e x) q)
    (hB : ∀ e x, (fun q => scalarFourierModes (b e) (B e x) q) =ᵐ[ScalarModeMeasure]
      fun q => (normalSymbol δ freq e q / (normalWeight freq e q : ℂ)) *
        scalarFourierModes (b e) x q)
    (hR : ∀ e, (B e).comp (R e) = ContinuousLinearMap.id ℂ (Lp (α := ℝ) V 2 volume))
    (henv : ∃ C > (0 : ℝ), ∀ e q, normalWeight freq e q ≤ C * ‖normalSymbol δ freq e q‖) :
    ∀ e u y, modalCompactWeakNormal (b e) (freq e) (normalShift δ e) u y ↔
      ∃ x : Lp (α := ℝ) V 2 volume, read e x = u ∧ B e x = y := by
  intro e u y
  constructor
  · intro hw
    let x := R e y
    have hBy : B e x = y := DFunLike.congr_fun (hR e) y
    refine ⟨x, ?_, hBy⟩
    have hJ := modalWeakNormal_implies_jointFourierGraph (b e) δ freq e u y hw
    obtain ⟨C,hC,henv⟩ := henv
    apply (scalarFourierModes (b e)).injective
    apply Lp.ext
    have hB' := hB e x
    rw [hBy] at hB'
    filter_upwards [hJ, hB', hread e x] with q hj hb hr
    have hw0 : (normalWeight freq e q : ℂ) ≠ 0 := by
      exact_mod_cast (normalWeight_pos freq e q).ne'
    have hs0 : normalSymbol δ freq e q ≠ 0 := by
      intro hz
      have hc := henv e q
      rw [hz, norm_zero, mul_zero] at hc
      exact (normalWeight_pos freq e q).not_ge hc
    rw [hr] at hb
    have hh : normalSymbol δ freq e q * scalarFourierModes (b e) (read e x) q =
        normalSymbol δ freq e q * scalarFourierModes (b e) u q := by
      rw [← hj, hb]
      field_simp
    exact mul_left_cancel₀ hs0 hh
  · rintro ⟨x,rfl,rfl⟩
    exact normalFactors_compactWeakNormal_forward b δ freq read B hread hB e x

#print axioms normalFactors_modalWeakGraph
end ModalWeakGraph

section ConstructedEndScalarInverse
variable {V : Type v} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]

/-- The actual end scalar inverse and its maximal compact-test graph.
The final original-data theorem applies this to its same physically linked `eb`.
No weak graph, inverse, or Fourier coordinate is an additional input. -/
theorem constructedEndScalarInverse
    (b : Bool → HilbertBasis ℕ ℂ V) (δ γ : ℝ) (hδ : 0 < δ) (hδγ : δ < γ)
    (freq : Bool → ℕ → ℝ)
    (hgap : ∀ e j, γ ≤ freq e j ∨ e = false ∧ freq e j = 0) :
    ∃ read B R : Bool → Lp (α := ℝ) V 2 volume →L[ℂ] Lp (α := ℝ) V 2 volume,
      (∀ e x, (fun q => scalarFourierModes (b e) x q) =ᵐ[ScalarModeMeasure]
        fun q => (normalWeight freq e q : ℂ) * scalarFourierModes (b e) (read e x) q) ∧
      (∀ e x, (fun q => scalarFourierModes (b e) (B e x) q) =ᵐ[ScalarModeMeasure]
        fun q => (normalSymbol δ freq e q / (normalWeight freq e q : ℂ)) *
          scalarFourierModes (b e) x q) ∧
      (∀ e u y, modalCompactWeakNormal (b e) (freq e) (normalShift δ e) u y ↔
        ∃ x : Lp (α := ℝ) V 2 volume, read e x = u ∧ B e x = y) ∧
      (∀ e, (R e).comp (B e) = ContinuousLinearMap.id ℂ (Lp (α := ℝ) V 2 volume) ∧
        (B e).comp (R e) = ContinuousLinearMap.id ℂ (Lp (α := ℝ) V 2 volume)) ∧
      (∀ e f, (fun q => scalarFourierModes (b e) (R e f) q) =ᵐ[ScalarModeMeasure]
        fun q => ((normalWeight freq e q : ℂ) / normalSymbol δ freq e q) *
          scalarFourierModes (b e) f q) ∧
      (∃ C > (0 : ℝ), ∀ e q, normalWeight freq e q ≤ C * ‖normalSymbol δ freq e q‖) := by
  obtain ⟨read,B,R,hr,hb,hi,hR,henv⟩ :=
    normalizedScalarNormalFactors (fun e => scalarFourierModes (b e)) δ γ hδ hδγ freq hgap
  exact ⟨read,B,R,hr,hb,
    normalFactors_modalWeakGraph b δ freq read B R hr hb (fun e => (hi e).2) henv,
    hi,hR,henv⟩

#print axioms constructedEndScalarInverse
run_cmd Lean.logInfo "AGY30:CONSTRUCTED_END_SCALAR_GRAPH_AND_INVERSE_END_NOT_PASS"
end ConstructedEndScalarInverse

section PositiveCollarClosedTail
variable {M : Type u}

def attachedNormalForm (A : Set M) (z : Completion.Pieces M A) : Completion.Pieces M A := by
  classical
  exact match z with
  | Sum.inl x => Sum.inl x
  | Sum.inr (a,t) => if t = Completion.endTimeZero then Sum.inl a.val else Sum.inr (a,t)

theorem attachedNormalForm_eq_of_seam (A : Set M) (x y : Completion.Pieces M A)
    (h : Relation.EqvGen (Completion.seam A) x y) :
    attachedNormalForm A x = attachedNormalForm A y := by
  induction h with
  | rel x y h =>
    rcases h with ⟨a,rfl,rfl⟩
    simp [attachedNormalForm]
  | refl x => rfl
  | symm x y h ih => exact ih.symm
  | trans x y z hxy hyz ihxy ihyz => exact ihxy.trans ihyz

theorem positiveEnd_class_unique (A : Set M) (p : A × Completion.EndTime)
    (hp : 0 < p.2.val) (z : Completion.Pieces M A)
    (hz : Completion.endMap A p = Quotient.mk (Completion.seamSetoid A) z) :
    z = Sum.inr p := by
  classical
  have hp0 : p.2 ≠ Completion.endTimeZero := by
    intro h
    have hv := congrArg Subtype.val h
    exact hp.ne' hv
  have hn := attachedNormalForm_eq_of_seam A (Sum.inr p) z (Quotient.exact hz)
  rcases p with ⟨a,t⟩
  cases z with
  | inl m => simp [attachedNormalForm,hp0] at hn
  | inr q =>
    rcases q with ⟨b,s⟩
    by_cases hs : s = Completion.endTimeZero
    · simp [attachedNormalForm,hp0,hs] at hn
    · simpa [attachedNormalForm,hp0,hs] using hn.symm

theorem positiveEnd_isClosed_image [TopologicalSpace M] (A : Set M)
    (F : Set (A × Completion.EndTime)) (hF : IsClosed F)
    (hpos : ∀ p ∈ F, 0 < p.2.val) : IsClosed (Completion.endMap A '' F) := by
  have heq : Quotient.mk (Completion.seamSetoid A) ⁻¹' (Completion.endMap A '' F) =
      Sum.inr '' F := by
    ext z
    constructor
    · rintro ⟨p,hp,hpz⟩
      exact ⟨p,hp,(positiveEnd_class_unique A p (hpos p hp) z hpz).symm⟩
    · rintro ⟨p,hp,rfl⟩
      exact ⟨p,hp,rfl⟩
  apply isQuotientMap_quotient_mk'.isClosed_preimage.mp
  change IsClosed (Quotient.mk (Completion.seamSetoid A) ⁻¹' (Completion.endMap A '' F))
  rw [heq]
  exact isClosedMap_inr _ hF

end PositiveCollarClosedTail

section OriginalIncomingTail
variable {K : Representative} {disk : ImmersedDisk K}

theorem incomingBoundary_isCompact : IsCompact (range (Completion.innerBoundary disk)) := by
  apply isCompact_range
  exact ((globalInnerCollar_smooth disk).continuous.comp
    (continuous_id.prodMk continuous_const)).subtype_mk _

def incomingAmbientTail (T : ℝ) : Set (Completion.Ambient disk) :=
  Completion.ambientEnd disk '' ((range (Completion.innerBoundary disk)) ×ˢ
    {t : Completion.EndTime | T ≤ t.val})

theorem incomingAmbientTail_isClosed (T : ℝ) (hT : 0 < T) :
    IsClosed (incomingAmbientTail (disk := disk) T) := by
  apply positiveEnd_isClosed_image
  · exact incomingBoundary_isCompact.isClosed.prod
      (isClosed_le continuous_const continuous_subtype_val)
  · intro p hp
    exact hT.trans_le hp.2

def incomingComplementTail (G : Completion.Geometry disk) (T : ℝ) :
    Set (ASDGeometry.Complement G) :=
  Subtype.val ⁻¹' incomingAmbientTail T

theorem incomingComplementTail_isClosed (G : Completion.Geometry disk) (T : ℝ) (hT : 0 < T) :
    IsClosed (incomingComplementTail G T) :=
  (incomingAmbientTail_isClosed T hT).preimage continuous_subtype_val

theorem incomingComplementTail_subset_region (G : Completion.Geometry disk)
    (region : Set (ASDGeometry.Complement G))
    (hregion : ∀ p, p ∈ region ↔
      ∃ (z : UnitS3 × Completion.PositiveTime)
        (hz : ASDGeometry.openEndMap (d := disk) false z ∉ range (Completion.surfaceMap disk)),
        1 < z.2.val ∧ ASDGeometry.endPoint G false z hz = p)
    (T : ℝ) (hT : 1 < T) : incomingComplementTail G T ⊆ region := by
  rintro p ⟨⟨a,t⟩,⟨⟨s,rfl⟩,ht⟩,hp⟩
  let z : UnitS3 × Completion.PositiveTime := (s,⟨t.val, lt_trans zero_lt_one (hT.trans_le ht)⟩)
  have he : ASDGeometry.openEndMap (d := disk) false z = p.val := by
    simpa only [z, ASDGeometry.openEndMap, Bool.false_eq_true, ↓reduceIte,
      Completion.innerOpenEnd, Completion.innerEndMap, Completion.positiveTimeToEndTime] using hp
  have hz : ASDGeometry.openEndMap (d := disk) false z ∉ range (Completion.surfaceMap disk) :=
    he ▸ p.property
  exact (hregion p).mpr ⟨z,hz,hT.trans_le ht,Subtype.ext he⟩

theorem incomingComplementTail_contains (G : Completion.Geometry disk)
    (region : Set (ASDGeometry.Complement G)) (r : ASDGeometry.Complement G → ℝ)
    (hregion : ∀ p, p ∈ region ↔
      ∃ (z : UnitS3 × Completion.PositiveTime)
        (hz : ASDGeometry.openEndMap (d := disk) false z ∉ range (Completion.surfaceMap disk)),
        1 < z.2.val ∧ ASDGeometry.endPoint G false z hz = p)
    (hr : ∀ (z : UnitS3 × Completion.PositiveTime)
        (hz : ASDGeometry.openEndMap (d := disk) false z ∉ range (Completion.surfaceMap disk)),
        1 < z.2.val → r (ASDGeometry.endPoint G false z hz) = z.2.val)
    (T : ℝ) (p : ASDGeometry.Complement G) (hp : p ∈ region) (ht : T ≤ r p) :
    p ∈ incomingComplementTail G T := by
  obtain ⟨z,hz,hzt,hzp⟩ := (hregion p).mp hp
  have hrt := hr z hz hzt
  rw [hzp] at hrt
  refine ⟨(Completion.innerBoundary disk z.1, Completion.positiveTimeToEndTime z.2),
    ⟨⟨z.1,rfl⟩,?_⟩,?_⟩
  · change T ≤ z.2.val
    rwa [← hrt]
  · simpa only [ASDGeometry.endPoint, ASDGeometry.openEndMap, Bool.false_eq_true, ↓reduceIte,
      Completion.innerOpenEnd, Completion.innerEndMap] using congrArg Subtype.val hzp

theorem originalIncomingScalarCutoff (G : Completion.Geometry disk)
    (region : Set (ASDGeometry.Complement G)) (r : ASDGeometry.Complement G → ℝ)
    (hopen : IsOpen region)
    (hregion : ∀ p, p ∈ region ↔
      ∃ (z : UnitS3 × Completion.PositiveTime)
        (hz : ASDGeometry.openEndMap (d := disk) false z ∉ range (Completion.surfaceMap disk)),
        1 < z.2.val ∧ ASDGeometry.endPoint G false z hz = p)
    (hr : ∀ (z : UnitS3 × Completion.PositiveTime)
        (hz : ASDGeometry.openEndMap (d := disk) false z ∉ range (Completion.surfaceMap disk)),
        1 < z.2.val → r (ASDGeometry.endPoint G false z hz) = z.2.val) :
    ∃ χ : ASDGeometry.Complement G → ℝ,
      ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ χ ∧
      (∀ p, 0 ≤ χ p ∧ χ p ≤ 1) ∧
      (∀ p ∉ region, χ =ᶠ[𝓝 p] 0) ∧
      (∀ p ∈ region, 2 ≤ r p → χ p = 1) ∧ tsupport χ ⊆ region := by
  letI : LocallyCompactSpace (ASDGeometry.Complement G) :=
    ChartedSpace.locallyCompactSpace (Model 4) (ASDGeometry.Complement G)
  have ht := incomingComplementTail_isClosed G 2 (by norm_num)
  have hsub := incomingComplementTail_subset_region G region hregion 2 (by norm_num)
  have hdisj : Disjoint regionᶜ (incomingComplementTail G 2) :=
    Set.disjoint_left.mpr fun p hp hq => hp (hsub hq)
  obtain ⟨f,hzero,hone,hbound⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed
    (𝓡 4) hopen.isClosed_compl ht hdisj (n := ⊤)
  have hz : ∀ p ∉ region, (f : ASDGeometry.Complement G → ℝ) =ᶠ[𝓝 p] 0 :=
    fun p hp => hzero.filter_mono (nhds_le_nhdsSet hp)
  refine ⟨f,f.contMDiff,hbound,hz,?_,?_⟩
  · intro p hp hrp
    exact hone.self_of_nhdsSet p (incomingComplementTail_contains G region r hregion hr 2 p hp hrp)
  · intro p hp
    by_contra hn
    exact ((notMem_tsupport_iff_eventuallyEq).mpr (hz p hn)) hp

#print axioms originalIncomingScalarCutoff
run_cmd Lean.logInfo "AGY30:ORIGINAL_INCOMING_SMOOTH_SCALAR_CUTOFF_END_NOT_PASS"
end OriginalIncomingTail

section SmoothZeroTensor
universe w
variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (Model n) M]
  [IsManifold (𝓡 n) ∞ M]
  {F : Type v} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type w} [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V (𝓡 n)]

set_option maxHeartbeats 300000 in
theorem smoothZeroTensor_of_contMDiff_section
    (a : CovariantSobolev.Tensor (n := n) (V := V) 0)
    (ha : ContMDiff (𝓡 n) ((𝓡 n).prod 𝓘(ℝ,F)) ∞
      (fun p => (⟨p,a p 0⟩ : TotalSpace F V))) : CovariantSobolev.SmoothTensor F a := by
  intro q index
  let e := trivializationAt F V q
  have hc : ContMDiffOn (𝓡 n) 𝓘(ℝ,F) ∞
      (fun p => (e (⟨p,a p 0⟩ : TotalSpace F V)).2) e.baseSet :=
    e.contMDiffOn_section_baseSet_iff.mp ha.contMDiffOn
  have hchart : ContMDiffOn 𝓘(ℝ,Model n) (𝓡 n) ∞ (extChartAt (𝓡 n) q).symm
      ((extChartAt (𝓡 n) q).target ∩ (extChartAt (𝓡 n) q).symm ⁻¹' e.baseSet) :=
    (contMDiffOn_extChartAt_symm (I := 𝓡 n) (n := ∞) q).mono inter_subset_left
  have hf := hc.comp hchart (fun z hz => hz.2)
  apply hf.contDiffOn.congr
  intro z hz
  dsimp only [Function.comp_def]
  have he : a ((extChartAt (𝓡 n) q).symm z)
      (fun j => chartFrame q z (index j)) = a ((extChartAt (𝓡 n) q).symm z) 0 :=
    congrArg (a _) (Subsingleton.elim _ _)
  rw [he]

theorem cutoff_zero_tensor_smooth
    (region : Set M) (hopen : IsOpen region) (χ : M → ℝ)
    (hχ : ContMDiff (𝓡 n) 𝓘(ℝ,ℝ) ∞ χ) (hsupp : tsupport χ ⊆ region)
    (ζ : CovariantSobolev.Tensor (n := n) (V := V) 0)
    (hζ : ContMDiffOn (𝓡 n) ((𝓡 n).prod 𝓘(ℝ,F)) ∞
      (fun p => (⟨p,ζ p 0⟩ : TotalSpace F V)) region) :
    CovariantSobolev.SmoothTensor F (fun p => χ p • ζ p) := by
  apply smoothZeroTensor_of_contMDiff_section
  exact hχ.contMDiffOn.smul_section_of_tsupport hopen hsupp hζ

#print axioms cutoff_zero_tensor_smooth
end SmoothZeroTensor

section ActualCompactScalarGraph
variable {H E : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem selfadjoint_graph_inner (T : H →ₗ.[ℝ] H) (hT : T.adjoint = T)
    {x y z w : H} (hxy : (x,y) ∈ T.graph) (hzw : (z,w) ∈ T.graph) :
    inner ℝ y z = inner ℝ x w := by
  have hsa : IsSelfAdjoint T := LinearPMap.isSelfAdjoint_def.mpr hT
  have hf : T.IsFormalAdjoint T := by
    simpa only [hT] using (LinearPMap.adjoint_isFormalAdjoint (T := T) hsa.dense_domain)
  obtain ⟨a,hax,hay⟩ := T.mem_graph_iff.mp hxy
  obtain ⟨b,hbz,hbw⟩ := T.mem_graph_iff.mp hzw
  simpa only [hax,hay,hbz,hbw] using hf a b

def compactScalarSquare (T : H →ₗ.[ℝ] H) (ι : E →ₗᵢ[ℝ] H) (x y : E) : Prop :=
  ∃ u : H, (ι x,u) ∈ T.graph ∧ (u,ι y) ∈ T.graph

theorem compactScalarSquare_inner (T : H →ₗ.[ℝ] H) (hT : T.adjoint = T)
    (ι : E →ₗᵢ[ℝ] H) {x y z w : E}
    (hxy : compactScalarSquare T ι x y) (hzw : compactScalarSquare T ι z w) :
    inner ℝ y z = inner ℝ x w := by
  obtain ⟨a,hxa,hay⟩ := hxy
  obtain ⟨b,hzb,hbw⟩ := hzw
  rw [← ι.inner_map_map y z, ← ι.inner_map_map x w]
  exact (selfadjoint_graph_inner T hT hay hzb).trans
    (selfadjoint_graph_inner T hT hxa hbw)

end ActualCompactScalarGraph

section ComplexifiedPhysicalScalarGraph
variable {H E : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {V : Type v} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]

set_option maxHeartbeats 300000 in
theorem complexifiedScalarSquare_graph_inner
    (T : H →ₗ.[ℝ] H) (hT : T.adjoint = T) (ι : E →ₗᵢ[ℝ] H)
    (read : V ≃ₗᵢ[ℝ] WithLp 2 (E × E)) (TB : V →ₗ.[ℂ] V)
    (hTB : ∀ x y, (x,y) ∈ TB.graph ↔
      compactScalarSquare T ι (WithLp.ofLp (read x)).1 (WithLp.ofLp (read y)).1 ∧
      compactScalarSquare T ι (WithLp.ofLp (read x)).2 (WithLp.ofLp (read y)).2) :
    ∀ {x y z w : V}, (x,y) ∈ TB.graph → (z,w) ∈ TB.graph →
      inner ℂ y z = inner ℂ x w := by
  letI : InnerProductSpace ℝ V := InnerProductSpace.complexToReal
  have hr {x y z w : V} (hx : (x,y) ∈ TB.graph) (hz : (z,w) ∈ TB.graph) :
      inner ℝ y z = inner ℝ x w := by
    rw [← read.inner_map_map y z, ← read.inner_map_map x w,
      WithLp.prod_inner_apply, WithLp.prod_inner_apply]
    exact congrArg₂ (fun a b : ℝ => a+b)
      (compactScalarSquare_inner T hT ι (hTB x y |>.mp hx).1 (hTB z w |>.mp hz).1)
      (compactScalarSquare_inner T hT ι (hTB x y |>.mp hx).2 (hTB z w |>.mp hz).2)
  intro x y z w hx hz
  apply Complex.ext
  · exact hr hx hz
  · have hIz : ((Complex.I:ℂ) • z, (Complex.I:ℂ) • w) ∈ TB.graph := by
      simpa only [Prod.smul_mk] using TB.graph.smul_mem (Complex.I:ℂ) hz
    have hi := hr hx hIz
    change (inner ℂ y ((Complex.I:ℂ) • z)).re = (inner ℂ x ((Complex.I:ℂ) • w)).re at hi
    simp only [inner_smul_right, Complex.mul_re, Complex.I_re, Complex.I_im,
      zero_mul, one_mul, zero_sub] at hi
    exact neg_inj.mp hi

end ComplexifiedPhysicalScalarGraph

section SameScalarEndKernels
variable {V : Type v} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]

theorem scalarZeroGraph_coefficient (TB : V →ₗ.[ℂ] V)
    (b : HilbertBasis ℕ ℂ V) (freq : ℕ → ℝ)
    (hsym : ∀ {x y z w : V}, (x,y) ∈ TB.graph → (z,w) ∈ TB.graph →
      inner ℂ y z = inner ℂ x w)
    (heig : ∀ j, (b j, (freq j : ℂ)^2 • b j) ∈ TB.graph)
    {u : V} (hu : (u,0) ∈ TB.graph) (j : ℕ) (hf : freq j ≠ 0) :
    b.repr u j = 0 := by
  have hh := hsym (heig j) hu
  simp only [inner_smul_left, inner_zero_right, map_pow, Complex.conj_ofReal,
    ← HilbertBasis.repr_apply_apply] at hh
  have hn : (freq j : ℂ)^2 ≠ 0 := pow_ne_zero 2 (by exact_mod_cast hf)
  exact (mul_eq_zero.mp hh).resolve_left hn

theorem sameScalarEndZeroGraph (TB : Bool → V →ₗ.[ℂ] V)
    (b : Bool → HilbertBasis ℕ ℂ V) (freq : Bool → ℕ → ℝ) (γ : ℝ) (hγ : 0 < γ)
    (hsym : ∀ e, ∀ {x y z w : V}, (x,y) ∈ (TB e).graph → (z,w) ∈ (TB e).graph →
      inner ℂ y z = inner ℂ x w)
    (heig : ∀ e j, (b e j, (freq e j : ℂ)^2 • b e j) ∈ (TB e).graph)
    (hgap : ∀ e j, γ ≤ freq e j ∨ (e = false ∧ j = 0 ∧ freq e j = 0))
    (hf0 : freq false 0 = 0) :
    ∀ e u, (u,0) ∈ (TB e).graph ↔ if e then u = 0 else ∃ c : ℂ, u = c • b false 0 := by
  have hne (e : Bool) (j : ℕ) (h : e = true ∨ j ≠ 0) : freq e j ≠ 0 := by
    intro hz
    rcases hgap e j with hg | ⟨hef,hj,hf⟩
    · linarith
    · rcases h with he | he <;> simp_all
  intro e u
  cases e with
  | true =>
    simp only [Bool.true_eq, ↓reduceIte]
    constructor
    · intro hu
      apply (b true).repr.injective
      ext j
      simpa using
        scalarZeroGraph_coefficient (TB true) (b true) (freq true) (hsym true)
          (heig true) hu j (hne true j (Or.inl rfl))
    · rintro rfl
      exact (TB true).graph.zero_mem
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    constructor
    · intro hu
      refine ⟨(b false).repr u 0, ?_⟩
      apply (b false).repr.injective
      ext j
      by_cases hj : j = 0
      · subst j
        simp [map_smul, HilbertBasis.repr_self]
      · have hc := scalarZeroGraph_coefficient (TB false) (b false) (freq false) (hsym false)
          (heig false) hu j (hne false j (Or.inr hj))
        simp [map_smul, HilbertBasis.repr_self, hc, hj, Ne.symm hj]
    · rintro ⟨c,rfl⟩
      have hz := heig false 0
      simp only [hf0, Complex.ofReal_zero, zero_pow (by norm_num : 2 ≠ 0), zero_smul] at hz
      simpa only [Prod.smul_mk, smul_zero] using (TB false).graph.smul_mem c hz

#print axioms complexifiedScalarSquare_graph_inner
#print axioms sameScalarEndZeroGraph
end SameScalarEndKernels

section PhysicalRealScalarKernel
variable {E H : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {V : Type v} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

theorem complexScalarRead_smul
    (read : V ≃ₗᵢ[ℝ] WithLp 2 (E × E))
    (hI : ∀ v : V, let xy := WithLp.ofLp (read v);
      read ((Complex.I:ℂ) • v) = WithLp.toLp 2 (-xy.2,xy.1))
    (c : ℂ) (v : V) :
    read (c • v) = WithLp.toLp 2
      (c.re • (WithLp.ofLp (read v)).1 - c.im • (WithLp.ofLp (read v)).2,
       c.im • (WithLp.ofLp (read v)).1 + c.re • (WithLp.ofLp (read v)).2) := by
  have he : c • v = c.re • v + c.im • ((Complex.I:ℂ) • v) := by
    calc
      c • v = ((c.re:ℂ) + (c.im:ℂ)*Complex.I) • v := by rw [Complex.re_add_im]
      _ = _ := by simp only [add_smul, mul_smul, ← Complex.coe_algebraMap, algebraMap_smul]
  rw [he, map_add, map_smul, map_smul, hI]
  apply WithLp.ofLp_injective 2
  ext <;> simp [sub_eq_add_neg, add_comm]

theorem compactScalarSquare_zero (T : H →ₗ.[ℝ] H) (ι : E →ₗᵢ[ℝ] H) :
    compactScalarSquare T ι 0 0 := by
  refine ⟨0,?_,?_⟩ <;> simpa using T.graph.zero_mem

theorem compactScalarSquare_smul (T : H →ₗ.[ℝ] H) (ι : E →ₗᵢ[ℝ] H)
    {x y : E} (h : compactScalarSquare T ι x y) (c : ℝ) :
    compactScalarSquare T ι (c • x) (c • y) := by
  obtain ⟨a,hx,hy⟩ := h
  refine ⟨c • a,?_,?_⟩
  · simpa only [Prod.smul_mk,map_smul] using T.graph.smul_mem c hx
  · simpa only [Prod.smul_mk,map_smul] using T.graph.smul_mem c hy

theorem compactScalarSquare_complexLift
    (T : H →ₗ.[ℝ] H) (ι : E →ₗᵢ[ℝ] H)
    (read : V ≃ₗᵢ[ℝ] WithLp 2 (E × E)) (TB : V →ₗ.[ℂ] V)
    (hTB : ∀ x y, (x,y) ∈ TB.graph ↔
      compactScalarSquare T ι (WithLp.ofLp (read x)).1 (WithLp.ofLp (read y)).1 ∧
      compactScalarSquare T ι (WithLp.ofLp (read x)).2 (WithLp.ofLp (read y)).2)
    (x : E) : compactScalarSquare T ι x 0 ↔
      (read.symm (WithLp.toLp 2 (x,0)), 0) ∈ TB.graph := by
  rw [hTB]
  simp only [LinearIsometryEquiv.apply_symm_apply, WithLp.ofLp_toLp, map_zero,
    WithLp.ofLp_zero, Prod.fst_zero, Prod.snd_zero]
  exact (and_iff_left (compactScalarSquare_zero T ι)).symm

theorem physicalScalarC_zeroGraph
    (T : H →ₗ.[ℝ] H) (ι : E →ₗᵢ[ℝ] H)
    (read : V ≃ₗᵢ[ℝ] WithLp 2 (E × E)) (TB : V →ₗ.[ℂ] V)
    (hTB : ∀ x y, (x,y) ∈ TB.graph ↔
      compactScalarSquare T ι (WithLp.ofLp (read x)).1 (WithLp.ofLp (read y)).1 ∧
      compactScalarSquare T ι (WithLp.ofLp (read x)).2 (WithLp.ofLp (read y)).2)
    (hzero : ∀ u, (u,0) ∈ TB.graph ↔ u = 0) :
    ∀ x, compactScalarSquare T ι x 0 ↔ x = 0 := by
  intro x
  constructor
  · intro hx
    have h := (hzero _).mp ((compactScalarSquare_complexLift T ι read TB hTB x).mp hx)
    have hh := congrArg (fun v => (WithLp.ofLp (read v)).1) h
    simpa using hh
  · rintro rfl
    exact compactScalarSquare_zero T ι

theorem physicalScalarR_zeroGraph
    (T : H →ₗ.[ℝ] H) (ι : E →ₗᵢ[ℝ] H)
    (read : V ≃ₗᵢ[ℝ] WithLp 2 (E × E)) (TB : V →ₗ.[ℂ] V)
    (hTB : ∀ x y, (x,y) ∈ TB.graph ↔
      compactScalarSquare T ι (WithLp.ofLp (read x)).1 (WithLp.ofLp (read y)).1 ∧
      compactScalarSquare T ι (WithLp.ofLp (read x)).2 (WithLp.ofLp (read y)).2)
    (hI : ∀ v : V, let xy := WithLp.ofLp (read v);
      read ((Complex.I:ℂ) • v) = WithLp.toLp 2 (-xy.2,xy.1))
    (v0 : V) (color : E) (scale : ℝ) (hscale : 0 < scale)
    (hv0 : read v0 = WithLp.toLp 2 (scale • color,0))
    (hzero : ∀ u, (u,0) ∈ TB.graph ↔ ∃ c : ℂ, u = c • v0) :
    ∀ x, compactScalarSquare T ι x 0 ↔ ∃ c : ℝ, x = c • color := by
  intro x
  constructor
  · intro hx
    obtain ⟨c,hc⟩ := (hzero _).mp ((compactScalarSquare_complexLift T ι read TB hTB x).mp hx)
    have hh := congrArg (fun v => (WithLp.ofLp (read v)).1) hc
    rw [complexScalarRead_smul read hI c v0, hv0] at hh
    simp only [LinearIsometryEquiv.apply_symm_apply, WithLp.ofLp_toLp, smul_zero,
      sub_zero, smul_smul] at hh
    exact ⟨c.re*scale,hh⟩
  · rintro ⟨c,rfl⟩
    have hz : (v0,0) ∈ TB.graph := (hzero v0).mpr ⟨1,by simp⟩
    have hb := ((hTB v0 0).mp hz).1
    simp only [hv0, WithLp.ofLp_toLp, map_zero, WithLp.ofLp_zero, Prod.fst_zero] at hb
    have hs := compactScalarSquare_smul T ι hb (c/scale)
    simpa only [smul_smul, div_mul_cancel₀ c hscale.ne', smul_zero] using hs

#print axioms physicalScalarC_zeroGraph
#print axioms physicalScalarR_zeroGraph
end PhysicalRealScalarKernel

section CompactScalarSpectralEnergy
variable {V : Type v} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]

theorem scalarGraph_coefficient (TB : V →ₗ.[ℂ] V)
    (b : HilbertBasis ℕ ℂ V) (freq : ℕ → ℝ)
    (hsym : ∀ {x y z w : V}, (x,y) ∈ TB.graph → (z,w) ∈ TB.graph →
      inner ℂ y z = inner ℂ x w)
    (heig : ∀ j, (b j, (freq j : ℂ)^2 • b j) ∈ TB.graph)
    {u y : V} (hu : (u,y) ∈ TB.graph) (j : ℕ) :
    b.repr y j = (freq j : ℂ)^2 * b.repr u j := by
  have hh := hsym (heig j) hu
  simpa only [inner_smul_left, map_pow, Complex.conj_ofReal,
    ← HilbertBasis.repr_apply_apply] using hh.symm

set_option maxHeartbeats 300000 in
theorem scalarGraph_energy_hasSum (TB : V →ₗ.[ℂ] V)
    (b : HilbertBasis ℕ ℂ V) (freq : ℕ → ℝ)
    (hsym : ∀ {x y z w : V}, (x,y) ∈ TB.graph → (z,w) ∈ TB.graph →
      inner ℂ y z = inner ℂ x w)
    (heig : ∀ j, (b j, (freq j : ℂ)^2 • b j) ∈ TB.graph)
    {u y : V} (hu : (u,y) ∈ TB.graph) :
    HasSum (fun j => freq j ^ 2 * ‖b.repr u j‖ ^ 2) (inner ℂ u y).re := by
  have hterm (j : ℕ) : (inner ℂ u (b j) * inner ℂ (b j) y).re =
      freq j ^ 2 * ‖b.repr u j‖ ^ 2 := by
    have hc := scalarGraph_coefficient TB b freq hsym heig hu j
    have hi : inner ℂ u (b j) = (starRingEnd ℂ) (b.repr u j) := by
      rw [HilbertBasis.repr_apply_apply, inner_conj_symm]
    rw [hi, ← HilbertBasis.repr_apply_apply, hc, Complex.sq_norm]
    simp only [pow_two, Complex.mul_re, Complex.mul_im, Complex.conj_re,
      Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im, Complex.normSq_apply,
      mul_zero, zero_mul, sub_zero, add_zero]
    ring
  simpa only [hterm] using Complex.hasSum_re (b.hasSum_inner_mul_inner u y)

theorem scalarGraph_spectral_poincare (TB : V →ₗ.[ℂ] V)
    (b : HilbertBasis ℕ ℂ V) (freq : ℕ → ℝ) (γ : ℝ) (hγ : 0 < γ)
    (hsym : ∀ {x y z w : V}, (x,y) ∈ TB.graph → (z,w) ∈ TB.graph →
      inner ℂ y z = inner ℂ x w)
    (heig : ∀ j, (b j, (freq j : ℂ)^2 • b j) ∈ TB.graph)
    {u y : V} (hu : (u,y) ∈ TB.graph)
    (hgap : ∀ j, γ ≤ freq j ∨ b.repr u j = 0) :
    γ^2 * ‖u‖^2 ≤ (inner ℂ u y).re := by
  have hnorm : HasSum (fun j => ‖b.repr u j‖^2) (‖u‖^2) := by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two, b.repr.norm_map] using
      lp.hasSum_norm (p := (2:ℝ≥0∞)) (by norm_num) (b.repr u)
  apply hasSum_le _ (hnorm.mul_left (γ^2)) (scalarGraph_energy_hasSum TB b freq hsym heig hu)
  intro j
  rcases hgap j with hf | hz
  · have hs : γ^2 ≤ freq j ^ 2 := by nlinarith
    exact mul_le_mul_of_nonneg_right hs (sq_nonneg _)
  · simp [hz]

theorem sameScalarEnds_spectral_poincare
    (TB : Bool → V →ₗ.[ℂ] V) (b : Bool → HilbertBasis ℕ ℂ V)
    (freq : Bool → ℕ → ℝ) (γ : ℝ) (hγ : 0 < γ)
    (hsym : ∀ e, ∀ {x y z w : V}, (x,y) ∈ (TB e).graph → (z,w) ∈ (TB e).graph →
      inner ℂ y z = inner ℂ x w)
    (heig : ∀ e j, (b e j, (freq e j : ℂ)^2 • b e j) ∈ (TB e).graph)
    (hgap : ∀ e j, γ ≤ freq e j ∨ (e = false ∧ j = 0 ∧ freq e j = 0)) :
    ∀ e {u y : V}, (u,y) ∈ (TB e).graph →
      (e = false → (b e).repr u 0 = 0) → γ^2 * ‖u‖^2 ≤ (inner ℂ u y).re := by
  intro e u y hu hperp
  apply scalarGraph_spectral_poincare (TB e) (b e) (freq e) γ hγ (hsym e) (heig e) hu
  intro j
  rcases hgap e j with hf | ⟨he,hj,hfreq⟩
  · exact Or.inl hf
  · subst j
    exact Or.inr (hperp he)

#print axioms sameScalarEnds_spectral_poincare
end CompactScalarSpectralEnergy

section PhysicalScalarEnergy
variable {E H : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {V : Type v} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]

theorem compactScalarSquare_energy (T : H →ₗ.[ℝ] H) (hT : T.adjoint = T)
    (ι : E →ₗᵢ[ℝ] H) {x y : E} {w : H}
    (hx : (ι x,w) ∈ T.graph) (hy : (w,ι y) ∈ T.graph) : inner ℝ x y = ‖w‖^2 := by
  rw [← ι.inner_map_map x y, ← selfadjoint_graph_inner T hT hx hy,
    real_inner_self_eq_norm_sq]

set_option maxHeartbeats 300000 in
theorem realScalarLift_perp_zeromode
    (read : V ≃ₗᵢ[ℝ] WithLp 2 (E × E))
    (hI : ∀ v : V, let xy := WithLp.ofLp (read v);
      read ((Complex.I:ℂ) • v) = WithLp.toLp 2 (-xy.2,xy.1))
    (v0 : V) (color : E) (scale : ℝ)
    (hv0 : read v0 = WithLp.toLp 2 (scale • color,0))
    (x : E) (hx : inner ℝ color x = 0) :
    inner ℂ v0 (read.symm (WithLp.toLp 2 (x,0))) = 0 := by
  letI : InnerProductSpace ℝ V := InnerProductSpace.complexToReal
  let u := read.symm (WithLp.toLp 2 (x,0))
  have hre := read.inner_map_map v0 u
  simp only [hv0,u,LinearIsometryEquiv.apply_symm_apply,WithLp.prod_inner_apply,
    WithLp.ofLp_toLp,real_inner_smul_left,inner_zero_left,inner_zero_right,add_zero,hx,mul_zero] at hre
  change 0 = (inner ℂ v0 u).re at hre
  have hIv : read ((Complex.I:ℂ) • v0) = WithLp.toLp 2 (0,scale • color) := by
    simpa only [hv0,WithLp.ofLp_toLp,neg_zero] using hI v0
  have him := read.inner_map_map ((Complex.I:ℂ) • v0) u
  simp only [hIv,u,LinearIsometryEquiv.apply_symm_apply,WithLp.prod_inner_apply,
    WithLp.ofLp_toLp,inner_zero_left,inner_zero_right,add_zero] at him
  change 0 = (inner ℂ ((Complex.I:ℂ) • v0) u).re at him
  simp [inner_smul_left, Complex.mul_re] at him
  exact Complex.ext hre.symm him.symm

set_option maxHeartbeats 300000 in
theorem physicalScalarSquare_spectral_poincare
    (T : H →ₗ.[ℝ] H) (hT : T.adjoint = T) (ι : E →ₗᵢ[ℝ] H)
    (read : V ≃ₗᵢ[ℝ] WithLp 2 (E × E)) (TB : V →ₗ.[ℂ] V)
    (hTB : ∀ x y, (x,y) ∈ TB.graph ↔
      compactScalarSquare T ι (WithLp.ofLp (read x)).1 (WithLp.ofLp (read y)).1 ∧
      compactScalarSquare T ι (WithLp.ofLp (read x)).2 (WithLp.ofLp (read y)).2)
    (b : HilbertBasis ℕ ℂ V) (freq : ℕ → ℝ) (γ : ℝ) (hγ : 0 < γ)
    (heig : ∀ j, (b j, (freq j : ℂ)^2 • b j) ∈ TB.graph)
    {x y : E} {w : H} (hx : (ι x,w) ∈ T.graph) (hy : (w,ι y) ∈ T.graph)
    (hgap : ∀ j, γ ≤ freq j ∨ b.repr (read.symm (WithLp.toLp 2 (x,0))) j = 0) :
    γ^2 * ‖x‖^2 ≤ ‖w‖^2 := by
  letI : InnerProductSpace ℝ V := InnerProductSpace.complexToReal
  let u := read.symm (WithLp.toLp 2 (x,0))
  let v := read.symm (WithLp.toLp 2 (y,0))
  have hgraph : (u,v) ∈ TB.graph := by
    apply (hTB u v).mpr
    simpa only [u,v,LinearIsometryEquiv.apply_symm_apply,WithLp.ofLp_toLp] using
      And.intro (show compactScalarSquare T ι x y from ⟨w,hx,hy⟩) (compactScalarSquare_zero T ι)
  have hs : ∀ {a b c d : V}, (a,b) ∈ TB.graph → (c,d) ∈ TB.graph →
      inner ℂ b c = inner ℂ a d :=
    complexifiedScalarSquare_graph_inner T hT ι read TB hTB
  have hbound := scalarGraph_spectral_poincare TB b freq γ hγ hs heig hgraph hgap
  have hn : ‖u‖ = ‖x‖ := by
    rw [← read.norm_map u]
    simp only [u,LinearIsometryEquiv.apply_symm_apply,WithLp.norm_toLp_fst]
  have hi := read.inner_map_map u v
  simp only [u,v,LinearIsometryEquiv.apply_symm_apply,WithLp.prod_inner_apply,
    WithLp.ofLp_toLp,inner_zero_left,add_zero] at hi
  change inner ℝ x y = (inner ℂ u v).re at hi
  rw [hn, ← hi, compactScalarSquare_energy T hT ι hx hy] at hbound
  exact hbound

#print axioms physicalScalarSquare_spectral_poincare
end PhysicalScalarEnergy

section ClosedPhysicalScalarSquare
variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

set_option maxHeartbeats 300000 in
theorem selfadjoint_square_graph_isClosed (T : H →ₗ.[ℝ] H) (hT : T.adjoint = T) :
    IsClosed {p : H × H | ∃ w : H, (p.1,w) ∈ T.graph ∧ (w,p.2) ∈ T.graph} := by
  apply IsSeqClosed.isClosed
  intro f p hmem hlim
  choose w hw1 hw2 using hmem
  have hx : Tendsto (fun n => (f n).1) atTop (𝓝 p.1) :=
    (continuous_fst.tendsto p).comp hlim
  have hy : Tendsto (fun n => (f n).2) atTop (𝓝 p.2) :=
    (continuous_snd.tendsto p).comp hlim
  have he (m n : ℕ) : ‖w m-w n‖^2 ≤ ‖(f m).1-(f n).1‖ * ‖(f m).2-(f n).2‖ := by
    have hh := selfadjoint_graph_inner T hT (T.graph.sub_mem (hw1 m) (hw1 n))
      (T.graph.sub_mem (hw2 m) (hw2 n))
    change inner ℝ (w m-w n) (w m-w n) =
      inner ℝ ((f m).1-(f n).1) ((f m).2-(f n).2) at hh
    rw [real_inner_self_eq_norm_sq] at hh
    rw [hh]
    exact real_inner_le_norm _ _
  have hcw : CauchySeq w := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨Nx,hNx⟩ := Metric.cauchySeq_iff.mp hx.cauchySeq ε hε
    obtain ⟨Ny,hNy⟩ := Metric.cauchySeq_iff.mp hy.cauchySeq ε hε
    refine ⟨max Nx Ny, fun m hm n hn => ?_⟩
    have hdx := hNx m (le_trans (le_max_left _ _) hm) n (le_trans (le_max_left _ _) hn)
    have hdy := hNy m (le_trans (le_max_right _ _) hm) n (le_trans (le_max_right _ _) hn)
    rw [dist_eq_norm] at hdx hdy ⊢
    have hp : ‖(f m).1-(f n).1‖ * ‖(f m).2-(f n).2‖ < ε^2 := by
      calc
        _ ≤ ‖(f m).1-(f n).1‖ * ε := mul_le_mul_of_nonneg_left hdy.le (norm_nonneg _)
        _ < ε*ε := mul_lt_mul_of_pos_right hdx hε
        _ = _ := by ring
    have hh := (he m n).trans_lt hp
    nlinarith [norm_nonneg (w m-w n)]
  obtain ⟨a,ha⟩ := cauchySeq_tendsto_of_complete hcw
  have hclosed : IsClosed (T.graph : Set (H × H)) :=
    (LinearPMap.isSelfAdjoint_def.mpr hT).isClosed
  exact ⟨a,hclosed.mem_of_tendsto (hx.prodMk_nhds ha) (Eventually.of_forall hw1),
    hclosed.mem_of_tendsto (ha.prodMk_nhds hy) (Eventually.of_forall hw2)⟩

theorem compactScalarSquare_graph_isClosed {E : Type u}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (T : H →ₗ.[ℝ] H) (hT : T.adjoint = T) (ι : E →ₗᵢ[ℝ] H) :
    IsClosed {p : E × E | compactScalarSquare T ι p.1 p.2} :=
  (selfadjoint_square_graph_isClosed T hT).preimage
    ((ι.continuous.comp continuous_fst).prodMk (ι.continuous.comp continuous_snd))

#print axioms compactScalarSquare_graph_isClosed
end ClosedPhysicalScalarSquare

section ClosedComplexifiedScalarGraph
variable {H E : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {V : Type v} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]

theorem complexifiedScalarSquare_graph_isClosed
    (T : H →ₗ.[ℝ] H) (hT : T.adjoint = T) (ι : E →ₗᵢ[ℝ] H)
    (read : V ≃ₗᵢ[ℝ] WithLp 2 (E × E)) (TB : V →ₗ.[ℂ] V)
    (hTB : ∀ x y, (x,y) ∈ TB.graph ↔
      compactScalarSquare T ι (WithLp.ofLp (read x)).1 (WithLp.ofLp (read y)).1 ∧
      compactScalarSquare T ι (WithLp.ofLp (read x)).2 (WithLp.ofLp (read y)).2) :
    TB.IsClosed := by
  have hr : Continuous (fun x : V => WithLp.ofLp (read x)) :=
    (WithLp.prod_continuous_ofLp 2 E E).comp read.continuous
  have h1 := (compactScalarSquare_graph_isClosed T hT ι).preimage
    ((((continuous_fst.comp hr).comp continuous_fst) : Continuous (fun p : V × V =>
      (WithLp.ofLp (read p.1)).1)).prodMk ((continuous_fst.comp hr).comp continuous_snd))
  have h2 := (compactScalarSquare_graph_isClosed T hT ι).preimage
    ((((continuous_snd.comp hr).comp continuous_fst) : Continuous (fun p : V × V =>
      (WithLp.ofLp (read p.1)).2)).prodMk ((continuous_snd.comp hr).comp continuous_snd))
  have heq : (TB.graph : Set (V × V)) =
      {p : V × V | compactScalarSquare T ι (WithLp.ofLp (read p.1)).1 (WithLp.ofLp (read p.2)).1} ∩
      {p : V × V | compactScalarSquare T ι (WithLp.ofLp (read p.1)).2 (WithLp.ofLp (read p.2)).2} :=
    Set.ext fun p => hTB p.1 p.2
  change IsClosed (TB.graph : Set (V × V))
  rw [heq]
  exact h1.inter h2

end ClosedComplexifiedScalarGraph

section FullScalarSpectralGraph
variable {V : Type v} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]

set_option maxHeartbeats 300000 in
theorem closedScalarGraph_iff_coefficients (TB : V →ₗ.[ℂ] V) (hclosed : TB.IsClosed)
    (b : HilbertBasis ℕ ℂ V) (freq : ℕ → ℝ)
    (hsym : ∀ {x y z w : V}, (x,y) ∈ TB.graph → (z,w) ∈ TB.graph →
      inner ℂ y z = inner ℂ x w)
    (heig : ∀ j, (b j, (freq j : ℂ)^2 • b j) ∈ TB.graph) :
    ∀ u y, (u,y) ∈ TB.graph ↔ ∀ j, b.repr y j = (freq j : ℂ)^2 * b.repr u j := by
  intro u y
  constructor
  · intro h j
    exact scalarGraph_coefficient TB b freq hsym heig h j
  · intro hc
    have hj (j : ℕ) : (b.repr u j • b j, b.repr y j • b j) ∈ TB.graph := by
      have hh := TB.graph.smul_mem (b.repr u j) (heig j)
      simpa only [Prod.smul_mk,smul_smul,hc j,mul_comm (b.repr u j)] using hh
    have hmem (s : Finset ℕ) :
        ((∑ j ∈ s, b.repr u j • b j), (∑ j ∈ s, b.repr y j • b j)) ∈ TB.graph := by
      classical
      induction s using Finset.induction_on with
      | empty => simpa using TB.graph.zero_mem
      | @insert j s hjs ih =>
        simpa only [Finset.sum_insert hjs,Prod.mk_add_mk] using TB.graph.add_mem (hj j) ih
    exact hclosed.mem_of_tendsto ((b.hasSum_repr u).prodMk_nhds (b.hasSum_repr y))
      (Eventually.of_forall hmem)

#print axioms complexifiedScalarSquare_graph_isClosed
#print axioms closedScalarGraph_iff_coefficients
end FullScalarSpectralGraph

section OriginalPhysicalReadoutUniqueness

/-- Two original Sobolev points realizing the same weighted physical tensor
are equal. This uses the existing original zero-jet theorem B54 on the same data. -/
theorem original_weighted_physical_realization_unique :
    ∀ {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
      (E : ASDSectors.FramedSU2Bundle.{u} disk G) (J : ASDAdjoint.Geometry E),
    letI := G.ambientCharts;
    letI := G.ambientManifold;
    letI := J.fiberBundle;
    letI := J.vectorBundle;
    letI := J.smoothBundle;
    letI : MeasurableSpace (ASDGeometry.Complement G) := borel _;
    ∀ {ν : ℕ} {omega : ℝ} (atlas : ASDAdjoint.OrbifoldAtlas E ν omega)
      (g : ASDGeometry.Metric G) (μ : ASDGeometry.VolumeMeasure G)
      (Aref : E.NativeConnection) (Dref : ASDAdjoint.NativeAdjointConnection E J Aref)
      (hμ : ASDGeometry.MetricVolumeCondition G g μ) (degree k : ℕ)
      (φ : ASDGeometry.Complement G → ℝ),
      (∀ p, φ p ≠ 0) →
      ∀ (x y : ASDDomains.Sobolev E J atlas g μ Aref Dref degree k)
        (a : ASDAdjoint.CovariantTensor E degree),
        ASDDomains.PhysicalRealization E J atlas g μ Aref Dref degree k φ x a →
        ASDDomains.PhysicalRealization E J atlas g μ Aref Dref degree k φ y a → x = y := by
  intro K disk G E J
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement G) := borel _
  intro ν omega atlas g μ Aref Dref hμ degree k φ hφ x y a hx hy
  apply AdjointZeroJetFaithfulness.zeroJet_injective E J atlas g μ Aref Dref degree k hμ
  apply Lp.ext
  unfold ASDDomains.PhysicalRealization at hx hy
  filter_upwards [hx,hy] with p hxp hyp
  have hh := congrArg (fun z => (φ p)⁻¹ • z) (hxp.symm.trans hyp)
  simpa only [smul_smul,inv_mul_cancel₀ (hφ p),one_smul] using hh

#print axioms original_weighted_physical_realization_unique

theorem original_weighted_physical_realization_unique_of_ae :
    ∀ {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
      (E : ASDSectors.FramedSU2Bundle.{u} disk G) (J : ASDAdjoint.Geometry E),
    letI := G.ambientCharts;
    letI := G.ambientManifold;
    letI := J.fiberBundle;
    letI := J.vectorBundle;
    letI := J.smoothBundle;
    letI : MeasurableSpace (ASDGeometry.Complement G) := borel _;
    ∀ {ν : ℕ} {omega : ℝ} (atlas : ASDAdjoint.OrbifoldAtlas E ν omega)
      (g : ASDGeometry.Metric G) (μ : ASDGeometry.VolumeMeasure G)
      (Aref : E.NativeConnection) (Dref : ASDAdjoint.NativeAdjointConnection E J Aref)
      (hμ : ASDGeometry.MetricVolumeCondition G g μ) (degree k : ℕ)
      (φ : ASDGeometry.Complement G → ℝ),
      (∀ p, φ p ≠ 0) →
      ∀ (x y : ASDDomains.Sobolev E J atlas g μ Aref Dref degree k)
        (a b : ASDAdjoint.CovariantTensor E degree),
        ASDDomains.PhysicalRealization E J atlas g μ Aref Dref degree k φ x a →
        ASDDomains.PhysicalRealization E J atlas g μ Aref Dref degree k φ y b →
        (∀ᵐ p ∂μ, a p = b p) → x = y := by
  intro K disk G E J
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement G) := borel _
  intro ν omega atlas g μ Aref Dref hμ degree k φ hφ x y a b hx hy hab
  apply original_weighted_physical_realization_unique E J atlas g μ Aref Dref hμ degree k φ hφ x y a hx
  unfold ASDDomains.PhysicalRealization at hy ⊢
  filter_upwards [hy,hab] with p hyp hp
  have he : CovariantWeakSobolev.weightedTensor ASDAdjoint.AdjointModel g
      ASDDomains.coefficientBasis (fun _ => 1) a p =
      CovariantWeakSobolev.weightedTensor ASDAdjoint.AdjointModel g
        ASDDomains.coefficientBasis (fun _ => 1) b p := by
    unfold CovariantWeakSobolev.weightedTensor
    rw [hp]
  exact he.trans hyp

#print axioms original_weighted_physical_realization_unique_of_ae
end OriginalPhysicalReadoutUniqueness

section FiniteScalarJetRestriction
variable {P : Type u} [MeasurableSpace P] (μ : Measure P)

def scalarJetRestrict {k m : ℕ} (h : k ≤ m) :
    CovariantSobolev.JetL2 (n := 4) (r := ASDDomains.coefficientDimension) μ 0 m →
      CovariantSobolev.JetL2 (n := 4) (r := ASDDomains.coefficientDimension) μ 0 k :=
  fun x => WithLp.toLp 2 fun j => x (j.castLE (Nat.succ_le_succ h))

theorem scalarJetRestrict_continuous {k m : ℕ} (h : k ≤ m) :
    Continuous (scalarJetRestrict μ h) := by
  unfold scalarJetRestrict
  apply (PiLp.continuous_toLp 2 _).comp
  exact continuous_pi fun j : Fin (k+1) => PiLp.continuous_apply 2 _ (j.castLE (Nat.succ_le_succ h))

def scalarJetRestrictCLM {k m : ℕ} (h : k ≤ m) :
    CovariantSobolev.JetL2 (n := 4) (r := ASDDomains.coefficientDimension) μ 0 m →L[ℝ]
      CovariantSobolev.JetL2 (n := 4) (r := ASDDomains.coefficientDimension) μ 0 k where
  toFun := scalarJetRestrict μ h
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := scalarJetRestrict_continuous μ h

theorem scalarJetRestrict_zero {k m : ℕ} (h : k ≤ m)
    (x : CovariantSobolev.JetL2 (n := 4) (r := ASDDomains.coefficientDimension) μ 0 m) :
    scalarJetRestrict μ h x 0 = x 0 := rfl

end FiniteScalarJetRestriction

section OriginalScalarSobolevRestriction

set_option maxHeartbeats 300000 in
theorem original_scalar_sobolev_restriction :
    ∀ {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
      (E : ASDSectors.FramedSU2Bundle.{u} disk G) (J : ASDAdjoint.Geometry E),
    letI := G.ambientCharts;
    letI := G.ambientManifold;
    letI := J.fiberBundle;
    letI := J.vectorBundle;
    letI := J.smoothBundle;
    letI : MeasurableSpace (ASDGeometry.Complement G) := borel _;
    ∀ {ν : ℕ} {omega : ℝ} (atlas : ASDAdjoint.OrbifoldAtlas E ν omega)
      (g : ASDGeometry.Metric G) (μ : ASDGeometry.VolumeMeasure G)
      (Aref : E.NativeConnection) (Dref : ASDAdjoint.NativeAdjointConnection E J Aref)
      (hμ : ASDGeometry.MetricVolumeCondition G g μ) (k m : ℕ) (h : k ≤ m),
      ∃ R : ASDDomains.Sobolev E J atlas g μ Aref Dref 0 m →
          ASDDomains.Sobolev E J atlas g μ Aref Dref 0 k,
        Continuous R ∧ Function.Injective R ∧
        (∀ x, (R x).val = scalarJetRestrict μ h x.val) ∧
        (∀ x, ASDDomains.zeroJet E J atlas g μ Aref Dref 0 k (R x) =
          ASDDomains.zeroJet E J atlas g μ Aref Dref 0 m x) ∧
        (∀ (φ : ASDGeometry.Complement G → ℝ) (x)
          (a : ASDAdjoint.CovariantTensor E 0),
          ASDDomains.PhysicalRealization E J atlas g μ Aref Dref 0 m φ x a →
          ASDDomains.PhysicalRealization E J atlas g μ Aref Dref 0 k φ (R x) a) := by
  intro K disk G E J
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement G) := borel _
  intro ν omega atlas g μ Aref Dref hμ k m h
  let lowerCore : ASDDomains.OrbifoldCore E J atlas g μ Aref Dref 0 m →
      ASDDomains.OrbifoldCore E J atlas g μ Aref Dref 0 k := fun a =>
    ⟨⟨a.val.val,a.val.property.1,
      fun j => a.val.property.2 (j.castLE (Nat.succ_le_succ h))⟩,a.property⟩
  have hcore (a : ASDDomains.OrbifoldCore E J atlas g μ Aref Dref 0 m) :
      scalarJetRestrict μ h (ASDDomains.jetMap E J atlas g μ Aref Dref 0 m a) =
        ASDDomains.jetMap E J atlas g μ Aref Dref 0 k (lowerCore a) := by
    rfl
  have hmem (x : ASDDomains.Sobolev E J atlas g μ Aref Dref 0 m) :
      scalarJetRestrict μ h x.val ∈ ASDDomains.SobolevJetSet E J atlas g μ Aref Dref 0 k := by
    have hh := mem_closure_image (scalarJetRestrict_continuous μ h).continuousAt x.property
    apply closure_mono (s := scalarJetRestrict μ h ''
      range (ASDDomains.jetMap E J atlas g μ Aref Dref 0 m)) ?_ hh
    rintro z ⟨w,⟨a,rfl⟩,rfl⟩
    exact ⟨lowerCore a,(hcore a).symm⟩
  let R : ASDDomains.Sobolev E J atlas g μ Aref Dref 0 m →
      ASDDomains.Sobolev E J atlas g μ Aref Dref 0 k := fun x => ⟨_,hmem x⟩
  have hz (x : ASDDomains.Sobolev E J atlas g μ Aref Dref 0 m) :
      ASDDomains.zeroJet E J atlas g μ Aref Dref 0 k (R x) =
        ASDDomains.zeroJet E J atlas g μ Aref Dref 0 m x := rfl
  refine ⟨R,?_,?_,fun x => rfl,hz,?_⟩
  · exact ((scalarJetRestrict_continuous μ h).comp continuous_subtype_val).subtype_mk _
  · intro x y hxy
    apply AdjointZeroJetFaithfulness.zeroJet_injective E J atlas g μ Aref Dref 0 m hμ
    exact (hz x).symm.trans ((congrArg (ASDDomains.zeroJet E J atlas g μ Aref Dref 0 k) hxy).trans (hz y))
  · intro φ x a hx
    unfold ASDDomains.PhysicalRealization at hx ⊢
    simpa only [hz] using hx

#print axioms original_scalar_sobolev_restriction
end OriginalScalarSobolevRestriction

section ScalarPhysicalCoefficientFaithfulness
universe w
variable {n r : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (Model n) M]
  [IsManifold (𝓡 n) ∞ M]
  {F : Type v} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type w} [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V (𝓡 n)]

set_option maxHeartbeats 300000 in
theorem scalarPhysicalCoefficient_injective
    (g : SmoothMetric (n := n) M) (b : Module.Basis (Fin r) ℝ F)
    (a c : CovariantSobolev.Tensor (n := n) (V := V) 0) (q : M)
    (h : CovariantWeakSobolev.weightedTensor F g b (fun _ => 1) a q =
      CovariantWeakSobolev.weightedTensor F g b (fun _ => 1) c q) : a q = c q := by
  have h0 : a q 0 = c q 0 := by
    apply (CFCMetricReadout.originalFiberIsometry (V := V) F q b).injective
    ext i
    change CovariantSobolev.metricFiberCoefficient F b q (a q 0) i =
      CovariantSobolev.metricFiberCoefficient F b q (c q 0) i
    have hi := congrArg (fun z : EuclideanSpace ℝ ((Fin 0 → Fin n) × Fin r) => z (Fin.elim0,i)) h
    have he : (fun j : Fin 0 => CovariantSobolev.metricFrame g q ((Fin.elim0 : Fin 0 → Fin n) j)) = 0 :=
      Subsingleton.elim _ _
    simpa only [CovariantWeakSobolev.weightedTensor,PiLp.toLp_apply,one_mul,he] using hi
  apply ContinuousMultilinearMap.ext
  intro v
  exact (congrArg (a q) (Subsingleton.elim v 0)).trans
    (h0.trans (congrArg (c q) (Subsingleton.elim 0 v)))

set_option maxHeartbeats 300000 in
/-- The scalar metric coefficient is exactly the physical trace-metric
pairing, including its empty covariant slot. -/
theorem scalarPhysicalCoefficient_inner
    (g : SmoothMetric (n := n) M) (b : Module.Basis (Fin r) ℝ F)
    (a c : CovariantSobolev.Tensor (n := n) (V := V) 0) (q : M) :
    inner ℝ (CovariantWeakSobolev.weightedTensor F g b (fun _ => 1) a q)
      (CovariantWeakSobolev.weightedTensor F g b (fun _ => 1) c q) =
      inner ℝ (a q 0) (c q 0) := by
  rw [← (CFCMetricReadout.originalFiberIsometry (V := V) F q b).inner_map_map
    (a q 0) (c q 0)]
  have hv (x : V q) := congrFun
    (CFCMetricReadout.originalFiberIsometry_full_value (n := n) (V := V) F q b) x
  rw [hv (a q 0),hv (c q 0)]
  have he : ∀ index : Fin 0 → Fin n,
      (fun j : Fin 0 => CovariantSobolev.metricFrame g q (index j)) = 0 :=
    fun _ => Subsingleton.elim _ _
  simp only [PiLp.inner_apply,CovariantWeakSobolev.weightedTensor,
    CFCMetricReadout.originalFiberIsometry_full_value,PiLp.toLp_apply,one_mul,
    Fintype.sum_prod_type,he,Fintype.sum_unique]

#print axioms scalarPhysicalCoefficient_inner

set_option maxHeartbeats 300000 in
/-- The L2 jet pairing is the literal inverse-weight physical scalar pairing.
In particular the displayed physical integrand is integrable. -/
theorem scalarPhysicalCoefficient_weighted_pairing
    [MeasurableSpace M] (μ : Measure M)
    (g : SmoothMetric (n := n) M) (b : Module.Basis (Fin r) ℝ F)
    (φ : M → ℝ) (hφ : ∀ p, φ p ≠ 0)
    (a c : CovariantSobolev.Tensor (n := n) (V := V) 0)
    (f h : Lp (EuclideanSpace ℝ ((Fin 0 → Fin n) × Fin r)) 2 μ)
    (ha : (fun p => CovariantWeakSobolev.weightedTensor F g b (fun _ => 1) a p) =ᵐ[μ]
      fun p => φ p • f p)
    (hc : (fun p => CovariantWeakSobolev.weightedTensor F g b (fun _ => 1) c p) =ᵐ[μ]
      fun p => φ p • h p) :
    Integrable (fun p => (φ p)⁻¹ ^ 2 * inner ℝ (a p 0) (c p 0)) μ ∧
    inner ℝ f h = ∫ p, (φ p)⁻¹ ^ 2 * inner ℝ (a p 0) (c p 0) ∂μ := by
  have hpoint : (fun p => inner ℝ (f p) (h p)) =ᵐ[μ]
      fun p => (φ p)⁻¹ ^ 2 * inner ℝ (a p 0) (c p 0) := by
    filter_upwards [ha,hc] with p hap hcp
    have hap' := congrArg (fun z => (φ p)⁻¹ • z) hap
    have hcp' := congrArg (fun z => (φ p)⁻¹ • z) hcp
    simp only [smul_smul,inv_mul_cancel₀ (hφ p),one_smul] at hap' hcp'
    rw [← hap',← hcp',real_inner_smul_left,real_inner_smul_right,
      scalarPhysicalCoefficient_inner]
    ring
  refine ⟨(L2.integrable_inner (𝕜 := ℝ) f h).congr hpoint,?_⟩
  rw [L2.inner_def]
  exact integral_congr_ae hpoint

#print axioms scalarPhysicalCoefficient_weighted_pairing

set_option maxHeartbeats 300000 in
/-- Every scalar metric coefficient vector is the coefficient of an actual
zero-form in the same fiber. This does not select a different bundle. -/
theorem scalarPhysicalCoefficient_surjective
    (g : SmoothMetric (n := n) M) (b : Module.Basis (Fin r) ℝ F)
    (c : M → EuclideanSpace ℝ ((Fin 0 → Fin n) × Fin r)) :
    ∃ a : CovariantSobolev.Tensor (n := n) (V := V) 0,
      ∀ p, CovariantWeakSobolev.weightedTensor F g b (fun _ => 1) a p = c p := by
  classical
  have hsurj (p : M) : Function.Surjective
      (CFCMetricReadout.originalFiberIsometry (V := V) F p b) := by
    let bV := b.map (CovariantSobolev.fiberCoordinates F (V := V) p).symm.toLinearEquiv
    letI : FiniteDimensional ℝ (V p) := Module.Finite.of_basis bV
    have hd : Module.finrank ℝ (V p) = Module.finrank ℝ (EuclideanSpace ℝ (Fin r)) := by
      rw [Module.finrank_eq_card_basis bV]
      simp
    exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).mp
      (CFCMetricReadout.originalFiberIsometry (V := V) F p b).injective
  choose v hv using fun p : M => hsurj p (WithLp.toLp 2 fun i => c p (Fin.elim0,i))
  let a : CovariantSobolev.Tensor (n := n) (V := V) 0 :=
    fun p => ContinuousMultilinearMap.constOfIsEmpty ℝ (fun _ : Fin 0 => TangentSpace (𝓡 n) p) (v p)
  refine ⟨a,?_⟩
  intro p
  apply PiLp.ext
  intro index
  have hh := hv p
  rw [congrFun (CFCMetricReadout.originalFiberIsometry_full_value (n := n) (V := V) F p b)
    (v p)] at hh
  have hi := congrArg (fun z : EuclideanSpace ℝ (Fin r) => z index.2) hh
  have he : (Fin.elim0 : Fin 0 → Fin n) = index.1 := Subsingleton.elim _ _
  simpa only [CovariantWeakSobolev.weightedTensor,a,ContinuousMultilinearMap.constOfIsEmpty_apply,
    PiLp.toLp_apply,one_mul,he] using hi

#print axioms scalarPhysicalCoefficient_surjective

set_option maxHeartbeats 300000 in
/-- A coefficient dual with the reciprocal physical rescaling pairs using
precisely the original, unweighted geometric integral. -/
theorem scalarPhysicalCoefficient_dual_pairing
    [MeasurableSpace M] (μ : Measure M)
    (g : SmoothMetric (n := n) M) (b : Module.Basis (Fin r) ℝ F)
    (φ : M → ℝ) (hφ : ∀ p, φ p ≠ 0)
    (a c : CovariantSobolev.Tensor (n := n) (V := V) 0)
    (f h : Lp (EuclideanSpace ℝ ((Fin 0 → Fin n) × Fin r)) 2 μ)
    (ha : (fun p => CovariantWeakSobolev.weightedTensor F g b (fun _ => 1) a p) =ᵐ[μ]
      fun p => (φ p)⁻¹ • f p)
    (hc : (fun p => CovariantWeakSobolev.weightedTensor F g b (fun _ => 1) c p) =ᵐ[μ]
      fun p => φ p • h p) :
    Integrable (fun p => inner ℝ (a p 0) (c p 0)) μ ∧
    inner ℝ f h = ∫ p, inner ℝ (a p 0) (c p 0) ∂μ := by
  have hpoint : (fun p => inner ℝ (f p) (h p)) =ᵐ[μ]
      fun p => inner ℝ (a p 0) (c p 0) := by
    filter_upwards [ha,hc] with p hap hcp
    rw [← scalarPhysicalCoefficient_inner g b a c p,hap,hcp,
      real_inner_smul_left,real_inner_smul_right,← mul_assoc,inv_mul_cancel₀ (hφ p),one_mul]
  refine ⟨(L2.integrable_inner (𝕜 := ℝ) f h).congr hpoint,?_⟩
  rw [L2.inner_def]
  exact integral_congr_ae hpoint

#print axioms scalarPhysicalCoefficient_dual_pairing

end ScalarPhysicalCoefficientFaithfulness

section OriginalScalarRepresentativeUniqueness

theorem original_scalar_physical_representative_unique :
    ∀ {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
      (E : ASDSectors.FramedSU2Bundle.{u} disk G) (J : ASDAdjoint.Geometry E),
    letI := G.ambientCharts;
    letI := G.ambientManifold;
    letI := J.fiberBundle;
    letI := J.vectorBundle;
    letI := J.smoothBundle;
    letI : MeasurableSpace (ASDGeometry.Complement G) := borel _;
    ∀ {ν : ℕ} {omega : ℝ} (atlas : ASDAdjoint.OrbifoldAtlas E ν omega)
      (g : ASDGeometry.Metric G) (μ : ASDGeometry.VolumeMeasure G)
      (Aref : E.NativeConnection) (Dref : ASDAdjoint.NativeAdjointConnection E J Aref)
      (k : ℕ) (φ : ASDGeometry.Complement G → ℝ)
      (x : ASDDomains.Sobolev E J atlas g μ Aref Dref 0 k)
      (a b : ASDAdjoint.CovariantTensor E 0),
      ASDDomains.PhysicalRealization E J atlas g μ Aref Dref 0 k φ x a →
      ASDDomains.PhysicalRealization E J atlas g μ Aref Dref 0 k φ x b →
      ∀ᵐ p ∂μ, a p = b p := by
  intro K disk G E J
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement G) := borel _
  intro ν omega atlas g μ Aref Dref k φ x a b ha hb
  unfold ASDDomains.PhysicalRealization at ha hb
  filter_upwards [ha,hb] with p hap hbp
  exact scalarPhysicalCoefficient_injective g ASDDomains.coefficientBasis a b p (hap.trans hbp.symm)

#print axioms original_scalar_physical_representative_unique
end OriginalScalarRepresentativeUniqueness

section OriginalScalarCarrierInclusion

set_option maxHeartbeats 600000 in
theorem original_scalar_carrier_inclusion :
    ∀ {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
      (E : ASDSectors.FramedSU2Bundle.{u} disk G) (J : ASDAdjoint.Geometry E),
    letI := G.ambientCharts;
    letI := G.ambientManifold;
    letI := J.fiberBundle;
    letI := J.vectorBundle;
    letI := J.smoothBundle;
    letI : MeasurableSpace (ASDGeometry.Complement G) := borel _;
    ∀ {ν : ℕ} {omega : ℝ} (atlas : ASDAdjoint.OrbifoldAtlas E ν omega)
      (g : ASDGeometry.Metric G) (μ : ASDGeometry.VolumeMeasure G)
      (Aref : E.NativeConnection) (Dref : ASDAdjoint.NativeAdjointConnection E J Aref)
      (hμ : ASDGeometry.MetricVolumeCondition G g μ) (k m : ℕ) (h : k ≤ m)
      (φ : ASDGeometry.Complement G → ℝ), (∀ p, φ p ≠ 0) →
    ∀ (X Z : Type v) [NormedAddCommGroup X] [NormedSpace ℝ X]
      [NormedAddCommGroup Z] [NormedSpace ℝ Z]
      (encLow : X ≃ₜ ASDDomains.Sobolev E J atlas g μ Aref Dref 0 k)
      (encHigh : Z ≃ₜ ASDDomains.Sobolev E J atlas g μ Aref Dref 0 m)
      (readLow : X → ASDAdjoint.CovariantTensor E 0)
      (readHigh : Z → ASDAdjoint.CovariantTensor E 0),
      (∀ x, ASDDomains.PhysicalRealization E J atlas g μ Aref Dref 0 k φ (encLow x) (readLow x)) →
      (∀ x, ASDDomains.PhysicalRealization E J atlas g μ Aref Dref 0 m φ (encHigh x) (readHigh x)) →
      (∀ x y (c : ℝ), readLow (x+c•y) = readLow x+c•readLow y) →
      (∀ x y (c : ℝ), readHigh (x+c•y) = readHigh x+c•readHigh y) →
      ∃ i : Z →L[ℝ] X, Function.Injective i ∧
        (∀ x, ∀ᵐ p ∂μ, readLow (i x) p = readHigh x p) ∧
        (∀ x, (encLow (i x)).val = scalarJetRestrict μ h (encHigh x).val) := by
  intro K disk G E J
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement G) := borel _
  intro ν omega atlas g μ Aref Dref hμ k m h φ hφ X Z _ _ _ _ encLow encHigh readLow readHigh
    hLow hHigh hLowLin hHighLin
  obtain ⟨R,hRc,hRi,hRval,hRzero,hRphys⟩ :=
    original_scalar_sobolev_restriction E J atlas g μ Aref Dref hμ k m h
  let f : Z → X := fun x => encLow.symm (R (encHigh x))
  have hfenc (x : Z) : encLow (f x) = R (encHigh x) := encLow.apply_symm_apply _
  have hfcont : Continuous f := encLow.symm.continuous.comp (hRc.comp encHigh.continuous)
  have hval (x : Z) : ∀ᵐ p ∂μ, readLow (f x) p = readHigh x p := by
    have hh : ASDDomains.PhysicalRealization E J atlas g μ Aref Dref 0 k φ
        (encLow (f x)) (readHigh x) := by
      rw [hfenc]
      exact hRphys φ (encHigh x) (readHigh x) (hHigh x)
    exact original_scalar_physical_representative_unique E J atlas g μ Aref Dref k φ
      (encLow (f x)) (readLow (f x)) (readHigh x) (hLow (f x)) hh
  have hfaith {x y : X} (heq : ∀ᵐ p ∂μ, readLow x p = readLow y p) : x = y := by
    apply encLow.injective
    exact original_weighted_physical_realization_unique_of_ae E J atlas g μ Aref Dref
      hμ 0 k φ hφ (encLow x) (encLow y) (readLow x) (readLow y) (hLow x) (hLow y) heq
  have hl0 : readLow (0:X) = 0 := by
    funext p
    apply ContinuousMultilinearMap.ext
    intro v
    change readLow (0:X) p v = 0
    have he := congrArg (fun t : ASDAdjoint.CovariantTensor E 0 => t p v) (hLowLin 0 0 (-1))
    change readLow ((0:X)+(-1:ℝ)•0) p v = readLow 0 p v+(-1:ℝ)•readLow 0 p v at he
    simpa only [smul_zero,zero_add,neg_one_smul,add_neg_cancel] using he
  have hh0 : readHigh (0:Z) = 0 := by
    funext p
    apply ContinuousMultilinearMap.ext
    intro v
    change readHigh (0:Z) p v = 0
    have he := congrArg (fun t : ASDAdjoint.CovariantTensor E 0 => t p v) (hHighLin 0 0 (-1))
    change readHigh ((0:Z)+(-1:ℝ)•0) p v = readHigh 0 p v+(-1:ℝ)•readHigh 0 p v at he
    simpa only [smul_zero,zero_add,neg_one_smul,add_neg_cancel] using he
  have hladd (x y : X) : readLow (x+y) = readLow x+readLow y := by
    funext p
    apply ContinuousMultilinearMap.ext
    intro v
    change readLow (x+y) p v = readLow x p v+readLow y p v
    have he := congrArg (fun t : ASDAdjoint.CovariantTensor E 0 => t p v) (hLowLin x y 1)
    change readLow (x+(1:ℝ)•y) p v = readLow x p v+(1:ℝ)•readLow y p v at he
    simpa only [one_smul] using he
  have hhadd (x y : Z) : readHigh (x+y) = readHigh x+readHigh y := by
    funext p
    apply ContinuousMultilinearMap.ext
    intro v
    change readHigh (x+y) p v = readHigh x p v+readHigh y p v
    have he := congrArg (fun t : ASDAdjoint.CovariantTensor E 0 => t p v) (hHighLin x y 1)
    change readHigh (x+(1:ℝ)•y) p v = readHigh x p v+(1:ℝ)•readHigh y p v at he
    simpa only [one_smul] using he
  have hlsmul (c : ℝ) (x : X) : readLow (c•x) = c•readLow x := by
    funext p
    apply ContinuousMultilinearMap.ext
    intro v
    change readLow (c•x) p v = c•readLow x p v
    have he := congrArg (fun t : ASDAdjoint.CovariantTensor E 0 => t p v) (hLowLin 0 x c)
    change readLow ((0:X)+c•x) p v = readLow 0 p v+c•readLow x p v at he
    have hz := congrArg (fun t : ASDAdjoint.CovariantTensor E 0 => t p v) hl0
    change readLow 0 p v = 0 at hz
    simpa only [zero_add,hz] using he
  have hhsmul (c : ℝ) (x : Z) : readHigh (c•x) = c•readHigh x := by
    funext p
    apply ContinuousMultilinearMap.ext
    intro v
    change readHigh (c•x) p v = c•readHigh x p v
    have he := congrArg (fun t : ASDAdjoint.CovariantTensor E 0 => t p v) (hHighLin 0 x c)
    change readHigh ((0:Z)+c•x) p v = readHigh 0 p v+c•readHigh x p v at he
    have hz := congrArg (fun t : ASDAdjoint.CovariantTensor E 0 => t p v) hh0
    change readHigh 0 p v = 0 at hz
    simpa only [zero_add,hz] using he
  have hfadd (x y : Z) : f (x+y) = f x+f y := by
    apply hfaith
    filter_upwards [hval (x+y),hval x,hval y] with p hxy hx hy
    rw [hladd,hxy,hhadd]
    simp only [Pi.add_apply,hx,hy]
  have hfsmul (c : ℝ) (x : Z) : f (c•x) = c•f x := by
    apply hfaith
    filter_upwards [hval (c•x),hval x] with p hcx hx
    rw [hlsmul,hcx,hhsmul]
    simp only [Pi.smul_apply,hx]
  let i : Z →L[ℝ] X := {
    toFun := f
    map_add' := hfadd
    map_smul' := hfsmul
    cont := hfcont }
  refine ⟨i,?_,hval,?_⟩
  · intro x y hxy
    apply encHigh.injective
    apply hRi
    have hh := congrArg encLow hxy
    simpa only [show ∀ z, i z = f z from fun z => rfl,hfenc] using hh
  · intro x
    change (encLow (f x)).val = _
    rw [hfenc]
    exact hRval _

#print axioms original_scalar_carrier_inclusion
end OriginalScalarCarrierInclusion

section SameRealConstantSlot
universe w
variable {X Z : Type v} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]

def scalarExtendedInclusion (i : Z →L[ℝ] X) :
    WithLp 2 (Z × ℝ) →L[ℝ] WithLp 2 (X × ℝ) :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ X ℝ).symm.toContinuousLinearMap.comp
    ((i.prodMap (ContinuousLinearMap.id ℝ ℝ)).comp
      (WithLp.prodContinuousLinearEquiv 2 ℝ Z ℝ).toContinuousLinearMap)

theorem scalarExtendedInclusion_value (i : Z →L[ℝ] X) (x : WithLp 2 (Z × ℝ)) :
    WithLp.ofLp (scalarExtendedInclusion i x) =
      (i (WithLp.ofLp x).1, (WithLp.ofLp x).2) := rfl

theorem scalarExtendedInclusion_injective (i : Z →L[ℝ] X) (hi : Function.Injective i) :
    Function.Injective (scalarExtendedInclusion i) := by
  intro x y hxy
  have hh := congrArg WithLp.ofLp hxy
  rw [scalarExtendedInclusion_value,scalarExtendedInclusion_value] at hh
  apply WithLp.ofLp_injective 2
  exact Prod.ext (hi (congrArg (fun p : X × ℝ => p.1) hh))
    (congrArg (fun p : X × ℝ => p.2) hh)

theorem scalarExtendedInclusion_constant (i : Z →L[ℝ] X) (x : WithLp 2 (Z × ℝ)) :
    (WithLp.ofLp (scalarExtendedInclusion i x)).2 = (WithLp.ofLp x).2 := rfl

theorem scalarExtendedInclusion_physical
    {P : Type u} [MeasurableSpace P] (μ : Measure P)
    {F : P → Type w} [∀ p, AddCommGroup (F p)] [∀ p, Module ℝ (F p)]
    (i : Z →L[ℝ] X) (readLow : X → ∀ p, F p) (readHigh : Z → ∀ p, F p)
    (cR : ∀ p, F p) (hread : ∀ x, ∀ᵐ p ∂μ, readLow (i x) p = readHigh x p) :
    ∀ x : WithLp 2 (Z × ℝ), ∀ᵐ p ∂μ,
      (readLow (WithLp.ofLp (scalarExtendedInclusion i x)).1 +
        (WithLp.ofLp (scalarExtendedInclusion i x)).2 • cR) p =
      (readHigh (WithLp.ofLp x).1 + (WithLp.ofLp x).2 • cR) p := by
  intro x
  filter_upwards [hread (WithLp.ofLp x).1] with p hp
  simp only [scalarExtendedInclusion_value,Pi.add_apply,Pi.smul_apply,hp]

end SameRealConstantSlot

section SameOriginalLowHighScalarCarriers

set_option maxHeartbeats 600000 in
theorem same_original_scalar_low_high_inclusions :
    ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
      (S : ASDSetup.Raw.{u} disk ν omega), S.GeometryConditions →
    letI := S.completion.ambientCharts;
    letI := S.completion.ambientManifold;
    letI := S.adjoint.fiberBundle;
    letI := S.adjoint.vectorBundle;
    letI := S.adjoint.smoothBundle;
    letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _;
    ∀ (X Y Xh Yh : Type v)
      [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
      [NormedAddCommGroup Xh] [NormedSpace ℝ Xh] [NormedAddCommGroup Yh] [NormedSpace ℝ Yh]
      (encX : X ≃ₜ ASDDomains.Sobolev S.bundle S.adjoint S.atlas S.metricData.metric S.measure
        S.reference.val.val S.nativeAdjoint 0 2)
      (encY : Y ≃ₜ ASDDomains.Sobolev S.bundle S.adjoint S.atlas S.metricData.metric S.measure
        S.reference.val.val S.nativeAdjoint 0 0)
      (encXh : Xh ≃ₜ ASDDomains.Sobolev S.bundle S.adjoint S.atlas S.metricData.metric S.measure
        S.reference.val.val S.nativeAdjoint 0 (S.order+1))
      (encYh : Yh ≃ₜ ASDDomains.Sobolev S.bundle S.adjoint S.atlas S.metricData.metric S.measure
        S.reference.val.val S.nativeAdjoint 0 (S.order-1))
      (readX : X → ASDAdjoint.CovariantTensor S.bundle 0)
      (readY : Y → ASDAdjoint.CovariantTensor S.bundle 0)
      (readXh : Xh → ASDAdjoint.CovariantTensor S.bundle 0)
      (readYh : Yh → ASDAdjoint.CovariantTensor S.bundle 0),
      (∀ p, 0 < S.weight p) →
      (∀ x, ASDDomains.PhysicalRealization S.bundle S.adjoint S.atlas S.metricData.metric S.measure
        S.reference.val.val S.nativeAdjoint 0 2 S.weight (encX x) (readX x)) →
      (∀ y, ASDDomains.PhysicalRealization S.bundle S.adjoint S.atlas S.metricData.metric S.measure
        S.reference.val.val S.nativeAdjoint 0 0 S.weight (encY y) (readY y)) →
      (∀ x, ASDDomains.PhysicalRealization S.bundle S.adjoint S.atlas S.metricData.metric S.measure
        S.reference.val.val S.nativeAdjoint 0 (S.order+1) S.weight (encXh x) (readXh x)) →
      (∀ y, ASDDomains.PhysicalRealization S.bundle S.adjoint S.atlas S.metricData.metric S.measure
        S.reference.val.val S.nativeAdjoint 0 (S.order-1) S.weight (encYh y) (readYh y)) →
      (∀ x y (c : ℝ), readX (x+c•y) = readX x+c•readX y) →
      (∀ x y (c : ℝ), readY (x+c•y) = readY x+c•readY y) →
      (∀ x y (c : ℝ), readXh (x+c•y) = readXh x+c•readXh y) →
      (∀ x y (c : ℝ), readYh (x+c•y) = readYh x+c•readYh y) →
      ∃ (iD : WithLp 2 (Xh × ℝ) →L[ℝ] WithLp 2 (X × ℝ)) (iY : Yh →L[ℝ] Y),
        Function.Injective iD ∧ Function.Injective iY ∧
        (∀ (cR : ASDAdjoint.CovariantTensor S.bundle 0) (x : WithLp 2 (Xh × ℝ)),
          (∀ᵐ p ∂S.measure,
            (readX (WithLp.ofLp (iD x)).1 + (WithLp.ofLp (iD x)).2 • cR) p =
              (readXh (WithLp.ofLp x).1 + (WithLp.ofLp x).2 • cR) p) ∧
          (WithLp.ofLp (iD x)).2 = (WithLp.ofLp x).2) ∧
        (∀ y, ∀ᵐ p ∂S.measure, readY (iY y) p = readYh y p) := by
  intro K disk ν omega S hGeom
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
  intro X Y Xh Yh _ _ _ _ _ _ _ _ encX encY encXh encYh readX readY readXh readYh
    hw hX hY hXh hYh hxlin hylin hxhlin hyhlin
  have hord : 2 ≤ S.order+1 := by
    have hh := hGeom.order_admissible
    omega
  obtain ⟨iX,hiX,hvalX,hjetX⟩ := original_scalar_carrier_inclusion S.bundle S.adjoint S.atlas
    S.metricData.metric S.measure S.reference.val.val S.nativeAdjoint hGeom.volume
    2 (S.order+1) hord S.weight (fun p => (hw p).ne') X Xh encX encXh readX readXh hX hXh hxlin hxhlin
  obtain ⟨iY,hiY,hvalY,hjetY⟩ := original_scalar_carrier_inclusion S.bundle S.adjoint S.atlas
    S.metricData.metric S.measure S.reference.val.val S.nativeAdjoint hGeom.volume
    0 (S.order-1) (Nat.zero_le _) S.weight (fun p => (hw p).ne') Y Yh encY encYh readY readYh hY hYh hylin hyhlin
  refine ⟨scalarExtendedInclusion iX,iY,scalarExtendedInclusion_injective iX hiX,hiY,?_,hvalY⟩
  intro cR x
  exact ⟨scalarExtendedInclusion_physical S.measure iX readX readXh cR hvalX x,
    scalarExtendedInclusion_constant iX x⟩

#print axioms same_original_scalar_low_high_inclusions
run_cmd Lean.logInfo "AGY30:ORIGINAL_LOW_HIGH_SCALAR_INCLUSIONS_END_NOT_PASS"
end SameOriginalLowHighScalarCarriers

section OriginalCarrierZeroJet

set_option maxHeartbeats 600000 in
/-- The actual weighted zeroth jet is continuous and linear in a carrier whose
physical readout is linear. No linearity of its supplied homeomorphism is assumed. -/
theorem original_carrier_zeroJet_clm :
    ∀ {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
      (E : ASDSectors.FramedSU2Bundle.{u} disk G) (J : ASDAdjoint.Geometry E),
    letI := G.ambientCharts;
    letI := G.ambientManifold;
    letI := J.fiberBundle;
    letI := J.vectorBundle;
    letI := J.smoothBundle;
    letI : MeasurableSpace (ASDGeometry.Complement G) := borel _;
    ∀ {ν : ℕ} {omega : ℝ} (atlas : ASDAdjoint.OrbifoldAtlas E ν omega)
      (g : ASDGeometry.Metric G) (μ : ASDGeometry.VolumeMeasure G)
      (Aref : E.NativeConnection) (Dref : ASDAdjoint.NativeAdjointConnection E J Aref)
      (hμ : ASDGeometry.MetricVolumeCondition G g μ) (degree k : ℕ)
      (φ : ASDGeometry.Complement G → ℝ),
      (∀ p, φ p ≠ 0) →
    ∀ (X : Type v) [NormedAddCommGroup X] [NormedSpace ℝ X]
      (enc : X ≃ₜ ASDDomains.Sobolev E J atlas g μ Aref Dref degree k)
      (read : X → ASDAdjoint.CovariantTensor E degree),
      (∀ x, ASDDomains.PhysicalRealization E J atlas g μ Aref Dref degree k φ (enc x) (read x)) →
      (∀ x y (c : ℝ), read (x+c•y) = read x+c•read y) →
      ∃ Z : X →L[ℝ] Lp (CovariantSobolev.JetValue (n := 4)
          (r := ASDDomains.coefficientDimension) degree 0) 2 μ,
        Function.Injective Z ∧
        (∀ x, Z x = ASDDomains.zeroJet E J atlas g μ Aref Dref degree k (enc x)) ∧
        (∀ x, (fun p => CovariantWeakSobolev.weightedTensor ASDAdjoint.AdjointModel
          g ASDDomains.coefficientBasis (fun _ => 1) (read x) p) =ᵐ[μ]
            fun p => φ p • Z x p) := by
  intro K disk G E J
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement G) := borel _
  intro ν omega atlas g μ Aref Dref hμ degree k φ hφ X _ _ enc read hPhys hlin
  let f := fun x : X => ASDDomains.zeroJet E J atlas g μ Aref Dref degree k (enc x)
  have hfcont : Continuous f :=
    (PiLp.continuous_apply 2 _ 0).comp (continuous_subtype_val.comp enc.continuous)
  have haff (x y : X) (c : ℝ) : f (x+c•y) = f x+c•f y := by
    apply Lp.ext
    filter_upwards [hPhys (x+c•y),hPhys x,hPhys y,Lp.coeFn_add (f x) (c•f y),
      Lp.coeFn_smul c (f y)] with p hxy hx hy hadd hsmul
    have hread :
        CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel g p
          ASDDomains.coefficientBasis (read (x+c•y) p) =
        CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel g p
          ASDDomains.coefficientBasis (read x p) +
        c • CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel g p
          ASDDomains.coefficientBasis (read y p) := by
      rw [hlin]
      change (CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel g p
        ASDDomains.coefficientBasis) (read x p+c•read y p) = _
      rw [map_add,map_smul]
    have hxy' : CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel g p
        ASDDomains.coefficientBasis (read (x+c•y) p) = φ p • f (x+c•y) p := by
      simpa only [CovariantWeakSobolev.weightedTensor,CFCMetricReadout.originalTensorReadout_full_value,f,one_mul] using hxy
    have hx' : CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel g p
        ASDDomains.coefficientBasis (read x p) = φ p • f x p := by
      simpa only [CovariantWeakSobolev.weightedTensor,CFCMetricReadout.originalTensorReadout_full_value,f,one_mul] using hx
    have hy' : CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel g p
        ASDDomains.coefficientBasis (read y p) = φ p • f y p := by
      simpa only [CovariantWeakSobolev.weightedTensor,CFCMetricReadout.originalTensorReadout_full_value,f,one_mul] using hy
    rw [hxy',hx',hy'] at hread
    have heq : φ p • f (x+c•y) p = φ p • (f x p+c•f y p) := by
      simpa only [smul_add,smul_comm c (φ p)] using hread
    have heq' := congrArg (fun z => (φ p)⁻¹ • z) heq
    have hh : f (x+c•y) p = f x p+c•f y p := by
      simpa only [smul_smul,inv_mul_cancel₀ (hφ p),one_smul] using heq'
    exact hh.trans (hadd.trans (congrArg (fun z => f x p+z) hsmul)).symm
  have hfzero : f 0 = 0 := by
    have hh := haff 0 0 (-1)
    simpa only [smul_zero,zero_add,neg_one_smul,add_neg_cancel] using hh
  let Z : X →L[ℝ] Lp (CovariantSobolev.JetValue (n := 4)
      (r := ASDDomains.coefficientDimension) degree 0) 2 μ :=
    { toFun := f
      map_add' := fun x y => by simpa only [one_smul] using haff x y 1
      map_smul' := fun c x => by simpa only [zero_add,hfzero,RingHom.id_apply] using haff 0 x c
      cont := hfcont }
  refine ⟨Z,?_,fun _ => rfl,hPhys⟩
  intro x y hxy
  apply enc.injective
  exact AdjointZeroJetFaithfulness.zeroJet_injective E J atlas g μ Aref Dref degree k hμ hxy

#print axioms original_carrier_zeroJet_clm
run_cmd Lean.logInfo "AGY30:ACTUAL_CARRIER_ZERO_JET_END_NOT_PASS"
end OriginalCarrierZeroJet

section OriginalZeroOrderClosedRange

set_option maxHeartbeats 300000 in
/-- At order zero the literal original Sobolev carrier embeds isometrically
as a closed subset of its physical coefficient L2 space. -/
theorem original_zero_order_zeroJet_closed_embedding :
    ∀ {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
      (E : ASDSectors.FramedSU2Bundle.{u} disk G) (J : ASDAdjoint.Geometry E),
    letI := G.ambientCharts;
    letI := G.ambientManifold;
    letI := J.fiberBundle;
    letI := J.vectorBundle;
    letI := J.smoothBundle;
    letI : MeasurableSpace (ASDGeometry.Complement G) := borel _;
    ∀ {ν : ℕ} {omega : ℝ} (atlas : ASDAdjoint.OrbifoldAtlas E ν omega)
      (g : ASDGeometry.Metric G) (μ : ASDGeometry.VolumeMeasure G)
      (Aref : E.NativeConnection) (Dref : ASDAdjoint.NativeAdjointConnection E J Aref)
      (degree : ℕ),
      Isometry (ASDDomains.zeroJet E J atlas g μ Aref Dref degree 0) ∧
      IsClosedEmbedding (ASDDomains.zeroJet E J atlas g μ Aref Dref degree 0) := by
  intro K disk G E J
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement G) := borel _
  intro ν omega atlas g μ Aref Dref degree
  have hclosed : IsClosed (ASDDomains.SobolevJetSet E J atlas g μ Aref Dref degree 0) :=
    isClosed_closure
  letI : CompleteSpace (ASDDomains.Sobolev E J atlas g μ Aref Dref degree 0) :=
    hclosed.completeSpace_coe
  have hi : Isometry (ASDDomains.zeroJet E J atlas g μ Aref Dref degree 0) := by
    apply Isometry.of_dist_eq
    intro x y
    change dist (x.val 0) (y.val 0) = dist x.val y.val
    rw [PiLp.dist_eq_of_L2]
    have hs : (∑ i : Fin 1, dist (x.val i) (y.val i) ^ 2) =
        dist (x.val 0) (y.val 0) ^ 2 := Fin.sum_univ_one _
    rw [hs,Real.sqrt_sq dist_nonneg]
  exact ⟨hi,hi.isClosedEmbedding⟩

#print axioms original_zero_order_zeroJet_closed_embedding
end OriginalZeroOrderClosedRange

section ClosedRangePhysicalDual
universe w
variable {Y : Type v} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
  {H : Type w} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- The actual coefficient map gives a continuous L2 representative of every
carrier inner-product functional, even if the carrier Hilbert norm was supplied
through a homeomorphism rather than an isometry. -/
theorem closed_coefficient_map_has_same_pairing_dual (Z : Y →L[ℝ] H)
    (hi : Function.Injective Z) (hc : IsClosed (Set.range Z)) :
    ∃ (W : H →L[ℝ] Y) (dual : Y →L[ℝ] H),
      W.comp Z = ContinuousLinearMap.id ℝ Y ∧
      (∀ y z, inner ℝ y z = inner ℝ (dual y) (Z z)) := by
  letI : CompleteSpace Z.range := hc.completeSpace_coe
  let e := Z.equivRange hi hc
  let W := e.symm.toContinuousLinearMap.comp Z.range.orthogonalProjectionOnto
  have hW : W.comp Z = ContinuousLinearMap.id ℝ Y := by
    ext y
    change e.symm (Z.range.orthogonalProjectionOnto (↑(e y) : H)) = y
    rw [Submodule.orthogonalProjectionOnto_mem_subspace_eq_self,e.symm_apply_apply]
  refine ⟨W,W.adjoint,hW,?_⟩
  intro y z
  rw [ContinuousLinearMap.adjoint_inner_left]
  have hz : W (Z z) = z := DFunLike.congr_fun hW z
  rw [hz]

#print axioms closed_coefficient_map_has_same_pairing_dual
run_cmd Lean.logInfo "AGY30:ORIGINAL_ZERO_ORDER_CLOSED_DUAL_END_NOT_PASS"
end ClosedRangePhysicalDual

section OriginalZeroOrderCarrierDual

set_option maxHeartbeats 600000 in
/-- Construct the closed coefficient realization and its Hilbert dual from
exactly the original zero-order space and physical carrier readout. -/
theorem original_zero_order_carrier_has_coefficient_dual :
    ∀ {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
      (E : ASDSectors.FramedSU2Bundle.{u} disk G) (J : ASDAdjoint.Geometry E),
    letI := G.ambientCharts;
    letI := G.ambientManifold;
    letI := J.fiberBundle;
    letI := J.vectorBundle;
    letI := J.smoothBundle;
    letI : MeasurableSpace (ASDGeometry.Complement G) := borel _;
    ∀ {ν : ℕ} {omega : ℝ} (atlas : ASDAdjoint.OrbifoldAtlas E ν omega)
      (g : ASDGeometry.Metric G) (μ : ASDGeometry.VolumeMeasure G)
      (Aref : E.NativeConnection) (Dref : ASDAdjoint.NativeAdjointConnection E J Aref)
      (hμ : ASDGeometry.MetricVolumeCondition G g μ) (degree : ℕ)
      (φ : ASDGeometry.Complement G → ℝ),
      (∀ p, φ p ≠ 0) →
    ∀ (Y : Type v) [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
      (enc : Y ≃ₜ ASDDomains.Sobolev E J atlas g μ Aref Dref degree 0)
      (read : Y → ASDAdjoint.CovariantTensor E degree),
      (∀ x, ASDDomains.PhysicalRealization E J atlas g μ Aref Dref degree 0 φ (enc x) (read x)) →
      (∀ x y (c : ℝ), read (x+c•y) = read x+c•read y) →
    let H := Lp (CovariantSobolev.JetValue (n := 4)
      (r := ASDDomains.coefficientDimension) degree 0) 2 μ;
    ∃ (Z : Y →L[ℝ] H) (W : H →L[ℝ] Y) (dual : Y →L[ℝ] H),
      Function.Injective Z ∧ IsClosed (Set.range Z) ∧
      (∀ y, Z y = ASDDomains.zeroJet E J atlas g μ Aref Dref degree 0 (enc y)) ∧
      W.comp Z = ContinuousLinearMap.id ℝ Y ∧
      (∀ y z, inner ℝ y z = inner ℝ (dual y) (Z z)) ∧
      (∀ y, ‖y‖ ≤ ‖W‖*‖Z y‖) := by
  intro K disk G E J
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement G) := borel _
  intro ν omega atlas g μ Aref Dref hμ degree φ hφ Y _ _ _ enc read hPhys hlin
  obtain ⟨Z,hi,hval,hread⟩ := original_carrier_zeroJet_clm E J atlas g μ Aref Dref
    hμ degree 0 φ hφ Y enc read hPhys hlin
  have hc : IsClosed (Set.range Z) := by
    have he : (Z : Y → _) = (ASDDomains.zeroJet E J atlas g μ Aref Dref degree 0) ∘ enc :=
      funext hval
    rw [he]
    exact ((original_zero_order_zeroJet_closed_embedding E J atlas g μ Aref Dref degree).2.comp
      enc.isClosedEmbedding).isClosed_range
  obtain ⟨W,dual,hW,hdual⟩ := closed_coefficient_map_has_same_pairing_dual Z hi hc
  refine ⟨Z,W,dual,hi,hc,hval,hW,hdual,?_⟩
  intro y
  have hy : W (Z y) = y := DFunLike.congr_fun hW y
  calc
    ‖y‖ = ‖W (Z y)‖ := congrArg norm hy.symm
    _ ≤ ‖W‖*‖Z y‖ := W.le_opNorm _

#print axioms original_zero_order_carrier_has_coefficient_dual
run_cmd Lean.logInfo "AGY30:ORIGINAL_Y_DUAL_CONSTRUCTED_NOT_PASS"
end OriginalZeroOrderCarrierDual

section OriginalPhysicalScalarDual

set_option maxHeartbeats 600000 in
/-- The physical scalar dual field is constructed on the original bundle and
measure from the actual Y carrier. Its pairing is the carrier inner product. -/
theorem original_zero_order_scalar_has_physical_dual :
    ∀ {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
      (E : ASDSectors.FramedSU2Bundle.{u} disk G) (J : ASDAdjoint.Geometry E),
    letI := G.ambientCharts;
    letI := G.ambientManifold;
    letI := J.fiberBundle;
    letI := J.vectorBundle;
    letI := J.smoothBundle;
    letI : MeasurableSpace (ASDGeometry.Complement G) := borel _;
    ∀ {ν : ℕ} {omega : ℝ} (atlas : ASDAdjoint.OrbifoldAtlas E ν omega)
      (g : ASDGeometry.Metric G) (μ : ASDGeometry.VolumeMeasure G)
      (Aref : E.NativeConnection) (Dref : ASDAdjoint.NativeAdjointConnection E J Aref)
      (hμ : ASDGeometry.MetricVolumeCondition G g μ)
      (φ : ASDGeometry.Complement G → ℝ),
      (∀ p, φ p ≠ 0) →
    ∀ (Y : Type v) [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
      (enc : Y ≃ₜ ASDDomains.Sobolev E J atlas g μ Aref Dref 0 0)
      (read : Y → ASDAdjoint.CovariantTensor E 0),
      (∀ x, ASDDomains.PhysicalRealization E J atlas g μ Aref Dref 0 0 φ (enc x) (read x)) →
      (∀ x y (c : ℝ), read (x+c•y) = read x+c•read y) →
    ∃ (dual : Y → ASDAdjoint.CovariantTensor E 0)
      (Q : Y →L[ℝ] Lp (CovariantSobolev.JetValue (n := 4)
        (r := ASDDomains.coefficientDimension) 0 0) 2 μ),
      (∀ y p, CovariantWeakSobolev.weightedTensor ASDAdjoint.AdjointModel g
        ASDDomains.coefficientBasis (fun _ => 1) (dual y) p = (φ p)⁻¹ • Q y p) ∧
      (∀ y z, Integrable (fun p => inner ℝ (dual y p 0) (read z p 0)) μ ∧
        inner ℝ y z = ∫ p, inner ℝ (dual y p 0) (read z p 0) ∂μ) := by
  intro K disk G E J
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement G) := borel _
  intro ν omega atlas g μ Aref Dref hμ φ hφ Y _ _ _ enc read hPhys hlin
  obtain ⟨Z,W,Q,hi,hc,hval,hW,hQ,hnorm⟩ :=
    original_zero_order_carrier_has_coefficient_dual E J atlas g μ Aref Dref hμ 0 φ hφ
      Y enc read hPhys hlin
  choose dual hdual using fun y : Y =>
    scalarPhysicalCoefficient_surjective (V := ASDAdjoint.Fiber E) g
      ASDDomains.coefficientBasis (fun p => (φ p)⁻¹ • Q y p)
  refine ⟨dual,Q,hdual,?_⟩
  intro y z
  have hz := hPhys z
  unfold ASDDomains.PhysicalRealization at hz
  rw [← hval z] at hz
  have hh := scalarPhysicalCoefficient_dual_pairing μ g ASDDomains.coefficientBasis
    φ hφ (dual y) (read z) (Q y) (Z z) (Filter.Eventually.of_forall (hdual y)) hz
  exact ⟨hh.1,(hQ y z).trans hh.2⟩

#print axioms original_zero_order_scalar_has_physical_dual
run_cmd Lean.logInfo "AGY30:ORIGINAL_PHYSICAL_SCALAR_DUAL_END_NOT_PASS"
end OriginalPhysicalScalarDual

section OriginalEndRadius
variable {K : Representative} {disk : ImmersedDisk K}

set_option maxHeartbeats 300000 in
/-- The supplied radius is the literal positive-time coordinate in each
original open end, so its continuity is derived from that same end embedding. -/
theorem original_end_radius_continuousOn (G : Completion.Geometry disk)
    (e : Bool) (region : Set (ASDGeometry.Complement G))
    (r : ASDGeometry.Complement G → ℝ)
    (hregion : ∀ p, p ∈ region ↔
      ∃ (z : UnitS3 × Completion.PositiveTime)
        (hz : ASDGeometry.openEndMap (d := disk) e z ∉ range (Completion.surfaceMap disk)),
        1 < z.2.val ∧ ASDGeometry.endPoint G e z hz = p)
    (hr : ∀ (z : UnitS3 × Completion.PositiveTime)
        (hz : ASDGeometry.openEndMap (d := disk) e z ∉ range (Completion.surfaceMap disk)),
        1 < z.2.val → r (ASDGeometry.endPoint G e z hz) = z.2.val) :
    ContinuousOn r region := by
  letI : Nonempty UnitS3 :=
    ((NormedSpace.sphere_nonempty (x := (0 : EuclideanSpace ℝ (Fin 4))) (r := 1)).mpr
      (by norm_num)).coe_sort
  letI : Nonempty Completion.PositiveTime := ⟨⟨1,by change (0:ℝ)<1; norm_num⟩⟩
  let f := ASDGeometry.openEndMap (d := disk) e
  have hf : IsOpenEmbedding f := by
    cases e with
    | false => exact G.innerOpenEnd_openEmbedding
    | true => exact G.outerOpenEnd_openEmbedding
  have hinv : Function.LeftInverse (Function.invFun f) f :=
    Function.leftInverse_invFun hf.injective
  have hci := hf.isOpenMap.continuousOn_range_of_leftInverse hinv
  have htime : Continuous (fun z : UnitS3 × Completion.PositiveTime => z.2.val) :=
    continuous_subtype_val.comp continuous_snd
  have hsub : ∀ p ∈ region, p.val ∈ range f := by
    intro p hp
    obtain ⟨z,hz,hzt,hzp⟩ := (hregion p).mp hp
    exact ⟨z,congrArg Subtype.val hzp⟩
  have hc : ContinuousOn (fun p : ASDGeometry.Complement G =>
      (Function.invFun f p.val).2.val) region :=
    (htime.comp_continuousOn hci).comp continuous_subtype_val.continuousOn hsub
  apply hc.congr
  intro p hp
  obtain ⟨z,hz,hzt,hzp⟩ := (hregion p).mp hp
  have hpval : p.val = f z := congrArg Subtype.val hzp.symm
  change r p = (Function.invFun f p.val).2.val
  rw [hpval,hinv z]
  simpa only [hzp] using hr z hz hzt

#print axioms original_end_radius_continuousOn
run_cmd Lean.logInfo "AGY30:ORIGINAL_END_RADIUS_CONTINUOUS_NOT_PASS"
end OriginalEndRadius

section ScalarEndTimeCutoffs
variable {P : Type u}

def scalarEndTimeCutoff (region : Set P) (r : P → ℝ) (T : ℝ) (n : ℕ) : P → ℝ := by
  classical
  exact fun p => if p ∈ region then 1-Real.smoothTransition (r p-(T+(n:ℝ))) else 1

theorem scalarEndTimeCutoff_bounds (region : Set P) (r : P → ℝ) (T : ℝ) (n : ℕ) (p : P) :
    0 ≤ scalarEndTimeCutoff region r T n p ∧ scalarEndTimeCutoff region r T n p ≤ 1 := by
  classical
  by_cases hp : p ∈ region
  · simp only [scalarEndTimeCutoff,hp,↓reduceIte]
    exact ⟨sub_nonneg.mpr (Real.smoothTransition.le_one _),
      sub_le_self _ (Real.smoothTransition.nonneg _)⟩
  · simp [scalarEndTimeCutoff,hp]

theorem scalarEndTimeCutoff_outside (region : Set P) (r : P → ℝ) (T : ℝ) (n : ℕ)
    {p : P} (hp : p ∉ region) : scalarEndTimeCutoff region r T n p = 1 := by
  classical
  simp [scalarEndTimeCutoff,hp]

theorem scalarEndTimeCutoff_lower (region : Set P) (r : P → ℝ) (T : ℝ) (n : ℕ)
    {p : P} (ht : r p ≤ T+(n:ℝ)) : scalarEndTimeCutoff region r T n p = 1 := by
  classical
  by_cases hp : p ∈ region
  · simp [scalarEndTimeCutoff,hp,Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr ht)]
  · exact scalarEndTimeCutoff_outside region r T n hp

theorem scalarEndTimeCutoff_upper (region : Set P) (r : P → ℝ) (T : ℝ) (n : ℕ)
    {p : P} (hp : p ∈ region) (ht : T+(n:ℝ)+1 ≤ r p) :
    scalarEndTimeCutoff region r T n p = 0 := by
  classical
  simp [scalarEndTimeCutoff,hp,Real.smoothTransition.one_of_one_le (by linarith :
    1 ≤ r p-(T+(n:ℝ)))]

theorem scalarEndTimeCutoff_eventually_one (region : Set P) (r : P → ℝ) (T : ℝ) (p : P) :
    (fun n => scalarEndTimeCutoff region r T n p) =ᶠ[atTop] fun _ => 1 := by
  obtain ⟨N,hN⟩ := exists_nat_ge (r p-T)
  filter_upwards [eventually_ge_atTop N] with n hn
  apply scalarEndTimeCutoff_lower
  have hcast : (N:ℝ) ≤ (n:ℝ) := by exact_mod_cast hn
  linarith

theorem scalarEndTimeCutoff_measurable [TopologicalSpace P] [MeasurableSpace P] [BorelSpace P]
    (region : Set P) (r : P → ℝ) (T : ℝ) (n : ℕ)
    (hopen : IsOpen region) (hr : ContinuousOn r region) :
    Measurable (scalarEndTimeCutoff region r T n) := by
  classical
  change Measurable (region.piecewise
    (fun p => 1-Real.smoothTransition (r p-(T+(n:ℝ)))) (fun _ => 1))
  exact (continuous_const.continuousOn.sub
    (Real.smoothTransition.continuous.comp_continuousOn
      (hr.sub continuous_const.continuousOn))).measurable_piecewise
        continuous_const.continuousOn hopen.measurableSet

#print axioms scalarEndTimeCutoff_measurable
run_cmd Lean.logInfo "AGY30:ACTUAL_END_TIME_CUTOFFS_NOT_PASS"

def twoEndScalarTimeCutoff (region : Bool → Set P) (r : Bool → P → ℝ)
    (T : ℝ) (n : ℕ) (p : P) : ℝ :=
  scalarEndTimeCutoff (region false) (r false) T n p *
    scalarEndTimeCutoff (region true) (r true) T n p

theorem twoEndScalarTimeCutoff_bounds (region : Bool → Set P) (r : Bool → P → ℝ)
    (T : ℝ) (n : ℕ) (p : P) :
    0 ≤ twoEndScalarTimeCutoff region r T n p ∧ twoEndScalarTimeCutoff region r T n p ≤ 1 := by
  have ha := scalarEndTimeCutoff_bounds (region false) (r false) T n p
  have hb := scalarEndTimeCutoff_bounds (region true) (r true) T n p
  dsimp only [twoEndScalarTimeCutoff]
  exact ⟨mul_nonneg ha.1 hb.1,by nlinarith⟩

theorem twoEndScalarTimeCutoff_lower (region : Bool → Set P) (r : Bool → P → ℝ)
    (hd : Disjoint (region false) (region true)) (T : ℝ) (n : ℕ)
    (e : Bool) {p : P} (hp : p ∈ region e) (ht : r e p ≤ T+(n:ℝ)) :
    twoEndScalarTimeCutoff region r T n p = 1 := by
  cases e with
  | false =>
    have hn : p ∉ region true := fun hq => Set.disjoint_left.mp hd hp hq
    rw [twoEndScalarTimeCutoff,scalarEndTimeCutoff_lower _ _ _ _ ht,
      scalarEndTimeCutoff_outside _ _ _ _ hn,one_mul]
  | true =>
    have hn : p ∉ region false := fun hq => Set.disjoint_left.mp hd hq hp
    rw [twoEndScalarTimeCutoff,scalarEndTimeCutoff_outside _ _ _ _ hn,
      scalarEndTimeCutoff_lower _ _ _ _ ht,one_mul]

theorem twoEndScalarTimeCutoff_upper (region : Bool → Set P) (r : Bool → P → ℝ)
    (T : ℝ) (n : ℕ) (e : Bool) {p : P} (hp : p ∈ region e)
    (ht : T+(n:ℝ)+1 ≤ r e p) : twoEndScalarTimeCutoff region r T n p = 0 := by
  cases e with
  | false => rw [twoEndScalarTimeCutoff,scalarEndTimeCutoff_upper _ _ _ _ hp ht,zero_mul]
  | true => rw [twoEndScalarTimeCutoff,scalarEndTimeCutoff_upper _ _ _ _ hp ht,mul_zero]

theorem twoEndScalarTimeCutoff_eventually_one (region : Bool → Set P) (r : Bool → P → ℝ)
    (T : ℝ) (p : P) : (fun n => twoEndScalarTimeCutoff region r T n p) =ᶠ[atTop] fun _ => 1 := by
  filter_upwards [scalarEndTimeCutoff_eventually_one (region false) (r false) T p,
    scalarEndTimeCutoff_eventually_one (region true) (r true) T p] with n hn hm
  simp only [twoEndScalarTimeCutoff,hn,hm,one_mul]

theorem twoEndScalarTimeCutoff_measurable [TopologicalSpace P] [MeasurableSpace P] [BorelSpace P]
    (region : Bool → Set P) (r : Bool → P → ℝ) (T : ℝ) (n : ℕ)
    (hopen : ∀ e, IsOpen (region e)) (hr : ∀ e, ContinuousOn (r e) (region e)) :
    Measurable (twoEndScalarTimeCutoff region r T n) :=
  (scalarEndTimeCutoff_measurable _ _ _ _ (hopen false) (hr false)).mul
    (scalarEndTimeCutoff_measurable _ _ _ _ (hopen true) (hr true))

theorem twoEndScalarTimeCutoff_integral_tendsto
    [TopologicalSpace P] [MeasurableSpace P] [BorelSpace P] (μ : Measure P)
    (region : Bool → Set P) (r : Bool → P → ℝ) (T : ℝ)
    (hopen : ∀ e, IsOpen (region e)) (hr : ∀ e, ContinuousOn (r e) (region e))
    (F : P → ℝ) (hF : Integrable F μ) :
    Tendsto (fun n => ∫ p, twoEndScalarTimeCutoff region r T n p * F p ∂μ)
      atTop (𝓝 (∫ p, F p ∂μ)) := by
  apply tendsto_integral_of_dominated_convergence (fun p => ‖F p‖)
  · intro n
    exact (twoEndScalarTimeCutoff_measurable region r T n hopen hr).aestronglyMeasurable.mul
      hF.aestronglyMeasurable
  · exact hF.norm
  · intro n
    exact Filter.Eventually.of_forall fun p => by
      have hb := twoEndScalarTimeCutoff_bounds region r T n p
      rw [norm_mul,Real.norm_of_nonneg hb.1]
      calc
        twoEndScalarTimeCutoff region r T n p * ‖F p‖ ≤ 1*‖F p‖ :=
          mul_le_mul_of_nonneg_right hb.2 (norm_nonneg _)
        _ = ‖F p‖ := one_mul _
  · exact Filter.Eventually.of_forall fun p => by
      have he : (fun n => twoEndScalarTimeCutoff region r T n p * F p) =ᶠ[atTop] fun _ => F p :=
        (twoEndScalarTimeCutoff_eventually_one region r T p).mono fun n hn => by
          change twoEndScalarTimeCutoff region r T n p = 1 at hn
          change twoEndScalarTimeCutoff region r T n p * F p = F p
          rw [hn,one_mul]
      exact tendsto_const_nhds.congr' he.symm

#print axioms twoEndScalarTimeCutoff_integral_tendsto

end ScalarEndTimeCutoffs

section OriginalTwoEndScalarCutoffData
variable {K : Representative} {disk : ImmersedDisk K}

set_option maxHeartbeats 300000 in
/-- The actual original end regions give measurable smooth-transition cutoffs
with the exact two shells. Only the stated measurability and limit are asserted
here; the global derivative/Green statements are proved separately. -/
theorem original_two_end_scalar_cutoff_data (G : Completion.Geometry disk) :
    letI : MeasurableSpace (ASDGeometry.Complement G) := borel _;
    ∀ (region : Bool → Set (ASDGeometry.Complement G)) (r : Bool → ASDGeometry.Complement G → ℝ),
    (∀ e, IsOpen (region e)) → Disjoint (region false) (region true) →
    (∀ e p, p ∈ region e ↔
      ∃ (z : UnitS3 × Completion.PositiveTime)
        (hz : ASDGeometry.openEndMap (d := disk) e z ∉ range (Completion.surfaceMap disk)),
        1 < z.2.val ∧ ASDGeometry.endPoint G e z hz = p) →
    (∀ (e : Bool) (z : UnitS3 × Completion.PositiveTime)
        (hz : ASDGeometry.openEndMap (d := disk) e z ∉ range (Completion.surfaceMap disk)),
        1 < z.2.val → r e (ASDGeometry.endPoint G e z hz) = z.2.val) →
    ∀ T : ℝ, ∃ χ : ℕ → ASDGeometry.Complement G → ℝ,
      (∀ n, Measurable (χ n)) ∧
      (∀ n p, 0 ≤ χ n p ∧ χ n p ≤ 1) ∧
      (∀ (n : ℕ) e p, p ∈ region e → r e p ≤ T+(n:ℝ) → χ n p = 1) ∧
      (∀ (n : ℕ) e p, p ∈ region e → T+(n:ℝ)+1 ≤ r e p → χ n p = 0) ∧
      (∀ p, (fun n => χ n p) =ᶠ[atTop] fun _ => 1) ∧
      (∀ (μ : Measure (ASDGeometry.Complement G)) (F : ASDGeometry.Complement G → ℝ),
        Integrable F μ → Tendsto (fun n => ∫ p, χ n p*F p ∂μ) atTop (𝓝 (∫ p, F p ∂μ))) := by
  letI : MeasurableSpace (ASDGeometry.Complement G) := borel _
  letI : BorelSpace (ASDGeometry.Complement G) := ⟨rfl⟩
  intro region r hopen hd hregion hr T
  have hrc : ∀ e, ContinuousOn (r e) (region e) := fun e =>
    original_end_radius_continuousOn G e (region e) (r e) (hregion e) (hr e)
  refine ⟨twoEndScalarTimeCutoff region r T,
    fun n => twoEndScalarTimeCutoff_measurable region r T n hopen hrc,
    twoEndScalarTimeCutoff_bounds region r T,?_,?_,
    twoEndScalarTimeCutoff_eventually_one region r T,?_⟩
  · intro n e p hp ht
    exact twoEndScalarTimeCutoff_lower region r hd T n e hp ht
  · intro n e p hp ht
    exact twoEndScalarTimeCutoff_upper region r T n e hp ht
  · intro μ F hF
    exact twoEndScalarTimeCutoff_integral_tendsto μ region r T hopen hrc F hF

#print axioms original_two_end_scalar_cutoff_data
run_cmd Lean.logInfo "AGY30:ORIGINAL_TWO_END_SCALAR_CUTOFF_DATA_NOT_PASS"
end OriginalTwoEndScalarCutoffData

section SameOriginalScalarDualFlux

set_option maxHeartbeats 600000 in
/-- The original Y data supply the physical dual, actual two-end cutoffs and
native cutoff-pairing flux limit. No Laplacian or Green theorem is assumed. -/
theorem same_original_scalar_dual_and_cutoff_flux :
    ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
      (S : ASDSetup.Raw.{u} disk ν omega), S.GeometryConditions →
    letI := S.completion.ambientCharts;
    letI := S.completion.ambientManifold;
    letI := S.adjoint.fiberBundle;
    letI := S.adjoint.vectorBundle;
    letI := S.adjoint.smoothBundle;
    letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _;
    ∀ (Y : Type v) [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
      (encY : Y ≃ₜ ASDDomains.Sobolev S.bundle S.adjoint S.atlas S.metricData.metric S.measure
        S.reference.val.val S.nativeAdjoint 0 0)
      (readY : Y → ASDAdjoint.CovariantTensor S.bundle 0),
      (∀ y, ASDDomains.PhysicalRealization S.bundle S.adjoint S.atlas S.metricData.metric S.measure
        S.reference.val.val S.nativeAdjoint 0 0 S.weight (encY y) (readY y)) →
      (∀ x y (c : ℝ), readY (x+c•y) = readY x+c•readY y) →
      (∀ p, 0 < S.weight p) →
    ∀ (region : Bool → Set (ASDGeometry.Complement S.completion))
      (r : Bool → ASDGeometry.Complement S.completion → ℝ),
      (∀ e, IsOpen (region e)) → Disjoint (region false) (region true) →
      (∀ e p, p ∈ region e ↔
        ∃ (z : UnitS3 × Completion.PositiveTime)
          (hz : ASDGeometry.openEndMap (d := disk) e z ∉ range (Completion.surfaceMap disk)),
          1 < z.2.val ∧ ASDGeometry.endPoint S.completion e z hz = p) →
      (∀ (e : Bool) (z : UnitS3 × Completion.PositiveTime)
          (hz : ASDGeometry.openEndMap (d := disk) e z ∉ range (Completion.surfaceMap disk)),
          1 < z.2.val → r e (ASDGeometry.endPoint S.completion e z hz) = z.2.val) →
    ∀ (T : ℝ) (z0 : Y),
    ∃ (dual : Y → ASDAdjoint.CovariantTensor S.bundle 0)
      (χ : ℕ → ASDGeometry.Complement S.completion → ℝ)
      (flux : Y → ℕ → ℝ) (slope : Y →L[ℝ] ℝ),
      (∀ n, Measurable (χ n)) ∧
      (∀ n p, 0 ≤ χ n p ∧ χ n p ≤ 1) ∧
      (∀ (n : ℕ) e p, p ∈ region e → r e p ≤ T+(n:ℝ) → χ n p = 1) ∧
      (∀ (n : ℕ) e p, p ∈ region e → T+(n:ℝ)+1 ≤ r e p → χ n p = 0) ∧
      (∀ y z, Integrable (fun p => inner ℝ (dual y p 0) (readY z p 0)) S.measure ∧
        inner ℝ y z = ∫ p, inner ℝ (dual y p 0) (readY z p 0) ∂S.measure) ∧
      (∀ y n, flux y n = ∫ p, χ n p * inner ℝ (dual y p 0) (readY z0 p 0) ∂S.measure) ∧
      (∀ y, slope y = inner ℝ y z0) ∧
      (∀ y, Tendsto (flux y) atTop (𝓝 (inner ℝ y z0)) ∧
        Tendsto (flux y) atTop (𝓝 (slope y))) := by
  intro K disk ν omega S hGeom
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
  intro Y _ _ _ encY readY hPhys hlin hw region r hopen hd hregion hr T z0
  obtain ⟨dual,Q,hQ,hpair⟩ := original_zero_order_scalar_has_physical_dual S.bundle S.adjoint
    S.atlas S.metricData.metric S.measure S.reference.val.val S.nativeAdjoint hGeom.volume
      S.weight (fun p => (hw p).ne') Y encY readY hPhys hlin
  obtain ⟨χ,hχmeas,hχbound,hχlow,hχhigh,hχevent,hχint⟩ :=
    original_two_end_scalar_cutoff_data S.completion region r hopen hd hregion hr T
  let flux := fun (y : Y) (n : ℕ) =>
    ∫ p, χ n p * inner ℝ (dual y p 0) (readY z0 p 0) ∂S.measure
  let slope : Y →L[ℝ] ℝ := innerSL ℝ z0
  have hslope (y : Y) : slope y = inner ℝ y z0 := real_inner_comm _ _
  refine ⟨dual,χ,flux,slope,hχmeas,hχbound,hχlow,hχhigh,hpair,fun _ _ => rfl,hslope,?_⟩
  intro y
  have hh := hχint S.measure (fun p => inner ℝ (dual y p 0) (readY z0 p 0)) (hpair y z0).1
  rw [← (hpair y z0).2] at hh
  exact ⟨hh,by simpa only [hslope] using hh⟩

#print axioms same_original_scalar_dual_and_cutoff_flux
run_cmd Lean.logInfo "AGY30:SAME_ORIGINAL_SCALAR_DUAL_FLUX_END_NOT_PASS"
end SameOriginalScalarDualFlux

section OriginalCarrierFullJet

set_option maxHeartbeats 600000 in
/-- The exact original full finite-jet realization is linear in the supplied
carrier. The only jet-set algebra used is the already published same-core B56
submodule; B54 identifies the original Sobolev points through their zero jets. -/
theorem original_carrier_full_jet_clm :
    ∀ {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
      (E : ASDSectors.FramedSU2Bundle.{u} disk G) (J : ASDAdjoint.Geometry E),
    letI := G.ambientCharts;
    letI := G.ambientManifold;
    letI := J.fiberBundle;
    letI := J.vectorBundle;
    letI := J.smoothBundle;
    letI : MeasurableSpace (ASDGeometry.Complement G) := borel _;
    ∀ {ν : ℕ} {omega : ℝ} (atlas : ASDAdjoint.OrbifoldAtlas E ν omega)
      (g : ASDGeometry.Metric G) (μ : ASDGeometry.VolumeMeasure G)
      (Aref : E.NativeConnection) (Dref : ASDAdjoint.NativeAdjointConnection E J Aref)
      (hμ : ASDGeometry.MetricVolumeCondition G g μ) (degree k : ℕ)
      (φ : ASDGeometry.Complement G → ℝ),
      (∀ p, φ p ≠ 0) →
    ∀ (X : Type v) [NormedAddCommGroup X] [NormedSpace ℝ X]
      (enc : X ≃ₜ ASDDomains.Sobolev E J atlas g μ Aref Dref degree k)
      (read : X → ASDAdjoint.CovariantTensor E degree),
      (∀ x, ASDDomains.PhysicalRealization E J atlas g μ Aref Dref degree k φ (enc x) (read x)) →
      (∀ x y (c : ℝ), read (x+c•y) = read x+c•read y) →
    ∃ F : X →L[ℝ] ASDDomains.JetSpace μ degree k,
      Function.Injective F ∧ (∀ x, F x = (enc x).val) ∧
      Set.range F = ASDDomains.SobolevJetSet E J atlas g μ Aref Dref degree k ∧
      IsClosed (Set.range F) := by
  intro K disk G E J
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement G) := borel _
  intro ν omega atlas g μ Aref Dref hμ degree k φ hφ X _ _ enc read hPhys hlin
  obtain ⟨Z,hZi,hZval,hZread⟩ := original_carrier_zeroJet_clm E J atlas g μ Aref Dref
    hμ degree k φ hφ X enc read hPhys hlin
  let U := AdjointCoreSubspace.sobolevSubmodule E J atlas g μ Aref Dref degree k
  have hU : (U : Set (ASDDomains.JetSpace μ degree k)) =
      ASDDomains.SobolevJetSet E J atlas g μ Aref Dref degree k :=
    AdjointCoreSubspace.sobolevSubmodule_carrier E J atlas g μ Aref Dref degree k
  have hUenc (x : X) : (enc x).val ∈ U := by
    change (enc x).val ∈ (U : Set (ASDDomains.JetSpace μ degree k))
    rw [hU]
    exact (enc x).property
  have hmem (v : ASDDomains.JetSpace μ degree k) (hv : v ∈ U) :
      v ∈ ASDDomains.SobolevJetSet E J atlas g μ Aref Dref degree k :=
    (congrArg (fun T : Set (ASDDomains.JetSpace μ degree k) => v ∈ T) hU).mp hv
  let f := fun x : X => (enc x).val
  have hfa (x y : X) : f (x+y) = f x+f y := by
    have hm : (enc x).val+(enc y).val ∈
        ASDDomains.SobolevJetSet E J atlas g μ Aref Dref degree k := by
      exact hmem _ (U.add_mem (hUenc x) (hUenc y))
    let z : ASDDomains.Sobolev E J atlas g μ Aref Dref degree k := ⟨_,hm⟩
    have heq : enc (x+y) = z := by
      apply AdjointZeroJetFaithfulness.zeroJet_injective E J atlas g μ Aref Dref degree k hμ
      change ASDDomains.zeroJet E J atlas g μ Aref Dref degree k (enc (x+y)) =
        ASDDomains.zeroJet E J atlas g μ Aref Dref degree k (enc x) +
          ASDDomains.zeroJet E J atlas g μ Aref Dref degree k (enc y)
      simpa only [hZval] using Z.map_add x y
    exact congrArg Subtype.val heq
  have hfs (c : ℝ) (x : X) : f (c•x) = c•f x := by
    have hm : c•(enc x).val ∈ ASDDomains.SobolevJetSet E J atlas g μ Aref Dref degree k := by
      exact hmem _ (U.smul_mem c (hUenc x))
    let z : ASDDomains.Sobolev E J atlas g μ Aref Dref degree k := ⟨_,hm⟩
    have heq : enc (c•x) = z := by
      apply AdjointZeroJetFaithfulness.zeroJet_injective E J atlas g μ Aref Dref degree k hμ
      change ASDDomains.zeroJet E J atlas g μ Aref Dref degree k (enc (c•x)) =
        c•ASDDomains.zeroJet E J atlas g μ Aref Dref degree k (enc x)
      simpa only [hZval] using Z.map_smul c x
    exact congrArg Subtype.val heq
  let F : X →L[ℝ] ASDDomains.JetSpace μ degree k :=
    { toFun := f
      map_add' := hfa
      map_smul' := fun c x => by simpa only [RingHom.id_apply] using hfs c x
      cont := continuous_subtype_val.comp enc.continuous }
  have hRange : Set.range F = ASDDomains.SobolevJetSet E J atlas g μ Aref Dref degree k := by
    ext v
    constructor
    · rintro ⟨x,rfl⟩
      exact (enc x).property
    · intro hv
      refine ⟨enc.symm ⟨v,hv⟩,?_⟩
      exact congrArg Subtype.val (enc.apply_symm_apply ⟨v,hv⟩)
  refine ⟨F,?_,fun _ => rfl,hRange,?_⟩
  · intro x y hxy
    apply enc.injective
    exact Subtype.ext hxy
  · rw [hRange]
    exact isClosed_closure

#print axioms original_carrier_full_jet_clm
run_cmd Lean.logInfo "AGY30:ACTUAL_ORIGINAL_CARRIER_FULL_JET_END_NOT_PASS"
end OriginalCarrierFullJet

section ScalarJetTraceOperators
variable {P : Type u} [MeasurableSpace P] (μ : Measure P)
  {X : Type v} [NormedAddCommGroup X] [NormedSpace ℝ X]

def originalJetComponent {degree k : ℕ}
    (F : X →L[ℝ] CovariantSobolev.JetL2 (n := 4) (r := ASDDomains.coefficientDimension) μ degree k)
    (j : Fin (k+1)) :
    X →L[ℝ] Lp (CovariantSobolev.JetValue (n := 4)
      (r := ASDDomains.coefficientDimension) degree j.val) 2 μ :=
  (PiLp.proj 2 _ j).comp F

theorem originalJetComponent_value {degree k : ℕ}
    (F : X →L[ℝ] CovariantSobolev.JetL2 (n := 4) (r := ASDDomains.coefficientDimension) μ degree k)
    (j : Fin (k+1)) (x : X) : originalJetComponent μ F j x = F x j := rfl

end ScalarJetTraceOperators

/-- The negative trace in the actual orthonormal metric-frame jet coordinates.
Conversion to the tangentFrame/metricGram formula and connection/weight terms
is a separate identity; this is not asserted to be the whole scalar operator. -/
def scalarSecondJetTrace (r : ℕ) :
    CovariantSobolev.JetValue (n := 4) (r := r) 0 2 →L[ℝ]
      CovariantSobolev.JetValue (n := 4) (r := r) 0 0 := by
  let L : CovariantSobolev.JetValue (n := 4) (r := r) 0 2 →ₗ[ℝ]
      CovariantSobolev.JetValue (n := 4) (r := r) 0 0 :=
    { toFun := fun v => WithLp.toLp 2 fun a => -(∑ i : Fin 4, v (![i,i],a.2))
      map_add' := by
        intro v w
        apply PiLp.ext
        intro a
        change -(∑ i : Fin 4, (v (![i,i],a.2)+w (![i,i],a.2))) =
          -(∑ i : Fin 4, v (![i,i],a.2)) + -(∑ i : Fin 4, w (![i,i],a.2))
        rw [Finset.sum_add_distrib,neg_add]
      map_smul' := by
        intro c v
        apply PiLp.ext
        intro a
        change -(∑ i : Fin 4, c*v (![i,i],a.2)) = c * (-(∑ i : Fin 4, v (![i,i],a.2)))
        rw [← Finset.mul_sum]
        ring }
  exact L.toContinuousLinearMap

theorem scalarSecondJetTrace_value (r : ℕ)
    (v : CovariantSobolev.JetValue (n := 4) (r := r) 0 2)
    (a : (Fin 0 → Fin 4) × Fin r) :
    scalarSecondJetTrace r v a = -(∑ i : Fin 4, v (![i,i],a.2)) := rfl

#print axioms scalarSecondJetTrace
run_cmd Lean.logInfo "AGY30:REFERENCE_SCALAR_METRIC_FRAME_TRACE_NOT_PASS"

end KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
