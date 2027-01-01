import FourierOriginalCompletion
import KnotHolonomy.ContractRevision20261125.P004.P033OriginalP004SignedWeightedSchwartzDensity

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxHeartbeats 900000
open scoped Topology ENNReal BigOperators ContDiff InnerProductSpace SchwartzMap
open MeasureTheory Filter FourierTransform
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open NativeEuclideanL2 NativeFiniteFourier NativeWeakJetFaithfulness NativeCompactMultipliers
open NativeIntegerFourierJets
open KnotHolonomy.Dots.Development.SingularAnalysis

namespace P038.FourierWeightedReal

abbrev Spectrum (d r : ℕ) := Lp (ComplexCoefficient r) 2 (volume : Measure (NativeE d))

def weight (d m : ℕ) (ξ : NativeE d) : ℝ := (Real.sqrt (1 + ‖ξ‖^2))^m

theorem weight_pos (d m : ℕ) (ξ : NativeE d) : 0 < weight d m ξ := by
  unfold weight
  exact pow_pos (Real.sqrt_pos.2 (by positivity)) _

theorem weight_even (d m : ℕ) (ξ : NativeE d) : weight d m (-ξ) = weight d m ξ := by
  simp only [weight,norm_neg]

theorem weight_sq (d m : ℕ) (ξ : NativeE d) : (weight d m ξ)^2 = (1+‖ξ‖^2)^m := by
  unfold weight
  rw [sq,← mul_pow,← sq,Real.sq_sqrt (by positivity)]

theorem reflection_ae (d r : ℕ) (z : Spectrum d r) :
    (fun ξ => reflectionL2 d r z ξ) =ᵐ[volume] (fun ξ : NativeE d => z (-ξ)) := by
  exact Lp.coeFn_compMeasurePreserving z (modelReflection d).measurePreserving

theorem conjugation_ae (d r : ℕ) (z : Spectrum d r) :
    (fun ξ => coefficientConjugateL2 d r z ξ) =ᵐ[volume]
      (fun ξ : NativeE d => coefficientConjugate r (z ξ)) := by
  filter_upwards [coefficientConjugateL2_ae d r z] with ξ hξ
  ext j
  exact (hξ j).trans (coefficientConjugate_apply r (z ξ) j).symm

theorem sector_operator_ae (d r : ℕ) (z : Spectrum d r) :
    (fun ξ => coefficientConjugateL2 d r (reflectionL2 d r z) ξ) =ᵐ[volume]
      (fun ξ : NativeE d => coefficientConjugate r (z (-ξ))) := by
  filter_upwards [conjugation_ae d r (reflectionL2 d r z),reflection_ae d r z] with ξ hC hR
  exact hC.trans (congrArg (coefficientConjugate r) hR)

theorem sector_fixed_ae (d r : ℕ) (z : realSpectrum d r) :
    (fun ξ : NativeE d => coefficientConjugate r (z.val (-ξ))) =ᵐ[volume] z.val := by
  have h := sector_operator_ae d r z.val
  have hz := z.property
  change coefficientConjugateL2 d r (reflectionL2 d r z.val) = z.val at hz
  simpa only [hz] using h.symm

/-- Multiplication by any literal real even weight preserves the original E08 sector. -/
theorem even_real_multiplier_sector (d r : ℕ) (b : NativeE d → ℝ)
    (hb : ∀ ξ, b (-ξ) = b ξ) (z : realSpectrum d r)
    (v : Spectrum d r)
    (hv : (fun ξ : NativeE d => v ξ) =ᵐ[volume] (fun ξ => b ξ • z.val ξ)) :
    v ∈ realSpectrum d r := by
  change coefficientConjugateL2 d r (reflectionL2 d r v) = v
  apply Lp.ext
  have hneg := (modelReflection d).measurePreserving.quasiMeasurePreserving.ae hv
  filter_upwards [sector_operator_ae d r v,hv,hneg,sector_fixed_ae d r z] with ξ hOp hV hN hZ
  change v (-ξ) = b (-ξ) • z.val (-ξ) at hN
  calc
    _ = coefficientConjugate r (v (-ξ)) := hOp
    _ = b ξ • coefficientConjugate r (z.val (-ξ)) := by rw [hN,map_smul,hb ξ]
    _ = b ξ • z.val ξ := congrArg (b ξ • ·) hZ
    _ = _ := hV.symm

theorem realSpectrum_isClosed (d r : ℕ) : IsClosed (realSpectrum d r : Set (Spectrum d r)) :=
  isClosed_eq ((coefficientConjugateL2 d r).continuous.comp (reflectionL2 d r).continuous) continuous_id

instance spectrumComplete (d r : ℕ) : CompleteSpace (realSpectrum d r) :=
  (realSpectrum_isClosed d r).completeSpace_coe

def weightedSchwartz {d r : ℕ} (m : ℕ) (f : SchwartzMap (NativeE d) (NativeE r))
    (ξ : NativeE d) : ComplexCoefficient r :=
  weight d m ξ • (𝓕 (complexifySchwartz d r f) : SchwartzMap (NativeE d) (ComplexCoefficient r)) ξ

theorem weightedSchwartz_mem {d r : ℕ} (m : ℕ) (f : SchwartzMap (NativeE d) (NativeE r)) :
    MemLp (weightedSchwartz m f) 2 (volume : Measure (NativeE d)) := by
  have hcont : Continuous (weightedSchwartz m f) := by
    unfold weightedSchwartz weight
    fun_prop
  apply (memLp_two_iff_integrable_sq_norm hcont.aestronglyMeasurable).2
  have hnorm (ξ : NativeE d) : ‖weightedSchwartz m f ξ‖^2 =
      (1+‖ξ‖^2)^m * ‖(𝓕 (complexifySchwartz d r f) : SchwartzMap (NativeE d) (ComplexCoefficient r)) ξ‖^2 := by
    rw [weightedSchwartz,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,weight_sq]
  simp_rw [hnorm]
  exact besselEnergy_integrable d r m (𝓕 (complexifySchwartz d r f))

def weightedSchwartzLp {d r : ℕ} (m : ℕ) (f : SchwartzMap (NativeE d) (NativeE r)) : Spectrum d r :=
  (weightedSchwartz_mem m f).toLp (weightedSchwartz m f)

theorem weightedSchwartzLp_ae {d r : ℕ} (m : ℕ) (f : SchwartzMap (NativeE d) (NativeE r)) :
    (fun ξ : NativeE d => weightedSchwartzLp m f ξ) =ᵐ[volume] weightedSchwartz m f :=
  (weightedSchwartz_mem m f).coeFn_toLp

theorem weightedSchwartzLp_sector {d r : ℕ} (m : ℕ) (f : SchwartzMap (NativeE d) (NativeE r)) :
    weightedSchwartzLp m f ∈ realSpectrum d r := by
  let z : realSpectrum d r := realSpectrumFourier d r (f.toLp 2 volume)
  apply even_real_multiplier_sector d r (weight d m) (weight_even d m) z
  have hF := (𝓕 (complexifySchwartz d r f) : SchwartzMap (NativeE d) (ComplexCoefficient r)).coeFn_toLp 2 volume
  have hz : z.val = (𝓕 (complexifySchwartz d r f) : SchwartzMap (NativeE d) (ComplexCoefficient r)).toLp 2 volume :=
    realCoefficientFourier_schwartz d r f
  filter_upwards [weightedSchwartzLp_ae m f,hF] with ξ hU hFξ
  rw [hz,hFξ]
  exact hU

theorem weightedSchwartzLp_norm_sq {d r : ℕ} (m : ℕ)
    (f : SchwartzMap (NativeE d) (NativeE r)) :
    ‖weightedSchwartzLp m f‖^2 = besselCoreNormSq d r m f := by
  rw [FourierCoefficientMap.lp_norm_sq_eq_integral volume]
  apply integral_congr_ae
  filter_upwards [weightedSchwartzLp_ae m f] with ξ hξ
  rw [hξ,weightedSchwartz,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,weight_sq]


theorem weightedSchwartzLp_add {d r : ℕ} (m : ℕ)
    (f g : SchwartzMap (NativeE d) (NativeE r)) :
    weightedSchwartzLp m (f+g) = weightedSchwartzLp m f + weightedSchwartzLp m g := by
  apply Lp.ext
  filter_upwards [weightedSchwartzLp_ae m (f+g),weightedSchwartzLp_ae m f,
    weightedSchwartzLp_ae m g,Lp.coeFn_add (weightedSchwartzLp m f) (weightedSchwartzLp m g)]
      with ξ hfg hf hg hadd
  rw [hfg,hadd]
  change weightedSchwartz m (f+g) ξ = weightedSchwartzLp m f ξ + weightedSchwartzLp m g ξ
  rw [hf,hg]
  simp only [weightedSchwartz,map_add,FourierTransform.fourier_add,SchwartzMap.add_apply,smul_add]

theorem weightedSchwartzLp_smul {d r : ℕ} (m : ℕ) (c : ℝ)
    (f : SchwartzMap (NativeE d) (NativeE r)) :
    weightedSchwartzLp m (c • f) = c • weightedSchwartzLp m f := by
  apply Lp.ext
  filter_upwards [weightedSchwartzLp_ae m (c • f),weightedSchwartzLp_ae m f,
    Lp.coeFn_smul c (weightedSchwartzLp m f)] with ξ hcf hf hsmul
  rw [hcf,hsmul]
  change weightedSchwartz m (c • f) ξ = c • weightedSchwartzLp m f ξ
  rw [hf]
  simp only [weightedSchwartz,map_smul,FourierTransform.fourier_smul,SchwartzMap.smul_apply]
  exact smul_comm _ _ _

def weightedCore (d r m : ℕ) : SchwartzGraphCore d r m →ₗ[ℝ] realSpectrum d r where
  toFun f := ⟨weightedSchwartzLp m (schwartzReadout d r m f),weightedSchwartzLp_sector m _⟩
  map_add' f g := by
    apply Subtype.ext
    change weightedSchwartzLp m (schwartzReadout d r m (f+g)) = _
    rw [map_add,weightedSchwartzLp_add]
    rfl
  map_smul' c f := by
    apply Subtype.ext
    change weightedSchwartzLp m (schwartzReadout d r m (c • f)) = _
    rw [map_smul,weightedSchwartzLp_smul]
    rfl

def forwardConstant (m : ℕ) : ℝ := Real.sqrt ((2:ℝ)^m * (m+1 : ℕ))

def inverseConstant (m : ℕ) : ℝ := Real.sqrt (fourierJetScale^m)

private theorem sqrt_norm_bound {a b C : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hC : 0 ≤ C)
    (h : a^2 ≤ C*b^2) : a ≤ Real.sqrt C * b := by
  apply (sq_le_sq₀ ha (mul_nonneg (Real.sqrt_nonneg C) hb)).1
  rwa [mul_pow,Real.sq_sqrt hC]

theorem weightedCore_bounds (d r m : ℕ) (f : SchwartzGraphCore d r m) :
    ‖weightedCore d r m f‖ ≤ forwardConstant m * ‖f‖ ∧
      ‖f‖ ≤ inverseConstant m * ‖weightedCore d r m f‖ := by
  have hn : ‖weightedCore d r m f‖^2 = besselCoreNormSq d r m (schwartzReadout d r m f) :=
    weightedSchwartzLp_norm_sq m (schwartzReadout d r m f)
  have hg := schwartzGraphCore_energy_comparison d r m f
  have hf := besselCoreNormSq_le_realJet d r m (schwartzReadout d r m f)
  have hi := realCoreJetNormSq_le_bessel d r m (schwartzReadout d r m f)
  constructor
  · apply sqrt_norm_bound (norm_nonneg _) (norm_nonneg _) (by positivity)
    rw [hn]
    exact hf.trans (by simpa only [mul_assoc] using
      mul_le_mul_of_nonneg_left hg.2 (by positivity : (0:ℝ) ≤ 2^m))
  · apply sqrt_norm_bound (norm_nonneg _) (norm_nonneg _)
      (pow_nonneg (le_trans zero_le_one fourierJetScale_one_le) m)
    rw [hn]
    exact hg.1.trans hi

def weightedCoreCLM (d r m : ℕ) : SchwartzGraphCore d r m →L[ℝ] realSpectrum d r :=
  (weightedCore d r m).mkContinuous (forwardConstant m) (fun f => (weightedCore_bounds d r m f).1)

/-- Actual E08 real spectrum, with the exact original finite-order graph completion. -/
def weightedCompletion (d r m : ℕ) : SchwartzGraphCompletion d r m →L[ℝ] realSpectrum d r :=
  (weightedCoreCLM d r m).fromCompletion

@[simp] theorem weightedCompletion_core (d r m : ℕ) (f : SchwartzGraphCore d r m) :
    weightedCompletion d r m (f : SchwartzGraphCompletion d r m) = weightedCore d r m f :=
  (weightedCoreCLM d r m).fromCompletion_apply_coe f

theorem weightedCompletion_bounds (d r m : ℕ) (u : SchwartzGraphCompletion d r m) :
    ‖weightedCompletion d r m u‖ ≤ forwardConstant m * ‖u‖ ∧
      ‖u‖ ≤ inverseConstant m * ‖weightedCompletion d r m u‖ := by
  let p : SchwartzGraphCompletion d r m → Prop := fun v =>
    ‖weightedCompletion d r m v‖ ≤ forwardConstant m * ‖v‖ ∧
      ‖v‖ ≤ inverseConstant m * ‖weightedCompletion d r m v‖
  change p u
  apply DenseRange.induction_on (p := p) (schwartzGraphCompletion_dense d r m) u
  · apply IsClosed.inter
    · exact isClosed_le (weightedCompletion d r m).continuous.norm
        (continuous_const.mul continuous_norm)
    · exact isClosed_le continuous_norm
        (continuous_const.mul (weightedCompletion d r m).continuous.norm)
  · intro f
    simpa only [p,weightedCompletion_core,UniformSpace.Completion.norm_coe] using
      weightedCore_bounds d r m f

theorem weightedCompletion_antilipschitz (d r m : ℕ) :
    AntilipschitzWith ⟨inverseConstant m,Real.sqrt_nonneg _⟩ (weightedCompletion d r m) :=
  (weightedCompletion d r m).antilipschitz_of_bound (fun u => (weightedCompletion_bounds d r m u).2)

theorem weightedCompletion_dense (d r m : ℕ) : DenseRange (weightedCompletion d r m) := by
  apply Metric.denseRange_iff.mpr
  intro z ε hε
  obtain ⟨f,hU,_,hSector,hClose⟩ :=
    KnotHolonomy.ContractRevision20261125.P004.P033OriginalP004SignedWeightedSchwartzDensity.originalP004SignedWeightedRealSchwartz_dense
      d r (m : ℤ) z ε hε
  let fc : SchwartzGraphCore d r m := f
  refine ⟨(fc : SchwartzGraphCompletion d r m),?_⟩
  rw [weightedCompletion_core,dist_comm,dist_eq_norm]
  change ‖weightedSchwartzLp m f - z.val‖ < ε
  have hEq : hU.toLp _ = weightedSchwartzLp m f := by
    apply Lp.ext
    filter_upwards [hU.coeFn_toLp,weightedSchwartzLp_ae m f] with ξ hξ hUξ
    rw [hξ,hUξ]
    simp only [weightedSchwartz,weight,zpow_natCast]
  simpa only [hEq] using hClose

theorem weightedCompletion_surjective (d r m : ℕ) : Function.Surjective (weightedCompletion d r m) := by
  intro z
  have h := weightedCompletion_dense d r m z
  have hClosed := (weightedCompletion_antilipschitz d r m).isClosed_range
    (weightedCompletion d r m).uniformContinuous
  rwa [hClosed.closure_eq] at h

/-- The required weighted Fourier coordinate map is onto the literal E08 real sector. -/
def realSpectrumEquiv (d r m : ℕ) : SchwartzGraphCompletion d r m ≃L[ℝ] realSpectrum d r :=
  let e := LinearEquiv.ofBijective (weightedCompletion d r m).toLinearMap
    ⟨(weightedCompletion_antilipschitz d r m).injective,weightedCompletion_surjective d r m⟩
  e.toContinuousLinearEquivOfBounds (forwardConstant m) (inverseConstant m)
    (fun u => (weightedCompletion_bounds d r m u).1)
    (fun z => by
      have h := (weightedCompletion_bounds d r m (e.symm z)).2
      have hz : weightedCompletion d r m (e.symm z) = z := e.apply_symm_apply z
      simpa only [hz] using h)

@[simp] theorem realSpectrumEquiv_apply (d r m : ℕ) (u : SchwartzGraphCompletion d r m) :
    realSpectrumEquiv d r m u = weightedCompletion d r m u := rfl



/-- Literal bounded scalar multiplication on the vector-valued coefficient L2 space. -/
def scalarRaw {d r : ℕ} (b : NativeE d → ℝ) (hcont : Continuous b)
    (C : ℝ) (hC : 0 ≤ C) (hb : ∀ ξ, ‖b ξ‖ ≤ C) (z : Spectrum d r) : Spectrum d r :=
  (show MemLp (fun ξ : NativeE d => b ξ • z ξ) 2 volume from by
    have hm := (Lp.memLp z).norm.const_smul C
    apply hm.of_le (hcont.aestronglyMeasurable.smul (Lp.aestronglyMeasurable z))
    filter_upwards [] with ξ
    change ‖b ξ • z ξ‖ ≤ ‖C * ‖z ξ‖‖
    rw [norm_smul,Real.norm_eq_abs (C * ‖z ξ‖),abs_of_nonneg (mul_nonneg hC (norm_nonneg _))]
    exact mul_le_mul_of_nonneg_right (hb ξ) (norm_nonneg _)).toLp _

theorem scalarRaw_ae {d r : ℕ} (b : NativeE d → ℝ) (hcont : Continuous b)
    (C : ℝ) (hC : 0 ≤ C) (hb : ∀ ξ, ‖b ξ‖ ≤ C) (z : Spectrum d r) :
    (fun ξ : NativeE d => scalarRaw b hcont C hC hb z ξ) =ᵐ[volume] (fun ξ => b ξ • z ξ) :=
  MemLp.coeFn_toLp _

def scalarLinear {d r : ℕ} (b : NativeE d → ℝ) (hcont : Continuous b)
    (C : ℝ) (hC : 0 ≤ C) (hb : ∀ ξ, ‖b ξ‖ ≤ C) : Spectrum d r →ₗ[ℝ] Spectrum d r where
  toFun := scalarRaw b hcont C hC hb
  map_add' u v := by
    apply Lp.ext
    filter_upwards [scalarRaw_ae b hcont C hC hb (u+v),scalarRaw_ae b hcont C hC hb u,
      scalarRaw_ae b hcont C hC hb v,Lp.coeFn_add u v,
      Lp.coeFn_add (scalarRaw b hcont C hC hb u) (scalarRaw b hcont C hC hb v)]
      with ξ huv hu hv hi ho
    rw [huv,ho]
    change b ξ • ((u+v) ξ) = scalarRaw b hcont C hC hb u ξ + scalarRaw b hcont C hC hb v ξ
    change (u+v) ξ = u ξ + v ξ at hi
    rw [hi,smul_add,hu,hv]
  map_smul' c u := by
    apply Lp.ext
    filter_upwards [scalarRaw_ae b hcont C hC hb (c • u),scalarRaw_ae b hcont C hC hb u,
      Lp.coeFn_smul c u,Lp.coeFn_smul c (scalarRaw b hcont C hC hb u)] with ξ hcu hu hi ho
    change scalarRaw b hcont C hC hb (c • u) ξ = (c • scalarRaw b hcont C hC hb u) ξ
    rw [hcu,ho]
    change b ξ • ((c • u) ξ) = c • scalarRaw b hcont C hC hb u ξ
    change (c • u) ξ = c • u ξ at hi
    rw [hi,hu]
    exact smul_comm _ _ _

theorem scalarRaw_bound {d r : ℕ} (b : NativeE d → ℝ) (hcont : Continuous b)
    (C : ℝ) (hC : 0 ≤ C) (hb : ∀ ξ, ‖b ξ‖ ≤ C) (z : Spectrum d r) :
    ‖scalarRaw b hcont C hC hb z‖ ≤ C * ‖z‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [scalarRaw_ae b hcont C hC hb z] with ξ hξ
  rw [hξ,norm_smul]
  exact mul_le_mul_of_nonneg_right (hb ξ) (norm_nonneg _)

def scalarCLM {d r : ℕ} (b : NativeE d → ℝ) (hcont : Continuous b)
    (C : ℝ) (hC : 0 ≤ C) (hb : ∀ ξ, ‖b ξ‖ ≤ C) : Spectrum d r →L[ℝ] Spectrum d r :=
  (scalarLinear b hcont C hC hb).mkContinuous C (scalarRaw_bound b hcont C hC hb)

theorem weight_one_le (d m : ℕ) (ξ : NativeE d) : 1 ≤ weight d m ξ := by
  apply one_le_pow₀
  exact (Real.le_sqrt (by norm_num) (by positivity)).2 (by nlinarith [sq_nonneg ‖ξ‖])

theorem inverseWeight_continuous (d m : ℕ) : Continuous (fun ξ : NativeE d => (weight d m ξ)⁻¹) := by
  apply Continuous.inv₀
  · unfold weight
    fun_prop
  · exact fun ξ => (weight_pos d m ξ).ne'

theorem inverseWeight_bound (d m : ℕ) (ξ : NativeE d) : ‖(weight d m ξ)⁻¹‖ ≤ 1 := by
  rw [Real.norm_eq_abs,abs_of_pos (inv_pos.2 (weight_pos d m ξ))]
  exact inv_le_one_of_one_le₀ (weight_one_le d m ξ)

def inverseWeight (d r m : ℕ) : Spectrum d r →L[ℝ] Spectrum d r :=
  scalarCLM (fun ξ => (weight d m ξ)⁻¹) (inverseWeight_continuous d m) 1 zero_le_one
    (inverseWeight_bound d m)

theorem inverseWeight_ae (d r m : ℕ) (z : Spectrum d r) :
    (fun ξ : NativeE d => inverseWeight d r m z ξ) =ᵐ[volume]
      (fun ξ => (weight d m ξ)⁻¹ • z ξ) :=
  scalarRaw_ae (fun ξ => (weight d m ξ)⁻¹) (inverseWeight_continuous d m) 1 zero_le_one
    (inverseWeight_bound d m) z

theorem inverseWeight_sector (d r m : ℕ) (z : realSpectrum d r) :
    inverseWeight d r m z.val ∈ realSpectrum d r :=
  even_real_multiplier_sector d r _ (fun ξ => by rw [weight_even]) z _ (inverseWeight_ae d r m z.val)

theorem inverseWeight_core (d r m : ℕ) (f : SchwartzGraphCore d r m) :
    inverseWeight d r m (weightedCore d r m f).val =
      realCoefficientFourier d r ((schwartzReadout d r m f).toLp 2 volume) := by
  rw [realCoefficientFourier_schwartz]
  apply Lp.ext
  filter_upwards [inverseWeight_ae d r m (weightedCore d r m f).val,
    weightedSchwartzLp_ae m (schwartzReadout d r m f),
    (𝓕 (complexifySchwartz d r (schwartzReadout d r m f)) :
      SchwartzMap (NativeE d) (ComplexCoefficient r)).coeFn_toLp 2 volume] with ξ hI hW hF
  rw [hI]
  change (weight d m ξ)⁻¹ • weightedSchwartzLp m (schwartzReadout d r m f) ξ = _
  rw [hW,hF,weightedSchwartz,← mul_smul,inv_mul_cancel₀ (weight_pos d m ξ).ne',one_smul]

/-- Inverse weight recovers the Fourier transform of the same original zeroth slot. -/
theorem inverseWeight_completed (d r m : ℕ) (u : SchwartzGraphCompletion d r m) :
    inverseWeight d r m (weightedCompletion d r m u).val =
      realCoefficientFourier d r (completedWeakSlot d r m (zeroJetIndex d m) u) := by
  let p : SchwartzGraphCompletion d r m → Prop := fun v =>
    inverseWeight d r m (weightedCompletion d r m v).val =
      realCoefficientFourier d r (completedWeakSlot d r m (zeroJetIndex d m) v)
  change p u
  apply DenseRange.induction_on (p := p) (schwartzGraphCompletion_dense d r m) u
  · exact isClosed_eq
      ((inverseWeight d r m).continuous.comp
        (continuous_subtype_val.comp (weightedCompletion d r m).continuous))
      ((realCoefficientFourier d r).continuous.comp (completedWeakSlot d r m (zeroJetIndex d m)).continuous)
  · intro f
    change inverseWeight d r m (weightedCompletion d r m (f : SchwartzGraphCompletion d r m)).val = _
    rw [weightedCompletion_core,show completedWeakSlot d r m (zeroJetIndex d m)
      (f : SchwartzGraphCompletion d r m) = (schwartzReadout d r m f).toLp 2 volume from
        completedWeakJet_zero_core d r m f]
    exact inverseWeight_core d r m f

/-- Literal positive weighted Fourier readback on the exact original completion. -/
theorem weightedCompletion_ae (d r m : ℕ) (u : SchwartzGraphCompletion d r m) :
    (fun ξ : NativeE d => (weightedCompletion d r m u).val ξ) =ᵐ[volume]
      (fun ξ => weight d m ξ • realCoefficientFourier d r
        (completedWeakSlot d r m (zeroJetIndex d m) u) ξ) := by
  have h := inverseWeight_ae d r m (weightedCompletion d r m u).val
  rw [inverseWeight_completed d r m u] at h
  filter_upwards [h] with ξ hξ
  rw [hξ,← mul_smul,mul_inv_cancel₀ (weight_pos d m ξ).ne',one_smul]

theorem realSpectrumEquiv_symm_fourier (d r m : ℕ) (z : realSpectrum d r) :
    realCoefficientFourier d r (completedWeakSlot d r m (zeroJetIndex d m)
      ((realSpectrumEquiv d r m).symm z)) = inverseWeight d r m z.val := by
  have h := inverseWeight_completed d r m ((realSpectrumEquiv d r m).symm z)
  have hz : weightedCompletion d r m ((realSpectrumEquiv d r m).symm z) = z :=
    (realSpectrumEquiv d r m).apply_symm_apply z
  rw [hz] at h
  exact h.symm

end P038.FourierWeightedReal
