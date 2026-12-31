import KnotHolonomy.ProofExecution20261113.S4StereographicMetric
import KnotHolonomy.ProofExecution20261113.S4TwistedDiracSmooth
import KnotHolonomy.ProofExecution20261113.S4OutwardRoundVolumeMeasure
import KnotHolonomy.ProofExecution20261113.S4ClosedRoundDivergenceIntegral
import KnotHolonomy.ProofExecution20261113.S4TwistedPlusHermitianPairingSmooth
import KnotHolonomy.ProofExecution20261113.S4DiracGreenFlux
import KnotHolonomy.ProofExecution20261113.S4TwistedCovariantDerivative

noncomputable section

open Set Function Filter Bundle Manifold Module Topology
open KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.ASDSectors
open KnotHolonomy.ProofExecution20261113
open S4NativeSpinBundles S4LocalTwistedCharts S4TwistedTensorPrebundleFactory
open S4TwistedComplexVectorBundle S4TwistedClifford S4StereographicMetric
open MeasureTheory
open scoped BigOperators _root_.Topology Manifold ContDiff TensorProduct InnerProductSpace
open scoped Matrix Matrix.Norms.Elementwise ComplexConjugate
open scoped KnotHolonomy.ProofExecution20261113.S4RoundVolume

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192

attribute [local instance]
  KnotHolonomy.ProofExecution20261113.S4TwistedDiracContraction.h4Inner
  KnotHolonomy.ProofExecution20261113.S4TwistedDiracContraction.plusReal
  KnotHolonomy.ProofExecution20261113.S4TwistedDiracContraction.minusReal
  KnotHolonomy.ProofExecution20261113.S4TwistedDiracContraction.plusTower
  KnotHolonomy.ProofExecution20261113.S4TwistedDiracContraction.minusTower
  KnotHolonomy.ProofExecution20261113.S4TwistedDiracContraction.plusComm
  KnotHolonomy.ProofExecution20261113.S4TwistedDiracContraction.minusComm
  KnotHolonomy.ProofExecution20261113.S4TwistedDiracContraction.plusComm'
  KnotHolonomy.ProofExecution20261113.S4TwistedDiracContraction.minusComm'
  KnotHolonomy.ProofExecution20261113.S4TwistedDiracContraction.plusBounded
  KnotHolonomy.ProofExecution20261113.S4TwistedDiracContraction.minusBounded
  KnotHolonomy.ProofExecution20261113.S4TwistedDiracContraction.plusContinuous
  KnotHolonomy.ProofExecution20261113.S4TwistedDiracContraction.minusContinuous
  KnotHolonomy.ProofExecution20261113.S4TwistedDiracContraction.plusConstContinuous
  KnotHolonomy.ProofExecution20261113.S4TwistedDiracContraction.minusConstContinuous

namespace KnotHolonomy.ProofExecution20261113.S4TwistedComplexDiracGreen

universe u

private abbrev S4 := S4StereographicMetric.S4

private def recordBoundary (stage : String) : IO Unit := do
  let stamp ← IO.monoMsNow
  let message := s!"B320:{stage}:NOT_PASS {stamp}"
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_283d1aabf652_B320_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else if (cwd.parent.bind (fun p => p.fileName)) == some "B320" then
    IO.FS.withFile "B320_RESIDENT_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  let out ← IO.getStderr
  out.putStrLn message
  out.flush

run_cmd recordBoundary "BEGIN"

private abbrev roundMeasure : Measure S4 := S4RoundVolume.roundVolume

private theorem minus_multiply_I (E : ASDSectors.NativeSU2Bundle.{u} S4)
    (A : CovariantDerivative (𝓡 4) ASDSectors.SU2Model E.Fiber) :
    letI := (plusRealPrebundle E).totalSpaceTopology;
    letI := (minusRealPrebundle E).totalSpaceTopology;
    letI := (plusRealPrebundle E).toFiberBundle;
    letI := (minusRealPrebundle E).toFiberBundle;
    letI := (plusRealPrebundle E).toVectorBundle;
    letI := (minusRealPrebundle E).toVectorBundle;
    letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E;
    letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E;
    ∀ (τ : (p : S4) → TwistedMinus E p),
      ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞
        (fun p : S4 => Bundle.TotalSpace.mk' TensorModel p (τ p)) →
      ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞
        (fun p : S4 => Bundle.TotalSpace.mk' TensorModel p (Complex.I • τ p)) ∧
      ∀ p : S4, S4TwistedDirac.diracMinus E A (fun q => Complex.I • τ q) p =
        Complex.I • S4TwistedDirac.diracMinus E A τ p := by
  letI := (plusRealPrebundle E).totalSpaceTopology
  letI := (minusRealPrebundle E).totalSpaceTopology
  letI := (plusRealPrebundle E).toFiberBundle
  letI := (minusRealPrebundle E).toFiberBundle
  letI := (plusRealPrebundle E).toVectorBundle
  letI := (minusRealPrebundle E).toVectorBundle
  letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E
  letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E
  letI : ContMDiffVectorBundle ∞ TensorModel (TwistedMinus E) (𝓡 4) :=
    (S4TwistedCliffordSmooth.twisted_bundle_smooth E).2
  intro τ hτ
  constructor
  · intro p
    have ht := hτ p
    rw [Bundle.contMDiffAt_section] at ht ⊢
    let e := trivializationAt TensorModel (TwistedMinus E) p
    have he : p ∈ e.baseSet := mem_baseSet_trivializationAt TensorModel (TwistedMinus E) p
    letI : NormedSpace ℝ TensorModel := NormedSpace.restrictScalars ℝ ℂ TensorModel
    letI : IsScalarTower ℝ ℂ TensorModel := IsScalarTower.restrictScalars ℝ ℂ TensorModel
    let m : TensorModel →L[ℝ] TensorModel := ContinuousLinearMap.lsmul ℝ ℂ Complex.I
    have hm : ContMDiffAt (𝓡 4) 𝓘(ℝ, TensorModel) ∞
        (fun q : S4 => Complex.I • (e ⟨q, τ q⟩).2) p :=
      m.contDiff.comp_contMDiffAt ht
    apply hm.congr_of_eventuallyEq
    filter_upwards [e.open_baseSet.mem_nhds he] with q hq
    exact (e.linear ℂ hq).2 Complex.I (τ q)
  · intro p
    have hConst : mvfderiv (𝓡 4) (fun _ : S4 => Complex.I) p = 0 := mvfderiv_const _
    have hLeibniz := S4TwistedCovariantDerivative.tensor_connection_local_laws.2.2 E A
      τ (fun _ : S4 => Complex.I) p (hτ.mdifferentiableAt (by simp)) mdifferentiableAt_const
    have hSection : ((fun _ : S4 => Complex.I) • τ) = (fun q : S4 => Complex.I • τ q) :=
      funext (fun _ => rfl)
    have hJet :
        S4TwistedCovariantDerivative.tensorConnectionMinus E A (fun q => Complex.I • τ q) p =
          Complex.I • S4TwistedCovariantDerivative.tensorConnectionMinus E A τ p := by
      apply ContinuousLinearMap.ext
      intro v
      change S4TwistedCovariantDerivative.tensorConnectionMinus E A (fun q => Complex.I • τ q) p v =
        Complex.I • S4TwistedCovariantDerivative.tensorConnectionMinus E A τ p v
      simpa only [hSection, hConst, zero_apply, zero_smul, add_zero] using! hLeibniz v
    rw [S4TwistedDirac.dirac_data_values.2 E A]
    change S4TwistedDiracContraction.cliffordContractMinus E p
      (S4TwistedCovariantDerivative.tensorConnectionMinus E A (fun q => Complex.I • τ q) p) =
        Complex.I • S4TwistedDiracContraction.cliffordContractMinus E p
          (S4TwistedCovariantDerivative.tensorConnectionMinus E A τ p)
    rw [hJet, map_smul]

run_cmd recordBoundary "ACTUAL_MINUS_DIRAC_COMPLEX_SCALING_END"

private theorem integrable_complex_of_real_imaginary (F : S4 → ℂ)
    (hReal : Integrable (fun p : S4 => (F p).re) roundMeasure)
    (hImag : Integrable (fun p : S4 => (F p).im) roundMeasure)
    (hRealZero : (∫ p : S4, (F p).re ∂roundMeasure) = 0)
    (hImagZero : (∫ p : S4, (F p).im ∂roundMeasure) = 0) :
    Integrable F roundMeasure ∧ (∫ p : S4, F p ∂roundMeasure) = 0 := by
  have hRealC : Integrable (fun p : S4 => ((F p).re : ℂ)) roundMeasure :=
    Complex.ofRealCLM.integrable_comp hReal
  have hImagC : Integrable (fun p : S4 => ((F p).im : ℂ)) roundMeasure :=
    Complex.ofRealCLM.integrable_comp hImag
  have hDecompose : (fun p : S4 => ((F p).re : ℂ) + ((F p).im : ℂ) * Complex.I) = F :=
    funext (fun p => Complex.re_add_im (F p))
  have hF : Integrable F roundMeasure := by
    rw [← hDecompose]
    exact hRealC.add (hImagC.mul_const Complex.I)
  refine ⟨hF, Complex.ext ?_ ?_⟩
  · exact (integral_re hF).symm.trans hRealZero
  · exact (integral_im hF).symm.trans hImagZero

run_cmd recordBoundary "COMPLEX_INTEGRAL_RECONSTRUCTION_END"

theorem original_round_complex_chiral_dirac_green :
  ∀ (E : ASDSectors.NativeSU2Bundle.{u} S4)
    (A : CovariantDerivative (𝓡 4) ASDSectors.SU2Model E.Fiber),
  letI := (plusRealPrebundle E).totalSpaceTopology;
  letI := (minusRealPrebundle E).totalSpaceTopology;
  letI := (plusRealPrebundle E).toFiberBundle;
  letI := (minusRealPrebundle E).toFiberBundle;
  letI := (plusRealPrebundle E).toVectorBundle;
  letI := (minusRealPrebundle E).toVectorBundle;
  letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E;
  letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E;
  ∀ (hA : CovariantDerivative.ContMDiffCovariantDerivative A ∞)
    (hC : ∀ (f : S4 → ℂ) (t : (q : S4) → E.Fiber q),
      ContMDiff (𝓡 4) 𝓘(ℝ, ℂ) ∞ f →
      ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDSectors.SU2Model)) ∞
        (fun q => Bundle.TotalSpace.mk' ASDSectors.SU2Model q (t q)) →
      ∀ (p : S4) (v : TangentSpace (𝓡 4) p),
        A (fun q => f q • t q) p v =
          f p • A t p v + (mvfderiv (𝓡 4) f p v) • t p),
  (∀ (s t : (q : S4) → E.Fiber q),
   ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,ASDSectors.SU2Model)) ∞ (fun q=>Bundle.TotalSpace.mk' ASDSectors.SU2Model q (s q)) →
   ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,ASDSectors.SU2Model)) ∞ (fun q=>Bundle.TotalSpace.mk' ASDSectors.SU2Model q (t q)) →
   ∀ (p:S4)(u:TangentSpace (𝓡 4) p),
   mvfderiv (𝓡 4) (fun q:S4=>inner ℂ (s q) (t q)) p u =
   inner ℂ (A s p u) (t p) + inner ℂ (s p) (A t p u)) →
  ∀ (σ : (q : S4) → TwistedPlus E q) (τ : (q : S4) → TwistedMinus E q),
  ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞
    (fun q : S4 => Bundle.TotalSpace.mk' TensorModel q (σ q)) →
  ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞
    (fun q : S4 => Bundle.TotalSpace.mk' TensorModel q (τ q)) →
  let L := fun p : S4 => inner ℂ (S4TwistedDirac.diracPlus E A σ p) (τ p);
      let R := fun p : S4 => inner ℂ (σ p) (S4TwistedDirac.diracMinus E A τ p);
      Integrable L S4RoundVolume.roundVolume ∧ Integrable R S4RoundVolume.roundVolume ∧
        (∫ p : S4, L p ∂S4RoundVolume.roundVolume) = ∫ p : S4, R p ∂S4RoundVolume.roundVolume := by
  intro E A
  letI := (plusRealPrebundle E).totalSpaceTopology
  letI := (minusRealPrebundle E).totalSpaceTopology
  letI := (plusRealPrebundle E).toFiberBundle
  letI := (minusRealPrebundle E).toFiberBundle
  letI := (plusRealPrebundle E).toVectorBundle
  letI := (minusRealPrebundle E).toVectorBundle
  letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E
  letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E
  intro hA hC hHermitian σ τ hσ hτ L R
  let F (p : S4) := L p - R p
  let T (p : S4) : TwistedMinus E p := Complex.I • τ p
  obtain ⟨hT, hDiracT⟩ := minus_multiply_I E A τ hτ
  obtain ⟨J, _, hJ, hDivJ⟩ := S4DiracGreenFlux.dirac_green_flux E A hA hC hHermitian σ τ hσ hτ
  obtain ⟨K, _, hK, hDivK⟩ := S4DiracGreenFlux.dirac_green_flux E A hA hC hHermitian σ T hσ hT
  have hRealDiv : S4RoundWeightedDivergence.roundDivergence J = fun p : S4 => (F p).re :=
    funext (fun p => (hDivJ p).trans (Complex.sub_re (L p) (R p)).symm)
  have hImagDiv : S4RoundWeightedDivergence.roundDivergence K = fun p : S4 => -(F p).im := by
    funext p
    rw [hDivK p, hDiracT p]
    change (inner ℂ (S4TwistedDirac.diracPlus E A σ p) (Complex.I • τ p)).re -
      (inner ℂ (σ p) (Complex.I • S4TwistedDirac.diracMinus E A τ p)).re = -(F p).im
    have hLeft : inner ℂ (S4TwistedDirac.diracPlus E A σ p) (Complex.I • τ p) =
        Complex.I * L p :=
      inner_smul_right (𝕜 := ℂ) (S4TwistedDirac.diracPlus E A σ p) (τ p) Complex.I
    have hRight : inner ℂ (σ p) (Complex.I • S4TwistedDirac.diracMinus E A τ p) =
        Complex.I * R p :=
      inner_smul_right (𝕜 := ℂ) (σ p) (S4TwistedDirac.diracMinus E A τ p) Complex.I
    rw [hLeft, hRight, ← Complex.sub_re, ← mul_sub]
    change (Complex.I * F p).re = -(F p).im
    simp [Complex.mul_re]
  obtain ⟨_, hReal, hRealZero⟩ := S4ClosedRoundDivergenceIntegral.round_integral_divergence_eq_zero J hJ
  obtain ⟨_, hNegImag, hNegImagZero⟩ := S4ClosedRoundDivergenceIntegral.round_integral_divergence_eq_zero K hK
  rw [hRealDiv] at hReal hRealZero
  rw [hImagDiv] at hNegImag hNegImagZero
  have hImag : Integrable (fun p : S4 => (F p).im) roundMeasure := by
    have h := hNegImag.neg
    change Integrable (fun p : S4 => -(-(F p).im)) roundMeasure at h
    simpa only [neg_neg] using h
  have hImagZero : (∫ p : S4, (F p).im ∂roundMeasure) = 0 := by
    rw [integral_neg] at hNegImagZero
    exact neg_eq_zero.mp hNegImagZero
  obtain ⟨hF, hFZero⟩ := integrable_complex_of_real_imaginary F hReal hImag hRealZero hImagZero
  have hMinusSmooth := S4TwistedDiracSmooth.dirac_smooth_sections.2 E A hA hC τ hτ
  have hRSmooth : ContMDiff (𝓡 4) 𝓘(ℝ, ℂ) ∞ R :=
    S4TwistedPlusHermitianPairingSmooth.twistedPlus_inner_smooth E σ
      (S4TwistedDirac.diracMinus E A τ) hσ hMinusSmooth
  letI : IsFiniteMeasure roundMeasure :=
    S4OutwardRoundVolumeMeasure.roundVolume_finite_open_positive.1
  have hR : Integrable R roundMeasure :=
    hRSmooth.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hDecompose : L = F + R :=
    funext (fun p => (sub_add_cancel (L p) (R p)).symm)
  have hL : Integrable L roundMeasure := by
    rw [hDecompose]
    exact hF.add hR
  refine ⟨hL, hR, ?_⟩
  change (∫ p : S4, L p ∂roundMeasure) = ∫ p : S4, R p ∂roundMeasure
  rw [hDecompose]
  change (∫ p : S4, F p + R p ∂roundMeasure) = ∫ p : S4, R p ∂roundMeasure
  rw [integral_add hF hR, hFZero, zero_add]

run_cmd recordBoundary "TRUE_COMPLEX_ROUND_DIRAC_GREEN_END"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.S4TwistedComplexDiracGreen

set_option linter.ambiguousOpen false
