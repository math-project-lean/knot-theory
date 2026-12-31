import KnotHolonomy.ProofExecution20261113.S4StereographicMetric
import KnotHolonomy.ProofExecution20261113.FourTorusPhysicalChartScalingAndFourier
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 1200000
set_option linter.style.haveILetI false
set_option linter.ambiguousOpen false

namespace KnotHolonomy.ProofExecution20261113.FourTorusSamePhysicalWeakDerivativeFourierModes

open MeasureTheory Set Complex Function UnitAddTorus
open KnotHolonomy.ProofExecution20261113.S4StereographicMetric
open scoped BigOperators ENNReal _root_.Topology InnerProductSpace ContDiff ComplexConjugate

private def recordBoundary (stage : String) : IO Unit := do
  let stamp ← IO.monoMsNow
  let message := s!"B482:{stage}:NOT_PASS {stamp}"
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_10eb15a51bfb_B482_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else if (cwd.parent.bind (fun p => p.fileName)) == some "B482" then
    IO.FS.withFile "B482_RESIDENT_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "BEGIN"

private def frequency (k : Fin 4 → ℤ) : E4 →L[ℝ] ℝ :=
  ∑ j : Fin 4, (k j : ℝ) • PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 4 => ℝ) j

private theorem frequency_apply (k : Fin 4 → ℤ) (x : E4) :
    frequency k x = ∑ j : Fin 4, (k j : ℝ) * WithLp.ofLp x j := by
  rw [frequency, sum_apply]
  exact Finset.sum_congr rfl (fun _ _ => rfl)

private theorem frequency_basis (k : Fin 4 → ℤ) (j : Fin 4) :
    frequency k (basis j) = k j := by
  rw [frequency_apply]
  simp [basis, PiLp.single_apply, mul_ite]

private def positivePhase (k : Fin 4 → ℤ) : E4 →L[ℝ] ℂ :=
  Complex.I • (Complex.ofRealCLM.comp (frequency k))

private theorem positive_phase_basis (k : Fin 4 → ℤ) (j : Fin 4) :
    positivePhase k (basis j) = Complex.I * (k j : ℂ) := by
  change Complex.I * (↑(frequency k (basis j)) : ℂ) = _
  rw [frequency_basis, Complex.ofReal_intCast]

private def negativeWave (k : Fin 4 → ℤ) (x : E4) : ℂ :=
  Complex.exp (-Complex.I * (∑ j : Fin 4, (k j : ℂ) * (WithLp.ofLp x j : ℂ)))

private theorem conjugate_positive_wave (k : Fin 4 → ℤ) (x : E4) :
    conj (Complex.exp (positivePhase k x)) = negativeWave k x := by
  change conj (Complex.exp (Complex.I * (↑(frequency k x) : ℂ))) = _
  rw [← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal, frequency_apply]
  unfold negativeWave
  push_cast
  rfl

private def cutoffWave (χ : E4 → ℝ) (k : Fin 4 → ℤ) (x : E4) : ℂ :=
  (χ x : ℂ) * Complex.exp (positivePhase k x)

private theorem smooth_cutoff_wave (χ : E4 → ℝ) (hχ : ContDiff ℝ ∞ χ)
    (k : Fin 4 → ℤ) : ContDiff ℝ ∞ (cutoffWave χ k) := by
  have hCut : ContDiff ℝ ∞ (fun x : E4 => (χ x : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp hχ
  have hWave : ContDiff ℝ ∞ (fun x : E4 => Complex.exp (positivePhase k x)) :=
    Complex.contDiff_exp.comp (positivePhase k).contDiff
  exact hCut.mul hWave

private theorem compact_cutoff_wave (χ : E4 → ℝ) (hχ : HasCompactSupport χ)
    (k : Fin 4 → ℤ) : HasCompactSupport (cutoffWave χ k) := by
  apply HasCompactSupport.of_support_subset_isCompact (K := tsupport χ) hχ
  intro x hx
  apply subset_tsupport
  apply Function.mem_support.mpr
  intro hx₀
  exact (Function.mem_support.mp hx) (by simp [cutoffWave, hx₀])

private theorem cutoff_wave_derivative (χ : E4 → ℝ) (hχ : ContDiff ℝ ∞ χ)
    (k : Fin 4 → ℤ) (x : E4) (j : Fin 4)
    (hValue : χ x = 1) (hDerivative : fderiv ℝ χ x (basis j) = 0) :
    fderiv ℝ (cutoffWave χ k) x (basis j) =
      (Complex.I * (k j : ℂ)) * Complex.exp (positivePhase k x) := by
  have hdχ : DifferentiableAt ℝ χ x := (hχ.differentiable (by simp)) x
  have hCut : HasFDerivAt (fun p : E4 => (χ p : ℂ))
      (Complex.ofRealCLM.comp (fderiv ℝ χ x)) x :=
    Complex.ofRealCLM.hasFDerivAt.comp x hdχ.hasFDerivAt
  have hWave := (Complex.hasStrictFDerivAt_exp_real (positivePhase k x)).hasFDerivAt.comp x
    (positivePhase k).hasFDerivAt
  change fderiv ℝ ((fun p : E4 => (χ p : ℂ)) * (Complex.exp ∘ (positivePhase k : E4 → ℂ))) x
    (basis j) = _
  rw [(hCut.mul hWave).fderiv]
  change (χ x : ℂ) * (Complex.exp (positivePhase k x) * positivePhase k (basis j)) +
    Complex.exp (positivePhase k x) * (↑(fderiv ℝ χ x (basis j)) : ℂ) = _
  rw [hValue, hDerivative, positive_phase_basis]
  simp only [Complex.ofReal_one, Complex.ofReal_zero, one_mul, mul_zero, add_zero]
  exact mul_comm _ _

run_cmd recordBoundary "ACTUAL_PHYSICAL_CUTOFF_WAVE"

private theorem weak_mode_integral
    (C K : Set E4) (hKC : K ⊆ C) (χ : E4 → ℝ) (hχ : ContDiff ℝ ∞ χ)
    (hχSupp : HasCompactSupport χ)
    (hPlateau : ∀ x ∈ K, χ x = 1 ∧ ∀ j : Fin 4, fderiv ℝ χ x (basis j) = 0)
    (u g : E4 → ℂ) (hu : Function.support u ⊆ K) (hg : Function.support g ⊆ K)
    (j : Fin 4) (k : Fin 4 → ℤ)
    (hWeak : ∀ φ : E4 → ℂ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      (∫ x : E4, inner ℂ (φ x) (g x)) =
        -(∫ x : E4, inner ℂ (fderiv ℝ φ x (basis j)) (u x))) :
    (∫ x : E4 in C, negativeWave k x * g x) =
      (Complex.I * (k j : ℂ)) * ∫ x : E4 in C, negativeWave k x * u x := by
  let φ := cutoffWave χ k
  have hEq := hWeak φ (smooth_cutoff_wave χ hχ k) (compact_cutoff_wave χ hχSupp k)
  have hLeft : (fun x : E4 => inner ℂ (φ x) (g x)) =
      fun x : E4 => negativeWave k x * g x := by
    funext x
    by_cases hx : x ∈ K
    · have hφ : φ x = Complex.exp (positivePhase k x) := by
        simp only [φ, cutoffWave, (hPlateau x hx).1, Complex.ofReal_one, one_mul]
      rw [hφ, RCLike.inner_apply', conjugate_positive_wave]
    · have h₀ : g x = 0 := notMem_support.mp (fun h => hx (hg h))
      simp only [h₀, inner_zero_right, mul_zero]
  have hRight : (fun x : E4 => inner ℂ (fderiv ℝ φ x (basis j)) (u x)) =
      fun x : E4 => -(Complex.I * (k j : ℂ)) * (negativeWave k x * u x) := by
    funext x
    by_cases hx : x ∈ K
    · have hD := cutoff_wave_derivative χ hχ k x j (hPlateau x hx).1 ((hPlateau x hx).2 j)
      change fderiv ℝ φ x (basis j) = _ at hD
      rw [hD, RCLike.inner_apply', map_mul, map_mul, Complex.conj_I, map_intCast,
        conjugate_positive_wave, neg_mul, mul_assoc]
    · have h₀ : u x = 0 := notMem_support.mp (fun h => hx (hu h))
      simp only [h₀, inner_zero_right, mul_zero]
  rw [hLeft, hRight, integral_const_mul, neg_mul, neg_neg] at hEq
  have hG : (∫ x : E4 in C, negativeWave k x * g x) = ∫ x : E4, negativeWave k x * g x := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    have h₀ : g x = 0 := notMem_support.mp (fun h => hx (hKC (hg h)))
    rw [h₀, mul_zero]
  have hU : (∫ x : E4 in C, negativeWave k x * u x) = ∫ x : E4, negativeWave k x * u x := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    have h₀ : u x = 0 := notMem_support.mp (fun h => hx (hKC (hu h)))
    rw [h₀, mul_zero]
  rw [hG, hU]
  exact hEq

run_cmd recordBoundary "PHYSICAL_HERMITIAN_WEAK_MODE"

theorem original_four_torus_chart_weak_dirac_derivatives_fourier_modes :
  letI : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩;
    let X := UnitAddTorus (Fin 4);
    let V := Fin 4 → ℝ;
    let a := fun _ : Fin 4 => -(1 / 2 : ℝ);
    let w : ℝ := 2 * Real.pi;
    let c : ℝ := (w ^ 4)⁻¹;
    let C : Set E4 := {x | ∀ j, WithLp.ofLp x j ∈ Set.Ioc (-Real.pi) Real.pi};
    let ν : Measure X := volume;
    let μ : Measure E4 := volume;
    let q : X → V := fun z => (UnitAddTorus.measurableEquivPiIoc a z).1;
    let xMap : X → E4 := fun z => WithLp.toLp 2 (w • q z);
    let zMap : E4 → X := fun x j => ((WithLp.ofLp x j / w : ℝ) : UnitAddCircle);
    MeasurableEmbedding xMap ∧
    MeasurePreserving xMap ν (ENNReal.ofReal c • μ.restrict C) ∧
    (∀ z : X, xMap z ∈ C ∧ zMap (xMap z) = z) ∧
    (∀ x : E4, x ∈ C → xMap (zMap x) = x) ∧
    (∀ u : E4 → ℂ, MemLp (u ∘ xMap) 2 ν ↔ MemLp u 2 (μ.restrict C)) ∧
    (∀ (u : E4 → ℂ) (k : Fin 4 → ℤ),
      UnitAddTorus.mFourierCoeff (u ∘ xMap) k =
        c • ∫ x : E4 in C, Complex.exp (-Complex.I *
          (∑ j : Fin 4, (k j : ℂ) * (WithLp.ofLp x j : ℂ))) * u x) ∧
    let H := Lp ℂ 2 ν;
    let D := fun (φ : E4 → ℂ) (j : Fin 4) (x : E4) => fderiv ℝ φ x (basis j);
    ∀ (K : Set E4), IsCompact K → K ⊆ C →
      ∀ (χ : E4 → ℝ), ContDiff ℝ ∞ χ → HasCompactSupport χ →
      (∀ x ∈ K, χ x = 1 ∧ ∀ j : Fin 4, fderiv ℝ χ x (basis j) = 0) →
      ∀ (u : E4 → ℂ) (g : Fin 4 → E4 → ℂ),
        MemLp u 2 μ → Function.support u ⊆ K →
        (∀ j, MemLp (g j) 2 μ ∧ Function.support (g j) ⊆ K) →
        (∀ (j : Fin 4) (φ : E4 → ℂ), ContDiff ℝ ∞ φ → HasCompactSupport φ →
          Integrable (fun x : E4 => inner ℂ (φ x) (g j x)) μ ∧
          Integrable (fun x : E4 => inner ℂ (D φ j x) (u x)) μ ∧
          (∫ x : E4, inner ℂ (φ x) (g j x) ∂μ) =
            -(∫ x : E4, inner ℂ (D φ j x) (u x) ∂μ)) →
        ∃ (f : H) (G : Fin 4 → H),
          (fun z : X => f z) =ᵐ[ν] u ∘ xMap ∧
          (∀ j, (fun z : X => G j z) =ᵐ[ν] (g j) ∘ xMap) ∧
          ∀ (j : Fin 4) (k : Fin 4 → ℤ),
            UnitAddTorus.mFourierCoeff (G j) k =
              (Complex.I * (k j : ℂ)) * UnitAddTorus.mFourierCoeff f k := by
  letI : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
  dsimp only
  let X := UnitAddTorus (Fin 4)
  let V := Fin 4 → ℝ
  let a := fun _ : Fin 4 => -(1 / 2 : ℝ)
  let w : ℝ := 2 * Real.pi
  let c : ℝ := (w ^ 4)⁻¹
  let C : Set E4 := {x | ∀ j, WithLp.ofLp x j ∈ Ioc (-Real.pi) Real.pi}
  let ν : Measure X := volume
  let μ : Measure E4 := volume
  let q : X → V := fun z => (UnitAddTorus.measurableEquivPiIoc a z).1
  let xMap : X → E4 := fun z => WithLp.toLp 2 (w • q z)
  let H := Lp ℂ 2 ν
  have physical := FourTorusPhysicalChartScalingAndFourier.original_four_torus_physical_box_scaled_fourier_measure
  dsimp only at physical
  obtain ⟨hEmbed, hMeasure, hForward, hInverse, hMem, hCoeff⟩ := physical
  refine ⟨hEmbed, hMeasure, hForward, hInverse, hMem, hCoeff, ?_⟩
  intro K _ hKC χ hχ hχSupp hPlateau u g hu huSupp hg hWeak
  have hU : MemLp (u ∘ xMap) 2 ν := (hMem u).2 (hu.restrict C)
  have hG (j : Fin 4) : MemLp ((g j) ∘ xMap) 2 ν := (hMem (g j)).2 ((hg j).1.restrict C)
  let f : H := hU.toLp (u ∘ xMap)
  let G : Fin 4 → H := fun j => (hG j).toLp ((g j) ∘ xMap)
  have hfAE : (fun z : X => f z) =ᵐ[ν] u ∘ xMap := hU.coeFn_toLp
  have hgAE (j : Fin 4) : (fun z : X => G j z) =ᵐ[ν] (g j) ∘ xMap := (hG j).coeFn_toLp
  refine ⟨f, G, hfAE, hgAE, ?_⟩
  have hCoeffAE (r s : X → ℂ) (heq : r =ᵐ[ν] s) (k : Fin 4 → ℤ) :
      mFourierCoeff r k = mFourierCoeff s k := by
    unfold mFourierCoeff
    apply integral_congr_ae
    filter_upwards [heq] with z hz
    rw [hz]
  intro j k
  have hInt := weak_mode_integral C K hKC χ hχ hχSupp hPlateau u (g j) huSupp (hg j).2 j k
    (fun φ hSmooth hCompact => (hWeak j φ hSmooth hCompact).2.2)
  calc
    mFourierCoeff (G j) k = mFourierCoeff ((g j) ∘ xMap) k := hCoeffAE _ _ (hgAE j) k
    _ = c • ∫ x : E4 in C, negativeWave k x * g j x := hCoeff (g j) k
    _ = c • ((Complex.I * (k j : ℂ)) * ∫ x : E4 in C, negativeWave k x * u x) :=
      congrArg (fun value : ℂ => c • value) hInt
    _ = (Complex.I * (k j : ℂ)) * (c • ∫ x : E4 in C, negativeWave k x * u x) :=
      (mul_smul_comm _ _ _).symm
    _ = (Complex.I * (k j : ℂ)) * mFourierCoeff (u ∘ xMap) k := by
      rw [hCoeff u k]
      rfl
    _ = (Complex.I * (k j : ℂ)) * mFourierCoeff f k := by
      rw [hCoeffAE _ _ hfAE k]

run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.FourTorusSamePhysicalWeakDerivativeFourierModes
