import KnotHolonomy.ProofExecution20261113.S4StereographicMetric
import Mathlib.Analysis.Fourier.FourierTransformDeriv
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.OpenPos

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false

namespace KnotHolonomy.ProofExecution20261113.FourCoordinateFourierSmoothRepresentative

open KnotHolonomy.ProofExecution20261113.S4StereographicMetric MeasureTheory Set Filter
open scoped Topology MeasureTheory ContDiff ENNReal BigOperators InnerProductSpace BoundedContinuousFunction NNReal Pointwise FourierTransform

private def recordBoundary (stage : String) : IO Unit := do
  let stamp ← IO.monoMsNow
  let message := s!"B418:{stage}:NOT_PASS {stamp}"
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_aa60026528f8_B418_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else if (cwd.parent.bind (fun p => p.fileName)) == some "B418" then
    IO.FS.withFile "B418_RESIDENT_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  let out ← IO.getStderr
  out.putStrLn message
  out.flush

run_cmd recordBoundary "BEGIN"





private abbrev Fiber := EuclideanSpace ℂ (Fin 2 × Fin 2)
private abbrev μ₀ : Measure E4 := volume
private abbrev L : E4 →ₗ[ℝ] E4 →ₗ[ℝ] ℝ := innerₗ E4

private theorem pairing_flip : L.flip = L := by
  apply LinearMap.ext
  intro x
  apply LinearMap.ext
  intro y
  change inner ℝ y x = inner ℝ x y
  exact real_inner_comm x y

private theorem neg_pairing_flip : (-L).flip = -L := by
  apply LinearMap.ext
  intro x
  apply LinearMap.ext
  intro y
  change -inner ℝ y x = -inner ℝ x y
  rw [real_inner_comm y x]

private theorem pairing_continuous : Continuous (fun p : E4 × E4 => L p.1 p.2) :=
  continuous_inner

private theorem fourier_smul_swap (f : E4 → ℂ) (g : E4 → Fiber)
    (hf : Integrable f μ₀) (hg : Integrable g μ₀) :
    (∫ ξ : E4, (𝓕 f : E4 → ℂ) ξ • g ξ ∂μ₀) =
      ∫ x : E4, f x • (𝓕 g : E4 → Fiber) x ∂μ₀ := by
  have h := VectorFourier.integral_fourierIntegral_smul_eq_flip (L := L)
    Real.continuous_fourierChar pairing_continuous hf hg
  rw [pairing_flip] at h
  exact h

private theorem fourierInv_smul_swap (f : E4 → ℂ) (g : E4 → Fiber)
    (hf : Integrable f μ₀) (hg : Integrable g μ₀) :
    (∫ ξ : E4, (𝓕⁻ f : E4 → ℂ) ξ • g ξ ∂μ₀) =
      ∫ x : E4, f x • (𝓕⁻ g : E4 → Fiber) x ∂μ₀ := by
  have hContinuous : Continuous (fun p : E4 × E4 => (-L) p.1 p.2) :=
    pairing_continuous.neg
  have h := VectorFourier.integral_fourierIntegral_smul_eq_flip (L := -L)
    Real.continuous_fourierChar hContinuous hf hg
  rw [neg_pairing_flip] at h
  exact h

run_cmd recordBoundary "ACTUAL_FOURIER_AND_INVERSE_BILINEAR_SWAPS_END"

private theorem compact_real_test_schwartz (ρ : E4 → ℝ)
    (hρ : ContDiff ℝ ∞ ρ) (hSupp : HasCompactSupport ρ) :
    ∃ ψ : SchwartzMap E4 ℂ, (ψ : E4 → ℂ) = fun x => (ρ x : ℂ) := by
  let ρC : E4 → ℂ := fun x => (ρ x : ℂ)
  have hSmooth : ContDiff ℝ ∞ ρC := Complex.ofRealCLM.contDiff.comp hρ
  have hSupportEq : Function.support ρC = Function.support ρ := by
    ext x
    simp [ρC, Function.mem_support]
  have hCompact : HasCompactSupport ρC := by
    simpa only [HasCompactSupport, tsupport, hSupportEq] using hSupp
  exact ⟨hCompact.toSchwartzMap hSmooth, rfl⟩

private theorem inverse_fourier_test_identity (u : E4 → Fiber)
    (hu : Integrable u μ₀) (hFu : Integrable (𝓕 u : E4 → Fiber) μ₀)
    (ρ : E4 → ℝ) (hρ : ContDiff ℝ ∞ ρ) (hρSupp : HasCompactSupport ρ) :
    (∫ x : E4, ρ x • (𝓕⁻ (𝓕 u) : E4 → Fiber) x ∂μ₀) =
      ∫ x : E4, ρ x • u x ∂μ₀ := by
  obtain ⟨ψ, hψ⟩ := compact_real_test_schwartz ρ hρ hρSupp
  let f : E4 → ℂ := ψ
  let fInv : E4 → ℂ := 𝓕⁻ f
  have hf : Integrable f μ₀ := ψ.integrable
  have hInv : fInv = ((𝓕⁻ ψ : SchwartzMap E4 ℂ) : E4 → ℂ) :=
    (SchwartzMap.fourierInv_coe ψ).symm
  have hInvI : Integrable fInv μ₀ := by
    rw [hInv]
    exact (𝓕⁻ ψ : SchwartzMap E4 ℂ).integrable
  have hFourierInv : (𝓕 fInv : E4 → ℂ) = f := by
    rw [hInv, ← SchwartzMap.fourier_coe, FourierTransform.fourier_fourierInv_eq]
  have hC (x : E4) (z : Fiber) : f x • z = ρ x • z := by
    change ψ x • z = _
    rw [show ψ x = (ρ x : ℂ) from congrFun hψ x]
    exact algebraMap_smul ℂ (ρ x) z
  have hFirst := (fourierInv_smul_swap f (𝓕 u : E4 → Fiber) hf hFu).symm
  have hSecond := (fourier_smul_swap fInv u hInvI hu).symm
  have hEquation : (∫ x : E4, f x • (𝓕⁻ (𝓕 u) : E4 → Fiber) x ∂μ₀) =
      ∫ x : E4, (𝓕 fInv : E4 → ℂ) x • u x ∂μ₀ :=
    hFirst.trans hSecond
  rw [hFourierInv] at hEquation
  simpa only [hC] using hEquation

run_cmd recordBoundary "ACTUAL_SCHWARTZ_INVERSION_AND_COMPACT_TEST_IDENTITY_END"

private theorem original_fourier_integrable_of_moments (u : E4 → Fiber)
    (hu : Integrable u μ₀) (hMom : ∀ n : ℕ,
      Integrable (fun ξ : E4 => ‖ξ‖ ^ n * ‖(𝓕 u : E4 → Fiber) ξ‖) μ₀) :
    Integrable (𝓕 u : E4 → Fiber) μ₀ := by
  have hCont : Continuous (𝓕 u : E4 → Fiber) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (innerSL ℝ).continuous₂ hu
  apply (integrable_norm_iff hCont.aestronglyMeasurable).1
  simpa only [pow_zero, one_mul] using hMom 0

private theorem actual_inverse_smooth (u : E4 → Fiber) (hMom : ∀ n : ℕ,
    Integrable (fun ξ : E4 => ‖ξ‖ ^ n * ‖(𝓕 u : E4 → Fiber) ξ‖) μ₀) :
    ContDiff ℝ ∞ (𝓕⁻ (𝓕 u) : E4 → Fiber) := by
  have hFourier : ContDiff ℝ ∞ (𝓕 (𝓕 u : E4 → Fiber) : E4 → Fiber) :=
    Real.contDiff_fourier (fun n _ => hMom n)
  have hInv : (𝓕⁻ (𝓕 u : E4 → Fiber) : E4 → Fiber) =
      (𝓕 (𝓕 u : E4 → Fiber) : E4 → Fiber) ∘ fun x : E4 => -x :=
    funext (Real.fourierInv_eq_fourier_neg (𝓕 u : E4 → Fiber))
  rw [hInv]
  exact hFourier.comp contDiff_id.neg

private theorem continuous_representative_support {K : Set E4} (hK : IsCompact K)
    {u w : E4 → Fiber} (hSupp : Function.support u ⊆ K)
    (hw : Continuous w) (hEq : w =ᵐ[μ₀] u) :
    Function.support w ⊆ K := by
  have hZero : w =ᵐ[μ₀.restrict Kᶜ] (0 : E4 → Fiber) := by
    filter_upwards [ae_restrict_of_ae (s := Kᶜ) hEq,
      ae_restrict_mem hK.isClosed.measurableSet.compl] with x hux hx
    have huZero : u x = 0 := by
      by_contra hu
      exact hx (hSupp hu)
    exact hux.trans huZero
  have hOn : EqOn w (0 : E4 → Fiber) Kᶜ :=
    Measure.eqOn_open_of_ae_eq hZero hK.isClosed.isOpen_compl hw.continuousOn
      continuous_const.continuousOn
  intro x hx
  by_contra hxK
  exact hx (hOn (show x ∈ Kᶜ from hxK))

run_cmd recordBoundary "ACTUAL_SMOOTH_AND_POINTWISE_COMPACT_SUPPORT_END"

set_option linter.unusedVariables false in
theorem original_fourier_inverse_smooth_compact_representative :
    let C := EuclideanSpace ℂ (Fin 2 × Fin 2);
      let μ : Measure E4 := volume;
      ∀ (K : Set E4) (u : E4 → C),
        IsCompact K → Function.support u ⊆ K → Integrable u μ →
        (∀ n : ℕ, Integrable (fun ξ : E4 => ‖ξ‖ ^ n * ‖(𝓕 u) ξ‖) μ) →
        let w := 𝓕⁻ (𝓕 u);
        ContDiff ℝ ∞ w ∧ w =ᵐ[μ] u ∧ Function.support w ⊆ K := by
  intro C μ K u hK hSupp hu hMom w
  have hSmooth : ContDiff ℝ ∞ w := actual_inverse_smooth u hMom
  have hFourier : Integrable (𝓕 u : E4 → Fiber) μ := original_fourier_integrable_of_moments u hu hMom
  have hEq : w =ᵐ[μ] u :=
    ae_eq_of_integral_contDiff_smul_eq hSmooth.continuous.locallyIntegrable hu.locallyIntegrable
      (inverse_fourier_test_identity u hu hFourier)
  exact ⟨hSmooth, hEq, continuous_representative_support hK hSupp hSmooth.continuous hEq⟩

run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.FourCoordinateFourierSmoothRepresentative

set_option linter.ambiguousOpen false
set_option linter.unusedVariables false
