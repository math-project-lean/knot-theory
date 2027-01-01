import P053E25
import P046CutoffGeometry
import P046CompositionRegularity

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
set_option maxErrors 1
open MeasureTheory Filter Set FourierTransform
open scoped Topology InnerProductSpace SchwartzMap
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open NativeEuclideanL2 NativeFiniteFourier NativeCompactMultipliers NativeWeakJetFaithfulness
open KnotHolonomy.ContractRevision20261125.P004.P033OriginalP004HighFrequencyCutoff

namespace P053.RealFourierTests

abbrev RS (d r : ℕ) := SchwartzMap (NativeE d) (NativeE r)
abbrev CS (d r : ℕ) := SchwartzMap (NativeE d) (ComplexCoefficient r)

def conjugateReflection (d r : ℕ) : CS d r →L[ℝ] CS d r :=
  (conjugateSchwartz d r).comp (reflectionSchwartz d r)

@[simp] theorem conjugateReflection_apply {d r : ℕ} (f : CS d r) (x : NativeE d) :
    conjugateReflection d r f x = coefficientConjugate r (f (-x)) := rfl

theorem conjugate_complexify (d r : ℕ) (f : RS d r) :
    conjugateSchwartz d r (complexifySchwartz d r f) = complexifySchwartz d r f := by
  ext x j
  change (coefficientConjugate r (coefficientComplexify r (f x))) j =
    coefficientComplexify r (f x) j
  rw [coefficientConjugate_apply]
  change star ((f x j : ℝ) : ℂ) = ((f x j : ℝ) : ℂ)
  simp

theorem fourier_real_fixed (d r : ℕ) (f : RS d r) :
    conjugateReflection d r (𝓕 (complexifySchwartz d r f)) =
      𝓕 (complexifySchwartz d r f) := by
  change conjugateSchwartz d r (reflectionSchwartz d r
    (𝓕 (complexifySchwartz d r f))) = _
  rw [← schwartz_fourier_conjugate_reflection,conjugate_complexify]

/-- The real inverse is obtained by taking the real part of the actual
Schwartz inverse Fourier transform. This reproduces the fixed E08 proof. -/
theorem real_inverse {d r : ℕ} (g : CS d r)
    (hfixed : conjugateReflection d r g = g) :
    ∃ f : RS d r, 𝓕 (complexifySchwartz d r f) = g := by
  let ψ : CS d r := 𝓕⁻ g
  let f : RS d r := SchwartzMap.postcompCLM (coefficientRealPart r) ψ
  have hcomp : complexifySchwartz d r f =
      (1 / 2 : ℝ) • (ψ + conjugateSchwartz d r ψ) := by
    ext x : 1
    change coefficientComplexify r (coefficientRealPart r (ψ x)) =
      (1 / 2 : ℝ) • (ψ x + coefficientConjugate r (ψ x))
    change coefficientComplexify r (coefficientRealPart r (ψ x)) =
      (1 / 2 : ℝ) • (ψ x + ((2 : ℝ) •
        coefficientComplexify r (coefficientRealPart r (ψ x)) - ψ x))
    module
  have hFψ : 𝓕 ψ = g := fourier_fourierInv_eq g
  have hCFψ : 𝓕 (conjugateSchwartz d r ψ) = g := by
    rw [schwartz_fourier_conjugate_reflection,hFψ]
    exact hfixed
  refine ⟨f,?_⟩
  rw [hcomp,FourierTransform.fourier_smul,FourierTransform.fourier_add,hFψ,hCFψ]
  module

theorem cutoff_eq_original (d : ℕ) (ξ : NativeE d) :
    E25.cutoff d 1 ξ = P046.CutoffGeometry.lowFrequencyBump d ξ := by
  simp [E25.cutoff,originalP004HighFrequencyCutoff,scaledCoreCutoff,
    fixedCoreCutoff,P046.CutoffGeometry.lowFrequencyBump]

private theorem compact_smul_left {d r : ℕ} (b : NativeE d → ℝ)
    (f : NativeE d → ComplexCoefficient r) (hb : HasCompactSupport b) :
    HasCompactSupport (fun x => b x • f x) := by
  apply hb.mono
  intro x hx
  by_contra hz
  have hz0 : b x = 0 := not_not.mp hz
  exact hx (by simp only [hz0,zero_smul])

def lowFourier {d r : ℕ} (f : RS d r) : CS d r :=
  (compact_smul_left (P046.CutoffGeometry.lowFrequencyBump d)
    (fun ξ => (𝓕 (complexifySchwartz d r f) : CS d r) ξ)
    (P046.CutoffGeometry.lowFrequencyBump d).hasCompactSupport).toSchwartzMap
      ((P046.CutoffGeometry.lowFrequencyBump d).contDiff.smul
        ((𝓕 (complexifySchwartz d r f) : CS d r).smooth (⊤ : ℕ∞)))

@[simp] theorem lowFourier_apply {d r : ℕ} (f : RS d r) (ξ : NativeE d) :
    lowFourier f ξ = P046.CutoffGeometry.lowFrequencyBump d ξ •
      (𝓕 (complexifySchwartz d r f) : CS d r) ξ := rfl

theorem lowFourier_fixed {d r : ℕ} (f : RS d r) :
    conjugateReflection d r (lowFourier f) = lowFourier f := by
  ext ξ : 1
  rw [conjugateReflection_apply,lowFourier_apply,lowFourier_apply,map_smul,
    (P046.CutoffGeometry.lowFrequencyBump d).neg]
  exact congrArg (fun v => P046.CutoffGeometry.lowFrequencyBump d ξ • v)
    (congrArg (fun h : CS d r => h ξ) (fourier_real_fixed d r f))

def lowTest {d r : ℕ} (f : RS d r) : RS d r :=
  (real_inverse (lowFourier f) (lowFourier_fixed f)).choose

theorem lowTest_fourier {d r : ℕ} (f : RS d r) :
    𝓕 (complexifySchwartz d r (lowTest f)) = lowFourier f :=
  (real_inverse (lowFourier f) (lowFourier_fixed f)).choose_spec

def highTest {d r : ℕ} (f : RS d r) : RS d r := f - lowTest f

theorem highTest_fourier {d r : ℕ} (f : RS d r) (ξ : NativeE d) :
    (𝓕 (complexifySchwartz d r (highTest f)) : CS d r) ξ =
      P046.CutoffGeometry.highFrequency d ξ •
        (𝓕 (complexifySchwartz d r f) : CS d r) ξ := by
  rw [highTest,map_sub,sub_eq_add_neg,FourierTransform.fourier_add,
    FourierTransform.fourier_neg,lowTest_fourier]
  simp only [SchwartzMap.add_apply,SchwartzMap.neg_apply,lowFourier_apply,
    P046.CutoffGeometry.highFrequency,sub_smul,one_smul]
  rfl

theorem highTest_add_lowTest {d r : ℕ} (f : RS d r) : highTest f + lowTest f = f :=
  sub_add_cancel f (lowTest f)

/-- The low-frequency gain acts on the literal original distribution. -/
theorem low_value_distribution {d r : ℕ} (s : ℤ) (u : P038.SignedFourier.Chart d r s)
    (f : RS d r) :
    P046.SignedTests.distribution d r (s+1) (E25.value d r 1 zero_lt_one s u) f =
      P046.SignedTests.distribution d r s u (lowTest f) := by
  rw [E25.value_distribution,E25.distribution_fourier,lowTest_fourier]
  apply integral_congr_ae
  exact Eventually.of_forall fun ξ => by
    dsimp only
    rw [lowFourier_apply,cutoff_eq_original,real_inner_smul_left,real_inner_smul_right]

/-- The high-frequency operator uses the same 2π phase and matrix action as
E23, and is precisely the real Schwartz high-frequency test constructed above. -/
theorem original_highpass {d r : ℕ} (f : RS d r) (x : NativeE d) :
    I07FourierCore.Op
      (fun (_ : NativeE d) ξ => (P046.CutoffGeometry.highFrequency d ξ : ℂ) •
        (1 : P046.Composition.Mat r)) (complexifySchwartz d r f) x =
      complexifySchwartz d r (highTest f) x := by
  have he : (fun ξ => P046.CutoffGeometry.highFrequency d ξ •
      (𝓕 (complexifySchwartz d r f) : CS d r) ξ) =
      (𝓕 (complexifySchwartz d r (highTest f)) : CS d r) :=
    funext fun ξ => (highTest_fourier f ξ).symm
  calc
    _ = 𝓕⁻ (fun ξ => P046.CutoffGeometry.highFrequency d ξ •
        (𝓕 (complexifySchwartz d r f) : CS d r) ξ) x := by
      rw [← P046.Composition.Op_original,P046.Composition.original_fourierInput_eq,
        P046.Composition.Op,Real.fourierInv_eq']
      apply integral_congr_ae
      apply Eventually.of_forall
      intro ξ
      simp only [P046.Composition.kernel,P046.Composition.phase_readback,map_smul,
        ContinuousLinearMap.smul_apply,P046.Composition.action_one,
        real_inner_comm x ξ,RCLike.real_smul_eq_coe_smul (K := ℂ)]
      rfl
    _ = complexifySchwartz d r (highTest f) x := by
      rw [he,← SchwartzMap.fourierInv_coe,fourierInv_fourier_eq]

end P053.RealFourierTests
