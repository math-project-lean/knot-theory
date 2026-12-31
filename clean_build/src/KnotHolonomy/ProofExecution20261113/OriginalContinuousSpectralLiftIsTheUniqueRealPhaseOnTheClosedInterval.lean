import KnotHolonomy.Dots.ParameterDomain
import KnotHolonomy.ConcretePhase
import KnotHolonomy.Handoff20261011.BirthTargetParameterInterval
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Set KnotHolonomy KnotHolonomy.Dots.Interface KnotHolonomy.Handoff20261011
open KnotHolonomy.Dots.Development.FlatCorrespondence
open scoped Topology
set_option maxHeartbeats 5500000
set_option maxRecDepth 6800

namespace KnotHolonomy.ProofExecution20261113.OriginalContinuousSpectralLiftIsTheUniqueRealPhaseOnTheClosedInterval

private theorem zero_of_exp_one_near_zero (x : ℝ)
    (hx : x ∈ Ioo (-Real.pi) Real.pi) (he : Complex.exp ((x : ℂ) * Complex.I) = 1) :
    x = 0 := by
  have h : (x : ℂ) * Complex.I = 0 := by
    apply Complex.exp_inj_of_neg_pi_lt_of_le_pi
    · simpa only [Complex.mul_I_im, Complex.ofReal_re] using hx.1
    · simpa only [Complex.mul_I_im, Complex.ofReal_re] using hx.2.le
    · simpa only [Complex.zero_im] using neg_lt_zero.mpr Real.pi_pos
    · simpa only [Complex.zero_im] using Real.pi_pos.le
    · rw [Complex.exp_zero, he]
  simpa only [Complex.mul_I_im, Complex.ofReal_re, Complex.zero_im] using congrArg Complex.im h

theorem the_dense_exponential_test_with_the_original_birth_anchor_determines_the_unique_real_phase_difference :
  ∀ (m : ℕ) (hm : 2 ≤ m) (d : ParameterInterval m → ℝ),
    Continuous d →
    (∀ x : ParameterInterval m, x.val = birthTargetLowerResidue m → d x = 0) →
    (∀ x : ParameterInterval m, x ∈ spectralParameters m →
      Complex.exp (((-(d x) : ℝ) : ℂ) * Complex.I) =
        Complex.exp ((((KnotHolonomy.concretePhaseModel m hm).beta
          (2 * Real.pi * (x : ℝ)) : ℝ) : ℂ) * Complex.I)) →
    ∀ x : ParameterInterval m,
      d x = -(KnotHolonomy.concretePhaseModel m hm).beta (2 * Real.pi * x.val) := by
  intro m hm d hd hbirth htest
  let β := fun x : ParameterInterval m => (concretePhaseModel m hm).beta (2 * Real.pi * x.val)
  have hβ : Continuous β :=
    (concretePhaseModel m hm).continuous_phase.comp_continuous
      (continuous_const.mul continuous_subtype_val)
      (fun x => birthTargetPhase_mem_range m hm x.property)
  let g := fun x : ParameterInterval m => -d x - β x
  have hg : Continuous g := hd.neg.sub hβ
  let E := fun x : ParameterInterval m => Complex.exp ((g x : ℂ) * Complex.I)
  have hE : Continuous E :=
    Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp hg).mul continuous_const)
  have hsub : spectralParameters m ⊆ {x | E x = 1} := by
    intro x hx
    change Complex.exp (((-d x - β x : ℝ) : ℂ) * Complex.I) = 1
    rw [Complex.ofReal_sub, sub_mul]
    exact Complex.exp_eq_exp_iff_exp_sub_eq_one.mp (htest x hx)
  have hall (x : ParameterInterval m) : E x = 1 :=
    closure_minimal hsub (isClosed_eq hE continuous_const) (spectralParameters_dense m hm x)
  let Z := {x : ParameterInterval m | g x = 0}
  have hopen : IsOpen Z := by
    have heq : Z = g ⁻¹' Ioo (-Real.pi) Real.pi := by
      ext x
      constructor
      · intro hx
        change g x = 0 at hx
        change g x ∈ Ioo (-Real.pi) Real.pi
        rw [hx]
        exact ⟨neg_lt_zero.mpr Real.pi_pos, Real.pi_pos⟩
      · intro hx
        exact zero_of_exp_one_near_zero (g x) hx (hall x)
    rw [heq]
    exact isOpen_Ioo.preimage hg
  have hcl : IsClopen Z := ⟨isClosed_eq hg continuous_const, hopen⟩
  let x₀ : ParameterInterval m :=
    ⟨birthTargetLowerResidue m, le_rfl, (birthTargetResidue_bounds m hm).2.1.le⟩
  have hzero : x₀ ∈ Z := by
    change -d x₀ - (concretePhaseModel m hm).beta (2 * Real.pi * birthFrequency (m : ℝ)) = 0
    rw [hbirth x₀ rfl, concretePhaseModel_birth, neg_zero, sub_zero]
  let : PreconnectedSpace (ParameterInterval m) :=
    isPreconnected_iff_preconnectedSpace.mp
      (isPreconnected_Icc (a := birthTargetLowerResidue m) (b := birthTargetUpperResidue m))
  intro x
  have hx : x ∈ Z := (hcl.eq_univ ⟨x₀, hzero⟩).symm ▸ Set.mem_univ x
  exact neg_eq_iff_eq_neg.mp (sub_eq_zero.mp (show -d x - β x = 0 from hx))

end KnotHolonomy.ProofExecution20261113.OriginalContinuousSpectralLiftIsTheUniqueRealPhaseOnTheClosedInterval
