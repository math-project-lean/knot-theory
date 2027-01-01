import KnotHolonomy.ContractRevision20261020.NativeRealL2DistributionAlgebra
import KnotHolonomy.ContractRevision20261020.NativeFiniteCoefficientAction

/-! Multiplication of the SAME real L² function becomes actual physical
multiplication of its tempered distribution. The finite constant matrix
formula retains the identical coefficient family throughout. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function MeasureTheory Filter FourierTransform TemperedDistribution
open scoped Topology ContDiff ENNReal SchwartzMap LineDeriv BigOperators Matrix

namespace KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry

variable {n : ℕ}

/-- The actual multiplier acts on the same physical scalar function;
this is not a Fourier-variable multiplier. -/
theorem nativeRealL2Distribution_mul_temperate
    (c f : Model n → ℝ) (hc : (fun z => (c z : ℂ)).HasTemperateGrowth)
    (hf : MemLp f 2 volume) (hcf : MemLp (fun z => c z*f z) 2 volume) :
    nativeRealL2Distribution (fun z => c z*f z) hcf =
      smulLeftCLM ℂ (fun z => (c z : ℂ)) (nativeRealL2Distribution f hf) := by
  ext test
  rw [TemperedDistribution.smulLeftCLM_apply_apply,nativeRealL2Distribution_apply,
    nativeRealL2Distribution_apply]
  apply integral_congr_ae
  exact Eventually.of_forall fun z => by
    change test z*((c z*f z : ℝ) : ℂ) =
      (SchwartzMap.smulLeftCLM ℂ (fun y => (c y : ℂ)) test) z*(f z : ℂ)
    rw [SchwartzMap.smulLeftCLM_apply_apply hc]
    simp only [smul_eq_mul,Complex.ofReal_mul]
    ring

theorem nativeRealL2Distribution_const_mul
    (c : ℝ) (f : Model n → ℝ) (hf : MemLp f 2 volume) :
    nativeRealL2Distribution (fun z => c*f z) (hf.const_mul c) =
      c • nativeRealL2Distribution f hf := by
  have h := nativeRealL2Distribution_mul_temperate (fun _ => c) f (by fun_prop) hf (hf.const_mul c)
  rw [TemperedDistribution.smulLeftCLM_const] at h
  exact h.trans (RCLike.real_smul_eq_coe_smul (K := ℂ) c
    (nativeRealL2Distribution f hf)).symm

/-- Exact real finite coefficient action on the same distributions. -/
theorem nativeRealL2Distribution_matrixAction
    {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : Matrix ι κ ℝ) (f : κ → Model n → ℝ)
    (hf : ∀ j, MemLp (f j) 2 volume) (i : ι) :
    nativeRealL2Distribution (fun z => ∑ j, A i j*f j z)
      (memLp_finsetSum Finset.univ (fun j _ => (hf j).const_mul (A i j))) =
      nativeCoefficientMatrixAction A (fun j => nativeRealL2Distribution (f j) (hf j)) i := by
  rw [nativeRealL2Distribution_finsetSum Finset.univ (fun j z => A i j*f j z)
    (fun j => (hf j).const_mul (A i j))]
  simp only [nativeCoefficientMatrixAction]
  apply Finset.sum_congr rfl
  intro j hj
  exact nativeRealL2Distribution_const_mul (A i j) (f j) (hf j)

/-- An a.e. equality of the actual real functions gives the exact
finite physical-multiplier equation of their same distributions. -/
theorem nativeRealL2Distribution_finite_physical_equation
    {ι : Type*} [Fintype ι] (c : ι → Model n → ℝ) (f : ι → Model n → ℝ)
    (g : Model n → ℝ) (hc : ∀ i, (fun z => (c i z : ℂ)).HasTemperateGrowth)
    (hf : ∀ i, MemLp (f i) 2 volume) (hg : MemLp g 2 volume)
    (hprod : ∀ i, MemLp (fun z => c i z*f i z) 2 volume)
    (heq : g =ᵐ[volume] fun z => ∑ i, c i z*f i z) :
    nativeRealL2Distribution g hg =
      ∑ i, smulLeftCLM ℂ (fun z => (c i z : ℂ)) (nativeRealL2Distribution (f i) (hf i)) := by
  have hs : MemLp (fun z => ∑ i, c i z*f i z) 2 volume :=
    memLp_finsetSum Finset.univ (fun i _ => hprod i)
  rw [nativeRealL2Distribution_ae_congr g (fun z => ∑ i, c i z*f i z) hg hs heq,
    nativeRealL2Distribution_finsetSum Finset.univ (fun i z => c i z*f i z) hprod]
  apply Finset.sum_congr rfl
  intro i hi
  exact nativeRealL2Distribution_mul_temperate (c i) (f i) (hc i) (hf i) (hprod i)

end KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
