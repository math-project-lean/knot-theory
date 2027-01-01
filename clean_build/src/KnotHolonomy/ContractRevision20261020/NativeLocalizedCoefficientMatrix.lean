import KnotHolonomy.ContractRevision20261020.NativeRealL2PhysicalMultiplication
import KnotHolonomy.ContractRevision20261020.NativeLocalFourierSobolev

/-! Constant finite frame changes of the SAME localized coefficients.
Their actual real L² functions, tempered distributions and Fourier
orders are identified by one literal matrix action. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function MeasureTheory Filter TemperedDistribution
open scoped Topology ContDiff ENNReal SchwartzMap BigOperators Matrix

namespace KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013.CovariantWeakSobolev
open NativeFourierRegularity

variable {n : ℕ} {ι κ : Type*} [Fintype ι] [Fintype κ]

theorem nativeLocalizedCoefficientMatrix_function
    (A : Matrix ι κ ℝ) (c : κ → Model n → ℝ) (chi : Model n → ℝ) (i : ι) :
    (fun z => chi z*nativeCoefficientMatrixAction A (fun j => c j z) i) =
      fun z => ∑ j, A i j*(chi z*c j z) := by
  funext z
  simp only [nativeCoefficientMatrixAction,smul_eq_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  ring

theorem nativeLocalizedCoefficientMatrix_memLp
    (U : Set (Model n)) (A : Matrix ι κ ℝ) (c : κ → Model n → ℝ)
    (hc : ∀ j, LocallyL2 U (c j)) (chi : Model n → ℝ)
    (hchi : ContDiff ℝ ∞ chi) (hcompact : HasCompactSupport chi) (hsub : tsupport chi ⊆ U)
    (i : ι) : MemLp (fun z => chi z*nativeCoefficientMatrixAction A (fun j => c j z) i) 2 volume := by
  rw [nativeLocalizedCoefficientMatrix_function]
  apply memLp_finsetSum
  intro j hj
  exact (nativeLocalFourierSobolev_cutoff_memLp
    (nativeLocalFourierSobolev_order_zero U (c j) (hc j)) chi hchi hcompact hsub).const_mul (A i j)

/-- Exactly the same real localized frame coefficient embeds into the
actual constant matrix action on the original localized distributions. -/
theorem nativeLocalizedCoefficientMatrix_distribution
    (U : Set (Model n)) (A : Matrix ι κ ℝ) (c : κ → Model n → ℝ)
    (hc : ∀ j, LocallyL2 U (c j)) (chi : Model n → ℝ)
    (hchi : ContDiff ℝ ∞ chi) (hcompact : HasCompactSupport chi) (hsub : tsupport chi ⊆ U)
    (i : ι) :
    nativeRealL2Distribution (fun z => chi z*nativeCoefficientMatrixAction A (fun j => c j z) i)
      (nativeLocalizedCoefficientMatrix_memLp U A c hc chi hchi hcompact hsub i) =
      nativeCoefficientMatrixAction A
        (fun j => nativeRealL2Distribution (fun z => chi z*c j z)
          (nativeLocalFourierSobolev_cutoff_memLp
            (nativeLocalFourierSobolev_order_zero U (c j) (hc j)) chi hchi hcompact hsub)) i := by
  have hLp (j : κ) := nativeLocalFourierSobolev_cutoff_memLp
    (nativeLocalFourierSobolev_order_zero U (c j) (hc j)) chi hchi hcompact hsub
  have hd := nativeRealL2Distribution_ae_congr
    (fun z => chi z*nativeCoefficientMatrixAction A (fun j => c j z) i)
    (fun z => ∑ j, A i j*(chi z*c j z))
    (nativeLocalizedCoefficientMatrix_memLp U A c hc chi hchi hcompact hsub i)
    (memLp_finsetSum Finset.univ (fun j _ => (hLp j).const_mul (A i j)))
    (Eventually.of_forall fun z => congrFun (nativeLocalizedCoefficientMatrix_function A c chi i) z)
  rw [hd,nativeRealL2Distribution_matrixAction]

/-- The actual constant matrix action preserves every fixed Fourier
order by finite linearity in the SAME distributions. -/
theorem nativeCoefficientMatrixAction_memSobolev
    (A : Matrix ι κ ℝ) (u : κ → 𝓢'(Model n,ℂ)) (s : ℝ)
    (hu : ∀ j, MemSobolev s 2 (u j)) (i : ι) :
    MemSobolev s 2 (nativeCoefficientMatrixAction A u i) := by
  apply nativeSobolev_finsetSum Finset.univ s
  intro j hj
  simpa only [Complex.coe_smul] using (hu j).smul ((A i j : ℝ) : ℂ)

end KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
