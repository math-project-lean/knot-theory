import KnotHolonomy.ContractRevision20261029.ActualNormalCoulombCoefficients

/-! Finite linearity of the SAME original normal four-row readout.
These identities expand a smooth test's actual first jet into its
principal coefficient array and full reference/LC remainder. They do not
assert any derivative or regularity of a rough maximal-domain field. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function
open scoped BigOperators Matrix

namespace KnotHolonomy.ContractRevision20261029.ActualNormalReadoutLinearity
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open KnotHolonomy.ContractRevision20261021.ActualNormalPrincipalReadout
open KnotHolonomy.ContractRevision20261029.ActualNormalCoulombCoefficients

universe u
variable {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} disk nu omega)
variable {W : Type*} [AddCommGroup W] [Module ℝ W]

theorem normalFourJetReadout_add
    (s : Completion.Surface disk) (z₀ z : Model 4)
    (M N : Fin 4 → Fin 4 → W) :
    normalFourJetReadout S s z₀ z (M+N) =
      normalFourJetReadout S s z₀ z M + normalFourJetReadout S s z₀ z N := by
  have halt : alternatingJetCoefficients (M+N) =
      alternatingJetCoefficients M + alternatingJetCoefficients N := by
    funext k
    simp only [alternatingJetCoefficients,Pi.add_apply]
    abel
  funext r
  refine Fin.cases ?_ (fun r => ?_) r
  · simp only [normalFourJetReadout,Fin.cases_zero,Pi.add_apply,smul_add,
      Finset.sum_add_distrib]
  · simp only [normalFourJetReadout,Fin.cases_succ,halt,
      nativeCoefficientMatrixAction,Pi.add_apply,smul_add,Finset.sum_add_distrib]
    abel

theorem normalFourJetReadout_zero (s : Completion.Surface disk) (z₀ z : Model 4) :
    normalFourJetReadout S s z₀ z (0 : Fin 4 → Fin 4 → W) = 0 := by
  funext r
  refine Fin.cases ?_ (fun r => ?_) r <;>
    simp [normalFourJetReadout,alternatingJetCoefficients,nativeCoefficientMatrixAction]

theorem normalFourJetReadout_real_array_smul
    (s : Completion.Surface disk) (z₀ z : Model 4)
    (M : Fin 4 → Fin 4 → ℝ) (w : W) :
    normalFourJetReadout S s z₀ z (fun i j => M i j • w) =
      fun r => normalFourJetReadout S s z₀ z M r • w := by
  have halt : alternatingJetCoefficients (fun i j => M i j • w) =
      fun k => alternatingJetCoefficients M k • w := by
    funext k
    exact (sub_smul _ _ _).symm
  funext r
  refine Fin.cases ?_ (fun r => ?_) r
  · simp only [normalFourJetReadout,Fin.cases_zero,smul_smul,smul_eq_mul,Finset.sum_smul]
  · simp only [normalFourJetReadout,Fin.cases_succ,halt,nativeCoefficientMatrixAction,
      Pi.add_apply,smul_eq_mul,Finset.sum_smul,add_smul,smul_smul,
      smul_add,Finset.smul_sum,Finset.mul_sum,mul_add,Finset.sum_add_distrib,mul_assoc]

theorem normalFourJetReadout_finsetSum
    {ι : Type*} (t : Finset ι) (s : Completion.Surface disk) (z₀ z : Model 4)
    (M : ι → Fin 4 → Fin 4 → W) :
    normalFourJetReadout S s z₀ z (∑ i ∈ t, M i) =
      ∑ i ∈ t, normalFourJetReadout S s z₀ z (M i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp only [Finset.sum_empty,normalFourJetReadout_zero]
  | @insert i t hi ih =>
    simp only [Finset.sum_insert hi,normalFourJetReadout_add,ih]

/-- The exact derivative array associated to the same frozen one-form
components expands with the ACTUAL variable principal coefficients. -/
theorem actualNormalCoulomb_principal_array_expansion
    (s : Completion.Surface disk) (z₀ z : Model 4)
    (D : Fin 4 → Fin 4 → W) (r : Fin 4) :
    actualCoulombTargetSign r • normalFourJetReadout S s z₀ z
      (fun i l => ∑ d : Fin 4, nativeNormalFrozenFrameMatrix S s z₀ d i • D d l) r =
      ∑ j : Fin 4, ∑ d : Fin 4,
        actualNormalCoulombCoefficient S s z₀ r j d z • D d j := by
  have harray : (fun i l => ∑ d : Fin 4, nativeNormalFrozenFrameMatrix S s z₀ d i • D d l) =
      ∑ j : Fin 4, ∑ d : Fin 4, (fun i l =>
        actualNormalOneFormPrincipalArray S s z₀ j d i l • D d j) := by
    funext i l
    simp only [Finset.sum_apply,actualNormalOneFormPrincipalArray]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro d hd
    simp
  rw [harray,normalFourJetReadout_finsetSum]
  simp_rw [normalFourJetReadout_finsetSum,normalFourJetReadout_real_array_smul]
  simp only [Finset.sum_apply,Finset.smul_sum,smul_smul,actualNormalCoulombCoefficient]

#print axioms normalFourJetReadout_add
#print axioms normalFourJetReadout_zero
#print axioms normalFourJetReadout_real_array_smul
#print axioms normalFourJetReadout_finsetSum
#print axioms actualNormalCoulomb_principal_array_expansion
end KnotHolonomy.ContractRevision20261029.ActualNormalReadoutLinearity
end
