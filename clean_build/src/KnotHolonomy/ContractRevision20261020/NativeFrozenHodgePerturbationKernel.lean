import KnotHolonomy.ContractRevision20261020.NativeFrozenHodgeResolvent
import KnotHolonomy.ContractRevision20261020.NativeConstantFrameBianchi
import KnotHolonomy.ContractRevision20261020.NativeBesselMatrixPerturbation

/-! The precise finite Fourier kernels obtained from the actual Hodge
defect. There are six input/output coefficients and the literal two
signed sums over four directions and three complementary pairs. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Function MeasureTheory TemperedDistribution
open scoped Topology BesselPotentialSpace SchwartzMap BigOperators

namespace KnotHolonomy.ContractRevision20261020.NativeFourierRegularity
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013

abbrev NativeFrozenDefectIndex := Fin 2 × (Fin 4 × Fin 3)

def nativeFrozenHodgeSymbol (A : Model 4 ≃L[ℝ] Model 4) (sigma : ℂ)
    (i j : Fin 6) (q : NativeFrozenDefectIndex) : Model 4 → ℂ :=
  if q.1 = 0 then
    -(nativeFrameDefectCoefficient sigma (ASDGeometry.pairSecond i) q.2.1 q.2.2) •
      nativeFrozenSecondSymbol A (nativeFrozenStandardDirections A (ASDGeometry.pairFirst i))
        (nativeFrozenStandardDirections A q.2.1)
  else
    nativeFrameDefectCoefficient sigma (ASDGeometry.pairFirst i) q.2.1 q.2.2 •
      nativeFrozenSecondSymbol A (nativeFrozenStandardDirections A (ASDGeometry.pairSecond i))
        (nativeFrozenStandardDirections A q.2.1)

def nativeFrozenHodgeEpsilon (eps : Fin 3 → Fin 6 → Model 4 → ℂ)
    (i j : Fin 6) (q : NativeFrozenDefectIndex) : Model 4 → ℂ := eps q.2.2 j

def nativeFrozenHodgeSymbolBound (A : Model 4 ≃L[ℝ] Model 4) : ℝ :=
  ∑ i : Fin 4, ∑ j : Fin 4,
    (nativeFrozenInverseFrameNorm A)^2*
      ‖nativeFrozenStandardDirections A i‖*‖nativeFrozenStandardDirections A j‖

theorem nativeFrozenHodgeSymbolBound_nonneg (A : Model 4 ≃L[ℝ] Model 4) :
    0 ≤ nativeFrozenHodgeSymbolBound A := by
  exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
    mul_nonneg (mul_nonneg (sq_nonneg _) (norm_nonneg _)) (norm_nonneg _)

theorem nativeFrozenSecondSymbol_uniform_norm_le
    (A : Model 4 ≃L[ℝ] Model 4) (i j : Fin 4) (x : Model 4) :
    ‖nativeFrozenSecondSymbol A (nativeFrozenStandardDirections A i)
      (nativeFrozenStandardDirections A j) x‖ ≤ nativeFrozenHodgeSymbolBound A := by
  let t : Fin 4 → Fin 4 → ℝ := fun k l =>
    (nativeFrozenInverseFrameNorm A)^2 *
      ‖nativeFrozenStandardDirections A k‖ * ‖nativeFrozenStandardDirections A l‖
  have ht (k l : Fin 4) : 0 ≤ t k l :=
    mul_nonneg (mul_nonneg (sq_nonneg _) (norm_nonneg _)) (norm_nonneg _)
  have h₁ : t i j ≤ ∑ l : Fin 4, t i l :=
    Finset.single_le_sum (fun l _ => ht i l) (Finset.mem_univ j)
  have h₂ : (∑ l : Fin 4, t i l) ≤ ∑ k : Fin 4, ∑ l : Fin 4, t k l :=
    Finset.single_le_sum (fun k _ => Finset.sum_nonneg fun l _ => ht k l)
      (Finset.mem_univ i)
  exact (nativeFrozenSecondSymbol_norm_le A _ _ x).trans (h₁.trans h₂)

theorem nativeFrozenHodgeSymbol_temperate
    (A : Model 4 ≃L[ℝ] Model 4) (sigma : ℂ) (i j : Fin 6) (q : NativeFrozenDefectIndex) :
    (nativeFrozenHodgeSymbol A sigma i j q).HasTemperateGrowth := by
  have hscale (c : ℂ) (v w : Model 4) :
      (c • nativeFrozenSecondSymbol A v w).HasTemperateGrowth := by
    have heq : c • nativeFrozenSecondSymbol A v w =
        (fun _ : Model 4 => c)*nativeFrozenSecondSymbol A v w := by
      funext x
      rfl
    rw [heq]
    exact (HasTemperateGrowth.const c).mul (nativeFrozenSecondSymbol_temperate A v w)
  unfold nativeFrozenHodgeSymbol
  split <;> exact hscale _ _ _

theorem nativeFrozenHodgeSymbol_norm_le
    (A : Model 4 ≃L[ℝ] Model 4) (sigma : ℂ) (hsigma : sigma = 1 ∨ sigma = -1)
    (i j : Fin 6) (q : NativeFrozenDefectIndex) (x : Model 4) :
    ‖nativeFrozenHodgeSymbol A sigma i j q x‖ ≤ nativeFrozenHodgeSymbolBound A := by
  unfold nativeFrozenHodgeSymbol
  split
  · simp only [Pi.smul_apply,norm_smul,norm_neg]
    exact (mul_le_mul (nativeFrameDefectCoefficient_norm_le sigma hsigma _ _ _)
      (nativeFrozenSecondSymbol_uniform_norm_le A _ _ x) (norm_nonneg _) zero_le_one).trans
      (by rw [one_mul])
  · simp only [Pi.smul_apply,norm_smul]
    exact (mul_le_mul (nativeFrameDefectCoefficient_norm_le sigma hsigma _ _ _)
      (nativeFrozenSecondSymbol_uniform_norm_le A _ _ x) (norm_nonneg _) zero_le_one).trans
      (by rw [one_mul])

section Distribution
variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]

theorem nativeFrozenDefectResolved_add
    (A : Model 4 ≃L[ℝ] Model 4) (sigma : ℂ) (R Z : Fin 3 → 𝓢'(Model 4,W)) (i j : Fin 4) :
    nativeFrozenDefectResolved A sigma (R+Z) i j =
      nativeFrozenDefectResolved A sigma R i j + nativeFrozenDefectResolved A sigma Z i j := by
  simp only [nativeFrozenDefectResolved,Pi.add_apply,map_add,smul_add,Finset.sum_add_distrib]
  abel

/-- The real defect resolvent is exactly the finite system used by the
proved two-level Neumann theorem, component by component. -/
theorem nativeFrozenDefectResolved_matrix
    (A : Model 4 ≃L[ℝ] Model 4) (sigma : ℂ)
    (eps : Fin 3 → Fin 6 → Model 4 → ℂ) (u : Fin 6 → 𝓢'(Model 4,W)) (i : Fin 6) :
    nativeFrozenDefectResolved A sigma
      (fun r => ∑ j : Fin 6, smulLeftCLM W (eps r j) (u j))
      (ASDGeometry.pairFirst i) (ASDGeometry.pairSecond i) =
        ∑ j : Fin 6, ∑ q : NativeFrozenDefectIndex,
          fourierMultiplierCLM W (nativeFrozenHodgeSymbol A sigma i j q)
            (smulLeftCLM W (nativeFrozenHodgeEpsilon eps i j q) (u j)) := by
  simp only [Fintype.sum_prod_type,Fin.sum_univ_two,nativeFrozenHodgeSymbol,
    nativeFrozenHodgeEpsilon,↓reduceIte,show ¬ ((1 : Fin 2) = 0) by decide,
    fourierMultiplierCLM_smul (nativeFrozenSecondSymbol_temperate A _ _),
    ContinuousLinearMap.smul_apply,Finset.sum_add_distrib,nativeFrozenDefectResolved,
    map_sum,Finset.smul_sum]
  apply congrArg₂ (· + ·)
  · calc
      _ = ∑ k : Fin 4, ∑ j : Fin 6, ∑ r : Fin 3,
          -(nativeFrameDefectCoefficient sigma (ASDGeometry.pairSecond i) k r) •
            fourierMultiplierCLM W (nativeFrozenSecondSymbol A
              (nativeFrozenStandardDirections A (ASDGeometry.pairFirst i))
              (nativeFrozenStandardDirections A k)) (smulLeftCLM W (eps r j) (u j)) := by
        apply Finset.sum_congr rfl
        intro k hk
        exact Finset.sum_comm
      _ = _ := Finset.sum_comm
  · calc
      _ = ∑ k : Fin 4, ∑ j : Fin 6, ∑ r : Fin 3,
          nativeFrameDefectCoefficient sigma (ASDGeometry.pairFirst i) k r •
            fourierMultiplierCLM W (nativeFrozenSecondSymbol A
              (nativeFrozenStandardDirections A (ASDGeometry.pairSecond i))
              (nativeFrozenStandardDirections A k)) (smulLeftCLM W (eps r j) (u j)) := by
        apply Finset.sum_congr rfl
        intro k hk
        exact Finset.sum_comm
      _ = _ := Finset.sum_comm

end Distribution
end KnotHolonomy.ContractRevision20261020.NativeFourierRegularity
