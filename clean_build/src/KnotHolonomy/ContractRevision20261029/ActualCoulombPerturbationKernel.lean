import KnotHolonomy.ContractRevision20261029.ActualFrozenCoulombWeakGain
import KnotHolonomy.ContractRevision20261020.NativeBesselMatrixPerturbation

/-! Exact finite kernels for the original four Coulomb/selfdual rows.
The perturbation is in distributional divergence form, so the unknown
does not need individual weak derivatives before the regularity gain. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Function MeasureTheory TemperedDistribution FourierTransform LineDeriv
open scoped Topology BesselPotentialSpace SchwartzMap LineDeriv BigOperators Matrix

namespace KnotHolonomy.ContractRevision20261029.ActualCoulombPerturbationKernel
open KnotHolonomy.ContractRevision20261020.NativeFourierRegularity
open KnotHolonomy.ContractRevision20261029.ActualFrozenCoulombWeakGain
open KnotHolonomy.Dots.Development.SingularAnalysis

abbrev ActualCoulombDefectIndex := Fin 4 × (Fin 4 × Fin 4)

def actualCoulombCoefficient (sigma : ℂ) (r i k : Fin 4) : ℂ :=
  ![!![-1,0,0,0; 0,1,0,0; 0,0,1,0; 0,0,0,1],
    !![0,-1,0,0; -1,0,0,0; 0,0,0,-sigma; 0,0,sigma,0],
    !![0,0,-1,0; 0,0,0,sigma; -1,0,0,0; 0,-sigma,0,0],
    !![0,0,0,-1; 0,0,-sigma,0; 0,sigma,0,0; -1,0,0,0]] k r i

theorem actualCoulombCoefficient_norm_le
    (sigma : ℂ) (hsigma : sigma = 1 ∨ sigma = -1) (r i k : Fin 4) :
    ‖actualCoulombCoefficient sigma r i k‖ ≤ 1 := by
  rcases hsigma with rfl | rfl <;> fin_cases k <;> fin_cases r <;> fin_cases i <;>
    norm_num [actualCoulombCoefficient]

def actualCoulombDirections (A : CoulombASD.Base ≃L[ℝ] CoulombASD.Base) :
    Fin 4 → CoulombASD.Base :=
  nativeFrozenFrameDirections A (EuclideanSpace.basisFun (Fin 4) ℝ)

def actualCoulombKernel (A : CoulombASD.Base ≃L[ℝ] CoulombASD.Base)
    (sigma : ℂ) (i j : Fin 4) (q : ActualCoulombDefectIndex) :
    CoulombASD.Base → ℂ :=
  actualCoulombCoefficient sigma q.1 i q.2.1 •
    nativeFrozenSecondSymbol A (actualCoulombDirections A q.2.1)
      (EuclideanSpace.basisFun (Fin 4) ℝ q.2.2)

def actualCoulombEpsilon
    (eps : Fin 4 → Fin 4 → Fin 4 → CoulombASD.Base → ℂ)
    (i j : Fin 4) (q : ActualCoulombDefectIndex) : CoulombASD.Base → ℂ :=
  eps q.1 j q.2.2

def actualCoulombKernelBound (A : CoulombASD.Base ≃L[ℝ] CoulombASD.Base) : ℝ :=
  ∑ k : Fin 4, ∑ d : Fin 4, (nativeFrozenInverseFrameNorm A)^2 *
    ‖actualCoulombDirections A k‖ * ‖EuclideanSpace.basisFun (Fin 4) ℝ d‖

theorem actualCoulombKernelBound_nonneg (A : CoulombASD.Base ≃L[ℝ] CoulombASD.Base) :
    0 ≤ actualCoulombKernelBound A := by
  exact Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun d _ =>
    mul_nonneg (mul_nonneg (sq_nonneg _) (norm_nonneg _)) (norm_nonneg _)

theorem actualCoulombKernel_temperate (A : CoulombASD.Base ≃L[ℝ] CoulombASD.Base)
    (sigma : ℂ) (i j : Fin 4) (q : ActualCoulombDefectIndex) :
    (actualCoulombKernel A sigma i j q).HasTemperateGrowth := by
  change ((fun _ : CoulombASD.Base => actualCoulombCoefficient sigma q.1 i q.2.1) *
    nativeFrozenSecondSymbol A (actualCoulombDirections A q.2.1)
      (EuclideanSpace.basisFun (Fin 4) ℝ q.2.2)).HasTemperateGrowth
  exact (HasTemperateGrowth.const _).mul (nativeFrozenSecondSymbol_temperate A _ _)

theorem actualCoulombKernel_norm_le (A : CoulombASD.Base ≃L[ℝ] CoulombASD.Base)
    (sigma : ℂ) (hsigma : sigma = 1 ∨ sigma = -1)
    (i j : Fin 4) (q : ActualCoulombDefectIndex) (x : CoulombASD.Base) :
    ‖actualCoulombKernel A sigma i j q x‖ ≤ actualCoulombKernelBound A := by
  let t : Fin 4 → Fin 4 → ℝ := fun k d => (nativeFrozenInverseFrameNorm A)^2 *
    ‖actualCoulombDirections A k‖ * ‖EuclideanSpace.basisFun (Fin 4) ℝ d‖
  have ht (k d : Fin 4) : 0 ≤ t k d :=
    mul_nonneg (mul_nonneg (sq_nonneg _) (norm_nonneg _)) (norm_nonneg _)
  have hb : t q.2.1 q.2.2 ≤ actualCoulombKernelBound A :=
    (Finset.single_le_sum (fun d _ => ht q.2.1 d) (Finset.mem_univ q.2.2)).trans
      (Finset.single_le_sum (fun k _ => Finset.sum_nonneg fun d _ => ht k d)
        (Finset.mem_univ q.2.1))
  change ‖actualCoulombCoefficient sigma q.1 i q.2.1 *
    nativeFrozenSecondSymbol A (actualCoulombDirections A q.2.1)
      (EuclideanSpace.basisFun (Fin 4) ℝ q.2.2) x‖ ≤ _
  rw [norm_mul]
  exact (mul_le_mul (actualCoulombCoefficient_norm_le sigma hsigma _ _ _)
    ((nativeFrozenSecondSymbol_norm_le A _ _ x).trans hb)
      (norm_nonneg _) zero_le_one).trans (by rw [one_mul])

section Distribution
variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]

theorem actualCoulombTranspose_matrix
    (v : Fin 4 → CoulombASD.Base) (sigma : ℂ)
    (g : Fin 4 → 𝓢'(CoulombASD.Base,W)) (i : Fin 4) :
    actualFrozenCoulombCoefficientTranspose v sigma g i =
      ∑ r : Fin 4, ∑ k : Fin 4, actualCoulombCoefficient sigma r i k • ∂_{v k} (g r) := by
  fin_cases i <;> simp [actualFrozenCoulombCoefficientTranspose,
    actualCoulombCoefficient,Fin.sum_univ_succ,smul_sub,smul_add] <;> abel

def actualCoulombDivergenceDefect
    (eps : Fin 4 → Fin 4 → Fin 4 → CoulombASD.Base → ℂ)
    (u : Fin 4 → 𝓢'(CoulombASD.Base,W)) : Fin 4 → 𝓢'(CoulombASD.Base,W) :=
  fun r => ∑ j : Fin 4, ∑ d : Fin 4,
    ∂_{EuclideanSpace.basisFun (Fin 4) ℝ d} (smulLeftCLM W (eps r j d) (u j))

theorem actualCoulomb_normalized_second
    (A : CoulombASD.Base ≃L[ℝ] CoulombASD.Base) (v w : CoulombASD.Base)
    (f : 𝓢'(CoulombASD.Base,W)) :
    -nativeBesselLaplacianFactor •
      fourierMultiplierCLM W (nativeFrozenResolventSymbol A) (∂_{v} (∂_{w} f)) =
        fourierMultiplierCLM W (nativeFrozenSecondSymbol A v w) f := by
  rw [nativeFrozenResolvent_secondDerivative,smul_smul]
  have hc : -nativeBesselLaplacianFactor * (2*Real.pi*Complex.I)^2 = (1 : ℂ) := by
    unfold nativeBesselLaplacianFactor
    simp only [mul_pow,Complex.I_sq]
    push_cast
    field_simp [Real.pi_ne_zero]
    <;> ring
  rw [hc,one_smul]

theorem actualCoulomb_normalized_scaled_second
    (A : CoulombASD.Base ≃L[ℝ] CoulombASD.Base) (c : ℂ) (v w : CoulombASD.Base)
    (f : 𝓢'(CoulombASD.Base,W)) :
    -nativeBesselLaplacianFactor •
      fourierMultiplierCLM W (nativeFrozenResolventSymbol A) (c • ∂_{v} (∂_{w} f)) =
        c • fourierMultiplierCLM W (nativeFrozenSecondSymbol A v w) f := by
  rw [map_smul,smul_comm,actualCoulomb_normalized_second]

/-- The exact zero-order matrix kernel of the original distributional
principal defect; no derivative of u is taken as an input function. -/
theorem actualCoulomb_defect_resolved_matrix
    (A : CoulombASD.Base ≃L[ℝ] CoulombASD.Base) (sigma : ℂ)
    (eps : Fin 4 → Fin 4 → Fin 4 → CoulombASD.Base → ℂ)
    (u : Fin 4 → 𝓢'(CoulombASD.Base,W)) (i : Fin 4) :
    -nativeBesselLaplacianFactor • fourierMultiplierCLM W (nativeFrozenResolventSymbol A)
      (actualFrozenCoulombCoefficientTranspose (actualCoulombDirections A) sigma
        (actualCoulombDivergenceDefect eps u) i) =
      ∑ j : Fin 4, ∑ q : ActualCoulombDefectIndex,
        fourierMultiplierCLM W (actualCoulombKernel A sigma i j q)
          (smulLeftCLM W (actualCoulombEpsilon eps i j q) (u j)) := by
  rw [actualCoulombTranspose_matrix]
  simp only [actualCoulombDivergenceDefect,lineDerivOp_sum,map_sum,Finset.smul_sum]
  simp_rw [actualCoulomb_normalized_scaled_second]
  simp only [Fintype.sum_prod_type,actualCoulombKernel,actualCoulombEpsilon,
    fourierMultiplierCLM_smul (nativeFrozenSecondSymbol_temperate A _ _),
    ContinuousLinearMap.smul_apply]
  calc
    _ = ∑ r : Fin 4, ∑ j : Fin 4, ∑ k : Fin 4, ∑ d : Fin 4,
        actualCoulombCoefficient sigma r i k •
          fourierMultiplierCLM W (nativeFrozenSecondSymbol A (actualCoulombDirections A k)
            (EuclideanSpace.basisFun (Fin 4) ℝ d)) (smulLeftCLM W (eps r j d) (u j)) := by
      apply Finset.sum_congr rfl
      intro r hr
      exact Finset.sum_comm
    _ = _ := Finset.sum_comm

end Distribution
#print axioms actualCoulombCoefficient_norm_le
#print axioms actualCoulombTranspose_matrix
#print axioms actualCoulombKernel_norm_le
#print axioms actualCoulomb_defect_resolved_matrix
end KnotHolonomy.ContractRevision20261029.ActualCoulombPerturbationKernel
end
