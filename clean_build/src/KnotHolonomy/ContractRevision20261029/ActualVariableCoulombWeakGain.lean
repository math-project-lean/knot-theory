import KnotHolonomy.ContractRevision20261029.ActualCoulombPerturbationKernel

/-! A genuine variable-principal-coefficient H0-to-H1 gain for the
original four Coulomb/selfdual rows. The same unknown distribution and
complete forcing are retained. Coefficient gradients need only finite
bounds; smallness concerns amplitudes. The actual chart caller must
derive these coefficient conditions and its weak PDE internally. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Function MeasureTheory TemperedDistribution FourierTransform LineDeriv
open scoped Topology ContDiff BesselPotentialSpace SchwartzMap LineDeriv BigOperators Matrix

namespace KnotHolonomy.ContractRevision20261029.ActualVariableCoulombWeakGain
open KnotHolonomy.ContractRevision20261020.NativeFourierRegularity
open KnotHolonomy.ContractRevision20261029.ActualFrozenCoulombWeakGain
open KnotHolonomy.ContractRevision20261029.ActualCoulombPerturbationKernel
open KnotHolonomy.Dots.Development.SingularAnalysis

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]

theorem actualCoulombTranspose_add
    (v : Fin 4 → CoulombASD.Base) (sigma : ℂ)
    (g h : Fin 4 → 𝓢'(CoulombASD.Base,W)) (i : Fin 4) :
    actualFrozenCoulombCoefficientTranspose v sigma (g+h) i =
      actualFrozenCoulombCoefficientTranspose v sigma g i +
      actualFrozenCoulombCoefficientTranspose v sigma h i := by
  simp only [actualCoulombTranspose_matrix,Pi.add_apply,lineDerivOp_add,
    smul_add,Finset.sum_add_distrib]

private theorem actualCoulombLowFrequency_gain
    (A : CoulombASD.Base ≃L[ℝ] CoulombASD.Base)
    (u : 𝓢'(CoulombASD.Base,W)) (hu : MemSobolev 0 2 u) :
    MemSobolev 1 2 (fourierMultiplierCLM W (nativeFrozenResolventSymbol A) u) := by
  let v := nativeBesselInclusion 2 1 (by norm_num)
    (nativeFrozenResolventTwo A hu.toBesselPotentialSpace)
  have h := v.memSobolev_toDistr
  simpa only [v,nativeBesselInclusion_toDistr,nativeFrozenResolventTwo_toDistr,
    MemSobolev.toBesselPotentialSpace] using h

/-- An exact distributional parametrix identity, retaining the
low-frequency value term and the full four-row source. -/
theorem actualCoulombWeakSystem_resolvent_identity
    (A : CoulombASD.Base ≃L[ℝ] CoulombASD.Base) (sigma : ℂ)
    (hsigma : sigma = 1 ∨ sigma = -1)
    (eps : Fin 4 → Fin 4 → Fin 4 → CoulombASD.Base → ℂ)
    (u g : Fin 4 → 𝓢'(CoulombASD.Base,W))
    (hweak : actualFrozenCoulombRows (actualCoulombDirections A) sigma u =
      g + actualCoulombDivergenceDefect eps u) (i : Fin 4) :
    u i =
      (∑ j : Fin 4, ∑ q : ActualCoulombDefectIndex,
        fourierMultiplierCLM W (actualCoulombKernel A sigma i j q)
          (smulLeftCLM W (actualCoulombEpsilon eps i j q) (u j))) +
      (fourierMultiplierCLM W (nativeFrozenResolventSymbol A) (u i) -
        nativeBesselLaplacianFactor • fourierMultiplierCLM W (nativeFrozenResolventSymbol A)
          (actualFrozenCoulombCoefficientTranspose (actualCoulombDirections A) sigma g i)) := by
  have hlap : nativeFrozenLaplacian A (EuclideanSpace.basisFun (Fin 4) ℝ) (u i) =
      actualFrozenCoulombCoefficientTranspose (actualCoulombDirections A) sigma
        (actualFrozenCoulombRows (actualCoulombDirections A) sigma u) i :=
    (actualFrozenCoulomb_transpose_rows (actualCoulombDirections A) sigma hsigma u i).symm
  have hid := nativeFrozenResolvent_inverse A (EuclideanSpace.basisFun (Fin 4) ℝ) (u i)
  rw [hlap,hweak,actualCoulombTranspose_add,map_sub,map_smul,map_add] at hid
  calc
    u i = _ := hid.symm
    _ = -nativeBesselLaplacianFactor •
        fourierMultiplierCLM W (nativeFrozenResolventSymbol A)
          (actualFrozenCoulombCoefficientTranspose (actualCoulombDirections A) sigma
            (actualCoulombDivergenceDefect eps u) i) +
        (fourierMultiplierCLM W (nativeFrozenResolventSymbol A) (u i) -
          nativeBesselLaplacianFactor • fourierMultiplierCLM W (nativeFrozenResolventSymbol A)
            (actualFrozenCoulombCoefficientTranspose (actualCoulombDirections A) sigma g i)) := by
      simp only [smul_add,neg_smul]
      abel
    _ = _ := by rw [actualCoulomb_defect_resolved_matrix]

/-- This conclusion is H1 of the SAME initial L2 unknown, obtained
from its full distributional first-order system. Individual derivatives
and H1 membership are not assumptions. -/
theorem actualVariableCoulombWeakSystem_gain_one
    (A : CoulombASD.Base ≃L[ℝ] CoulombASD.Base) (sigma : ℂ)
    (hsigma : sigma = 1 ∨ sigma = -1)
    (eps : Fin 4 → Fin 4 → Fin 4 → CoulombASD.Base → ℂ)
    (heps : ∀ r j d, ContDiff ℝ ∞ (eps r j d))
    (hc : ∀ r j d, HasCompactSupport (eps r j d))
    (C : ℝ) (hC : 0 ≤ C) (hamp : ∀ r j d x, ‖eps r j d x‖ ≤ C)
    (hsmall₀ : nativeBesselMatrixSize (Fin 4) ActualCoulombDefectIndex *
      actualCoulombKernelBound A * C < 1)
    (hsmall₁ : nativeBesselMatrixSize (Fin 4) ActualCoulombDefectIndex *
      actualCoulombKernelBound A * nativeBesselMultiplierAmplitudeConstant (Fin 4) * C < 1)
    (u g : Fin 4 → 𝓢'(CoulombASD.Base,W))
    (hu : ∀ i, MemSobolev 0 2 (u i)) (hg : ∀ i, MemSobolev 0 2 (g i))
    (hweak : actualFrozenCoulombRows (actualCoulombDirections A) sigma u =
      g + actualCoulombDivergenceDefect eps u) :
    ∀ i, MemSobolev 1 2 (u i) := by
  let b := EuclideanSpace.basisFun (Fin 4) ℝ
  choose R hR using fun p : Fin 4 × (Fin 4 × Fin 4) =>
    ((hc p.1 p.2.1 p.2.2).fderiv ℝ).exists_bound_of_continuous
      ((heps p.1 p.2.1 p.2.2).continuous_fderiv (by simp))
  let D : ℝ := ∑ p : Fin 4 × (Fin 4 × Fin 4), |R p|
  have hD0 : 0 ≤ D := Finset.sum_nonneg fun p _ => abs_nonneg _
  have hD (r j d : Fin 4) (x : CoulombASD.Base) : ‖fderiv ℝ (eps r j d) x‖ ≤ D :=
    (hR (r,j,d) x).trans ((le_abs_self _).trans
      (Finset.single_le_sum (fun p _ => abs_nonneg (R p)) (Finset.mem_univ (r,j,d))))
  let B : Fin 4 → ℝ := fun d => D*‖b d‖
  have hB (d : Fin 4) : 0 ≤ B d := mul_nonneg hD0 (norm_nonneg _)
  have hgrad (i j : Fin 4) (q : ActualCoulombDefectIndex) (d : Fin 4) (x : CoulombASD.Base) :
      ‖fderiv ℝ (actualCoulombEpsilon eps i j q) x (b d)‖ ≤ B d := by
    change ‖fderiv ℝ (eps q.1 j q.2.2) x (b d)‖ ≤ D*‖b d‖
    exact ((fderiv ℝ (eps q.1 j q.2.2) x).le_opNorm (b d)).trans
      (mul_le_mul_of_nonneg_right (hD q.1 j q.2.2 x) (norm_nonneg _))
  let f : Fin 4 → 𝓢'(CoulombASD.Base,W) := fun i =>
    fourierMultiplierCLM W (nativeFrozenResolventSymbol A) (u i) -
      nativeBesselLaplacianFactor • fourierMultiplierCLM W (nativeFrozenResolventSymbol A)
        (actualFrozenCoulombCoefficientTranspose (actualCoulombDirections A) sigma g i)
  have hf (i : Fin 4) : MemSobolev 1 2 (f i) :=
    (actualCoulombLowFrequency_gain A (u i) (hu i)).sub
      ((actualFrozenCoulombTranspose_resolvent_memSobolev A (actualCoulombDirections A)
        sigma g hg i).smul nativeBesselLaplacianFactor)
  let ub : Fin 4 → H^{0}(CoulombASD.Base,W) := fun i => (hu i).toBesselPotentialSpace
  let fb : Fin 4 → H^{1}(CoulombASD.Base,W) := fun i => (hf i).toBesselPotentialSpace
  have hequation (i : Fin 4) : (ub i).toDistr =
      (∑ j : Fin 4, ∑ q : ActualCoulombDefectIndex,
        fourierMultiplierCLM W (actualCoulombKernel A sigma i j q)
          (smulLeftCLM W (actualCoulombEpsilon eps i j q) (ub j).toDistr)) + (fb i).toDistr := by
    change u i = _ + f i
    exact actualCoulombWeakSystem_resolvent_identity A sigma hsigma eps u g hweak i
  obtain ⟨v,hv⟩ := nativeBesselMatrixPerturbation_regularizes b
    (actualCoulombKernel A sigma) (actualCoulombEpsilon eps)
    (actualCoulombKernel_temperate A sigma)
    (fun i j q => (hc q.1 j q.2.2).hasTemperateGrowth (heps q.1 j q.2.2))
    (actualCoulombKernelBound A) C (actualCoulombKernelBound_nonneg A) hC
    (actualCoulombKernel_norm_le A sigma hsigma) (fun i j q x => hamp q.1 j q.2.2 x)
    B hB hgrad hsmall₀ hsmall₁ fb ub hequation
  intro i
  have h := (v i).memSobolev_toDistr
  rw [hv i] at h
  exact h

#print axioms actualCoulombWeakSystem_resolvent_identity
#print axioms actualVariableCoulombWeakSystem_gain_one
end KnotHolonomy.ContractRevision20261029.ActualVariableCoulombWeakGain
end
