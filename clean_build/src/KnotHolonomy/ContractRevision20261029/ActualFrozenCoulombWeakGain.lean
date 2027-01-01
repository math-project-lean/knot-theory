import KnotHolonomy.ContractRevision20261020.NativeFrozenEllipticResolvent
import KnotHolonomy.Dots.Development.SingularAnalysis.CoulombASDSymbol

/-! The four Coulomb/selfdual rows gain H1 from their SAME H0 distribution
and H0 full source. The individual derivatives are never assumed to be
functions. The exact frozen inverse retains the low-frequency value term.

This supplies a local analytic ingredient for the maximal-domain bridge.
Its actual normal-coordinate weak equation, principal-coefficient freezing
and cutoff source must still be supplied before applying it to that field. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Function MeasureTheory TemperedDistribution FourierTransform LineDeriv
open scoped Topology BesselPotentialSpace SchwartzMap LineDeriv BigOperators Matrix

namespace KnotHolonomy.ContractRevision20261029.ActualFrozenCoulombWeakGain
open KnotHolonomy.ContractRevision20261020.NativeFourierRegularity
open KnotHolonomy.Dots.Development.SingularAnalysis

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]

/-- The literal oriented four rows: scalar divergence and the three
selfdual pairs (01+23), (02+31), (03+12). -/
def actualFrozenCoulombRows (v : Fin 4 → CoulombASD.Base) (sigma : ℂ)
    (u : Fin 4 → 𝓢'(CoulombASD.Base,W)) : Fin 4 → 𝓢'(CoulombASD.Base,W) :=
  ![- ∂_{v 0} (u 0) - ∂_{v 1} (u 1) - ∂_{v 2} (u 2) - ∂_{v 3} (u 3),
    ∂_{v 0} (u 1) - ∂_{v 1} (u 0) + sigma • (∂_{v 2} (u 3) - ∂_{v 3} (u 2)),
    ∂_{v 0} (u 2) - ∂_{v 2} (u 0) + sigma • (∂_{v 3} (u 1) - ∂_{v 1} (u 3)),
    ∂_{v 0} (u 3) - ∂_{v 3} (u 0) + sigma • (∂_{v 1} (u 2) - ∂_{v 2} (u 1))]

/-- In positive orientation these are exactly the original retained
Coulomb/selfdual principal-symbol matrices, applied to the distributions. -/
theorem actualFrozenCoulombRows_original_symbol (v : Fin 4 → CoulombASD.Base)
    (u : Fin 4 → 𝓢'(CoulombASD.Base,W)) (r : Fin 4) :
    actualFrozenCoulombRows v 1 u r =
      ∑ i : Fin 4, ∑ j : Fin 4,
        CoulombASD.symbolMatrix (EuclideanSpace.basisFun (Fin 4) ℝ i) r j • ∂_{v i} (u j) := by
  fin_cases r <;>
    simp [actualFrozenCoulombRows,CoulombASD.symbolMatrix,Fin.sum_univ_succ,
      EuclideanSpace.basisFun_apply] <;> abel

/-- Coefficient transpose with the same derivative directions. Its
composition with the rows is the frozen Laplacian, including all colours. -/
def actualFrozenCoulombCoefficientTranspose (v : Fin 4 → CoulombASD.Base) (sigma : ℂ)
    (g : Fin 4 → 𝓢'(CoulombASD.Base,W)) : Fin 4 → 𝓢'(CoulombASD.Base,W) :=
  ![- ∂_{v 0} (g 0) - ∂_{v 1} (g 1) - ∂_{v 2} (g 2) - ∂_{v 3} (g 3),
    - ∂_{v 1} (g 0) + ∂_{v 0} (g 1) + sigma • (∂_{v 3} (g 2) - ∂_{v 2} (g 3)),
    - ∂_{v 2} (g 0) + ∂_{v 0} (g 2) + sigma • (∂_{v 1} (g 3) - ∂_{v 3} (g 1)),
    - ∂_{v 3} (g 0) + ∂_{v 0} (g 3) + sigma • (∂_{v 2} (g 1) - ∂_{v 1} (g 2))]

private theorem actualDistribution_derivatives_commute (m n : CoulombASD.Base)
    (u : 𝓢'(CoulombASD.Base,W)) : ∂_{m} (∂_{n} u) = ∂_{n} (∂_{m} u) := by
  simp_rw [lineDeriv_eq_fourierMultiplierCLM,map_smul]
  rw [fourierMultiplierCLM_fourierMultiplierCLM_apply (by fun_prop) (by fun_prop),
    fourierMultiplierCLM_fourierMultiplierCLM_apply (by fun_prop) (by fun_prop)]
  simp only [mul_comm]

/-- This is an identity of distributions, with no derivative regularity
or smoothness premise on the unknown. -/
theorem actualFrozenCoulomb_transpose_rows
    (v : Fin 4 → CoulombASD.Base) (sigma : ℂ) (hsigma : sigma = 1 ∨ sigma = -1)
    (u : Fin 4 → 𝓢'(CoulombASD.Base,W)) (i : Fin 4) :
    actualFrozenCoulombCoefficientTranspose v sigma (actualFrozenCoulombRows v sigma u) i =
      ∑ j : Fin 4, ∂_{v j} (∂_{v j} (u i)) := by
  rcases hsigma with rfl | rfl <;> fin_cases i <;>
    simp [actualFrozenCoulombRows,actualFrozenCoulombCoefficientTranspose,
      sub_eq_add_neg,lineDerivOp_add,lineDerivOp_neg,Fin.sum_univ_succ,
      actualDistribution_derivatives_commute (v 1) (v 0),
      actualDistribution_derivatives_commute (v 2) (v 0),
      actualDistribution_derivatives_commute (v 3) (v 0),
      actualDistribution_derivatives_commute (v 2) (v 1),
      actualDistribution_derivatives_commute (v 3) (v 1),
      actualDistribution_derivatives_commute (v 3) (v 2)] <;> abel

private theorem actualFrozenResolvent_memSobolev_one
    (A : CoulombASD.Base ≃L[ℝ] CoulombASD.Base)
    (u : 𝓢'(CoulombASD.Base,W)) (hu : MemSobolev 0 2 u) :
    MemSobolev 1 2 (fourierMultiplierCLM W (nativeFrozenResolventSymbol A) u) := by
  let v := nativeBesselInclusion 2 1 (by norm_num)
    (nativeFrozenResolventTwo A hu.toBesselPotentialSpace)
  have h := v.memSobolev_toDistr
  simpa only [v,nativeBesselInclusion_toDistr,nativeFrozenResolventTwo_toDistr,
    MemSobolev.toBesselPotentialSpace] using h

private theorem actualFrozenFirstResolvent_memSobolev_one
    (A : CoulombASD.Base ≃L[ℝ] CoulombASD.Base) (m : CoulombASD.Base)
    (u : 𝓢'(CoulombASD.Base,W)) (hu : MemSobolev 0 2 u) :
    MemSobolev 1 2 (fourierMultiplierCLM W (nativeFrozenResolventSymbol A) (∂_{m} u)) := by
  rw [nativeFrozenResolvent_firstDerivative]
  have h := (nativeFrozenFirstResolventOne A m hu.toBesselPotentialSpace).memSobolev_toDistr
  rw [nativeFrozenFirstResolventOne_toDistr] at h
  exact h.smul _

/-- Applying the frozen inverse to the coefficient transpose of an H0
source gains one order, before imposing any equation on the unknown. -/
theorem actualFrozenCoulombTranspose_resolvent_memSobolev
    (A : CoulombASD.Base ≃L[ℝ] CoulombASD.Base)
    (v : Fin 4 → CoulombASD.Base) (sigma : ℂ)
    (g : Fin 4 → 𝓢'(CoulombASD.Base,W)) (hg : ∀ i, MemSobolev 0 2 (g i))
    (i : Fin 4) :
    MemSobolev 1 2 (fourierMultiplierCLM W (nativeFrozenResolventSymbol A)
      (actualFrozenCoulombCoefficientTranspose v sigma g i)) := by
  have h (j k : Fin 4) := actualFrozenFirstResolvent_memSobolev_one A (v j) (g k) (hg k)
  fin_cases i
  · change MemSobolev 1 2 (fourierMultiplierCLM W (nativeFrozenResolventSymbol A)
      (- ∂_{v 0} (g 0) - ∂_{v 1} (g 1) - ∂_{v 2} (g 2) - ∂_{v 3} (g 3)))
    simp only [map_sub,map_neg]
    exact (((h 0 0).neg.sub (h 1 1)).sub (h 2 2)).sub (h 3 3)
  · change MemSobolev 1 2 (fourierMultiplierCLM W (nativeFrozenResolventSymbol A)
      (- ∂_{v 1} (g 0) + ∂_{v 0} (g 1) + sigma • (∂_{v 3} (g 2) - ∂_{v 2} (g 3))))
    simp only [map_add,map_neg,map_smul,map_sub]
    exact ((h 1 0).neg.add (h 0 1)).add (((h 3 2).sub (h 2 3)).smul sigma)
  · change MemSobolev 1 2 (fourierMultiplierCLM W (nativeFrozenResolventSymbol A)
      (- ∂_{v 2} (g 0) + ∂_{v 0} (g 2) + sigma • (∂_{v 1} (g 3) - ∂_{v 3} (g 1))))
    simp only [map_add,map_neg,map_smul,map_sub]
    exact ((h 2 0).neg.add (h 0 2)).add (((h 1 3).sub (h 3 1)).smul sigma)
  · change MemSobolev 1 2 (fourierMultiplierCLM W (nativeFrozenResolventSymbol A)
      (- ∂_{v 3} (g 0) + ∂_{v 0} (g 3) + sigma • (∂_{v 2} (g 1) - ∂_{v 1} (g 2))))
    simp only [map_add,map_neg,map_smul,map_sub]
    exact ((h 3 0).neg.add (h 0 3)).add (((h 2 1).sub (h 1 2)).smul sigma)

/-- Genuine H0-to-H1 gain for the SAME four-component distribution.
Only its value and its four full Coulomb/selfdual rows have H0 hypotheses.
No individual derivative or H1 membership is assumed. -/
theorem actualFrozenCoulombRows_gain_one
    (A : CoulombASD.Base ≃L[ℝ] CoulombASD.Base) (sigma : ℂ)
    (hsigma : sigma = 1 ∨ sigma = -1)
    (u : Fin 4 → 𝓢'(CoulombASD.Base,W)) (hu : ∀ i, MemSobolev 0 2 (u i))
    (hrows : ∀ i, MemSobolev 0 2
      (actualFrozenCoulombRows (nativeFrozenFrameDirections A (EuclideanSpace.basisFun (Fin 4) ℝ))
        sigma u i)) :
    ∀ i, MemSobolev 1 2 (u i) := by
  intro i
  let v := nativeFrozenFrameDirections A (EuclideanSpace.basisFun (Fin 4) ℝ)
  have hlap : nativeFrozenLaplacian A (EuclideanSpace.basisFun (Fin 4) ℝ) (u i) =
      actualFrozenCoulombCoefficientTranspose v sigma (actualFrozenCoulombRows v sigma u) i :=
    (actualFrozenCoulomb_transpose_rows v sigma hsigma u i).symm
  have hid := nativeFrozenResolvent_inverse A (EuclideanSpace.basisFun (Fin 4) ℝ) (u i)
  rw [hlap,map_sub,map_smul] at hid
  rw [← hid]
  exact (actualFrozenResolvent_memSobolev_one A (u i) (hu i)).sub
    ((actualFrozenCoulombTranspose_resolvent_memSobolev A v sigma
      (actualFrozenCoulombRows v sigma u) hrows i).smul nativeBesselLaplacianFactor)

/-- The supplied source is retained as the exact distributional RHS.
This is a first-order system theorem, not a preexisting weak-derivative
or Sobolev-domain admission premise. -/
theorem actualFrozenCoulombWeakSystem_gain_one
    (A : CoulombASD.Base ≃L[ℝ] CoulombASD.Base) (sigma : ℂ)
    (hsigma : sigma = 1 ∨ sigma = -1)
    (u g : Fin 4 → 𝓢'(CoulombASD.Base,W))
    (hu : ∀ i, MemSobolev 0 2 (u i)) (hg : ∀ i, MemSobolev 0 2 (g i))
    (hweak : actualFrozenCoulombRows
      (nativeFrozenFrameDirections A (EuclideanSpace.basisFun (Fin 4) ℝ)) sigma u = g) :
    ∀ i, MemSobolev 1 2 (u i) := by
  apply actualFrozenCoulombRows_gain_one A sigma hsigma u hu
  simpa only [hweak] using hg

#print axioms actualFrozenCoulombRows_original_symbol
#print axioms actualFrozenCoulomb_transpose_rows
#print axioms actualFrozenCoulombTranspose_resolvent_memSobolev
#print axioms actualFrozenCoulombRows_gain_one
#print axioms actualFrozenCoulombWeakSystem_gain_one
end KnotHolonomy.ContractRevision20261029.ActualFrozenCoulombWeakGain
end
