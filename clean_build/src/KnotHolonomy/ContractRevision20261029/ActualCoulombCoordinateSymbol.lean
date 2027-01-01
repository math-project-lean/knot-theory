import KnotHolonomy.ContractRevision20261029.ActualCoulombPerturbationKernel

/-! The literal original signed Coulomb/selfdual principal symbol in
the actual frozen directions and in the original coordinate directions.
This is an identity for arbitrary distributions; no regularity of their
individual derivatives is assumed. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
open Function MeasureTheory TemperedDistribution LineDeriv
open scoped Topology SchwartzMap LineDeriv BigOperators Matrix

namespace KnotHolonomy.ContractRevision20261029.ActualCoulombCoordinateSymbol
open KnotHolonomy.ContractRevision20261029.ActualFrozenCoulombWeakGain
open KnotHolonomy.ContractRevision20261029.ActualCoulombPerturbationKernel
open KnotHolonomy.Dots.Development.SingularAnalysis

def actualCoulombRealCoefficient (sigma : ℝ) (r j k : Fin 4) : ℝ :=
  ![!![-1,0,0,0; 0,1,0,0; 0,0,1,0; 0,0,0,1],
    !![0,-1,0,0; -1,0,0,0; 0,0,0,-sigma; 0,0,sigma,0],
    !![0,0,-1,0; 0,0,0,sigma; -1,0,0,0; 0,-sigma,0,0],
    !![0,0,0,-1; 0,0,-sigma,0; 0,sigma,0,0; -1,0,0,0]] k r j

theorem actualCoulombRealCoefficient_ofReal (sigma : ℝ) (r j k : Fin 4) :
    (actualCoulombRealCoefficient sigma r j k : ℂ) =
      actualCoulombCoefficient (sigma : ℂ) r j k := by
  fin_cases k <;> fin_cases r <;> fin_cases j <;>
    simp [actualCoulombRealCoefficient,actualCoulombCoefficient]

def actualCoulombCoordinateCoefficient
    (A : CoulombASD.Base ≃L[ℝ] CoulombASD.Base) (sigma : ℝ)
    (r j d : Fin 4) : ℝ :=
  ∑ k : Fin 4, actualCoulombRealCoefficient sigma r j k * actualCoulombDirections A k d

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]

theorem actualCoulombRows_matrix
    (v : Fin 4 → CoulombASD.Base) (sigma : ℂ)
    (u : Fin 4 → 𝓢'(CoulombASD.Base,W)) (r : Fin 4) :
    actualFrozenCoulombRows v sigma u r =
      ∑ j : Fin 4, ∑ k : Fin 4, actualCoulombCoefficient sigma r j k • ∂_{v k} (u j) := by
  fin_cases r <;> simp [actualFrozenCoulombRows,actualCoulombCoefficient,
    Fin.sum_univ_succ,smul_sub,smul_add] <;> abel

theorem actualDistribution_direction_coordinates
    (v : CoulombASD.Base) (u : 𝓢'(CoulombASD.Base,W)) :
    ∂_{v} u = ∑ d : Fin 4,
      (v d : ℂ) • ∂_{EuclideanSpace.basisFun (Fin 4) ℝ d} u := by
  have hv : ∑ d : Fin 4, v d • EuclideanSpace.basisFun (Fin 4) ℝ d = v := by
    simpa only [EuclideanSpace.basisFun_repr] using
      (EuclideanSpace.basisFun (Fin 4) ℝ).sum_repr v
  conv_lhs => rw [← hv]
  simp only [lineDerivOp_left_sum,lineDerivOp_left_smul,Complex.coe_smul]

/-- Explicit frozen principal coefficients in the original coordinates.
The real orientation sign is retained through complexification. -/
theorem actualCoulombRows_coordinate_matrix
    (A : CoulombASD.Base ≃L[ℝ] CoulombASD.Base) (sigma : ℝ)
    (u : Fin 4 → 𝓢'(CoulombASD.Base,W)) (r : Fin 4) :
    actualFrozenCoulombRows (actualCoulombDirections A) (sigma : ℂ) u r =
      ∑ j : Fin 4, ∑ d : Fin 4,
        (actualCoulombCoordinateCoefficient A sigma r j d : ℂ) •
          ∂_{EuclideanSpace.basisFun (Fin 4) ℝ d} (u j) := by
  have hcoords : actualFrozenCoulombRows (actualCoulombDirections A) (sigma : ℂ) u r =
      ∑ j : Fin 4, ∑ k : Fin 4, actualCoulombCoefficient (sigma : ℂ) r j k •
        (∑ d : Fin 4, (actualCoulombDirections A k d : ℂ) •
          ∂_{EuclideanSpace.basisFun (Fin 4) ℝ d} (u j)) := by
    rw [actualCoulombRows_matrix]
    apply Finset.sum_congr rfl
    intro j hj
    apply Finset.sum_congr rfl
    intro k hk
    rw [actualDistribution_direction_coordinates]
  rw [hcoords]
  simp only [Finset.smul_sum,smul_smul,actualCoulombCoordinateCoefficient,
    Complex.ofReal_sum,Complex.ofReal_mul,Finset.sum_smul,actualCoulombRealCoefficient_ofReal]
  apply Finset.sum_congr rfl
  intro j hj
  exact Finset.sum_comm

#print axioms actualCoulombRealCoefficient_ofReal
#print axioms actualCoulombRows_matrix
#print axioms actualDistribution_direction_coordinates
#print axioms actualCoulombRows_coordinate_matrix
end KnotHolonomy.ContractRevision20261029.ActualCoulombCoordinateSymbol
end
