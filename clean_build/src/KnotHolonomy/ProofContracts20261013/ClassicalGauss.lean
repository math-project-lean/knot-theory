import KnotHolonomy.Handoff20261011.IntegralHurewiczSphereLocalOrientation

/-! Exact, unproved task 03.02 propositions. The entries below are actual singular
homology pushforwards, not prescribed entries of a written Seifert matrix. -/
noncomputable section
set_option autoImplicit false
namespace KnotHolonomy.ProofContracts20261013.Classical
open KnotHolonomy.Handoff20261011

/-- Integer coordinates of the four original positive-push-off Gauss maps. -/
def actualGaussMatrixZ (m : ℕ) (hm : 0 < m) : Matrix (Fin 2) (Fin 2) ℤ :=
  IntegralHurewiczSphereLocalOrientation.actualGauss2EquatorCoordinateZ m hm

/-- Literal 022 Gauss10 target, with its original physical factory binder. -/
def ActualGauss10Goal : Prop :=
  ∀ (m : ℕ) (hm : 0 < m), 2 ≤ m → actualGaussMatrixZ m hm 1 0 = -1

/-- All four actual values in the unchanged Fin.rev physical basis. -/
def ActualGaussFourGoal : Prop :=
  ∀ (m : ℕ) (hm : 0 < m), 2 ≤ m →
    actualGaussMatrixZ m hm 0 0 = -(m : ℤ) ∧
    actualGaussMatrixZ m hm 0 1 = 0 ∧
    actualGaussMatrixZ m hm 1 0 = -1 ∧
    actualGaussMatrixZ m hm 1 1 = -(m : ℤ)

end KnotHolonomy.ProofContracts20261013.Classical
