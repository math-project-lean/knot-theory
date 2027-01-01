import KnotHolonomy.ContractRevision20261020.NativeConstantFrameBianchi

/-! A finite algebraic elimination rule for the literal six-to-sixteen
alternating coefficient table. It keeps large analytic predicates opaque
while checking the sixteen actual zero, positive and negative entries. -/
noncomputable section
set_option autoImplicit false
open scoped Matrix

namespace KnotHolonomy.ContractRevision20261020.NativeFourierRegularity

theorem nativeAlternatingPairFamily_property
    {W : Type*} [AddCommGroup W] [Module ℝ W]
    (u : Fin 6 → W) (R : W → Prop)
    (hzero : R 0) (hpos : ∀ k, R (u k)) (hneg : ∀ k, R (-u k)) (i j : Fin 4) :
    R (nativeAlternatingPairFamily u i j) := by
  fin_cases i <;> fin_cases j <;>
    simp only [nativeAlternatingPairFamily,Matrix.cons_val_zero,Matrix.cons_val_one,
      Matrix.cons_val_succ,Matrix.cons_val_fin_one]
  all_goals first | exact hzero | exact hpos _ | exact hneg _

end KnotHolonomy.ContractRevision20261020.NativeFourierRegularity
