import KnotHolonomy.Dots.Development.SphereIntegration.GramSchmidtThree

/-! A proved orthonormal spanning coefficient frame for every positive
symmetric three-dimensional bilinear form, without replacing a norm instance. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Function Module
open scoped Matrix

namespace KnotHolonomy.Dots.Development.SphereIntegration

theorem gsThreeRaw_orthogonal (B : LinearMap.BilinForm ℝ R3) (hs : B.IsSymm)
    (hB : B.toQuadraticMap.PosDef) (i j : Fin 3) (hij : i ≠ j) :
    B (gsThreeRaw B i) (gsThreeRaw B j) = 0 := by
  fin_cases i <;> fin_cases j
  · exact (hij rfl).elim
  · exact gsThree_first_second B hB
  · exact gsThree_first_third B hB
  · exact (hs.eq _ _).trans (gsThree_first_second B hB)
  · exact (hij rfl).elim
  · exact gsThree_second_third B hs hB
  · exact (hs.eq _ _).trans (gsThree_first_third B hB)
  · exact (hs.eq _ _).trans (gsThree_second_third B hs hB)
  · exact (hij rfl).elim

/-- Normalization uses exactly the positive length in the actual supplied pairing. -/
def gsThreeNormalized (B : LinearMap.BilinForm ℝ R3) (i : Fin 3) : R3 :=
  (gsThreeLength B i)⁻¹ • gsThreeRaw B i

theorem gsThreeNormalized_inner (B : LinearMap.BilinForm ℝ R3) (hs : B.IsSymm)
    (hB : B.toQuadraticMap.PosDef) (i j : Fin 3) :
    B (gsThreeNormalized B i) (gsThreeNormalized B j) = if i = j then 1 else 0 := by
  simp only [gsThreeNormalized, map_smul, LinearMap.smul_apply, smul_eq_mul]
  by_cases hij : i = j
  · subst j
    rw [ite_eq_left rfl]
    have hn := (gsThreeLength_pos B hB i).ne'
    have he : gsThreeLength B i ^ 2 = B (gsThreeRaw B i) (gsThreeRaw B i) :=
      Real.sq_sqrt (hB _ (gsThreeRaw_ne_zero B i)).le
    rw [← he]
    field_simp
  · rw [ite_eq_right hij, gsThreeRaw_orthogonal B hs hB i j hij, mul_zero, mul_zero]

/-- The actual linear combination map of the constructed normalized vectors. -/
def gsThreeLinear (B : LinearMap.BilinForm ℝ R3) : R3 →ₗ[ℝ] R3 :=
  (Pi.basisFun ℝ (Fin 3)).constr ℝ (gsThreeNormalized B)

theorem gsThreeLinear_apply (B : LinearMap.BilinForm ℝ R3) (x : R3) :
    gsThreeLinear B x = ∑ i : Fin 3, x i • gsThreeNormalized B i := by
  rw [gsThreeLinear, Module.Basis.constr_apply_fintype]
  rfl

/-- The pairing extracts each literal coefficient of the actual linear combination. -/
theorem gsThreeLinear_pairing (B : LinearMap.BilinForm ℝ R3) (hs : B.IsSymm)
    (hB : B.toQuadraticMap.PosDef) (i : Fin 3) (x : R3) :
    B (gsThreeNormalized B i) (gsThreeLinear B x) = x i := by
  rw [gsThreeLinear_apply, map_sum]
  simp only [map_smul, smul_eq_mul, gsThreeNormalized_inner B hs hB]
  simp

theorem gsThreeLinear_injective (B : LinearMap.BilinForm ℝ R3) (hs : B.IsSymm)
    (hB : B.toQuadraticMap.PosDef) : Injective (gsThreeLinear B) := by
  intro x y h
  ext i
  have he := congrArg (fun v => B (gsThreeNormalized B i) v) h
  simpa only [gsThreeLinear_pairing B hs hB] using he

/-- The normalized three-frame is genuinely spanning, by dimension three and
proved injectivity; no spanning certificate is assumed. -/
def gsThreeEquiv (B : LinearMap.BilinForm ℝ R3) (hs : B.IsSymm)
    (hB : B.toQuadraticMap.PosDef) : R3 ≃ₗ[ℝ] R3 :=
  LinearMap.linearEquivOfInjective (gsThreeLinear B) (gsThreeLinear_injective B hs hB) rfl

theorem gsThreeLinear_surjective (B : LinearMap.BilinForm ℝ R3) (hs : B.IsSymm)
    (hB : B.toQuadraticMap.PosDef) : Surjective (gsThreeLinear B) :=
  (gsThreeEquiv B hs hB).surjective

/-- The supplied positive form becomes the exact Euclidean coefficient sum
under the constructed frame; the source's existing norm has not been relabeled. -/
theorem gsThreeLinear_inner (B : LinearMap.BilinForm ℝ R3) (hs : B.IsSymm)
    (hB : B.toQuadraticMap.PosDef) (x y : R3) :
    B (gsThreeLinear B x) (gsThreeLinear B y) = ∑ i : Fin 3, x i * y i := by
  rw [gsThreeLinear_apply B x, map_sum]
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, LinearMap.sum_apply, gsThreeLinear_pairing B hs hB]

end KnotHolonomy.Dots.Development.SphereIntegration
