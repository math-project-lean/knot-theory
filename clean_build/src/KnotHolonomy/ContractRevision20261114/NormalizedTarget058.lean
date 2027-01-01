import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
A NEW separate exterior-half target. The norm is CONSTRUCTED by pullback through
an explicit invertible linear map, not assumed as an expected-U interface.
The generic restriction applies to an actual linear two-tensor submodule.
The concrete local full16 genuine SD carrier below is also explicitly built.

This unit is NOT a new Raw, a native field/core-completion theorem, a heat
operator, or FullContract. Source prepared without compiler execution; actual
Lean validation requires the parent's separately granted compiler slot.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

open scoped InnerProductSpace BigOperators

namespace KnotHolonomy.ContractRevision20261114.NormalizedTarget058

universe u v

/-- The original scalar/full-ordered-tensor product, with its genuine L2 norm. -/
abbrev OrderedTarget (A : Type u) (F : Type v) := WithLp 2 (A × F)

/-- A separate type synonym: its norm below is NOT the ordinary product norm. -/
def ExteriorTarget (A : Type u) (F : Type v) := A × F

instance exteriorAddCommGroup (A : Type u) (F : Type v)
    [AddCommGroup A] [AddCommGroup F] : AddCommGroup (ExteriorTarget A F) :=
  inferInstanceAs (AddCommGroup (A × F))

instance exteriorModule (A : Type u) (F : Type v)
    [AddCommGroup A] [Module ℝ A] [AddCommGroup F] [Module ℝ F] :
    Module ℝ (ExteriorTarget A F) :=
  inferInstanceAs (Module ℝ (A × F))

section Algebra
variable (A : Type u) (F : Type v)
  [AddCommGroup A] [Module ℝ A] [AddCommGroup F] [Module ℝ F]

/-- The explicit inverse normalization, before any metric is installed. -/
def exteriorToOrdered : ExteriorTarget A F ≃ₗ[ℝ] OrderedTarget A F where
  toFun p := WithLp.toLp 2 (-p.1, (Real.sqrt 2)⁻¹ • p.2)
  invFun p := (-(WithLp.ofLp p).1, Real.sqrt 2 • (WithLp.ofLp p).2)
  left_inv p := by
    have hs : Real.sqrt (2 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    apply Prod.ext
    · change -(-p.1) = p.1
      exact neg_neg _
    · change Real.sqrt 2 • ((Real.sqrt 2)⁻¹ • p.2) = p.2
      rw [smul_smul, mul_inv_cancel₀ hs, one_smul]
  right_inv p := by
    have hs : Real.sqrt (2 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    apply WithLp.ofLp_injective 2
    apply Prod.ext
    · change -(-(WithLp.ofLp p).1) = (WithLp.ofLp p).1
      exact neg_neg _
    · change (Real.sqrt 2)⁻¹ • (Real.sqrt 2 • (WithLp.ofLp p).2) =
        (WithLp.ofLp p).2
      rw [smul_smul, inv_mul_cancel₀ hs, one_smul]
  map_add' p q := by
    apply WithLp.ofLp_injective 2
    apply Prod.ext
    · change -(p.1 + q.1) = -p.1 + -q.1
      exact neg_add _ _
    · change (Real.sqrt 2)⁻¹ • (p.2 + q.2) =
        (Real.sqrt 2)⁻¹ • p.2 + (Real.sqrt 2)⁻¹ • q.2
      exact smul_add _ _ _
  map_smul' c p := by
    apply WithLp.ofLp_injective 2
    apply Prod.ext
    · change -(c • p.1) = c • (-p.1)
      exact (smul_neg c p.1).symm
    · change (Real.sqrt 2)⁻¹ • (c • p.2) = c • ((Real.sqrt 2)⁻¹ • p.2)
      simp only [smul_smul, mul_comm]

@[simp] theorem exteriorToOrdered_apply (p : ExteriorTarget A F) :
    exteriorToOrdered A F p = WithLp.toLp 2 (-p.1, (Real.sqrt 2)⁻¹ • p.2) := rfl

@[simp] theorem exteriorToOrdered_symm_apply (p : OrderedTarget A F) :
    (exteriorToOrdered A F).symm p =
      (-(WithLp.ofLp p).1, Real.sqrt 2 • (WithLp.ofLp p).2) := rfl
end Algebra

section Metric
variable (A : Type u) (F : Type v)
  [NormedAddCommGroup A] [InnerProductSpace ℝ A]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- Pull back the ACTUAL ordered norm by the displayed inverse normalization. -/
instance exteriorNormedAddCommGroup : NormedAddCommGroup (ExteriorTarget A F) :=
  NormedAddCommGroup.induced (ExteriorTarget A F) (OrderedTarget A F)
    (exteriorToOrdered A F) (exteriorToOrdered A F).injective

instance exteriorNormedSpace : NormedSpace ℝ (ExteriorTarget A F) :=
  NormedSpace.induced ℝ (ExteriorTarget A F) (OrderedTarget A F)
    (exteriorToOrdered A F)

/-- The new inner product is the induced one, not a changed instance on the old target. -/
instance exteriorInnerProductSpace : InnerProductSpace ℝ (ExteriorTarget A F) :=
  InnerProductSpace.induced (exteriorToOrdered A F).toLinearMap

/-- The explicit U is onto and norm-preserving for the CONSTRUCTED two metrics. -/
def normalization : OrderedTarget A F ≃ₗᵢ[ℝ] ExteriorTarget A F where
  __ := (exteriorToOrdered A F).symm
  norm_map' p := by
    change ‖exteriorToOrdered A F ((exteriorToOrdered A F).symm p)‖ = ‖p‖
    rw [LinearEquiv.apply_symm_apply]

@[simp] theorem normalization_apply (p : OrderedTarget A F) :
    normalization A F p =
      (-(WithLp.ofLp p).1, Real.sqrt 2 • (WithLp.ofLp p).2) := rfl

@[simp] theorem normalization_symm_apply (p : ExteriorTarget A F) :
    (normalization A F).symm p =
      WithLp.toLp 2 (-p.1, (Real.sqrt 2)⁻¹ • p.2) := rfl

/-- This is a continuous linear equivalence, not just two algebraic inverse maps. -/
def normalizationCLE : OrderedTarget A F ≃L[ℝ] ExteriorTarget A F :=
  (normalization A F).toContinuousLinearEquiv

/-- Explicit original product norm, using the existing L2 product theorem. -/
theorem ordered_norm_sq (p : OrderedTarget A F) :
    ‖p‖ ^ 2 = ‖(WithLp.ofLp p).1‖ ^ 2 + ‖(WithLp.ofLp p).2‖ ^ 2 :=
  WithLp.prod_norm_sq_eq_of_L2 p

/-- The new norm really is scalar plus ONE HALF the original ordered two-tensor norm. -/
theorem exterior_norm_sq (p : ExteriorTarget A F) :
    ‖p‖ ^ 2 = ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 / 2 := by
  change ‖WithLp.toLp 2 (-p.1, (Real.sqrt 2)⁻¹ • p.2)‖ ^ 2 = _
  rw [WithLp.prod_norm_sq_eq_of_L2]
  change ‖-p.1‖ ^ 2 + ‖(Real.sqrt 2)⁻¹ • p.2‖ ^ 2 = _
  have hi : 0 ≤ (Real.sqrt (2 : ℝ))⁻¹ := inv_nonneg.mpr (Real.sqrt_nonneg 2)
  rw [norm_neg, norm_smul, Real.norm_eq_abs, abs_of_nonneg hi, mul_pow,
    inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  ring

/-- The separately constructed metric also has the independent exterior-half INNER formula. -/
theorem exterior_inner (p q : ExteriorTarget A F) :
    inner ℝ p q = inner ℝ p.1 q.1 + inner ℝ p.2 q.2 / 2 := by
  change inner ℝ (WithLp.toLp 2 (-p.1, (Real.sqrt 2)⁻¹ • p.2))
      (WithLp.toLp 2 (-q.1, (Real.sqrt 2)⁻¹ • q.2)) = _
  rw [WithLp.prod_inner_apply]
  change inner ℝ (-p.1) (-q.1) +
      inner ℝ ((Real.sqrt 2)⁻¹ • p.2) ((Real.sqrt 2)⁻¹ • q.2) = _
  rw [inner_neg_neg, real_inner_smul_left, real_inner_smul_right]
  have h : (Real.sqrt (2 : ℝ))⁻¹ * (Real.sqrt 2)⁻¹ = (1 / 2 : ℝ) := by
    rw [← mul_inv, ← pow_two, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  rw [← mul_assoc, h]
  ring

/-- Actual norm equation of U, without an assumed energy-preservation field. -/
theorem normalization_energy (p : OrderedTarget A F) :
    ‖(normalization A F p).1‖ ^ 2 +
        ‖(normalization A F p).2‖ ^ 2 / 2 =
      ‖(WithLp.ofLp p).1‖ ^ 2 + ‖(WithLp.ofLp p).2‖ ^ 2 := by
  rw [← exterior_norm_sq, (normalization A F).norm_map, ordered_norm_sq]

/-- The same isometry applies to differences, hence to every core Cauchy sequence. -/
theorem normalization_difference_norm (p q : OrderedTarget A F) :
    ‖normalization A F p - normalization A F q‖ = ‖p - q‖ := by
  rw [← map_sub, (normalization A F).norm_map]

/-- A structural genuine two-form submodule, inside the original ordered product. -/
def orderedGenuine (K : Submodule ℝ F) : Submodule ℝ (OrderedTarget A F) where
  carrier := {p | (WithLp.ofLp p).2 ∈ K}
  zero_mem' := by change (0 : F) ∈ K; exact K.zero_mem
  add_mem' := by
    intro p q hp hq
    change (WithLp.ofLp p).2 + (WithLp.ofLp q).2 ∈ K
    exact K.add_mem hp hq
  smul_mem' := by
    intro c p hp
    change c • (WithLp.ofLp p).2 ∈ K
    exact K.smul_mem c hp

/-- SAME condition in the new exterior-half target; no new SD subspace is chosen. -/
def exteriorGenuine (K : Submodule ℝ F) : Submodule ℝ (ExteriorTarget A F) where
  carrier := {p | p.2 ∈ K}
  zero_mem' := by change (0 : F) ∈ K; exact K.zero_mem
  add_mem' := by intro p q hp hq; exact K.add_mem hp hq
  smul_mem' := by intro c p hp; exact K.smul_mem c hp

theorem normalization_genuine_mem (K : Submodule ℝ F)
    (p : OrderedTarget A F) (hp : p ∈ orderedGenuine A F K) :
    normalization A F p ∈ exteriorGenuine A F K := by
  change Real.sqrt 2 • (WithLp.ofLp p).2 ∈ K
  exact K.smul_mem _ hp

theorem denormalization_genuine_mem (K : Submodule ℝ F)
    (p : ExteriorTarget A F) (hp : p ∈ exteriorGenuine A F K) :
    (normalization A F).symm p ∈ orderedGenuine A F K := by
  change (Real.sqrt 2)⁻¹ • p.2 ∈ K
  exact K.smul_mem _ hp

/-- Actual inverse linear isometry on SAME genuine carriers, not an ambient-only result. -/
def normalizationGenuine (K : Submodule ℝ F) :
    orderedGenuine A F K ≃ₗᵢ[ℝ] exteriorGenuine A F K where
  toFun p := ⟨normalization A F p.val, normalization_genuine_mem A F K p.val p.property⟩
  invFun p := ⟨(normalization A F).symm p.val,
    denormalization_genuine_mem A F K p.val p.property⟩
  left_inv p := Subtype.ext ((normalization A F).symm_apply_apply p.val)
  right_inv p := Subtype.ext ((normalization A F).apply_symm_apply p.val)
  map_add' p q := Subtype.ext ((normalization A F).map_add p.val q.val)
  map_smul' c p := Subtype.ext ((normalization A F).map_smul c p.val)
  norm_map' p := (normalization A F).norm_map p.val
end Metric

section Full16
variable (C : Type*) [Fintype C]

/-- Every ordered tangent pair and every orthonormal colour coordinate is retained. -/
abbrev Tensor16 := EuclideanSpace ℝ ((Fin 4 × Fin 4) × C)
abbrev ScalarColour := EuclideanSpace ℝ C

/-- Literal positive-frame alternation plus the three positive self-dual equations.
This is a concrete genuine SD submodule, not a supplied expected-normalization predicate. -/
def selfDual16 : Submodule ℝ (Tensor16 C) where
  carrier := fun T =>
    (∀ i j c, T ((i,j),c) = -T ((j,i),c)) ∧
    (∀ c, T ((0,1),c) = T ((2,3),c)) ∧
    (∀ c, T ((0,2),c) = T ((3,1),c)) ∧
    (∀ c, T ((0,3),c) = T ((1,2),c))
  zero_mem' := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro i j c; simp
    · intro c; rfl
    · intro c; rfl
    · intro c; rfl
  add_mem' := by
    intro T U hT hU
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro i j c
      change T ((i,j),c) + U ((i,j),c) = -(T ((j,i),c) + U ((j,i),c))
      rw [hT.1 i j c, hU.1 i j c]
      ring
    · intro c
      change T ((0,1),c) + U ((0,1),c) = T ((2,3),c) + U ((2,3),c)
      rw [hT.2.1 c, hU.2.1 c]
    · intro c
      change T ((0,2),c) + U ((0,2),c) = T ((3,1),c) + U ((3,1),c)
      rw [hT.2.2.1 c, hU.2.2.1 c]
    · intro c
      change T ((0,3),c) + U ((0,3),c) = T ((1,2),c) + U ((1,2),c)
      rw [hT.2.2.2 c, hU.2.2.2 c]
  smul_mem' := by
    intro a T hT
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro i j c
      change a * T ((i,j),c) = -(a * T ((j,i),c))
      rw [hT.1 i j c]
      ring
    · intro c
      change a * T ((0,1),c) = a * T ((2,3),c)
      rw [hT.2.1 c]
    · intro c
      change a * T ((0,2),c) = a * T ((3,1),c)
      rw [hT.2.2.1 c]
    · intro c
      change a * T ((0,3),c) = a * T ((1,2),c)
      rw [hT.2.2.2 c]

/-- Actual full16 Hilbert norm, not the operator norm of a multilinear map. -/
theorem tensor16_norm_sq (T : Tensor16 C) :
    ‖T‖ ^ 2 = ∑ i : Fin 4, ∑ j : Fin 4, ∑ c : C, (T ((i,j),c)) ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  simp only [Fintype.sum_prod_type]

/-- Concrete local-fibre restriction of U to the SAME full16 SD equations. -/
def normalizationSelfDual16 :
    orderedGenuine (ScalarColour C) (Tensor16 C) (selfDual16 C) ≃ₗᵢ[ℝ]
      exteriorGenuine (ScalarColour C) (Tensor16 C) (selfDual16 C) :=
  normalizationGenuine (ScalarColour C) (Tensor16 C) (selfDual16 C)

/-- The actual local energy statement on the concrete genuine full16 carrier. -/
theorem normalizationSelfDual16_energy
    (p : orderedGenuine (ScalarColour C) (Tensor16 C) (selfDual16 C)) :
    ‖((normalizationSelfDual16 C p).val).1‖ ^ 2 +
      ‖((normalizationSelfDual16 C p).val).2‖ ^ 2 / 2 =
        ‖(WithLp.ofLp p.val).1‖ ^ 2 + ‖(WithLp.ofLp p.val).2‖ ^ 2 :=
  normalization_energy (ScalarColour C) (Tensor16 C) p.val
end Full16

end KnotHolonomy.ContractRevision20261114.NormalizedTarget058
