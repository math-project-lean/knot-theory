import DenseFredholm
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.LinearAlgebra.Dimension.Constructions

/-! Fredholm behavior of the actual Hilbert direct sum of two operators. -/

noncomputable section

namespace Knot036.Excision

open Set Function Topology ContinuousLinearMap

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 900000

variable {X Y Z U : Type*}
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z]
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]

def block (A : X →L[ℝ] Y) (B : Z →L[ℝ] U) :
    WithLp 2 (X × Z) →L[ℝ] WithLp 2 (Y × U) :=
  ((WithLp.prodContinuousLinearEquiv 2 ℝ Y U).symm :
    (Y × U) →L[ℝ] WithLp 2 (Y × U)).comp
      ((A.prodMap B).comp (WithLp.prodContinuousLinearEquiv 2 ℝ X Z :
        WithLp 2 (X × Z) →L[ℝ] (X × Z)))

theorem block_apply (A : X →L[ℝ] Y) (B : Z →L[ℝ] U) (x : WithLp 2 (X × Z)) :
    block A B x = WithLp.toLp 2 (A x.ofLp.1, B x.ofLp.2) :=
  rfl

private theorem ker_coordinates (A : X →L[ℝ] Y) (B : Z →L[ℝ] U) (x : WithLp 2 (X × Z)) :
    x ∈ (block A B).ker ↔ x.ofLp.1 ∈ A.ker ∧ x.ofLp.2 ∈ B.ker := by
  change block A B x = 0 ↔ A x.ofLp.1 = 0 ∧ B x.ofLp.2 = 0
  rw [block_apply]
  constructor
  · intro h
    have he := congrArg (fun y : WithLp 2 (Y × U) => y.ofLp) h
    exact ⟨congrArg Prod.fst he, congrArg Prod.snd he⟩
  · rintro ⟨ha, hb⟩
    rw [ha, hb] <;> rfl

private theorem range_coordinates (A : X →L[ℝ] Y) (B : Z →L[ℝ] U)
    (y : WithLp 2 (Y × U)) :
    y ∈ (block A B).range ↔ y.ofLp.1 ∈ A.range ∧ y.ofLp.2 ∈ B.range := by
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨⟨x.ofLp.1, rfl⟩, ⟨x.ofLp.2, rfl⟩⟩
  · rintro ⟨⟨x, hx⟩, ⟨z, hz⟩⟩
    refine ⟨WithLp.toLp 2 (x, z), ?_⟩
    change block A B (WithLp.toLp 2 (x, z)) = y
    rw [block_apply]
    change WithLp.toLp 2 (A x, B z) = y
    rw [show A x = y.ofLp.1 from hx, show B z = y.ofLp.2 from hz]

private def ker_equiv (A : X →L[ℝ] Y) (B : Z →L[ℝ] U) :
    (block A B).ker ≃ₗ[ℝ] A.ker × B.ker where
  toFun x :=
    ⟨⟨x.val.ofLp.1, ((ker_coordinates A B x.val).mp x.property).1⟩,
      ⟨x.val.ofLp.2, ((ker_coordinates A B x.val).mp x.property).2⟩⟩
  invFun x := ⟨WithLp.toLp 2 (x.1.val, x.2.val),
    (ker_coordinates A B _).mpr ⟨x.1.property, x.2.property⟩⟩
  left_inv x := rfl
  right_inv x := by cases x; rfl
  map_add' x y := by apply Prod.ext <;> apply Subtype.ext <;> rfl
  map_smul' c x := by apply Prod.ext <;> apply Subtype.ext <;> rfl

private def coker_equiv (A : X →L[ℝ] Y) (B : Z →L[ℝ] U) :
    (WithLp 2 (Y × U) ⧸ (block A B).range) ≃ₗ[ℝ] (Y ⧸ A.range) × (U ⧸ B.range) := by
  let q : WithLp 2 (Y × U) →ₗ[ℝ] (Y ⧸ A.range) × (U ⧸ B.range) :=
    (A.range.mkQ.prodMap B.range.mkQ).comp (WithLp.linearEquiv 2 ℝ (Y × U)).toLinearMap
  have hker : q.ker = (block A B).range := by
    ext y
    rw [LinearMap.mem_ker, range_coordinates A B y]
    change (A.range.mkQ y.ofLp.1, B.range.mkQ y.ofLp.2) = (0, 0) ↔ _
    simp only [Prod.mk.injEq, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  have hsurj : Surjective q := by
    rintro ⟨y, u⟩
    obtain ⟨y', rfl⟩ := A.range.mkQ_surjective y
    obtain ⟨u', rfl⟩ := B.range.mkQ_surjective u
    exact ⟨WithLp.toLp 2 (y', u'), rfl⟩
  exact (Submodule.quotEquivOfEq _ _ hker.symm).trans (q.quotKerEquivOfSurjective hsurj)

private theorem closed_range_block_iff (A : X →L[ℝ] Y) (B : Z →L[ℝ] U) :
    IsClosed (Set.range (block A B)) ↔ IsClosed (Set.range A) ∧ IsClosed (Set.range B) := by
  let e := WithLp.prodContinuousLinearEquiv 2 ℝ Y U
  constructor
  · intro h
    have hEq : e.symm ⁻¹' Set.range (block A B) = Set.range A ×ˢ Set.range B :=
      Set.ext fun y => range_coordinates A B (e.symm y)
    have hProd : IsClosed (Set.range A ×ˢ Set.range B) := hEq ▸ h.preimage e.symm.continuous
    have hLeftEq : (fun y : Y => (y, (0 : U))) ⁻¹' (Set.range A ×ˢ Set.range B) = Set.range A := by
      ext y
      exact ⟨fun h => h.1, fun h => ⟨h, ⟨0, B.map_zero⟩⟩⟩
    have hRightEq : (fun u : U => ((0 : Y), u)) ⁻¹' (Set.range A ×ˢ Set.range B) = Set.range B := by
      ext u
      exact ⟨fun h => h.2, fun h => ⟨⟨0, A.map_zero⟩, h⟩⟩
    refine ⟨?_, ?_⟩
    · rw [← hLeftEq]
      exact hProd.preimage (continuous_id.prodMk continuous_const)
    · rw [← hRightEq]
      exact hProd.preimage (continuous_const.prodMk continuous_id)
  · rintro ⟨ha, hb⟩
    have hEq : Set.range (block A B) = e ⁻¹' (Set.range A ×ˢ Set.range B) :=
      Set.ext fun y => range_coordinates A B y
    rw [hEq]
    exact (ha.prod hb).preimage e.continuous

private theorem fredholm_of_finite {M N : Type*}
    [NormedAddCommGroup M] [InnerProductSpace ℝ M] [CompleteSpace M]
    [NormedAddCommGroup N] [InnerProductSpace ℝ N] [CompleteSpace N]
    (T : M →L[ℝ] N) (hclosed : IsClosed (Set.range T))
    (hker : FiniteDimensional ℝ T.ker) (hcoker : FiniteDimensional ℝ (N ⧸ T.range)) :
    T.IsFredholm := by
  letI : CompleteSpace T.range := hclosed.completeSpace_coe
  letI : CompleteSpace T.ker := T.isClosed_ker.completeSpace_coe
  refine ⟨?_, hclosed, hker, hcoker, T.ker.isTopCompl_orthogonal.closedComplemented⟩
  change IsQuotientMap T.rangeRestrict
  have hsurj : Surjective T.rangeRestrict := T.toLinearMap.surjective_rangeRestrict
  exact (T.rangeRestrict.isOpenMap hsurj).isQuotientMap T.rangeRestrict.continuous hsurj

theorem block_fredholm (A : X →L[ℝ] Y) (B : Z →L[ℝ] U)
    (ha : A.IsFredholm) (hb : B.IsFredholm) :
    (block A B).IsFredholm ∧
      (block A B).toLinearMap.index = A.toLinearMap.index + B.toLinearMap.index := by
  letI : FiniteDimensional ℝ A.ker := ha.finite_ker
  letI : FiniteDimensional ℝ B.ker := hb.finite_ker
  letI : FiniteDimensional ℝ (Y ⧸ A.range) := ha.finite_coker
  letI : FiniteDimensional ℝ (U ⧸ B.range) := hb.finite_coker
  let k := ker_equiv A B
  let q := coker_equiv A B
  have hk : FiniteDimensional ℝ (block A B).ker := FiniteDimensional.of_injective k.toLinearMap k.injective
  have hq : FiniteDimensional ℝ (WithLp 2 (Y × U) ⧸ (block A B).range) :=
    FiniteDimensional.of_injective q.toLinearMap q.injective
  have hClosed := (closed_range_block_iff A B).mpr ⟨ha.isClosed_range, hb.isClosed_range⟩
  refine ⟨fredholm_of_finite (block A B) hClosed hk hq, ?_⟩
  simp only [LinearMap.index_eq_finrank_sub, k.finrank_eq, q.finrank_eq,
    Module.finrank_prod, Nat.cast_add]
  ring

private theorem finite_factors {M N P : Type*} [AddCommGroup M] [Module ℝ M]
    [AddCommGroup N] [Module ℝ N] [AddCommGroup P] [Module ℝ P]
    [FiniteDimensional ℝ M] (e : M ≃ₗ[ℝ] N × P) :
    FiniteDimensional ℝ N ∧ FiniteDimensional ℝ P := by
  letI : FiniteDimensional ℝ (N × P) := FiniteDimensional.of_injective e.symm.toLinearMap e.symm.injective
  exact ⟨FiniteDimensional.of_surjective (LinearMap.fst ℝ N P) (fun n => ⟨(n, 0), rfl⟩),
    FiniteDimensional.of_surjective (LinearMap.snd ℝ N P) (fun p => ⟨(0, p), rfl⟩)⟩

theorem block_left (A : X →L[ℝ] Y) (B : Z →L[ℝ] U) (h : (block A B).IsFredholm) :
    A.IsFredholm ∧ B.IsFredholm := by
  letI : FiniteDimensional ℝ (block A B).ker := h.finite_ker
  letI : FiniteDimensional ℝ (WithLp 2 (Y × U) ⧸ (block A B).range) := h.finite_coker
  obtain ⟨hka, hkb⟩ := finite_factors (ker_equiv A B)
  obtain ⟨hqa, hqb⟩ := finite_factors (coker_equiv A B)
  obtain ⟨ha, hb⟩ := (closed_range_block_iff A B).mp h.isClosed_range
  exact ⟨fredholm_of_finite A ha hka hqa, fredholm_of_finite B hb hkb hqb⟩

#print axioms block
#print axioms block_apply
#print axioms block_fredholm
#print axioms block_left

end Knot036.Excision
end
