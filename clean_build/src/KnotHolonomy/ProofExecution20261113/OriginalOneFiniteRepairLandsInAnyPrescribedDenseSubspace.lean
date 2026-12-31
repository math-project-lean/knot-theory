import KnotHolonomy.ProofExecution20261113.OriginalOneKernelPairAddsBothCovariantTargetsAtTheSameIndex

noncomputable section

open Function
open scoped InnerProductSpace
open private actual_compact_perturbation from
  KnotHolonomy.ProofExecution20261113.OriginalOneKernelPairAddsBothCovariantTargetsAtTheSameIndex

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000
set_option synthInstance.maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace KnotHolonomy.ProofExecution20261113.OriginalOneFiniteRepairLandsInAnyPrescribedDenseSubspace

universe u v

section Defect

variable {U : Type u} [NormedAddCommGroup U] [InnerProductSpace ℝ U]

/-- Use the compact difference from the identity, with its given sign. -/
private theorem index_zero [CompleteSpace U]
    (H : U →L[ℝ] U)
    (hcompact : IsCompactOperator ((H - ContinuousLinearMap.id ℝ U) : U → U)) :
    H.IsFredholm ∧ H.index = 0 := by
  let I : U →L[ℝ] U := ContinuousLinearMap.id ℝ U
  have hI : I.IsFredholm := ContinuousLinearMap.IsFredholm.id
  have hi : I.index = 0 := by
    change (LinearMap.id : U →ₗ[ℝ] U).index = 0
    exact LinearMap.index_id
  have h := actual_compact_perturbation I (H - I) hI hcompact
  have heq : I + (H - I) = H := by abel
  rw [heq, hi] at h
  exact h

/-- Represent the quotient by an actual subspace. Its dimension is determined
by the kernel even if the operator is neither injective nor surjective. -/
private theorem dimensions [CompleteSpace U]
    (H : U →L[ℝ] U) (hH : H.IsFredholm) (hi : H.index = 0) :
    FiniteDimensional ℝ H.rangeᗮ ∧
    Module.finrank ℝ H.ker = Module.finrank ℝ H.rangeᗮ := by
  let _ := hH.finite_coker
  let _ : CompleteSpace H.range := hH.isClosed_range.isComplete.completeSpace_coe
  let q := H.range.quotientEquivOfIsCompl H.rangeᗮ H.range.isCompl_orthogonal
  have hf : FiniteDimensional ℝ H.rangeᗮ :=
    FiniteDimensional.of_surjective q.toLinearMap q.surjective
  have heq : Module.finrank ℝ H.ker = Module.finrank ℝ (U ⧸ H.range) := by
    change (Module.finrank ℝ H.ker : ℤ) - Module.finrank ℝ (U ⧸ H.range) = 0 at hi
    omega
  exact ⟨hf, heq.trans q.finrank_eq⟩

/-- The zero test for this coordinate uses the closedness of the Fredholm range. -/
private theorem defect_projection [CompleteSpace U]
    (H : U →L[ℝ] U) (hH : H.IsFredholm) :
    ∃ P : U →L[ℝ] H.rangeᗮ, Surjective P ∧ P.ker = H.range := by
  let P : U →L[ℝ] H.rangeᗮ := H.rangeᗮ.orthogonalProjectionOnto
  have hs : Surjective P := by
    intro c
    exact ⟨c.val, H.rangeᗮ.orthogonalProjectionOnto_mem_subspace_eq_self c⟩
  have hk : P.ker = H.range := by
    change H.rangeᗮ.orthogonalProjectionOnto.ker = H.range
    rw [Submodule.ker_orthogonalProjectionOnto, Submodule.orthogonal_orthogonal_eq_closure,
      hH.isClosed_range.submodule_topologicalClosure_eq]
  exact ⟨P, hs, hk⟩

end Defect

section DenseSection

variable {U C : Type u}
  [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup C] [NormedSpace ℝ C] [FiniteDimensional ℝ C]

/-- Only the image in the finite-dimensional target has to be closed. -/
private theorem dense_restriction_surjective
    (P : U →L[ℝ] C) (hs : Surjective P)
    (D : Submodule ℝ U) (hd : Dense (D : Set U)) :
    Surjective (P.comp D.subtypeL) := by
  let T : D →ₗ[ℝ] C := (P.comp D.subtypeL).toLinearMap
  have hd' : DenseRange D.subtypeL := hd.denseRange_val
  have hT : DenseRange T := hs.denseRange.comp hd' P.continuous
  intro c
  have hc := hT c
  change c ∈ closure (T.range : Set C) at hc
  rw [T.range.closed_of_finiteDimensional.closure_eq] at hc
  exact hc

/-- Lift the defect coordinate through the given dense subspace. The algebraic
right inverse is continuous because its source is finite dimensional. -/
private theorem section_inside_dense
    (P : U →L[ℝ] C) (hs : Surjective P)
    (D : Submodule ℝ U) (hd : Dense (D : Set U)) :
    ∃ J : C →L[ℝ] U, J.range ≤ D ∧ ∀ c, P (J c) = c := by
  let T := P.comp D.subtypeL
  have hT : Surjective T := dense_restriction_surjective P hs D hd
  obtain ⟨s, hs'⟩ := T.toLinearMap.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr hT)
  let J : C →L[ℝ] U := D.subtypeL.comp s.toContinuousLinearMap
  refine ⟨J, ?_, ?_⟩
  · rintro _ ⟨c, rfl⟩
    exact (s c).property
  · intro c
    exact LinearMap.congr_fun hs' c

end DenseSection

section Observation

variable {U : Type u} {V : Type v}
  [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The observation distinguishes any two points in the kernel. -/
private theorem injective_on_kernel
    (H : U →L[ℝ] U) (R : U →L[ℝ] V)
    (hsep : ∀ z, H z = 0 → R z = 0 → z = 0) :
    Injective (R.toLinearMap.comp H.ker.subtype) := by
  intro k l h
  have hk : H k.val = 0 := k.property
  have hl : H l.val = 0 := l.property
  have hH : H (k.val - l.val) = 0 := by
    rw [map_sub, hk, hl, sub_zero]
  have hR : R (k.val - l.val) = 0 := by
    rw [map_sub]
    exact sub_eq_zero.mpr h
  exact Subtype.ext (sub_eq_zero.mp (hsep _ hH hR))

/-- Extend the prescribed kernel coordinates to all of V. The projection
takes place in V, onto the range of the restricted observation. -/
private theorem extend_kernel_coordinates
    {C : Type u} [NormedAddCommGroup C] [NormedSpace ℝ C]
    (H : U →L[ℝ] U) [FiniteDimensional ℝ H.ker]
    (R : U →L[ℝ] V)
    (hsep : ∀ z, H z = 0 → R z = 0 → z = 0)
    (e : H.ker ≃ₗ[ℝ] C) :
    ∃ B : V →L[ℝ] C, ∀ k : H.ker, B (R k.val) = e k := by
  let r : H.ker →ₗ[ℝ] V := R.toLinearMap.comp H.ker.subtype
  have hr : Injective r := injective_on_kernel H R hsep
  let i : H.ker ≃ₗ[ℝ] r.range := LinearEquiv.ofInjective r hr
  let L : r.range →ₗ[ℝ] C := e.toLinearMap.comp i.symm.toLinearMap
  let _ : FiniteDimensional ℝ r.range :=
    FiniteDimensional.of_surjective i.toLinearMap i.surjective
  let P : V →L[ℝ] r.range := r.range.orthogonalProjectionOnto
  let B : V →L[ℝ] C := L.toContinuousLinearMap.comp P
  refine ⟨B, ?_⟩
  intro k
  have hP : P (R k.val) = i k :=
    r.range.orthogonalProjectionOnto_mem_subspace_eq_self (i k)
  change L (P (R k.val)) = e k
  rw [hP]
  exact congrArg e (i.symm_apply_apply k)

/-- A single coordinate map both detects the kernel and lets us vary the
defect arbitrarily while keeping the value of H fixed. -/
private theorem kernel_coordinates
    {C : Type u} [NormedAddCommGroup C] [NormedSpace ℝ C] [FiniteDimensional ℝ C]
    (H : U →L[ℝ] U) [FiniteDimensional ℝ H.ker]
    (R : U →L[ℝ] V)
    (hsep : ∀ z, H z = 0 → R z = 0 → z = 0)
    (hdim : Module.finrank ℝ H.ker = Module.finrank ℝ C) :
    ∃ B : V →L[ℝ] C,
      (∀ z, H z = 0 → B (R z) = 0 → z = 0) ∧
      ∀ c, ∃ k, H k = 0 ∧ B (R k) = c := by
  let e : H.ker ≃ₗ[ℝ] C := LinearEquiv.ofFinrankEq _ _ hdim
  obtain ⟨B, hB⟩ := extend_kernel_coordinates H R hsep e
  refine ⟨B, ?_, ?_⟩
  · intro z hz hzero
    let k : H.ker := ⟨z, hz⟩
    have he : e k = 0 := (hB k).symm.trans hzero
    have hk : k = 0 := e.injective (he.trans (map_zero e).symm)
    exact congrArg (fun w : H.ker => w.val) hk
  · intro c
    obtain ⟨k, hk⟩ := e.surjective c
    exact ⟨k.val, k.property, (hB k).trans hk⟩

end Observation

section Repair

variable {U C : Type u} {V : Type v}
  [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup C] [NormedSpace ℝ C]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

private theorem repair_range
    [FiniteDimensional ℝ C] (D : Submodule ℝ U)
    (J : C →L[ℝ] U) (hD : J.range ≤ D) (B : V →L[ℝ] C) :
    FiniteDimensional ℝ (J.comp B).range ∧ (J.comp B).range ≤ D := by
  have hle : (J.comp B).range ≤ J.range := by
    rintro _ ⟨v, rfl⟩
    exact ⟨B v, rfl⟩
  let _ : FiniteDimensional ℝ J.range :=
    LinearMap.finiteDimensional_range J.toLinearMap
  exact ⟨Submodule.finiteDimensional_of_le hle, hle.trans hD⟩

/-- Projection recovers exactly the correction coordinate from the repaired
operator, since it annihilates the original range. -/
private theorem recover_coordinate
    (H : U →L[ℝ] U) (R : U →L[ℝ] V)
    (P : U →L[ℝ] C) (hP : P.ker = H.range)
    (J : C →L[ℝ] U) (hJ : ∀ c, P (J c) = c)
    (B : V →L[ℝ] C) (z : U) :
    P ((H + (J.comp B).comp R) z) = B (R z) := by
  have hz : H z ∈ P.ker := by
    rw [hP]
    exact ⟨z, rfl⟩
  have hzero : P (H z) = 0 := hz
  change P (H z + J (B (R z))) = B (R z)
  rw [map_add, hzero, hJ, zero_add]

private theorem repair_injective
    (H : U →L[ℝ] U) (R : U →L[ℝ] V)
    (P : U →L[ℝ] C) (hP : P.ker = H.range)
    (J : C →L[ℝ] U) (hJ : ∀ c, P (J c) = c)
    (B : V →L[ℝ] C)
    (hdetect : ∀ z, H z = 0 → B (R z) = 0 → z = 0) :
    Injective (H + (J.comp B).comp R) := by
  let T := H + (J.comp B).comp R
  have hker (z : U) (hz : T z = 0) : z = 0 := by
    have hb : B (R z) = 0 := calc
      B (R z) = P (T z) := (recover_coordinate H R P hP J hJ B z).symm
      _ = 0 := by rw [hz, map_zero]
    change H z + J (B (R z)) = 0 at hz
    rw [hb, map_zero, add_zero] at hz
    exact hdetect z hz hb
  intro x y hxy
  have hzero : T (x - y) = 0 := by
    rw [map_sub]
    exact sub_eq_zero.mpr hxy
  exact sub_eq_zero.mp (hker _ hzero)

/-- Removing the lifted coordinate gives an element of the original range.
This uses the chosen right inverse, which need not be the orthogonal inclusion. -/
private theorem solve_range_component
    (H : U →L[ℝ] U)
    (P : U →L[ℝ] C) (hP : P.ker = H.range)
    (J : C →L[ℝ] U) (hJ : ∀ c, P (J c) = c)
    (y : U) :
    ∃ z, H z = y - J (P y) := by
  have hy : y - J (P y) ∈ P.ker := by
    change P (y - J (P y)) = 0
    rw [map_sub, hJ, sub_self]
  rw [hP] at hy
  exact hy

/-- First solve in the original range. Then the freedom to add a kernel
vector supplies precisely the discrepancy in the measured coordinate. -/
private theorem repair_surjective
    (H : U →L[ℝ] U) (R : U →L[ℝ] V)
    (P : U →L[ℝ] C) (hP : P.ker = H.range)
    (J : C →L[ℝ] U) (hJ : ∀ c, P (J c) = c)
    (B : V →L[ℝ] C)
    (hfill : ∀ c, ∃ k, H k = 0 ∧ B (R k) = c) :
    Surjective (H + (J.comp B).comp R) := by
  intro y
  obtain ⟨z, hz⟩ := solve_range_component H P hP J hJ y
  obtain ⟨k, hk, hb⟩ := hfill (P y - B (R z))
  have hmain : H (z + k) = y - J (P y) := by
    rw [map_add, hk, add_zero]
    exact hz
  have hext : B (R (z + k)) = P y := by
    rw [map_add, map_add, hb]
    abel
  refine ⟨z + k, ?_⟩
  change H (z + k) + J (B (R (z + k))) = y
  rw [hmain, hext, sub_add_cancel]

end Repair

/-- A compact perturbation of the identity can be repaired via any observation
separating its kernel. The correction has finite range in the prescribed
dense subspace, and both assertions concern the very same operator. -/
theorem one_finite_repair_lands_in_any_prescribed_dense_subspace :
    ∀ (U : Type u) (V : Type v)
      [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
      [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
      (H : U →L[ℝ] U) (R : U →L[ℝ] V) (D : Submodule ℝ U),
      Dense (D : Set U) →
      IsCompactOperator ((H - ContinuousLinearMap.id ℝ U) : U → U) →
      (∀ z, H z = 0 → R z = 0 → z = 0) →
      ∃ F : V →L[ℝ] U,
        FiniteDimensional ℝ F.range ∧ F.range ≤ D ∧
        Function.Bijective (H + F.comp R) := by
  intro U V _ _ _ _ _ _ H R D hd hcompact hsep
  obtain ⟨hH, hi⟩ := index_zero H hcompact
  obtain ⟨hf, hdim⟩ := dimensions H hH hi
  let _ : FiniteDimensional ℝ H.ker := hH.finite_ker
  let _ : FiniteDimensional ℝ H.rangeᗮ := hf
  obtain ⟨P, hs, hP⟩ := defect_projection H hH
  obtain ⟨J, hD, hJ⟩ := section_inside_dense P hs D hd
  obtain ⟨B, hdetect, hfill⟩ :=
    kernel_coordinates (C := H.rangeᗮ) H R hsep hdim
  obtain ⟨hfin, hle⟩ := repair_range D J hD B
  have hinj : Injective (H + (J.comp B).comp R) :=
    repair_injective H R P hP J hJ B hdetect
  have hsurj : Surjective (H + (J.comp B).comp R) :=
    repair_surjective H R P hP J hJ B hfill
  exact ⟨J.comp B, hfin, hle, hinj, hsurj⟩

private theorem checkedExpected :
  ∀ (U : Type u) (V : Type v)
      [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
      [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
      (H : U →L[ℝ] U) (R : U →L[ℝ] V) (D : Submodule ℝ U),
      Dense (D : Set U) →
      IsCompactOperator ((H - ContinuousLinearMap.id ℝ U) : U → U) →
      (∀ z, H z = 0 → R z = 0 → z = 0) →
      ∃ F : V →L[ℝ] U,
        FiniteDimensional ℝ F.range ∧ F.range ≤ D ∧
        Function.Bijective (H + F.comp R) := one_finite_repair_lands_in_any_prescribed_dense_subspace.{u,v}

end KnotHolonomy.ProofExecution20261113.OriginalOneFiniteRepairLandsInAnyPrescribedDenseSubspace
