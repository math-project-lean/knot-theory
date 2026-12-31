import KnotHolonomy.ProofExecution20261113.OriginalOneFiniteRepairLandsInAnyPrescribedDenseSubspace
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv

noncomputable section

open scoped Topology
open KnotHolonomy.ProofExecution20261113.OriginalOneFiniteRepairLandsInAnyPrescribedDenseSubspace

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000
set_option synthInstance.maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace KnotHolonomy.ProofExecution20261113.OriginalOneActualDenseScalarCorrectionMeetsEveryOpenOrbitNeighborhood

universe u

/-- Apply the inverse function theorem at the same point and with the same
strict derivative that was made bijective by the finite repair. -/
private theorem repaired_map_neighborhood
    {U : Type u} [NormedAddCommGroup U] [NormedSpace ℝ U] [CompleteSpace U]
    (G : U → U) (T : U →L[ℝ] U)
    (hg : HasStrictFDerivAt G T 0) (ht : Function.Bijective T) :
    Filter.map G (𝓝 0) = 𝓝 (G 0) := by
  have hi : T.ker = ⊥ := LinearMap.ker_eq_bot.mpr ht.1
  have hs : T.range = ⊤ := LinearMap.range_eq_top.mpr ht.2
  let e : U ≃L[ℝ] U := ContinuousLinearEquiv.ofBijective T hi hs
  have he : e.toContinuousLinearMap = T := ContinuousLinearEquiv.coe_ofBijective T hi hs
  have hge : HasStrictFDerivAt G e.toContinuousLinearMap 0 := by
    rw [he]
    exact hg
  exact HasStrictFDerivAt.map_nhds_eq_of_equiv (f' := e) hge

/-- The same F supplies the invertible derivative and the dense-subspace
correction in every neighborhood, without a new choice of F for each O. -/
theorem one_actual_dense_scalar_correction_meets_every_open_orbit_neighborhood :
    ∀ (U : Type u) [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
      (D : Submodule ℝ U), Dense (D : Set U) →
      ∀ (a : U → U) (K : U →L[ℝ] U),
      IsCompactOperator (K : U → U) →
      HasStrictFDerivAt a (K - ContinuousLinearMap.id ℝ U) 0 →
      ∃ F : U →L[ℝ] U,
        let G := fun η => F η - a η
        FiniteDimensional ℝ F.range ∧ F.range ≤ D ∧
        Function.Bijective (F - (K - ContinuousLinearMap.id ℝ U)) ∧
        Filter.map G (𝓝 0) = 𝓝 (-a 0) ∧
        ∀ O : Set U, O ∈ 𝓝 0 → ∃ η ∈ O, a η ∈ D := by
  intro U _ _ _ D hd a K hk ha
  let I := ContinuousLinearMap.id ℝ U
  have hc : IsCompactOperator (((I - K) - I) : U → U) := by
    have hdiff : (I : U → U) - (K : U → U) - (I : U → U) = -(K : U → U) := by
      abel
    rw [hdiff]
    exact hk.neg
  have hsep : ∀ z, (I - K) z = 0 → I z = 0 → z = 0 :=
    fun _ _ hz => hz
  obtain ⟨F, hfin, hD, hb⟩ :=
    one_finite_repair_lands_in_any_prescribed_dense_subspace U U (I - K) I D hd hc hsep
  have heq : (I - K) + F.comp I = F - (K - I) := by
    rw [show F.comp I = F from ContinuousLinearMap.comp_id F]
    abel
  rw [heq] at hb
  let G := fun η => F η - a η
  have hg : HasStrictFDerivAt G (F - (K - I)) 0 := F.hasStrictFDerivAt.sub ha
  have hmap : Filter.map G (𝓝 0) = 𝓝 (-a 0) := by
    have hg0 : G 0 = -a 0 := by
      change F 0 - a 0 = -a 0
      rw [map_zero, zero_sub]
    rw [← hg0]
    exact repaired_map_neighborhood G (F - (K - I)) hg hb
  refine ⟨F, hfin, hD, hb, hmap, ?_⟩
  intro O hO
  have himage : G '' O ∈ 𝓝 (-a 0) := by
    rw [← hmap]
    exact Filter.image_mem_map hO
  obtain ⟨_, ⟨η, hη, rfl⟩, hy⟩ := mem_closure_iff_nhds.mp (hd (-a 0)) _ himage
  have hF : F η ∈ D := hD (show F η ∈ F.range from ⟨η, rfl⟩)
  have hsub : F η - (F η - a η) ∈ D := D.sub_mem hF hy
  rw [sub_sub_cancel] at hsub
  exact ⟨η, hη, hsub⟩

private theorem checkedExpected :
  ∀ (U : Type u) [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
      (D : Submodule ℝ U), Dense (D : Set U) →
      ∀ (a : U → U) (K : U →L[ℝ] U),
      IsCompactOperator (K : U → U) →
      HasStrictFDerivAt a (K - ContinuousLinearMap.id ℝ U) 0 →
      ∃ F : U →L[ℝ] U,
        let G := fun η => F η - a η
        FiniteDimensional ℝ F.range ∧ F.range ≤ D ∧
        Function.Bijective (F - (K - ContinuousLinearMap.id ℝ U)) ∧
        Filter.map G (𝓝 0) = 𝓝 (-a 0) ∧
        ∀ O : Set U, O ∈ 𝓝 0 → ∃ η ∈ O, a η ∈ D := one_actual_dense_scalar_correction_meets_every_open_orbit_neighborhood.{u}

end KnotHolonomy.ProofExecution20261113.OriginalOneActualDenseScalarCorrectionMeetsEveryOpenOrbitNeighborhood
