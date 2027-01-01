import KnotHolonomy.FullContracts20261013.ASDCharacteristicNumbers

noncomputable section

open Manifold
open scoped Manifold

namespace Knot036.Chart

open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 ASDCharacteristicNumbers
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1700000

private theorem update_first_same {M : Type*} (b : Fin 2 → M) :
    Function.update b 0 (b 0) = b := by
  funext i
  by_cases hi : i = 0
  · subst i
    exact Function.update_self _ _ _
  · exact Function.update_of_ne hi _ _

private theorem map_flip_first {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] (L : V →L[ℝ] W) (b : Fin 2 → V) :
    (fun i => L (Function.update b 0 (-b 0) i)) =
      Function.update (fun i => L (b i)) 0 (-L (b 0)) := by
  funext i
  by_cases hi : i = 0
  · subst i
    simp only [Function.update_self, map_neg]
  · simp only [Function.update_of_ne hi]

theorem core_sign {K : Representative} {d : ImmersedDisk K} (G : Completion.Geometry d)
    (p : PuncturedSource d) :
    letI := G.surfaceCharts
    let r := properSourceReferenceArea d p (sourceBasis p)
    let v := fun i => mfderiv (modelWithCornersEuclideanHalfSpace 2) (𝓡 2)
      (Completion.surfaceCore d) p (sourceBasis p i)
    r = (properSourceInclusionDifferential d p).det ∧ r ≠ 0 ∧
      (if 0 < G.surfaceOrientation.topForm (Completion.surfaceCore d p) v then (1 : ℝ) else -1) /
        |r| = 1 / r := by
  letI := G.surfaceCharts
  let E : E2 →L[ℝ] E2 := properSourceInclusionDifferential d p
  let e := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  let b : Fin 2 → E2 := sourceBasis p
  let r := properSourceReferenceArea d p (sourceBasis p)
  let D : E2 →L[ℝ] E2 := mfderiv (modelWithCornersEuclideanHalfSpace 2) (𝓡 2) (Completion.surfaceCore d) p
  let v := fun i => D (b i)
  let Ω : E2 [⋀^Fin 2]→L[ℝ] ℝ := G.surfaceOrientation.topForm (Completion.surfaceCore d p)
  change r = E.det ∧ r ≠ 0 ∧ (if 0 < Ω v then (1 : ℝ) else -1) / |r| = 1 / r
  have hArea : r = E.det := by
    change physicalSourceArea (⇑E ∘ ⇑e) = LinearMap.det E.toLinearMap
    exact physicalSourceArea_det E
  let L : E2 ≃ₗ[ℝ] E2 := LinearEquiv.ofBijective E.toLinearMap
    ⟨properSourceInclusionDifferential_injective d p, properSourceInclusionDifferential_surjective d p⟩
  have hNonzero : r ≠ 0 := by
    rw [hArea]
    exact L.isUnit_det'.ne_zero
  have hDet : e.det (fun i => E (b i)) = r := by
    have h := Module.Basis.det_comp e E.toLinearMap (⇑e)
    rw [Module.Basis.det_self, mul_one] at h
    exact h.trans hArea.symm
  refine ⟨hArea, hNonzero, ?_⟩
  by_cases hr : 0 < r
  · have hPos : Completion.PositiveSourceFrame d p b := by
      change 0 < e.det (fun i => E (b i))
      rw [hDet]
      exact hr
    have hΩ : 0 < Ω v := G.surfaceOrientation_core p b hPos
    rw [ite_eq_left hΩ, abs_of_pos hr]
  · have hrNeg : r < 0 := lt_of_le_of_ne (le_of_not_gt hr) hNonzero
    let b' := Function.update b 0 (-b 0)
    have hFlip : e.det (fun i => E (b' i)) = -r := by
      change e.det (fun i => E (Function.update b 0 (-b 0) i)) = -r
      rw [map_flip_first]
      have h := e.det.map_update_neg (fun i => E (b i)) 0 (E (b 0))
      rwa [update_first_same, hDet] at h
    have hPos : Completion.PositiveSourceFrame d p b' := by
      change 0 < e.det (fun i => E (b' i))
      rw [hFlip]
      exact neg_pos.mpr hrNeg
    have hΩ' : 0 < Ω (fun i => D (b' i)) := G.surfaceOrientation_core p b' hPos
    have hΩFlip : Ω (fun i => D (b' i)) = -Ω v := by
      change Ω (fun i => D (Function.update b 0 (-b 0) i)) = -Ω v
      rw [map_flip_first]
      have h := Ω.toAlternatingMap.map_update_neg v 0 (v 0)
      change Ω (Function.update v 0 (-v 0)) = -Ω (Function.update v 0 (v 0)) at h
      rwa [update_first_same] at h
    have hΩ : ¬ 0 < Ω v := not_lt_of_ge (neg_pos.mp (hΩFlip ▸ hΩ')).le
    rw [ite_eq_right hΩ, abs_of_neg hrNeg, neg_div_neg_eq]

#print axioms Knot036.Chart.core_sign

end Knot036.Chart
