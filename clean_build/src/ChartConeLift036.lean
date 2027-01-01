import AreaCurl036
import RetainedCone036

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false

open Set Filter Topology
open scoped Topology ContDiff

namespace Knot036.Chart

open KnotHolonomy.FullContracts20261013 ASDGeometry
open KnotHolonomy.ContractRevision20261020
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open private cone_normal_projection from RetainedCone036

theorem cone_lift (n : ℕ) (hn : 0 < n) (W : Set Plane) (hW : W ∈ 𝓝 (axisBase 0)) :
    ∃ (c : Plane) (k : OpenPartialHomeomorph Plane Plane),
      c ∈ W ∧ c ∈ k.source ∧ (∀ v, k v = coneModel n v) ∧
        DifferentiableAt ℝ (k : Plane → Plane) c ∧ 0 < (fderiv ℝ (k : Plane → Plane) c).det := by
  let ray (t : ℝ) : Plane := axisNorm (t • axialBasis 0)
  have hCont : Continuous ray := axisNorm_continuous.comp (continuous_id.smul continuous_const)
  have hZero : ray 0 = axisBase 0 := by
    change axisNorm ((0 : ℝ) • axialBasis 0) = axisBase 0
    rw [zero_smul]
    exact (map_zero inclNorm).trans (map_zero inclAxis).symm
  have hRay : Tendsto ray (𝓝[>] (0 : ℝ)) (𝓝 (axisBase 0)) := by
    rw [← hZero]
    exact hCont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hPos : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
  obtain ⟨t, ht, htW⟩ := (hPos.and (hRay.eventually hW)).exists
  let c := ray t
  have hb : (axialBasis 0 : Axis2) ≠ 0 :=
    (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.ne_zero 0
  have hNormal : normalProjection c ≠ 0 := by
    rw [cone_normal_projection]
    change planeLast (axisNorm (t • axialBasis 0)) ≠ 0
    rw [planeLast_right]
    exact smul_ne_zero ht.ne' hb
  let f : Plane → Plane := normalUniformizingCoordinates n
  let D : Plane →L[ℝ] Plane := fderiv ℝ f c
  have hF : ContDiffAt ℝ ∞ f c := normalUniformizingCoordinates_contDiffAt n hNormal
  have hD : 0 < D.det :=
    NativeNormalCoverOrientation.actualNormalUniformizing_det_fderiv_pos n hn c hNormal
  have hKer : D.toLinearMap.ker = ⊥ := by
    by_contra hne
    exact hD.ne' (LinearMap.det_eq_zero_iff_ker_ne_bot.mpr hne)
  have hSurj : Function.Surjective D.toLinearMap :=
    (LinearMap.injective_iff_surjective (f := D.toLinearMap)).mp (LinearMap.ker_eq_bot.mp hKer)
  let L : Plane ≃L[ℝ] Plane :=
    ContinuousLinearEquiv.ofBijective D hKer (LinearMap.range_eq_top.mpr hSurj)
  have hStrict : HasStrictFDerivAt f L.toContinuousLinearMap c := hF.hasStrictFDerivAt (by simp)
  let k := HasStrictFDerivAt.toOpenPartialHomeomorph f hStrict
  have hk : (k : Plane → Plane) = f := HasStrictFDerivAt.toOpenPartialHomeomorph_coe hStrict
  refine ⟨c, k, htW, hStrict.mem_toOpenPartialHomeomorph_source, ?_, ?_, ?_⟩
  · intro v
    exact (congrFun hk v).trans (retained_cone n v)
  · rw [hk]
    exact hStrict.hasFDerivAt.differentiableAt
  · rw [hk]
    exact hD

#print axioms cone_lift

end Knot036.Chart
