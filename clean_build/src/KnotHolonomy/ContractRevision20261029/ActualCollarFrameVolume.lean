import KnotHolonomy.ContractRevision20261029.ActualNegativeCoreCollar

/-! Exact radial/spatial four-volume on the SAME original sphere and
patched-cone frame. The time normal comes first. The negative inner
radial derivative is retained through the actual positive chart Jacobian. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold
open scoped Topology ContDiff Manifold BigOperators Matrix

namespace KnotHolonomy.ContractRevision20261029.ActualCollarFrameVolume
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SphereIntegration
local notation "V4" => KnotHolonomy.Dots.SharedGeometry.E4

theorem physicalFourVolume_radial_spatial_smul (s : V4) (v : Fin 3 → V4) (a r : ℝ) :
    physicalFourVolume (Fin.cons (a • s) (fun i => r • v i)) =
      a * r^3 * physicalFourVolume (Fin.cons s v) := by
  let c : Fin 4 → ℝ := Fin.cons a (fun _ => r)
  let w : Fin 4 → V4 := Fin.cons s v
  have hw : (fun i => c i • w i) = Fin.cons (a • s) (fun i => r • v i) := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i <;> rfl
  rw [← hw,ContinuousAlternatingMap.map_smul_univ]
  simp only [c,w,Fin.prod_univ_succ,Fin.prod_univ_zero,Fin.cons_zero,Fin.cons_succ,
    mul_one,smul_eq_mul]
  ring

theorem physicalFourVolume_native_outward (L : Representative)
    (x : KnotHolonomy.Family.KnotComplement.Complement L)
    (v : Fin 3 → TangentSpace (𝓡 3) x) :
    physicalFourVolume (Fin.cons (complementAmbientMap L x)
      (fun i => complementAmbientTangent L x (v i))) = (nativeOutwardFirstRows L x v).det := by
  rw [physicalFourVolume_apply]
  change (nativeOutwardFirstRows L x v).transpose.det = _
  rw [Matrix.det_transpose]

theorem actualPatchedOuterRadialFrame_volume (L : Representative) {nu : ℝ} (hnu : nu ≠ 0)
    (z₀ : Circle) (x : KnotHolonomy.Family.KnotComplement.Complement L)
    {r : ℝ} (hr : 0 < r) :
    0 < physicalFourVolume (Fin.cons (complementAmbientMap L x)
      (fun i => r • complementAmbientTangent L x (patchedConeFrame L nu z₀ x i))) := by
  have h := physicalFourVolume_radial_spatial_smul (complementAmbientMap L x)
    (fun i => complementAmbientTangent L x (patchedConeFrame L nu z₀ x i)) 1 r
  simp only [one_smul,one_mul,physicalFourVolume_native_outward] at h
  rw [h]
  exact mul_pos (pow_pos hr 3) (patchedConeFrame_outward_det_pos L hnu z₀ x)

theorem actualPatchedInnerRadialFrame_volume (L : Representative) {nu : ℝ} (hnu : nu ≠ 0)
    (z₀ : Circle) (x : KnotHolonomy.Family.KnotComplement.Complement L)
    {r : ℝ} (hr : 0 < r) (J : V4 →L[ℝ] V4) (hJ : 0 < LinearMap.det J.toLinearMap) :
    physicalFourVolume (J ∘ Fin.cons (-complementAmbientMap L x)
      (fun i => r • complementAmbientTangent L x (patchedConeFrame L nu z₀ x i))) < 0 := by
  rw [physicalFourVolume_map]
  have h := physicalFourVolume_radial_spatial_smul (complementAmbientMap L x)
    (fun i => complementAmbientTangent L x (patchedConeFrame L nu z₀ x i)) (-1) r
  simp only [neg_one_smul,neg_one_mul,physicalFourVolume_native_outward] at h
  rw [h]
  exact mul_neg_of_pos_of_neg hJ (mul_neg_of_neg_of_pos (neg_neg_of_pos (pow_pos hr 3))
    (patchedConeFrame_outward_det_pos L hnu z₀ x))

#print axioms physicalFourVolume_radial_spatial_smul
#print axioms physicalFourVolume_native_outward
#print axioms actualPatchedOuterRadialFrame_volume
#print axioms actualPatchedInnerRadialFrame_volume
end KnotHolonomy.ContractRevision20261029.ActualCollarFrameVolume
end
