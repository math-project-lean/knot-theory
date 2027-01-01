import KnotHolonomy.ContractRevision20261025.NativeNormalFullIntegralBundle
import KnotHolonomy.ContractRevision20261025.NativeGivenGeometryEndMetricBundle
import KnotHolonomy.Family.KnotTubeOrientation
import KnotHolonomy.ContractRevision20261025.NativeActualNormalGeometryBundle

/- Exact original body 1; its open anonymous noncomputable section is closed below. -/

/-!
Actual source-plane Jacobian for the unchanged radial/angular coordinates.
The quotient of the original ambient and source Jacobians has positive sign
for either retained radial direction. These are local coordinate identities;
they do not yet assert the completed G-end orientation comparison.
-/
noncomputable section
open Set Function Filter Manifold
open scoped Topology ContDiff Manifold NNReal
set_option maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency false

run_cmd do
  for name in #[
    `KnotHolonomy.ContractRevision20261026.NativeOriginalRadialSourceOrientation.radialSource_fderiv_zero_apply,
    `KnotHolonomy.ContractRevision20261026.NativeOriginalRadialSourceOrientation.radialSource_jacobian,
    `KnotHolonomy.ContractRevision20261026.NativeOriginalRadialSourceOrientation.radialSource_jacobian_pos,
    `KnotHolonomy.ContractRevision20261026.NativeOriginalRadialSourceOrientation.radialSource_jacobian_neg,
    `KnotHolonomy.ContractRevision20261026.NativeOriginalRadialSourceOrientation.original_radial_normal_orientation_ratio,
    `KnotHolonomy.ContractRevision20261026.NativeOriginalRadialSourceOrientation.original_radial_normal_orientation_ratio_pos] do
    if (← Lean.getEnv).contains name then
      throwError "Existing declaration cannot be replaced: {name}"

namespace KnotHolonomy.ContractRevision20261026.NativeOriginalRadialSourceOrientation
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Family.KnotBoundaryTorus
open KnotHolonomy.Family.KnotTubeOrientation

/-- Differential of the literal source radial/angular map at its original
zero parameter, without changing the center, angle, radius or radial sign. -/
theorem radialSource_fderiv_zero_apply (p : E2) (z : Circle) (a ε : ℝ) (v : E2) :
    fderiv ℝ (radialSource p z a ε) 0 v =
      (ε * v 0) • circlePoint z + (a * v 1) • circleAngularCoordinates z := by
  let P0 : E2 →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 => ℝ) 0
  let P1 : E2 →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 => ℝ) 1
  have hscalar : HasFDerivAt (fun u : E2 => a + ε * u 0) (ε • P0) 0 :=
    (P0.hasFDerivAt.const_smul ε).const_add a
  have hangular := (circleCoordinates_angular_hasDerivAt z).hasFDerivAt.comp
    (0 : E2) P1.hasFDerivAt
  have h := (hscalar.smul hangular).const_add p
  have he := congrArg (fun L : E2 →L[ℝ] E2 => L v) h.fderiv
  change fderiv ℝ (fun u : E2 => p + (a + ε * u 0) •
      circleCoordinates (z * Circle.exp (u 1))) 0 v =
    (ε * v 0) • circleCoordinates z + (a * v 1) • circleAngularCoordinates z
  simpa [P0, P1, Function.comp_def,
    KnotHolonomy.Unknotting.DiagramEquivalence.DiagramReparametrization.angularCurve,
    smul_smul, add_comm] using he

/-- Exact source Jacobian: the original positive circle speed is one, while
the radial parameter and angular radius remain ε and a. -/
theorem radialSource_jacobian (p : E2) (z : Circle) (a ε : ℝ) :
    LinearMap.det (fderiv ℝ (radialSource p z a ε) 0).toLinearMap = ε * a := by
  rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis]
  have hm : LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
      (fderiv ℝ (radialSource p z a ε) 0).toLinearMap =
      ![![ε * circleCoordinates z 0, -(a * circleCoordinates z 1)],
        ![ε * circleCoordinates z 1, a * circleCoordinates z 0]] := by
    ext i j
    rw [LinearMap.toMatrix_apply]
    change (fderiv ℝ (radialSource p z a ε) 0
      ((EuclideanSpace.basisFun (Fin 2) ℝ) j)) i = _
    rw [radialSource_fderiv_zero_apply, circleAngularCoordinates_eq]
    fin_cases i <;> fin_cases j <;>
      simp [EuclideanSpace.basisFun_apply, circlePoint, PiLp.smul_apply]
  rw [hm, Matrix.det_fin_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  calc
    ε * circleCoordinates z 0 * (a * circleCoordinates z 0) -
        (-(a * circleCoordinates z 1)) * (ε * circleCoordinates z 1) =
      ε * a * ((circleCoordinates z 0)^2 + (circleCoordinates z 1)^2) := by ring
    _ = ε * a := by rw [circleCoordinates_sq_sum, mul_one]

theorem radialSource_jacobian_pos (p : E2) (z : Circle) {a : ℝ} (ha : 0 < a) :
    0 < LinearMap.det (fderiv ℝ (radialSource p z a 1) 0).toLinearMap := by
  rw [radialSource_jacobian, one_mul]
  exact ha

theorem radialSource_jacobian_neg (p : E2) (z : Circle) {a : ℝ} (ha : 0 < a) :
    LinearMap.det (fderiv ℝ (radialSource p z a (-1)) 0).toLinearMap < 0 := by
  rw [radialSource_jacobian, neg_one_mul]
  exact neg_neg_of_pos ha

/-- Ambient divided by source orientation uses the SAME radial direction.
The actual knot's positive speed remains in the answer. -/
theorem original_radial_normal_orientation_ratio (K : Representative)
    (p : E2) (z : Circle) {a ε : ℝ} (ha : a ≠ 0) (hε : ε ≠ 0) :
    LinearMap.det (fderiv ℝ (radialAmbient K z a ε) 0).toLinearMap /
      LinearMap.det (fderiv ℝ (radialSource p z a ε) 0).toLinearMap =
      a^2 * ‖KnotHolonomy.Family.KnotNormalFrame.angularTangent K z‖ := by
  rw [radialAmbient_jacobian, radialSource_jacobian]
  field_simp [ha, hε]
  <;> ring

theorem original_radial_normal_orientation_ratio_pos (K : Representative)
    (p : E2) (z : Circle) {a ε : ℝ} (ha : 0 < a) (hε : ε ≠ 0) :
    0 < LinearMap.det (fderiv ℝ (radialAmbient K z a ε) 0).toLinearMap /
      LinearMap.det (fderiv ℝ (radialSource p z a ε) 0).toLinearMap := by
  rw [original_radial_normal_orientation_ratio K p z (ne_of_gt ha) hε]
  exact mul_pos (sq_pos_of_pos ha)
    (norm_pos_iff.mpr (KnotHolonomy.Family.KnotNormalFrame.angularTangent_ne_zero K z))

end KnotHolonomy.ContractRevision20261026.NativeOriginalRadialSourceOrientation

end

/- Exact original body 2; its open anonymous noncomputable section is closed below. -/

/-!
Actual original core orientation bridge. The physical blowdown determinant is
related to the literal original global atlas and then to the same G orientation.
These intermediate lemmas do not yet assert the full native end comparison.
-/

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

open Set Function Filter Manifold Topology
open scoped Topology ContDiff Manifold
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 Completion

run_cmd do
  let env ← Lean.getEnv
  for name in #[
    `KnotHolonomy.ContractRevision20261026.NativeOriginalCoreOrientationBridge.physicalFourVolume_eq_originalBasisDet,
    `KnotHolonomy.ContractRevision20261026.NativeOriginalCoreOrientationBridge.originalExtendedChartTangent_reconstruct,
    `KnotHolonomy.ContractRevision20261026.NativeOriginalCoreOrientationBridge.originalExteriorReferenceVolume_frame,
    `KnotHolonomy.ContractRevision20261026.NativeOriginalCoreOrientationBridge.originalExteriorPositiveFrame_of_blowdown,
    `KnotHolonomy.ContractRevision20261026.NativeOriginalCoreOrientationBridge.originalExteriorCoreOrientation_positive
  ] do
    if env.contains name then
      throwError "Original core orientation bridge already has an owner: {name}"

namespace KnotHolonomy.ContractRevision20261026.NativeOriginalCoreOrientationBridge

variable {K : Representative}

theorem physicalFourVolume_eq_originalBasisDet (v : Fin 4 → E4) :
    physicalFourVolume v = (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.det v := by
  rw [physicalFourVolume_apply, Module.Basis.det_apply]
  rfl

theorem originalExtendedChartTangent_reconstruct (d : ImmersedDisk K)
    (a : GlobalBlowupPieces d) (x : E4)
    (hx : x ∈ ((globalPieceChart d a).extend (𝓡∂ 4)).target)
    (v : TangentSpace (𝓡∂ 4) (((globalPieceChart d a).extend (𝓡∂ 4)).symm x)) :
    globalExtendedChartTangent d a x
      (mvfderiv (𝓡∂ 4) ((globalPieceChart d a).extend (𝓡∂ 4))
        (((globalPieceChart d a).extend (𝓡∂ 4)).symm x) v) = v := by
  have hm : globalPieceChart d a ∈ IsManifold.maximalAtlas (𝓡∂ 4) 1
      (GlobalBlowup d) := IsManifold.subset_maximalAtlas ⟨a, rfl⟩
  have h := mfderivWithin_extend_symm_comp_mfderiv_extend hm hx
  have hv := congrArg (fun L => L v) h
  exact hv

theorem originalExteriorReferenceVolume_frame (d : ImmersedDisk K)
    (a : globalExteriorOpen d) (x : E4)
    (hx : x ∈ ((globalExteriorChart d a).extend (𝓡∂ 4)).target)
    (v : Fin 4 → TangentSpace (𝓡∂ 4)
      (((globalExteriorChart d a).extend (𝓡∂ 4)).symm x)) :
    globalReferenceFourVolume d (((globalExteriorChart d a).extend (𝓡∂ 4)).symm x) v =
      globalOrientationCoefficient d (.inl a) x *
        (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.det
          (fun i => mvfderiv (𝓡∂ 4) ((globalExteriorChart d a).extend (𝓡∂ 4))
            (((globalExteriorChart d a).extend (𝓡∂ 4)).symm x) (v i)) := by
  let w : Fin 4 → E4 := fun i =>
    mvfderiv (𝓡∂ 4) ((globalExteriorChart d a).extend (𝓡∂ 4))
      (((globalExteriorChart d a).extend (𝓡∂ 4)).symm x) (v i)
  have h := congrArg (fun A : E4 [⋀^Fin 4]→L[ℝ] ℝ => A w)
    (globalReferenceFourVolume_exterior_chart d a x hx)
  change globalReferenceFourVolume d
      (((globalExteriorChart d a).extend (𝓡∂ 4)).symm x)
      (fun i => globalExtendedChartTangent d (.inl a) x (w i)) =
    HalfspaceAtlas.orientationDensity (oldShellAmbientChartAt d a.val) x * physicalFourVolume w at h
  have he : (fun i => globalExtendedChartTangent d (.inl a) x (w i)) = v := by
    funext i
    exact originalExtendedChartTangent_reconstruct d (.inl a) x hx (v i)
  rw [he, physicalFourVolume_eq_originalBasisDet] at h
  exact h

theorem originalExteriorPositiveFrame_of_blowdown (d : ImmersedDisk K)
    (a : globalExteriorOpen d)
    (v : Fin 4 → TangentSpace (𝓡∂ 4) (globalExteriorInclusion d a))
    (hv : 0 < physicalFourVolume
      (fun i => mvfderiv (𝓡∂ 4) (globalBlowdown d)
        (globalExteriorInclusion d a) (v i))) :
    PositiveAmbientFrame d (globalExteriorInclusion d a) v := by
  let e := (globalExteriorChart d a).extend (𝓡∂ 4)
  have hp : globalExteriorInclusion d a ∈ (globalExteriorChart d a).source :=
    globalPieceChart_mem_source d (.inl a)
  have hp' : globalExteriorInclusion d a ∈ e.source := by
    simpa only [e, OpenPartialHomeomorph.extend_source] using hp
  have hx : e (globalExteriorInclusion d a) ∈ e.target := e.map_source hp'
  have h := originalExteriorReferenceVolume_frame d a
    (e (globalExteriorInclusion d a)) hx v
  change globalReferenceFourVolume d (e.symm (e (globalExteriorInclusion d a))) v =
    globalOrientationCoefficient d (.inl a) (e (globalExteriorInclusion d a)) *
      (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.det
        (fun i => mvfderiv (𝓡∂ 4) e (e.symm (e (globalExteriorInclusion d a))) (v i)) at h
  rw [e.left_inv hp', globalReferenceFourVolume_exterior] at h
  refine ⟨.inl a, hp, ?_⟩
  change 0 < globalOrientationCoefficient d (.inl a) (e (globalExteriorInclusion d a)) *
    (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.det
      (fun i => mvfderiv (𝓡∂ 4) e (globalExteriorInclusion d a) (v i))
  rw [← h]
  exact hv

theorem originalExteriorCoreOrientation_positive (d : ImmersedDisk K)
    (G : Geometry d) (a : globalExteriorOpen d)
    (v : Fin 4 → TangentSpace (𝓡∂ 4) (globalExteriorInclusion d a))
    (hv : 0 < physicalFourVolume
      (fun i => mvfderiv (𝓡∂ 4) (globalBlowdown d)
        (globalExteriorInclusion d a) (v i))) :
    letI := G.ambientCharts
    0 < G.ambientOrientation.topForm (ambientCore d (globalExteriorInclusion d a))
      (fun i => mfderiv (𝓡∂ 4) (𝓡 4) (ambientCore d)
        (globalExteriorInclusion d a) (v i)) := by
  letI := G.ambientCharts
  exact G.ambientOrientation_core _ v
    (originalExteriorPositiveFrame_of_blowdown d a v hv)

end KnotHolonomy.ContractRevision20261026.NativeOriginalCoreOrientationBridge

end

/- Exact original body 3; its open anonymous noncomputable section is closed below. -/

/-!
Actual original negative-collar anchor for the unchanged G orientations.

The parameters use the original positive angular direction and the original
normal pair. The ambient parameter order is (time, angle, normal 0, normal 1)
and the surface parameter order is (time, angle). Both are changed to
(angle, time, ...) only by the same explicit transposition at the end.

The inner physical radius is r - t, the outer physical radius is 1 + t.
The actual positive puncture chart occurs only on the inner side. No reflected
normal frame, new metric, or alternative completed surface is introduced.
The harmless total time extension is used only inside its proved open interval.
The final anchor is G-only at the literal time -globalCollarWidth / 2.
Propagation to every whole-seam time and the final quotient-frame comparison
are separate obligations; this file does not claim them.
-/

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

open Set Function Filter Manifold Topology
open scoped Topology ContDiff Manifold
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Family.KnotTubeMap
open KnotHolonomy.Family.KnotNormalFrame hiding E4
open KnotHolonomy.Family.KnotNormalTwoFrame hiding E2
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 Completion
open KnotHolonomy.ContractRevision20261025.NativeOrientationPullbackDensity
open KnotHolonomy.ContractRevision20261026.NativeOriginalCoreOrientationBridge
open KnotHolonomy.ContractRevision20261026.NativeOriginalRadialSourceOrientation

run_cmd do
  let env ← Lean.getEnv
  for name in #[
    `KnotHolonomy.ContractRevision20261026.NativeOriginalEndCoreAnchor.alternating_preserves_nonzero_sign,
    `KnotHolonomy.ContractRevision20261026.NativeOriginalEndCoreAnchor.physicalSourceArea_eq_originalBasisDet,
    `KnotHolonomy.ContractRevision20261026.NativeOriginalEndCoreAnchor.originalExteriorCoreOrientation_sameSign,
    `KnotHolonomy.ContractRevision20261026.NativeOriginalEndCoreAnchor.originalSourceCoreOrientation_sameSign,
    `KnotHolonomy.ContractRevision20261026.NativeOriginalEndCoreAnchor.originalInteriorCollarTime,
    `KnotHolonomy.ContractRevision20261026.NativeOriginalEndCoreAnchor.originalInteriorCollarTime_value,
    `KnotHolonomy.ContractRevision20261026.NativeOriginalEndCoreAnchor.originalInteriorCollarTime_contMDiffAt,
    `KnotHolonomy.ContractRevision20261026.NativeOriginalEndCoreAnchor.originalNegativeCoreAmbientExterior,
    `KnotHolonomy.ContractRevision20261026.NativeOriginalEndCoreAnchor.originalNegativeCoreAmbient,
    `KnotHolonomy.ContractRevision20261026.NativeOriginalEndCoreAnchor.originalNegativeCoreSurface,
    `KnotHolonomy.ContractRevision20261026.NativeOriginalEndCoreAnchor.originalNegativeCoreAmbient_contMDiffAt,
    `KnotHolonomy.ContractRevision20261026.NativeOriginalEndCoreAnchor.originalNegativeCoreSurface_contMDiffAt,
    `KnotHolonomy.ContractRevision20261026.NativeOriginalEndCoreAnchor.originalNegativeCoreAmbient_zero_is_originalSeam,
    `KnotHolonomy.ContractRevision20261026.NativeOriginalEndCoreAnchor.originalNegativeCoreSurface_zero_is_originalSeam,
    `KnotHolonomy.ContractRevision20261026.NativeOriginalEndCoreAnchor.originalNegativeAmbientPhysical,
    `KnotHolonomy.ContractRevision20261026.NativeOriginalEndCoreAnchor.originalNegativeSurfacePhysical,
    `KnotHolonomy.ContractRevision20261026.NativeOriginalEndCoreAnchor.originalNegativeCoreAmbient_blowdown_germ,
    `KnotHolonomy.ContractRevision20261026.NativeOriginalEndCoreAnchor.originalNegativeCoreSurface_inclusion_germ,
    `KnotHolonomy.ContractRevision20261026.NativeOriginalEndCoreAnchor.originalNegativeAmbientJacobian,
    `KnotHolonomy.ContractRevision20261026.NativeOriginalEndCoreAnchor.originalNegativeSurfaceJacobian,
    `KnotHolonomy.ContractRevision20261026.NativeOriginalEndCoreAnchor.originalNegativePhysicalJacobian_product_pos,
    `KnotHolonomy.ContractRevision20261026.NativeOriginalEndCoreAnchor.originalNegativeCoreAmbient_physical_frame,
    `KnotHolonomy.ContractRevision20261026.NativeOriginalEndCoreAnchor.originalNegativeCoreSurface_physical_frame,
    `KnotHolonomy.ContractRevision20261026.NativeOriginalEndCoreAnchor.originalNegativeCoreAmbientDensity,
    `KnotHolonomy.ContractRevision20261026.NativeOriginalEndCoreAnchor.originalNegativeCoreSurfaceDensity,
    `KnotHolonomy.ContractRevision20261026.NativeOriginalEndCoreAnchor.originalNegativeCoreAmbientDensity_sameSign,
    `KnotHolonomy.ContractRevision20261026.NativeOriginalEndCoreAnchor.originalNegativeCoreSurfaceDensity_sameSign,
    `KnotHolonomy.ContractRevision20261026.NativeOriginalEndCoreAnchor.originalNegativeCoreDensity_product_pos,
    `KnotHolonomy.ContractRevision20261026.NativeOriginalEndCoreAnchor.originalCoreAnchorTime,
    `KnotHolonomy.ContractRevision20261026.NativeOriginalEndCoreAnchor.originalCoreAnchorTime_mem,
    `KnotHolonomy.ContractRevision20261026.NativeOriginalEndCoreAnchor.originalCoreAnchor_product_pos,
    `KnotHolonomy.ContractRevision20261026.NativeOriginalEndCoreAnchor.alternating_four_angle_time_swap,
    `KnotHolonomy.ContractRevision20261026.NativeOriginalEndCoreAnchor.alternating_two_angle_time_swap,
    `KnotHolonomy.ContractRevision20261026.NativeOriginalEndCoreAnchor.originalCoreAmbientAngleTimeDensity,
    `KnotHolonomy.ContractRevision20261026.NativeOriginalEndCoreAnchor.originalCoreSurfaceAngleTimeDensity,
    `KnotHolonomy.ContractRevision20261026.NativeOriginalEndCoreAnchor.originalCoreAmbientAngleTimeDensity_eq,
    `KnotHolonomy.ContractRevision20261026.NativeOriginalEndCoreAnchor.originalCoreSurfaceAngleTimeDensity_eq,
    `KnotHolonomy.ContractRevision20261026.NativeOriginalEndCoreAnchor.originalCoreAnchor_angle_time_product_pos
  ] do
    if env.contains name then
      throwError "Original end core anchor already has an owner: {name}"

namespace KnotHolonomy.ContractRevision20261026.NativeOriginalEndCoreAnchor

variable {K : Representative} {d : ImmersedDisk K}

/-- A positive-frame preservation hypothesis preserves the sign on every
nonzero frame. The negated vector appears only inside this elementary proof;
the conclusion evaluates the original unchanged frame. -/
theorem alternating_preserves_nonzero_sign {n : ℕ} {V : Type*}
    [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
    (A B : V [⋀^Fin (n + 1)]→L[ℝ] ℝ)
    (h : ∀ v, 0 < B v → 0 < A v) (v : Fin (n + 1) → V)
    (hv : B v ≠ 0) : 0 < A v * B v := by
  rcases lt_or_gt_of_ne hv with hneg | hpos
  · let v' := Function.update v 0 (-v 0)
    have hA : A v' = -A v := by
      simpa only [v', Function.update_eq_self, ContinuousAlternatingMap.coe_toAlternatingMap] using
        A.toAlternatingMap.map_update_neg v 0 (v 0)
    have hB : B v' = -B v := by
      simpa only [v', Function.update_eq_self, ContinuousAlternatingMap.coe_toAlternatingMap] using
        B.toAlternatingMap.map_update_neg v 0 (v 0)
    have ha := h v' (by rw [hB]; exact neg_pos.mpr hneg)
    rw [hA] at ha
    exact mul_pos_of_neg_of_neg (neg_pos.mp ha) hneg
  · exact mul_pos (h v hpos) hpos

theorem physicalSourceArea_eq_originalBasisDet (v : Fin 2 → E2) :
    physicalSourceArea v = (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.det v := by
  have h := physicalSourceArea.toAlternatingMap.eq_smul_basis_det
    (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  change physicalSourceArea.toAlternatingMap =
    physicalSourceArea (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis • _ at h
  rw [physicalSourceArea_basis, one_smul] at h
  exact congrArg (fun A : E2 [⋀^Fin 2]→ₗ[ℝ] ℝ => A v) h

theorem originalExteriorCoreOrientation_sameSign (G : Geometry d)
    (a : globalExteriorOpen d)
    (v : Fin 4 → TangentSpace (𝓡∂ 4) (globalExteriorInclusion d a))
    (hv : physicalFourVolume (fun i => mvfderiv (𝓡∂ 4) (globalBlowdown d)
      (globalExteriorInclusion d a) (v i)) ≠ 0) :
    letI := G.ambientCharts
    0 < G.ambientOrientation.topForm (ambientCore d (globalExteriorInclusion d a))
      (fun i => mfderiv (𝓡∂ 4) (𝓡 4) (ambientCore d)
        (globalExteriorInclusion d a) (v i)) *
      physicalFourVolume (fun i => mvfderiv (𝓡∂ 4) (globalBlowdown d)
        (globalExteriorInclusion d a) (v i)) := by
  letI := G.ambientCharts
  let A := (G.ambientOrientation.topForm
      (ambientCore d (globalExteriorInclusion d a))).compContinuousLinearMap
    (mfderiv (𝓡∂ 4) (𝓡 4) (ambientCore d) (globalExteriorInclusion d a))
  let B := physicalFourVolume.compContinuousLinearMap
    (mvfderiv (𝓡∂ 4) (globalBlowdown d) (globalExteriorInclusion d a))
  exact alternating_preserves_nonzero_sign A B
    (fun w hw => originalExteriorCoreOrientation_positive d G a w hw) v hv

theorem originalSourceCoreOrientation_sameSign (G : Geometry d)
    (p : PuncturedSource d) (v : Fin 2 → TangentSpace (𝓡∂ 2) p)
    (hv : physicalSourceArea (fun i =>
      mvfderiv (𝓡∂ 2) (Subtype.val : PuncturedSource d → E2) p (v i)) ≠ 0) :
    letI := G.surfaceCharts
    0 < G.surfaceOrientation.topForm (surfaceCore d p)
      (fun i => mfderiv (𝓡∂ 2) (𝓡 2) (surfaceCore d) p (v i)) *
      physicalSourceArea (fun i =>
        mvfderiv (𝓡∂ 2) (Subtype.val : PuncturedSource d → E2) p (v i)) := by
  letI := G.surfaceCharts
  let A := (G.surfaceOrientation.topForm (surfaceCore d p)).compContinuousLinearMap
    (mfderiv (𝓡∂ 2) (𝓡 2) (surfaceCore d) p)
  let B := physicalSourceArea.compContinuousLinearMap
    (mvfderiv (𝓡∂ 2) (Subtype.val : PuncturedSource d → E2) p)
  apply alternating_preserves_nonzero_sign A B _ v hv
  intro w hw
  apply G.surfaceOrientation_core p w
  change 0 < (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.det
    (fun i => mvfderiv (𝓡∂ 2) (Subtype.val : PuncturedSource d → E2) p (w i))
  rw [← physicalSourceArea_eq_originalBasisDet]
  exact hw

/-- Total extension only for forming germs of the literal interior collar. -/
def originalInteriorCollarTime (d : ImmersedDisk K) (s : ℝ) :
    CollarTime (globalCollarWidth d) :=
  if h : 0 < s ∧ s < globalCollarWidth d then ⟨s, h.1.le, h.2⟩
  else ⟨globalCollarWidth d / 2, by linarith [(globalCollarWidth_properties d).1],
    by linarith [(globalCollarWidth_properties d).1]⟩

theorem originalInteriorCollarTime_value (s : ℝ)
    (hs : 0 < s ∧ s < globalCollarWidth d) :
    (originalInteriorCollarTime d s : ℝ) = s := by
  simp only [originalInteriorCollarTime, dif_pos hs]

theorem originalInteriorCollarTime_contMDiffAt (s : ℝ)
    (hs : 0 < s ∧ s < globalCollarWidth d) :
    ContMDiffAt 𝓘(ℝ, ℝ) (𝓡∂ 1) ∞ (originalInteriorCollarTime d) s := by
  have he : (fun y : ℝ => (originalInteriorCollarTime d y : ℝ)) =ᶠ[𝓝 s] id := by
    filter_upwards [isOpen_Ioo.mem_nhds hs] with y hy
    exact originalInteriorCollarTime_value y hy
  have hc : ContinuousAt (originalInteriorCollarTime d) s :=
    IsInducing.subtypeVal.continuousAt_iff.mpr
      (continuousAt_id.congr_of_eventuallyEq he)
  exact (ContMDiffAt.iff_comp_isImmersionAtOfComplement
    (collarTime_value_isImmersionOfComplement (globalCollarWidth d)
      (originalInteriorCollarTime d s))).mpr
    ⟨hc, contMDiffAt_id.congr_of_eventuallyEq he⟩

def originalNegativeCoreAmbientExterior (d : ImmersedDisk K) (side : Bool)
    (c : Circle) (t : ℝ) (u : E4) : globalExteriorOpen d :=
  if side then globalOuterCollarExterior d
    (tubeMap K (c * Circle.exp (u 1), (radialCoordinates u).2.2),
      originalInteriorCollarTime d (-t - u 0))
  else globalInnerCollarExterior d
    (tubeMap unknotRepresentative (c * Circle.exp (u 1), (radialCoordinates u).2.2),
      originalInteriorCollarTime d (-t - u 0))

def originalNegativeCoreAmbient (d : ImmersedDisk K) (side : Bool)
    (c : Circle) (t : ℝ) : E4 → GlobalBlowup d :=
  globalExteriorInclusion d ∘ originalNegativeCoreAmbientExterior d side c t

def originalNegativeCoreSurface (d : ImmersedDisk K) (side : Bool)
    (c : Circle) (t : ℝ) (u : E2) : PuncturedSource d :=
  if side then restrictedOuterSourceCollar d
    (c * Circle.exp (u 1), originalInteriorCollarTime d (-t - u 0))
  else restrictedInnerSourceCollar d
    (c * Circle.exp (u 1), originalInteriorCollarTime d (-t - u 0))

theorem originalNegativeCoreAmbient_contMDiffAt (side : Bool) (c : Circle)
    (t : ℝ) (ht : -globalCollarWidth d < t ∧ t < 0) :
    ContMDiffAt 𝓘(ℝ, E4) (𝓡∂ 4) ∞
      (originalNegativeCoreAmbient d side c t) 0 := by
  have htime : ContMDiffAt 𝓘(ℝ, E4) (𝓡∂ 1) ∞
      (fun u : E4 => originalInteriorCollarTime d (-t - u 0)) 0 := by
    have hs : 0 < -t - (0 : E4) 0 ∧ -t - (0 : E4) 0 < globalCollarWidth d := by
      simp only [PiLp.zero_apply]; constructor <;> linarith [ht.1, ht.2]
    have hscalar : ContDiff ℝ ∞ (fun u : E4 => -t - u 0) :=
      contDiff_const.sub
        (PiLp.proj 2 (fun _ : Fin 4 => ℝ) 0 : E4 →L[ℝ] ℝ).contDiff
    have hscalarM : ContMDiffAt 𝓘(ℝ, E4) 𝓘(ℝ, ℝ) ∞
        (fun u : E4 => -t - u 0) 0 := hscalar.contMDiff.contMDiffAt
    exact (originalInteriorCollarTime_contMDiffAt (-t - (0 : E4) 0) hs).comp 0 hscalarM
  have hangle : ContMDiff 𝓘(ℝ, E4) (𝓡 1) ∞
      (fun u : E4 => c * Circle.exp (u 1)) := by
    exact contMDiff_const.mul (contMDiff_circleExp.comp
      (PiLp.proj 2 (fun _ : Fin 4 => ℝ) 1 : E4 →L[ℝ] ℝ).contMDiff)
  have hn : ContMDiff 𝓘(ℝ, E4) 𝓘(ℝ, E2) ∞
      (fun u : E4 => (radialCoordinates u).2.2) :=
    radialCoordinates.contDiff.snd.snd.contMDiff
  cases side with
  | false =>
      exact (globalInnerCollar_smooth d).contMDiffAt.comp 0
        (((tubeMap_contMDiff unknotRepresentative).comp
          (hangle.prodMk hn)).contMDiffAt.prodMk htime)
  | true =>
      exact (globalOuterCollar_smooth d).contMDiffAt.comp 0
        (((tubeMap_contMDiff K).comp
          (hangle.prodMk hn)).contMDiffAt.prodMk htime)

theorem originalNegativeCoreSurface_contMDiffAt (side : Bool) (c : Circle)
    (t : ℝ) (ht : -globalCollarWidth d < t ∧ t < 0) :
    ContMDiffAt 𝓘(ℝ, E2) (𝓡∂ 2) ∞
      (originalNegativeCoreSurface d side c t) 0 := by
  have htime : ContMDiffAt 𝓘(ℝ, E2) (𝓡∂ 1) ∞
      (fun u : E2 => originalInteriorCollarTime d (-t - u 0)) 0 := by
    have hs : 0 < -t - (0 : E2) 0 ∧ -t - (0 : E2) 0 < globalCollarWidth d := by
      simp only [PiLp.zero_apply]; constructor <;> linarith [ht.1, ht.2]
    have hscalar : ContDiff ℝ ∞ (fun u : E2 => -t - u 0) :=
      contDiff_const.sub
        (PiLp.proj 2 (fun _ : Fin 2 => ℝ) 0 : E2 →L[ℝ] ℝ).contDiff
    have hscalarM : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) ∞
        (fun u : E2 => -t - u 0) 0 := hscalar.contMDiff.contMDiffAt
    exact (originalInteriorCollarTime_contMDiffAt (-t - (0 : E2) 0) hs).comp 0 hscalarM
  have hangle : ContMDiff 𝓘(ℝ, E2) (𝓡 1) ∞
      (fun u : E2 => c * Circle.exp (u 1)) := by
    exact contMDiff_const.mul (contMDiff_circleExp.comp
      (PiLp.proj 2 (fun _ : Fin 2 => ℝ) 1 : E2 →L[ℝ] ℝ).contMDiff)
  cases side with
  | false =>
      exact (restrictedInnerSourceCollar_smooth d).contMDiffAt.comp 0
        (hangle.contMDiffAt.prodMk htime)
  | true =>
      exact (restrictedOuterSourceCollar_smooth d).contMDiffAt.comp 0
        (hangle.contMDiffAt.prodMk htime)

/-- The anchor is on the literal original completed seam, with precisely the
original compact time -t. The extension's fallback is not used here. -/
theorem originalNegativeCoreAmbient_zero_is_originalSeam (side : Bool) (c : Circle)
    (t : ℝ) (ht : -globalCollarWidth d < t ∧ t < 0) :
    ambientCore d (originalNegativeCoreAmbient d side c t 0) =
      if side then outerSeam d (K c, ⟨t, ht.1⟩)
      else innerSeam d (unknotRepresentative c, ⟨t, ht.1⟩) := by
  have htime : originalInteriorCollarTime d (-t) =
      compactSeamTime d ⟨t, ht.1⟩ ht.2.le := by
    apply Subtype.ext
    exact originalInteriorCollarTime_value _ ⟨by linarith [ht.2], by linarith [ht.1]⟩
  cases side with
  | false =>
      simp only [Bool.false_eq_true, ite_false, innerSeam, ht.2.le, dif_pos,
        originalNegativeCoreAmbient, Function.comp_apply, originalNegativeCoreAmbientExterior,
        PiLp.zero_apply, map_zero,
        show ((0 : ℝ × (ℝ × E2)).2.2) = 0 from rfl,
        Circle.exp_zero, mul_one, sub_zero, tubeMap_zero,
        htime, globalInnerCollar]
  | true =>
      simp only [ite_true, outerSeam, ht.2.le, dif_pos,
        originalNegativeCoreAmbient, Function.comp_apply, originalNegativeCoreAmbientExterior,
        PiLp.zero_apply, map_zero,
        show ((0 : ℝ × (ℝ × E2)).2.2) = 0 from rfl,
        Circle.exp_zero, mul_one, sub_zero, tubeMap_zero,
        htime, globalOuterCollar]

theorem originalNegativeCoreSurface_zero_is_originalSeam (side : Bool) (c : Circle)
    (t : ℝ) (ht : -globalCollarWidth d < t ∧ t < 0) :
    surfaceCore d (originalNegativeCoreSurface d side c t 0) =
      if side then outerSurfaceSeam d (c, ⟨t, ht.1⟩)
      else innerSurfaceSeam d (c, ⟨t, ht.1⟩) := by
  have htime : originalInteriorCollarTime d (-t) =
      compactSeamTime d ⟨t, ht.1⟩ ht.2.le := by
    apply Subtype.ext
    exact originalInteriorCollarTime_value _ ⟨by linarith [ht.2], by linarith [ht.1]⟩
  cases side with
  | false =>
      simp only [Bool.false_eq_true, ite_false, innerSurfaceSeam, ht.2.le, dif_pos,
        originalNegativeCoreSurface, PiLp.zero_apply, Circle.exp_zero, mul_one, sub_zero, htime]
  | true =>
      simp only [ite_true, outerSurfaceSeam, ht.2.le, dif_pos,
        originalNegativeCoreSurface, PiLp.zero_apply, Circle.exp_zero, mul_one, sub_zero, htime]

def originalNegativeAmbientPhysical (d : ImmersedDisk K) (side : Bool)
    (c : Circle) (t : ℝ) : E4 → E4 :=
  if side then radialAmbient K c (1 + t) 1
  else (punctureGeometry d).chart ∘
    radialAmbient unknotRepresentative c ((punctureGeometry d).radius - t) (-1)

def originalNegativeSurfacePhysical (d : ImmersedDisk K) (side : Bool)
    (c : Circle) (t : ℝ) : E2 → E2 :=
  if side then radialSource 0 c (1 + t) 1
  else radialSource (punctureGeometry d).center c ((punctureGeometry d).radius - t) (-1)

theorem originalNegativeCoreAmbient_blowdown_germ (side : Bool) (c : Circle)
    (t : ℝ) (ht : -globalCollarWidth d < t ∧ t < 0) :
    globalBlowdown d ∘ originalNegativeCoreAmbient d side c t =ᶠ[𝓝 (0 : E4)]
      originalNegativeAmbientPhysical d side c t := by
  have hn : ∀ᶠ u : E4 in 𝓝 0,
      0 < -t - u 0 ∧ -t - u 0 < globalCollarWidth d := by
    have hc : Continuous (fun u : E4 => -t - u 0) := by fun_prop
    apply hc.continuousAt.preimage_mem_nhds (isOpen_Ioo.mem_nhds _)
    simp only [PiLp.zero_apply]; constructor <;> linarith [ht.1, ht.2]
  filter_upwards [hn] with u hu
  cases side with
  | false =>
      change (innerShellCollar d (globalSphereCollarInclusion d
        (tubeMap unknotRepresentative (c * Circle.exp (u 1), (radialCoordinates u).2.2),
          originalInteriorCollarTime d (-t - u 0))) : E4) = _
      rw [innerShellCollar_val]
      change (punctureGeometry d).chart
        (((punctureGeometry d).radius + (originalInteriorCollarTime d (-t - u 0) : ℝ)) •
          ambientTube unknotRepresentative (c * Circle.exp (u 1), (radialCoordinates u).2.2)) = _
      rw [originalInteriorCollarTime_value _ hu]
      change (punctureGeometry d).chart
        (((punctureGeometry d).radius + (-t - u 0)) • _) =
        (punctureGeometry d).chart
          ((((punctureGeometry d).radius - t) + (-1) * u 0) • _)
      congr 2 <;> ring
  | true =>
      change (outerShellCollar d (globalSphereCollarInclusion d
        (tubeMap K (c * Circle.exp (u 1), (radialCoordinates u).2.2),
          originalInteriorCollarTime d (-t - u 0))) : E4) = _
      rw [outerShellCollar_val]
      change (1 - (originalInteriorCollarTime d (-t - u 0) : ℝ)) •
        ambientTube K (c * Circle.exp (u 1), (radialCoordinates u).2.2) = _
      rw [originalInteriorCollarTime_value _ hu]
      change (1 - (-t - u 0)) • _ = ((1 + t) + 1 * u 0) • _
      congr 1 <;> ring

theorem originalNegativeCoreSurface_inclusion_germ (side : Bool) (c : Circle)
    (t : ℝ) (ht : -globalCollarWidth d < t ∧ t < 0) :
    (Subtype.val : PuncturedSource d → E2) ∘
      originalNegativeCoreSurface d side c t =ᶠ[𝓝 (0 : E2)]
      originalNegativeSurfacePhysical d side c t := by
  have hn : ∀ᶠ u : E2 in 𝓝 0,
      0 < -t - u 0 ∧ -t - u 0 < globalCollarWidth d := by
    have hc : Continuous (fun u : E2 => -t - u 0) := by fun_prop
    apply hc.continuousAt.preimage_mem_nhds (isOpen_Ioo.mem_nhds _)
    simp only [PiLp.zero_apply]; constructor <;> linarith [ht.1, ht.2]
  filter_upwards [hn] with u hu
  cases side with
  | false =>
      change (innerSourceCollar d (globalSourceCollarInclusion d
        (c * Circle.exp (u 1), originalInteriorCollarTime d (-t - u 0))) : E2) = _
      rw [innerSourceCollar_val]
      change (punctureGeometry d).center +
        ((punctureGeometry d).radius + (originalInteriorCollarTime d (-t - u 0) : ℝ)) •
          circlePoint (c * Circle.exp (u 1)) = _
      rw [originalInteriorCollarTime_value _ hu]
      change _ + ((punctureGeometry d).radius + (-t - u 0)) • _ =
        _ + (((punctureGeometry d).radius - t) + (-1) * u 0) • _
      congr 2 <;> ring
  | true =>
      change (outerSourceCollar d (globalSourceCollarInclusion d
        (c * Circle.exp (u 1), originalInteriorCollarTime d (-t - u 0))) : E2) = _
      rw [outerSourceCollar_val]
      change (1 - (originalInteriorCollarTime d (-t - u 0) : ℝ)) •
        circlePoint (c * Circle.exp (u 1)) = _
      rw [originalInteriorCollarTime_value _ hu]
      change (1 - (-t - u 0)) • _ = 0 + ((1 + t) + 1 * u 0) • _
      rw [zero_add]
      congr 1 <;> ring

def originalNegativeAmbientJacobian (d : ImmersedDisk K) (side : Bool)
    (c : Circle) (t : ℝ) : ℝ :=
  LinearMap.det (fderiv ℝ (originalNegativeAmbientPhysical d side c t) 0).toLinearMap

def originalNegativeSurfaceJacobian (d : ImmersedDisk K) (side : Bool)
    (c : Circle) (t : ℝ) : ℝ :=
  LinearMap.det (fderiv ℝ (originalNegativeSurfacePhysical d side c t) 0).toLinearMap

theorem originalNegativePhysicalJacobian_product_pos (side : Bool) (c : Circle)
    (t : ℝ) (ht : -globalCollarWidth d < t ∧ t < 0) :
    0 < originalNegativeAmbientJacobian d side c t *
      originalNegativeSurfaceJacobian d side c t := by
  have hwidth : globalCollarWidth d < 1 :=
    (globalCollarWidth_properties d).2.1.trans (uniformCollarWidth_properties d).2.1
  have houter : 0 < 1 + t := by linarith [ht.1]
  have hinner : 0 < (punctureGeometry d).radius - t := by
    linarith [(punctureGeometry d).radius_pos, ht.2]
  cases side with
  | false =>
      let g := punctureGeometry d
      have hsource : radialAmbient unknotRepresentative c (g.radius - t) (-1) 0
          ∈ g.chart.source := by
        apply (uniformCollarWidth_properties d).2.2.2.2.1
        rw [Metric.mem_closedBall, dist_zero_right, radialAmbient_norm]
        simp only [PiLp.zero_apply, mul_zero, add_zero]
        change |(punctureGeometry d).radius - t| ≤
          (punctureGeometry d).radius + uniformCollarWidth d
        rw [abs_of_pos hinner]
        linarith [ht.1, (globalCollarWidth_properties d).2.1]
      change 0 < LinearMap.det
        (fderiv ℝ (g.chart ∘ radialAmbient unknotRepresentative c (g.radius - t) (-1)) 0).toLinearMap *
        LinearMap.det (fderiv ℝ (radialSource g.center c (g.radius - t) (-1)) 0).toLinearMap
      rw [fderiv_comp 0 (g.smooth.differentiable (by simp) _)
        ((radialAmbient_contDiff unknotRepresentative c (g.radius - t) (-1)).differentiable
          (by simp) _)]
      change 0 < LinearMap.det
        ((fderiv ℝ g.chart _).toLinearMap.comp
          (fderiv ℝ (radialAmbient unknotRepresentative c (g.radius - t) (-1)) 0).toLinearMap) * _
      rw [LinearMap.det_comp]
      have ha : LinearMap.det
          (fderiv ℝ (radialAmbient unknotRepresentative c (g.radius - t) (-1)) 0).toLinearMap < 0 := by
        rw [radialAmbient_jacobian, neg_one_mul]
        exact mul_neg_of_neg_of_pos (neg_neg_of_pos (pow_pos hinner 3))
          (norm_pos_iff.mpr (angularTangent_ne_zero _ _))
      exact mul_pos_of_neg_of_neg
        (mul_neg_of_pos_of_neg (g.positive _ hsource) ha)
        (radialSource_jacobian_neg g.center c hinner)
  | true =>
      change 0 < LinearMap.det
        (fderiv ℝ (radialAmbient K c (1 + t) 1) 0).toLinearMap *
        LinearMap.det (fderiv ℝ (radialSource 0 c (1 + t) 1) 0).toLinearMap
      apply mul_pos _ (radialSource_jacobian_pos 0 c houter)
      rw [radialAmbient_jacobian]
      exact mul_pos (by positivity) (norm_pos_iff.mpr (angularTangent_ne_zero K c))

theorem originalNegativeCoreAmbient_physical_frame (side : Bool) (c : Circle)
    (t : ℝ) (ht : -globalCollarWidth d < t ∧ t < 0) :
    physicalFourVolume (fun i =>
      mvfderiv (𝓡∂ 4) (globalBlowdown d) (originalNegativeCoreAmbient d side c t 0)
        (mfderiv 𝓘(ℝ, E4) (𝓡∂ 4) (originalNegativeCoreAmbient d side c t) 0
          (EuclideanSpace.basisFun (Fin 4) ℝ i))) =
      originalNegativeAmbientJacobian d side c t := by
  have hA := (originalNegativeCoreAmbient_contMDiffAt side c t ht).mdifferentiableAt (by simp)
  have hc := mvfderiv_comp (0 : E4)
    ((globalBlowdown_smooth d _).mdifferentiableAt (by simp)) hA
  rw [mvfderiv_eq_fderiv] at hc
  have he := (originalNegativeCoreAmbient_blowdown_germ side c t ht).fderiv_eq (𝕜 := ℝ)
  rw [he] at hc
  have hcols :
      (fun i : Fin 4 => mvfderiv (𝓡∂ 4) (globalBlowdown d)
        (originalNegativeCoreAmbient d side c t 0)
        (mfderiv 𝓘(ℝ, E4) (𝓡∂ 4) (originalNegativeCoreAmbient d side c t) 0
          (EuclideanSpace.basisFun (Fin 4) ℝ i))) =
      (fun i : Fin 4 => fderiv ℝ (originalNegativeAmbientPhysical d side c t) 0
        (EuclideanSpace.basisFun (Fin 4) ℝ i)) := by
    funext i
    have h := congrArg
      (fun L : TangentSpace 𝓘(ℝ, E4) (0 : E4) →L[ℝ] E4 =>
        L ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (0 : E4)).symm
          (EuclideanSpace.basisFun (Fin 4) ℝ i))) hc
    change fderiv ℝ (originalNegativeAmbientPhysical d side c t) 0
        (EuclideanSpace.basisFun (Fin 4) ℝ i) =
      mvfderiv (𝓡∂ 4) (globalBlowdown d) (originalNegativeCoreAmbient d side c t 0)
        (mfderiv 𝓘(ℝ, E4) (𝓡∂ 4) (originalNegativeCoreAmbient d side c t) 0
          (EuclideanSpace.basisFun (Fin 4) ℝ i)) at h
    exact h.symm
  rw [hcols]
  exact physicalFourVolume_det (fderiv ℝ (originalNegativeAmbientPhysical d side c t) 0)

theorem originalNegativeCoreSurface_physical_frame (side : Bool) (c : Circle)
    (t : ℝ) (ht : -globalCollarWidth d < t ∧ t < 0) :
    physicalSourceArea (fun i =>
      mvfderiv (𝓡∂ 2) (Subtype.val : PuncturedSource d → E2)
        (originalNegativeCoreSurface d side c t 0)
        (mfderiv 𝓘(ℝ, E2) (𝓡∂ 2) (originalNegativeCoreSurface d side c t) 0
          (EuclideanSpace.basisFun (Fin 2) ℝ i))) =
      originalNegativeSurfaceJacobian d side c t := by
  have hA := (originalNegativeCoreSurface_contMDiffAt side c t ht).mdifferentiableAt (by simp)
  have hc := mvfderiv_comp (0 : E2)
    ((puncturedSource_inclusion_smooth d _).mdifferentiableAt (by simp)) hA
  rw [mvfderiv_eq_fderiv] at hc
  have he := (originalNegativeCoreSurface_inclusion_germ side c t ht).fderiv_eq (𝕜 := ℝ)
  rw [he] at hc
  have hcols :
      (fun i : Fin 2 => mvfderiv (𝓡∂ 2) (Subtype.val : PuncturedSource d → E2)
        (originalNegativeCoreSurface d side c t 0)
        (mfderiv 𝓘(ℝ, E2) (𝓡∂ 2) (originalNegativeCoreSurface d side c t) 0
          (EuclideanSpace.basisFun (Fin 2) ℝ i))) =
      (fun i : Fin 2 => fderiv ℝ (originalNegativeSurfacePhysical d side c t) 0
        (EuclideanSpace.basisFun (Fin 2) ℝ i)) := by
    funext i
    have h := congrArg
      (fun L : TangentSpace 𝓘(ℝ, E2) (0 : E2) →L[ℝ] E2 =>
        L ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (0 : E2)).symm
          (EuclideanSpace.basisFun (Fin 2) ℝ i))) hc
    change fderiv ℝ (originalNegativeSurfacePhysical d side c t) 0
        (EuclideanSpace.basisFun (Fin 2) ℝ i) =
      mvfderiv (𝓡∂ 2) (Subtype.val : PuncturedSource d → E2) (originalNegativeCoreSurface d side c t 0)
        (mfderiv 𝓘(ℝ, E2) (𝓡∂ 2) (originalNegativeCoreSurface d side c t) 0
          (EuclideanSpace.basisFun (Fin 2) ℝ i)) at h
    exact h.symm
  rw [hcols]
  exact physicalSourceArea_det (fderiv ℝ (originalNegativeSurfacePhysical d side c t) 0)

def originalNegativeCoreAmbientDensity (G : Geometry d) (side : Bool)
    (c : Circle) (t : ℝ) : ℝ :=
  letI := G.ambientCharts
  orientationPullbackDensity G.ambientOrientation
    (ambientCore d ∘ originalNegativeCoreAmbient d side c t) 0

def originalNegativeCoreSurfaceDensity (G : Geometry d) (side : Bool)
    (c : Circle) (t : ℝ) : ℝ :=
  letI := G.surfaceCharts
  orientationPullbackDensity G.surfaceOrientation
    (surfaceCore d ∘ originalNegativeCoreSurface d side c t) 0

theorem originalNegativeCoreAmbientDensity_sameSign (G : Geometry d)
    (side : Bool) (c : Circle) (t : ℝ)
    (ht : -globalCollarWidth d < t ∧ t < 0) :
    0 < originalNegativeCoreAmbientDensity G side c t *
      originalNegativeAmbientJacobian d side c t := by
  letI := G.ambientCharts
  let A := originalNegativeCoreAmbient d side c t
  have hp := originalNegativePhysicalJacobian_product_pos side c t ht
  have hJ : originalNegativeAmbientJacobian d side c t ≠ 0 := by
    intro h; rw [h, zero_mul] at hp; exact lt_irrefl 0 hp
  have hv : physicalFourVolume (fun i => mvfderiv (𝓡∂ 4) (globalBlowdown d) (A 0)
      (mfderiv 𝓘(ℝ, E4) (𝓡∂ 4) A 0 (EuclideanSpace.basisFun (Fin 4) ℝ i))) ≠ 0 := by
    rw [originalNegativeCoreAmbient_physical_frame side c t ht]
    exact hJ
  have h := originalExteriorCoreOrientation_sameSign G
    (originalNegativeCoreAmbientExterior d side c t 0)
    (fun i => mfderiv 𝓘(ℝ, E4) (𝓡∂ 4) A 0
      (EuclideanSpace.basisFun (Fin 4) ℝ i)) hv
  change 0 < G.ambientOrientation.topForm (ambientCore d (A 0))
    (fun i => mfderiv (𝓡∂ 4) (𝓡 4) (ambientCore d) (A 0)
      (mfderiv 𝓘(ℝ, E4) (𝓡∂ 4) A 0
        (EuclideanSpace.basisFun (Fin 4) ℝ i))) *
    physicalFourVolume (fun i => mvfderiv (𝓡∂ 4) (globalBlowdown d) (A 0)
      (mfderiv 𝓘(ℝ, E4) (𝓡∂ 4) A 0 (EuclideanSpace.basisFun (Fin 4) ℝ i))) at h
  have hframe : physicalFourVolume (fun i =>
      mvfderiv (𝓡∂ 4) (globalBlowdown d) (A 0)
        (mfderiv 𝓘(ℝ, E4) (𝓡∂ 4) A 0 (EuclideanSpace.basisFun (Fin 4) ℝ i))) =
      originalNegativeAmbientJacobian d side c t :=
    originalNegativeCoreAmbient_physical_frame side c t ht
  rw [hframe] at h
  unfold originalNegativeCoreAmbientDensity orientationPullbackDensity
  rw [mfderiv_comp 0 (G.ambientCore_smooth.mdifferentiable (by simp) _)
    ((originalNegativeCoreAmbient_contMDiffAt side c t ht).mdifferentiableAt (by simp))]
  exact h

theorem originalNegativeCoreSurfaceDensity_sameSign (G : Geometry d)
    (side : Bool) (c : Circle) (t : ℝ)
    (ht : -globalCollarWidth d < t ∧ t < 0) :
    0 < originalNegativeCoreSurfaceDensity G side c t *
      originalNegativeSurfaceJacobian d side c t := by
  letI := G.surfaceCharts
  let S := originalNegativeCoreSurface d side c t
  have hp := originalNegativePhysicalJacobian_product_pos side c t ht
  have hJ : originalNegativeSurfaceJacobian d side c t ≠ 0 := by
    intro h; rw [h, mul_zero] at hp; exact lt_irrefl 0 hp
  have hv : physicalSourceArea (fun i =>
      mvfderiv (𝓡∂ 2) (Subtype.val : PuncturedSource d → E2) (S 0)
        (mfderiv 𝓘(ℝ, E2) (𝓡∂ 2) S 0
          (EuclideanSpace.basisFun (Fin 2) ℝ i))) ≠ 0 := by
    rw [originalNegativeCoreSurface_physical_frame side c t ht]
    exact hJ
  have h := originalSourceCoreOrientation_sameSign G (S 0)
    (fun i => mfderiv 𝓘(ℝ, E2) (𝓡∂ 2) S 0
      (EuclideanSpace.basisFun (Fin 2) ℝ i)) hv
  rw [originalNegativeCoreSurface_physical_frame side c t ht] at h
  unfold originalNegativeCoreSurfaceDensity orientationPullbackDensity
  rw [mfderiv_comp 0 (G.surfaceCore_smooth.mdifferentiable (by simp) _)
    ((originalNegativeCoreSurface_contMDiffAt side c t ht).mdifferentiableAt (by simp))]
  exact h

/-- Actual G-only paired orientation on every negative time of the unchanged
original collar, using the same original knot, normal pair and surface. -/
theorem originalNegativeCoreDensity_product_pos (G : Geometry d)
    (side : Bool) (c : Circle) (t : ℝ)
    (ht : -globalCollarWidth d < t ∧ t < 0) :
    0 < originalNegativeCoreAmbientDensity G side c t *
      originalNegativeCoreSurfaceDensity G side c t := by
  have hA := originalNegativeCoreAmbientDensity_sameSign G side c t ht
  have hS := originalNegativeCoreSurfaceDensity_sameSign G side c t ht
  have hP := originalNegativePhysicalJacobian_product_pos side c t ht
  have h := mul_pos hA hS
  have he :
      (originalNegativeCoreAmbientDensity G side c t * originalNegativeAmbientJacobian d side c t) *
        (originalNegativeCoreSurfaceDensity G side c t * originalNegativeSurfaceJacobian d side c t) =
      (originalNegativeCoreAmbientDensity G side c t * originalNegativeCoreSurfaceDensity G side c t) *
        (originalNegativeAmbientJacobian d side c t * originalNegativeSurfaceJacobian d side c t) := by ring
  rw [he] at h
  rcases mul_pos_iff.mp h with hpos | hneg
  · exact hpos.1
  · exact (not_lt_of_ge hP.le hneg.2).elim

def originalCoreAnchorTime (d : ImmersedDisk K) : ℝ := -globalCollarWidth d / 2

theorem originalCoreAnchorTime_mem (d : ImmersedDisk K) :
    -globalCollarWidth d < originalCoreAnchorTime d ∧ originalCoreAnchorTime d < 0 := by
  unfold originalCoreAnchorTime
  constructor <;> linarith [(globalCollarWidth_properties d).1]

theorem originalCoreAnchor_product_pos (G : Geometry d) (side : Bool) (c : Circle) :
    0 < originalNegativeCoreAmbientDensity G side c (originalCoreAnchorTime d) *
      originalNegativeCoreSurfaceDensity G side c (originalCoreAnchorTime d) :=
  originalNegativeCoreDensity_product_pos G side c _ (originalCoreAnchorTime_mem d)

theorem alternating_four_angle_time_swap {V : Type*}
    [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
    (A : V [⋀^Fin 4]→L[ℝ] ℝ) (v : Fin 4 → V) :
    A ![v 1, v 0, v 2, v 3] = -A v := by
  have he : (![v 1, v 0, v 2, v 3] : Fin 4 → V) = v ∘ Equiv.swap 0 1 := by
    funext i; fin_cases i <;> simp [Equiv.swap_apply_def]
  change A.toAlternatingMap _ = -A.toAlternatingMap v
  rw [he, AlternatingMap.map_perm]
  norm_num [Equiv.Perm.sign_swap']

theorem alternating_two_angle_time_swap {V : Type*}
    [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
    (A : V [⋀^Fin 2]→L[ℝ] ℝ) (v : Fin 2 → V) :
    A ![v 1, v 0] = -A v := by
  have he : (![v 1, v 0] : Fin 2 → V) = v ∘ Equiv.swap 0 1 := by
    funext i; fin_cases i <;> simp [Equiv.swap_apply_def]
  change A.toAlternatingMap _ = -A.toAlternatingMap v
  rw [he, AlternatingMap.map_perm]
  norm_num [Equiv.Perm.sign_swap']

def originalCoreAmbientAngleTimeDensity (G : Geometry d) (side : Bool)
    (c : Circle) (t : ℝ) : ℝ :=
  letI := G.ambientCharts
  let f := ambientCore d ∘ originalNegativeCoreAmbient d side c t
  let v := fun i => mfderiv 𝓘(ℝ, E4) (𝓡 4) f 0
    (EuclideanSpace.basisFun (Fin 4) ℝ i)
  G.ambientOrientation.topForm (f 0) ![v 1, v 0, v 2, v 3]

def originalCoreSurfaceAngleTimeDensity (G : Geometry d) (side : Bool)
    (c : Circle) (t : ℝ) : ℝ :=
  letI := G.surfaceCharts
  let f := surfaceCore d ∘ originalNegativeCoreSurface d side c t
  let v := fun i => mfderiv 𝓘(ℝ, E2) (𝓡 2) f 0
    (EuclideanSpace.basisFun (Fin 2) ℝ i)
  G.surfaceOrientation.topForm (f 0) ![v 1, v 0]

theorem originalCoreAmbientAngleTimeDensity_eq (G : Geometry d) (side : Bool)
    (c : Circle) (t : ℝ) :
    originalCoreAmbientAngleTimeDensity G side c t =
      -originalNegativeCoreAmbientDensity G side c t := by
  letI := G.ambientCharts
  let f : E4 → Ambient d := ambientCore d ∘ originalNegativeCoreAmbient d side c t
  let v : Fin 4 → TangentSpace (𝓡 4) (f 0) := fun i =>
    mfderiv 𝓘(ℝ, E4) (𝓡 4) f 0 (EuclideanSpace.basisFun (Fin 4) ℝ i)
  change G.ambientOrientation.topForm (f 0) ![v 1, v 0, v 2, v 3] =
    -G.ambientOrientation.topForm (f 0) v
  exact alternating_four_angle_time_swap
    (G.ambientOrientation.topForm (f 0)) v

theorem originalCoreSurfaceAngleTimeDensity_eq (G : Geometry d) (side : Bool)
    (c : Circle) (t : ℝ) :
    originalCoreSurfaceAngleTimeDensity G side c t =
      -originalNegativeCoreSurfaceDensity G side c t := by
  letI := G.surfaceCharts
  let f : E2 → Surface d := surfaceCore d ∘ originalNegativeCoreSurface d side c t
  let v : Fin 2 → TangentSpace (𝓡 2) (f 0) := fun i =>
    mfderiv 𝓘(ℝ, E2) (𝓡 2) f 0 (EuclideanSpace.basisFun (Fin 2) ℝ i)
  change G.surfaceOrientation.topForm (f 0) ![v 1, v 0] =
    -G.surfaceOrientation.topForm (f 0) v
  exact alternating_two_angle_time_swap
    (G.surfaceOrientation.topForm (f 0)) v

/-- The actual original (angle,time,normal0,normal1)/(angle,time) core
anchor. Both radial signs are retained, and the original normal pair is never
reflected or replaced. There are no supplier hypotheses beyond the original G. -/
theorem originalCoreAnchor_angle_time_product_pos
    (G : Geometry d) (side : Bool) (c : Circle) :
    0 < originalCoreAmbientAngleTimeDensity G side c (originalCoreAnchorTime d) *
      originalCoreSurfaceAngleTimeDensity G side c (originalCoreAnchorTime d) := by
  rw [originalCoreAmbientAngleTimeDensity_eq, originalCoreSurfaceAngleTimeDensity_eq,
    neg_mul_neg]
  exact originalCoreAnchor_product_pos G side c

end KnotHolonomy.ContractRevision20261026.NativeOriginalEndCoreAnchor

end
