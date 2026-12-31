import KnotHolonomy.Dots.Development.SphereIntegration.TubeFiberMetric

/-! The normal-fiber formulas are the genuine induced round metric. The
zero-section longitudinal speed is retained explicitly. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology Metric Module Manifold
open scoped InnerProductSpace Manifold ContDiff

namespace KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Family.KnotNormalFrame KnotHolonomy.Family.KnotNormalTwoFrame
open KnotHolonomy.Family.KnotTubeMap
open KnotHolonomy.Unknotting.DiagramEquivalence

local instance : Fact (finrank ℝ E4 = 3 + 1) := ⟨by simp [E4]⟩

theorem tubeFiberMap_contMDiff (K : Representative) (s : Circle) :
    ContMDiff 𝓘(ℝ, E2) (𝓡 3) ∞ (fun v : E2 => tubeMap K (s, v)) :=
  (tubeMap_contMDiff K).comp (contMDiff_const.prodMk contMDiff_id)

/-- The actual manifold chain rule identifies the ambient fiber derivative
with the sphere-inclusion derivative of the actual tube tangent. -/
theorem sphereAmbientTangent_tubeFiber (K : Representative) (s : Circle) (v w : E2) :
    sphereAmbientTangent (tubeMap K (s, v))
      (mfderiv 𝓘(ℝ, E2) (𝓡 3) (fun x : E2 => tubeMap K (s, x)) v
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) v).symm w)) = tubeFiberDerivative K s v w := by
  have hc := mvfderiv_comp v
    ((contMDiff_coe_sphere (m := ∞) (n := 3)).mdifferentiable (by simp) (tubeMap K (s, v)))
    ((tubeFiberMap_contMDiff K s).mdifferentiable (by simp) v)
  change mvfderiv 𝓘(ℝ, E2) (fun x : E2 => ambientTube K (s, x)) v =
    (sphereAmbientTangent (tubeMap K (s, v))).comp
      (mfderiv 𝓘(ℝ, E2) (𝓡 3) (fun x : E2 => tubeMap K (s, x)) v) at hc
  have h := congrArg (fun L : TangentSpace 𝓘(ℝ, E2) v →L[ℝ] E4 =>
    L ((NormedSpace.fromTangentSpace (𝕜 := ℝ) v).symm w)) hc
  rw [mvfderiv_eq_fderiv, ambientTube_fderiv_fiber] at h
  simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.apply_symm_apply] using h.symm

/-- The full bilinear fiber metric is the pullback of the actual round pairing. -/
theorem sphereRoundInner_tubeFiber (K : Representative) (s : Circle) (v u w : E2) :
    sphereRoundInner (tubeMap K (s, v))
      (mfderiv 𝓘(ℝ, E2) (𝓡 3) (fun x : E2 => tubeMap K (s, x)) v
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) v).symm u))
      (mfderiv 𝓘(ℝ, E2) (𝓡 3) (fun x : E2 => tubeMap K (s, x)) v
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) v).symm w)) =
      scale v ^ 2 * ⟪u, w⟫_ℝ - scale v ^ 4 * ⟪v, u⟫_ℝ * ⟪v, w⟫_ℝ := by
  simp only [sphereRoundInner, sphereAmbientTangent_tubeFiber]
  exact tubeFiberDerivative_inner K s v u w

/-- The total actual tube tangent, including its longitudinal direction,
factors through the genuine sphere-inclusion differential. -/
theorem sphereAmbientTangent_tubeMap (K : Representative) (x : Source)
    (u : TangentSpace sourceModel x) :
    sphereAmbientTangent (tubeMap K x) (mfderiv sourceModel (𝓡 3) (tubeMap K) x u) =
      mvfderiv sourceModel (ambientTube K) x u := by
  have hc := mvfderiv_comp x
    ((contMDiff_coe_sphere (m := ∞) (n := 3)).mdifferentiable (by simp) (tubeMap K x))
    ((tubeMap_contMDiff K).mdifferentiable (by simp) x)
  change mvfderiv sourceModel (ambientTube K) x =
    (sphereAmbientTangent (tubeMap K x)).comp (mfderiv sourceModel (𝓡 3) (tubeMap K) x) at hc
  exact (congrArg (fun L : TangentSpace sourceModel x →L[ℝ] E4 => L u) hc).symm

theorem sphereRoundInner_tubeMap (K : Representative) (x : Source)
    (u v : TangentSpace sourceModel x) :
    sphereRoundInner (tubeMap K x) (mfderiv sourceModel (𝓡 3) (tubeMap K) x u)
      (mfderiv sourceModel (𝓡 3) (tubeMap K) x v) =
      ⟪mvfderiv sourceModel (ambientTube K) x u, mvfderiv sourceModel (ambientTube K) x v⟫_ℝ := by
  simp only [sphereRoundInner, sphereAmbientTangent_tubeMap]

/-- The actual zero-section metric in the angular longitudinal direction
retains the genuine knot speed, with Euclidean normal directions. -/
theorem ambientTube_zero_inner (K : Representative) (s : Circle) (a b : ℝ) (u v : E2) :
    ⟪mvfderiv sourceModel (ambientTube K) (s, (0 : E2))
        (a • DiagramReparametrization.angularDirection s, u),
      mvfderiv sourceModel (ambientTube K) (s, (0 : E2))
        (b • DiagramReparametrization.angularDirection s, v)⟫_ℝ =
      (‖angularTangent K s‖ ^ 2) * a * b + ⟪u, v⟫_ℝ := by
  simp only [ambientTube_mvfderiv_zero, map_smul, ← angularTangent_eq_mvfderiv]
  have htu := ((normalPlane_mem_iff K s _).mp (normalDirections_mem K s u)).2
  have htv := ((normalPlane_mem_iff K s _).mp (normalDirections_mem K s v)).2
  have hut : ⟪normalDirections K s u, angularTangent K s⟫_ℝ = 0 := by
    rw [real_inner_comm, htu]
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    htv, hut, mul_zero, add_zero, zero_add, real_inner_self_eq_norm_sq,
    (normalDirections K s).inner_map_map]
  ring

end KnotHolonomy.Dots.Development.SphereIntegration
