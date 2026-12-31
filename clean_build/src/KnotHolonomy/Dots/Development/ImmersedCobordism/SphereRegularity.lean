import KnotHolonomy.Dots.Development.ImmersedCobordism.SphereNormalization

/-! # Actual differential regularity of the ambient puncture sphere -/
noncomputable section
open Set Function Filter Manifold
open scoped Topology ContDiff Manifold NNReal
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType
local instance : Fact (Module.finrank ℝ E4 = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩

/-- Finite-dimensional Euclidean derivative injection transports through the actual tangent models. -/
theorem euclidean_mfderiv_injective {f : E4 → E4} {x : E4}
    (hf : Injective (fderiv ℝ f x)) : Injective (mfderiv 𝓘(ℝ, E4) 𝓘(ℝ, E4) f x) := by
  rw [mfderiv_eq_fderiv]
  exact (NormedSpace.fromTangentSpace (𝕜 := ℝ) (f x)).symm.injective.comp
    (hf.comp (NormedSpace.fromTangentSpace (𝕜 := ℝ) x).injective)

/-- The parametrized ambient boundary has injective actual manifold differential. -/
theorem coordinateSphereParameter_mfderiv_injective (e : OpenPartialHomeomorph E4 E4)
    (he : ContDiff ℝ ∞ e) (hpos : ∀ v ∈ e.source, 0 < LinearMap.det (fderiv ℝ e v).toLinearMap)
    {r : ℝ} (hr : 0 < r) (hsub : Metric.closedBall (0 : E4) r ⊆ e.source) (s : UnitS3) :
    Injective (mfderiv (𝓡 3) 𝓘(ℝ, E4) (coordinateSphereParameter e r) s) := by
  let S : E4 →L[ℝ] E4 := r • ContinuousLinearMap.id ℝ E4
  have hs : S (s : E4) ∈ e.source := by
    apply hsub
    simp [S, Metric.mem_closedBall, dist_zero_right, norm_smul, abs_of_pos hr,
      mem_sphere_zero_iff_norm.mp s.property]
  have hei : Injective (fderiv ℝ e (S (s : E4))) := by
    let L := (fderiv ℝ e (S (s : E4))).toContinuousLinearEquivOfDetNeZero (hpos _ hs).ne'
    exact L.injective
  have hSi : Injective S := smul_right_injective E4 hr.ne'
  have hci : Injective (mfderiv (𝓡 3) 𝓘(ℝ, E4) ((↑) : UnitS3 → E4) s) := by
    intro u v huv
    apply injective_mvfderiv_subtypeVal_sphere (E := E4) (n := 3) s
    exact congrArg (NormedSpace.fromTangentSpace (𝕜 := ℝ) (s : E4)) huv
  have hcd := (contMDiff_coe_sphere (E := E4) (n := 3) (m := ∞) s).mdifferentiableAt (by simp)
  have hSd := (S.contMDiff (n := ∞) (s : E4)).mdifferentiableAt (by simp)
  have hed := (he.contMDiff (S (s : E4))).mdifferentiableAt (by simp)
  change Injective (mfderiv (𝓡 3) 𝓘(ℝ, E4) (e ∘ (S ∘ ((↑) : UnitS3 → E4))) s)
  rw [mfderiv_comp s hed (hSd.comp s hcd), mfderiv_comp s hSd hcd]
  apply (euclidean_mfderiv_injective hei).comp
  apply Function.Injective.comp _ hci
  apply euclidean_mfderiv_injective
  simpa only [S.hasFDerivAt.fderiv] using hSi

/-- A smooth regular map of the actual unit S³ has genuine local immersion charts.
This constructs the normal form through the real stereographic source charts. -/
theorem unitSphere_isImmersion_of_injective_mfderiv {f : UnitS3 → E4}
    (hf : ContMDiff (𝓡 3) 𝓘(ℝ, E4) ∞ f)
    (hreg : ∀ s, Injective (mfderiv (𝓡 3) 𝓘(ℝ, E4) f s)) :
    IsImmersion (𝓡 3) 𝓘(ℝ, E4) ∞ f := by
  apply TauCeti.isImmersion_iff_forall_isImmersionAt.mpr
  intro x
  let A := EuclideanSpace ℝ (Fin 3)
  let c : OpenPartialHomeomorph UnitS3 A := chartAt A x
  have hx : x ∈ c.source := mem_chart_source A x
  have hc : c ∈ IsManifold.maximalAtlas (𝓡 3) ∞ UnitS3 := IsManifold.chart_mem_maximalAtlas x
  have hct : c.target = univ := by
    change (stereographic' (E := E4) 3 (-x)).target = univ
    exact stereographic'_target _
  have hcs : ContMDiff (𝓡 3) (𝓡 3) ∞ c.symm := by
    rw [← contMDiffOn_univ, ← hct]
    exact contMDiffOn_chart_symm
  have hg : ContDiff ℝ ∞ (f ∘ c.symm) := (hf.comp hcs).contDiff
  have hci : IsDiffImmersionAt (𝓡 3) (𝓡 3) c.symm (c x) :=
    IsDiffImmersionAt.of_injective_of_finiteDimensional
      ((mdifferentiable_chart (I := 𝓡 3) x).symm.mfderiv_injective (c.map_source hx))
  have hgi : Injective (fderiv ℝ (f ∘ c.symm) (c x)) := by
    have hd := (IsDiffImmersionAt.of_injective_of_finiteDimensional (hreg (c.symm (c x)))).comp hci
    intro u v huv
    apply (NormedSpace.fromTangentSpace (𝕜 := ℝ) (c x)).symm.injective
    apply hd.mfderiv_injective
    rw [mfderiv_eq_fderiv]
    change (NormedSpace.fromTangentSpace (𝕜 := ℝ) ((f ∘ c.symm) (c x))).symm
        (fderiv ℝ (f ∘ c.symm) (c x)
          ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (c x))
            ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (c x)).symm u))) =
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) ((f ∘ c.symm) (c x))).symm
        (fderiv ℝ (f ∘ c.symm) (c x)
          ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (c x))
            ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (c x)).symm v)))
    rw [(NormedSpace.fromTangentSpace (𝕜 := ℝ) (c x)).apply_symm_apply,
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) (c x)).apply_symm_apply]
    exact congrArg (NormedSpace.fromTangentSpace (𝕜 := ℝ) ((f ∘ c.symm) (c x))).symm huv

  exact KnotHolonomy.Unknotting.DiagramEquivalence.isImmersionAt_of_source_chart c hc hx
    (KnotHolonomy.Unknotting.DiagramEquivalence.isImmersionAt_of_injective_fderiv hg (c x) hgi)

/-- The actual sphere parametrization is a genuine smooth embedding in E4. -/
theorem coordinateSphereParameter_isSmoothEmbedding (e : OpenPartialHomeomorph E4 E4)
    (he : ContDiff ℝ ∞ e) (hpos : ∀ v ∈ e.source, 0 < LinearMap.det (fderiv ℝ e v).toLinearMap)
    {r : ℝ} (hr : 0 < r) (hsub : Metric.closedBall (0 : E4) r ⊆ e.source) :
    IsSmoothEmbedding (𝓡 3) 𝓘(ℝ, E4) ∞ (coordinateSphereParameter e r) :=
  ⟨unitSphere_isImmersion_of_injective_mfderiv (coordinateSphereParameter_smooth e he r)
    (coordinateSphereParameter_mfderiv_injective e he hpos hr hsub),
    coordinateSphereParameter_isEmbedding e hr hsub⟩

end KnotHolonomy.Dots.Development.ImmersedCobordism
