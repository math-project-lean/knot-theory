import KnotHolonomy.Dots.Development.ImmersedCobordism.CollarTimeManifold

/-! # Genuine joint smoothness and exact commuting squares for the uniform collars -/
noncomputable section
open Set Function Filter Manifold
open scoped Topology ContDiff Manifold NNReal
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType

abbrev sphereCollarModel := (𝓡 3).prod (𝓡∂ 1)
abbrev sourceCollarModel := (𝓡 1).prod (𝓡∂ 1)

local instance : Fact (Module.finrank ℝ E4 = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩

theorem outerShellCollar_smooth (d : ImmersedDisk K) :
    ContMDiff sphereCollarModel (𝓡∂ 4) ∞ (outerShellCollar d) := by
  rw [ContMDiff.iff_comp_isImmersionOfComplement (puncturedSpace_inclusion_immersion d)]
  refine ⟨(outerShellCollar_isEmbedding d).continuous, ?_⟩
  have ht := (collarTime_value_smooth (uniformCollarWidth d)).comp
    (contMDiff_snd (I := 𝓡 3) (J := 𝓡∂ 1) (M := UnitS3) (N := CollarTime (uniformCollarWidth d)))
  have hs := (contMDiff_coe_sphere (E := E4) (n := 3) (m := ∞)).comp
    (contMDiff_fst (I := 𝓡 3) (J := 𝓡∂ 1) (M := UnitS3) (N := CollarTime (uniformCollarWidth d)))
  simpa only [Function.comp_def, outerShellCollar_val, Pi.smul_apply, Pi.sub_apply, Pi.add_apply, circlePoint] using! (contMDiff_const.sub ht).smul hs

theorem innerShellCollar_smooth (d : ImmersedDisk K) :
    ContMDiff sphereCollarModel (𝓡∂ 4) ∞ (innerShellCollar d) := by
  rw [ContMDiff.iff_comp_isImmersionOfComplement (puncturedSpace_inclusion_immersion d)]
  refine ⟨(innerShellCollar_isEmbedding d).continuous, ?_⟩
  have ht := (collarTime_value_smooth (uniformCollarWidth d)).comp
    (contMDiff_snd (I := 𝓡 3) (J := 𝓡∂ 1) (M := UnitS3) (N := CollarTime (uniformCollarWidth d)))
  have hs := (contMDiff_coe_sphere (E := E4) (n := 3) (m := ∞)).comp
    (contMDiff_fst (I := 𝓡 3) (J := 𝓡∂ 1) (M := UnitS3) (N := CollarTime (uniformCollarWidth d)))
  simpa only [Function.comp_def, innerShellCollar_val, Pi.smul_apply, Pi.sub_apply, Pi.add_apply, circlePoint] using!
    (punctureGeometry d).smooth.contMDiff.comp ((contMDiff_const.add ht).smul hs)

theorem outerSourceCollar_smooth (d : ImmersedDisk K) :
    ContMDiff sourceCollarModel (𝓡∂ 2) ∞ (outerSourceCollar d) := by
  rw [ContMDiff.iff_comp_isImmersionOfComplement (puncturedSource_inclusion_immersion d)]
  refine ⟨(outerSourceCollar_isEmbedding d).continuous, ?_⟩
  have ht := (collarTime_value_smooth (uniformCollarWidth d)).comp
    (contMDiff_snd (I := 𝓡 1) (J := 𝓡∂ 1) (M := Circle) (N := CollarTime (uniformCollarWidth d)))
  have hs := KnotHolonomy.Family.KnotBoundaryTorus.circleCoordinates_contMDiff.comp
    (contMDiff_fst (I := 𝓡 1) (J := 𝓡∂ 1) (M := Circle) (N := CollarTime (uniformCollarWidth d)))
  simpa only [Function.comp_def, outerSourceCollar_val, Pi.smul_apply, Pi.sub_apply, Pi.add_apply, circlePoint] using! (contMDiff_const.sub ht).smul hs

theorem innerSourceCollar_smooth (d : ImmersedDisk K) :
    ContMDiff sourceCollarModel (𝓡∂ 2) ∞ (innerSourceCollar d) := by
  rw [ContMDiff.iff_comp_isImmersionOfComplement (puncturedSource_inclusion_immersion d)]
  refine ⟨(innerSourceCollar_isEmbedding d).continuous, ?_⟩
  have ht := (collarTime_value_smooth (uniformCollarWidth d)).comp
    (contMDiff_snd (I := 𝓡 1) (J := 𝓡∂ 1) (M := Circle) (N := CollarTime (uniformCollarWidth d)))
  have hs := KnotHolonomy.Family.KnotBoundaryTorus.circleCoordinates_contMDiff.comp
    (contMDiff_fst (I := 𝓡 1) (J := 𝓡∂ 1) (M := Circle) (N := CollarTime (uniformCollarWidth d)))
  simpa only [Function.comp_def, innerSourceCollar_val, Pi.smul_apply, Pi.sub_apply, Pi.add_apply, circlePoint] using!
    contMDiff_const.add ((contMDiff_const.add ht).smul hs)

/-- The whole genuine outer source collar commutes with the actual knot product,
not only the boundary-time-zero square. -/
theorem puncturedMap_outer_collar (d : ImmersedDisk K)
    (w : Circle × CollarTime (uniformCollarWidth d)) :
    puncturedMap d (outerSourceCollar d w) = outerShellCollar d (K w.1, w.2) := by
  apply Subtype.ext
  rw [puncturedMap_val, outerSourceCollar_val, outerShellCollar_val]
  exact d.collar_eq _ ⟨by linarith [w.2.property.2, (uniformCollarWidth_properties d).2.2.1],
    by linarith [w.2.property.1]⟩ w.1

/-- The whole genuine inner source collar commutes with the fixed standard unknot
product in the actual positive ambient chart. -/
theorem puncturedMap_inner_collar (d : ImmersedDisk K)
    (w : Circle × CollarTime (uniformCollarWidth d)) :
    puncturedMap d (innerSourceCollar d w) = innerShellCollar d (unknotRepresentative w.1, w.2) := by
  apply Subtype.ext
  rw [puncturedMap_val, innerSourceCollar_val, innerShellCollar_val]
  simpa only [map_smul, sourcePlane_circlePoint, ambientKnot] using!
    ((punctureGeometry d).plane (((punctureGeometry d).radius + (w.2 : ℝ)) • circlePoint w.1)).symm

/-- Actual ambient collar separation also separates the entire source collar neighborhoods. -/
theorem source_collar_neighborhoods_disjoint (d : ImmersedDisk K) :
    Disjoint (outerSourceNeighborhood d) (innerSourceNeighborhood d) := by
  rw [Set.disjoint_left]
  intro x hxout hxin
  rw [← range_outerSourceCollar] at hxout
  rw [← range_innerSourceCollar] at hxin
  obtain ⟨u, hu⟩ := hxout
  obtain ⟨v, hv⟩ := hxin
  have hout : puncturedMap d x ∈ outerShellNeighborhood d := by
    rw [← hu, puncturedMap_outer_collar]
    exact (outerShellCollarHomeomorph d (K u.1, u.2)).property
  have hin : puncturedMap d x ∈ innerShellNeighborhood d := by
    rw [← hv, puncturedMap_inner_collar]
    exact (innerShellCollarHomeomorph d (unknotRepresentative v.1, v.2)).property
  exact Set.disjoint_left.mp (shell_collar_neighborhoods_disjoint d) hout hin

end KnotHolonomy.Dots.Development.ImmersedCobordism
