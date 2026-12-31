import KnotHolonomy.Dots.Development.ImmersedCobordism.SignedExceptionalFrames
import Mathlib.Geometry.Manifold.SmoothEmbedding

/-! # Actual complex-oriented two-chart smooth structure on the exceptional sphere

The topology remains the inherited topology of the round Euclidean sphere.
-/
noncomputable section
open Set Function Filter Manifold Topology
open scoped Topology ContDiff Manifold NNReal ComplexConjugate
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.Dots.Development.ImmersedCobordism

theorem northSphere_to_south_source : (northSphereChart.symm.trans southSphereChart).source = {z : ℂ | z ≠ 0} := by
  ext z
  change (z ∈ univ ∧ blowupHeight (northSphere z) ≠ 1) ↔ z ≠ 0
  simp only [mem_univ, true_and, ne_eq, northSphere_height_eq_one_iff]

theorem southSphere_to_north_source : (southSphereChart.symm.trans northSphereChart).source = {z : ℂ | z ≠ 0} := by
  ext z
  change (z ∈ univ ∧ blowupHeight (southSphere z) ≠ -1) ↔ z ≠ 0
  simp only [mem_univ, true_and, ne_eq, southSphere_height_eq_neg_one_iff]

theorem northSphere_to_south_smooth : ContDiffOn ℝ ∞ (northSphereChart.symm.trans southSphereChart)
    (northSphereChart.symm.trans southSphereChart).source := by
  rw [northSphere_to_south_source]
  apply (contDiff_id.contDiffOn.inv (fun _ hz => hz) : ContDiffOn ℝ ∞ (fun z : ℂ => z⁻¹) {z | z ≠ 0}).congr
  intro z hz
  exact southSlope_northSphere z hz

theorem southSphere_to_north_smooth : ContDiffOn ℝ ∞ (southSphereChart.symm.trans northSphereChart)
    (southSphereChart.symm.trans northSphereChart).source := by
  rw [southSphere_to_north_source]
  apply (contDiff_id.contDiffOn.inv (fun _ hz => hz) : ContDiffOn ℝ ∞ (fun z : ℂ => z⁻¹) {z | z ≠ 0}).congr
  intro z hz
  exact northSlope_southSphere z hz

theorem sphere_self_transition_smooth (e : OpenPartialHomeomorph BlowupSphere ℂ) :
    ContDiffOn ℝ ∞ (e.symm.trans e) (e.symm.trans e).source := by
  apply contDiff_id.contDiffOn.congr
  intro z hz
  exact e.right_inv hz.1

instance blowupSphere_chartedSpace : ChartedSpace ℂ BlowupSphere where
  atlas := {northSphereChart, southSphereChart}
  chartAt s := if blowupHeight s ≠ -1 then northSphereChart else southSphereChart
  mem_chart_source s := by
    split_ifs with hs
    · exact hs
    · exact (blowupSphereCharts_cover s).resolve_left hs
  chart_mem_atlas s := by
    split_ifs <;> simp

instance blowupSphere_isManifold : IsManifold 𝓘(ℝ, ℂ) ∞ BlowupSphere := by
  apply isManifold_of_contDiffOn
  intro e e' he he'
  change e ∈ ({northSphereChart, southSphereChart} : Set _) at he
  change e' ∈ ({northSphereChart, southSphereChart} : Set _) at he'
  simp only [mem_insert_iff, mem_singleton_iff] at he he'
  simp only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm,
    range_id, preimage_id_eq, inter_univ, Function.id_comp, Function.comp_id]
  rcases he with rfl | rfl <;> rcases he' with rfl | rfl
  · exact sphere_self_transition_smooth _
  · exact northSphere_to_south_smooth
  · exact southSphere_to_north_smooth
  · exact sphere_self_transition_smooth _

theorem northSphereChart_mem_maximalAtlas : northSphereChart ∈ IsManifold.maximalAtlas 𝓘(ℝ, ℂ) ∞ BlowupSphere := by
  apply IsManifold.subset_maximalAtlas
  change northSphereChart ∈ ({northSphereChart, southSphereChart} : Set _)
  simp

theorem southSphereChart_mem_maximalAtlas : southSphereChart ∈ IsManifold.maximalAtlas 𝓘(ℝ, ℂ) ∞ BlowupSphere := by
  apply IsManifold.subset_maximalAtlas
  change southSphereChart ∈ ({northSphereChart, southSphereChart} : Set _)
  simp

theorem northSphere_smooth : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ northSphere :=
  contMDiffOn_univ.mp (contMDiffOn_symm_of_mem_maximalAtlas northSphereChart_mem_maximalAtlas)

theorem southSphere_smooth : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ southSphere :=
  contMDiffOn_univ.mp (contMDiffOn_symm_of_mem_maximalAtlas southSphereChart_mem_maximalAtlas)

/-- The existing zero-section map is a genuine immersion in these actual charts. -/
theorem exceptionalPoint_isImmersion : IsImmersion 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ × ℂ) ∞ exceptionalPoint := by
  apply IsImmersionOfComplement.isImmersion (F := ℂ)
  intro s
  rcases blowupSphereCharts_cover s with hs | hs
  · apply IsImmersionAtOfComplement.mk_of_charts (ContinuousLinearEquiv.refl ℝ (ℂ × ℂ))
      northSphereChart northBlowupChart hs hs northSphereChart_mem_maximalAtlas northBlowupChart_mem_maximalAtlas
    · intro t ht
      exact ht
    · intro z hz
      change northBlowupTo (exceptionalPoint (northSphere z)) = (z, 0)
      rw [← northExceptionalPatch_eq]
      exact northExceptionalPatch_chart z
  · apply IsImmersionAtOfComplement.mk_of_charts (ContinuousLinearEquiv.refl ℝ (ℂ × ℂ))
      southSphereChart southBlowupChart hs hs southSphereChart_mem_maximalAtlas southBlowupChart_mem_maximalAtlas
    · intro t ht
      exact ht
    · intro z hz
      change southBlowupTo (exceptionalPoint (southSphere z)) = (z, 0)
      rw [← southExceptionalPatch_eq]
      exact southExceptionalPatch_chart z

/-- A smooth embedding of the actual round sphere, derived from actual chart inclusions. -/
theorem exceptionalPoint_isSmoothEmbedding :
    IsSmoothEmbedding 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ × ℂ) ∞ exceptionalPoint :=
  ⟨exceptionalPoint_isImmersion, exceptionalPoint_isClosedEmbedding.isEmbedding⟩

end KnotHolonomy.Dots.Development.ImmersedCobordism
