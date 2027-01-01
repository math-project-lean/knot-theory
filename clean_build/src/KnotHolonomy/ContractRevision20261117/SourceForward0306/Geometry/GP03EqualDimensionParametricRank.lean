import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GP03OriginalRetainedInDivisor
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Manifold Topology
open scoped Manifold ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GP03
variable {V W X Y : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
variable {V W X Y N T : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [TopologicalSpace T]
  [TopologicalSpace X] [ChartedSpace W X] [TopologicalSpace Y] [ChartedSpace V Y]
  [TopologicalSpace N] [ChartedSpace T N] (K : ModelWithCorners ℝ V T)
theorem actualPieceRank {f : N → Y} {j : Y → X} {p : N}
    (hs : ContMDiffAt K 𝓘(ℝ,V) ∞ f p) (hj : ContMDiffAt 𝓘(ℝ,V) 𝓘(ℝ,W) ∞ j (f p))
    (hi : Injective (mfderiv K 𝓘(ℝ,W) (j ∘ f) p)) :
    Injective (mfderiv 𝓘(ℝ,V) 𝓘(ℝ,W) j (f p)) := by
  rw [mfderiv_comp p (hj.mdifferentiableAt (by simp)) (hs.mdifferentiableAt (by simp))] at hi
  let A : V →L[ℝ] V := mfderiv K 𝓘(ℝ,V) f p
  let B : V →L[ℝ] W := mfderiv 𝓘(ℝ,V) 𝓘(ℝ,W) j (f p)
  change Injective (B ∘ A) at hi
  change Injective B
  have ha : Injective A := fun a b e => hi (congrArg B e)
  let L := LinearMap.linearEquivOfInjective A.toLinearMap ha (by rfl)
  have onto : Surjective A := L.surjective
  intro a b h
  obtain ⟨v,rfl⟩ := onto a
  obtain ⟨w,rfl⟩ := onto b
  exact congrArg A (hi h)
section
variable {M : Type*} [TopologicalSpace M] [ChartedSpace V M] [IsManifold 𝓘(ℝ,V) ∞ M] [IsManifold 𝓘(ℝ,V) ∞ Y]
theorem smoothOfLiftedCharts {f : M → Y} (hf : IsOpenEmbedding f)
    (hc : ∀ a : M, (chartAt V a).lift_openEmbedding hf ∈ atlas V Y) :
    ContMDiff 𝓘(ℝ,V) 𝓘(ℝ,V) ∞ f := by
  intro a
  let A := chartAt V a
  let L := A.lift_openEmbedding hf
  have hm : L ∈ IsManifold.maximalAtlas 𝓘(ℝ,V) ∞ Y := IsManifold.subset_maximalAtlas (hc a)
  have ha : a ∈ A.source := mem_chart_source V a
  have ht : A a ∈ L.target := by
    rw [OpenPartialHomeomorph.lift_openEmbedding_target]; exact A.map_source ha
  have hs : ContMDiffAt 𝓘(ℝ,V) 𝓘(ℝ,V) ∞ (L.symm ∘ A) a :=
    (contMDiffAt_symm_of_mem_maximalAtlas hm ht).comp a (contMDiffOn_chart.contMDiffAt (A.open_source.mem_nhds ha))
  apply hs.congr_of_eventuallyEq
  filter_upwards [A.open_source.mem_nhds ha] with z hz
  change f z = L.symm (A z)
  rw [OpenPartialHomeomorph.lift_openEmbedding_symm,Function.comp_apply,A.left_inv hz]
end
#print axioms actualPieceRank
#print axioms smoothOfLiftedCharts
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GP03
