import KnotHolonomy.Geometry.SurfaceLocalGeometry
import KnotHolonomy.Unknotting.SphereChart
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace

/-!
The same actual physical map is a smooth immersion when all preferred-chart
parametrizations are smooth immersions. The tangent-space identifications are
explicit continuous linear equivalences; Sigma is not a normed vector space.
-/
noncomputable section
set_option autoImplicit false
universe u
open Set Function Filter Manifold IsManifold
open scoped Manifold ContDiff Topology

namespace KnotHolonomy.ProofExecution20261021.Task0304PhysicalAtlasImmersion

open KnotHolonomy.Geometry.SurfaceLocalGeometry (Plane)
open KnotHolonomy.Unknotting.SphereChart (E4)

theorem physical_atlas_smooth_immersion
    {Sigma : Type u} [TopologicalSpace Sigma] [ChartedSpace Plane Sigma]
    [IsManifold (𝓡 2) ∞ Sigma]
    (i : Sigma → E4) (hi : _root_.Topology.IsEmbedding i)
    (hparam : ∀ p : Sigma, ∀ q ∈ (chartAt Plane p).target,
      ContDiffAt ℝ ∞ (fun z : Plane => i ((chartAt Plane p).symm z)) q ∧
        Injective (fderiv ℝ (fun z : Plane => i ((chartAt Plane p).symm z)) q)) :
    ContMDiff (𝓡 2) 𝓘(ℝ, E4) ∞ i ∧
      ∀ p : Sigma, Injective (mfderiv (𝓡 2) 𝓘(ℝ, E4) i p) := by
  have hSmooth : ContMDiff (𝓡 2) 𝓘(ℝ, E4) ∞ i := by
    intro p
    refine contMDiffAt_iff.mpr ⟨hi.continuous.continuousAt, ?_⟩
    have hpsi : ContDiffAt ℝ ∞
        (fun z : Plane => i ((chartAt Plane p).symm z)) (chartAt Plane p p) :=
      (hparam p _ (mem_chart_target Plane p)).1
    simpa only [extChartAt_model_space_eq_id, PartialEquiv.refl_coe,
      extChartAt_coe, extChartAt_coe_symm, modelWithCornersSelf_coe,
      modelWithCornersSelf_coe_symm, Function.comp_def, id_eq,
      Set.range_id] using hpsi.contDiffWithinAt (s := Set.univ)
  refine ⟨hSmooth, ?_⟩
  intro p
  let c : OpenPartialHomeomorph Sigma Plane := chartAt Plane p
  let psi : Plane → E4 := fun z => i (c.symm z)
  have hp : p ∈ c.source := mem_chart_source Plane p
  have hq : c p ∈ c.target := c.map_source hp
  have hP : ContDiffAt ℝ ∞ psi (c p) ∧
      Injective (fderiv ℝ psi (c p)) := hparam p (c p) hq
  have hPsi : ContMDiffAt (𝓡 2) 𝓘(ℝ, E4) ∞ psi (c p) :=
    hP.1.contMDiffAt
  have hc : ContMDiffAt (𝓡 2) (𝓡 2) ∞ c p :=
    contMDiffAt_of_mem_maximalAtlas (I := 𝓡 2) (n := ∞)
      (IsManifold.chart_mem_maximalAtlas p) hp
  have hcInj : Injective (mfderiv (𝓡 2) (𝓡 2) c p) :=
    (mdifferentiable_chart (I := 𝓡 2) p).mfderiv_injective hp
  have hPsiInj : Injective (mfderiv (𝓡 2) 𝓘(ℝ, E4) psi (c p)) := by
    rw [mfderiv_eq_fderiv]
    exact (NormedSpace.fromTangentSpace (𝕜 := ℝ) (psi (c p))).symm.injective.comp
      (hP.2.comp (NormedSpace.fromTangentSpace (𝕜 := ℝ) (c p)).injective)
  have hCompInj : Injective (mfderiv (𝓡 2) 𝓘(ℝ, E4) (psi ∘ c) p) := by
    rw [mfderiv_comp p (hPsi.mdifferentiableAt (by simp))
      (hc.mdifferentiableAt (by simp))]
    exact hPsiInj.comp hcInj
  have heq : i =ᶠ[𝓝 p] (psi ∘ c) := by
    filter_upwards [c.open_source.mem_nhds hp] with y hy
    change i y = i (c.symm (c y))
    exact congrArg i (c.left_inv hy).symm
  have hderiv := Filter.EventuallyEq.mfderiv_eq
    (I := 𝓡 2) (I' := 𝓘(ℝ, E4)) heq
  rw [hderiv]
  exact (tangentSpaceCast 𝓘(ℝ, E4) ((psi ∘ c) p) (i p)).injective.comp hCompInj

end KnotHolonomy.ProofExecution20261021.Task0304PhysicalAtlasImmersion
