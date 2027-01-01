import TE09PositiveCharts
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Manifold IsManifold Bundle
open scoped Topology ContDiff Manifold
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.TE09
universe u
variable {M : Type u} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold 𝓘(ℝ, Plane) ∞ M]

def tangentSectionMap (s : ∀y : M, TangentSpace 𝓘(ℝ, Plane) y) :
    M → TangentBundle 𝓘(ℝ, Plane) M := fun y => ⟨y, s y⟩

theorem SmoothBaseChart.contMDiffOn_section (a : SmoothBaseChart M)
    (s : ∀y : M, TangentSpace 𝓘(ℝ, Plane) y)
    (hs : ContDiffOn ℝ ∞ (a.tangentChart.coefficient s) a.1.target) :
    ContMDiffOn 𝓘(ℝ, Plane) 𝓘(ℝ, Plane).tangent ∞ (tangentSectionMap s) a.1.source := by
  let V : ∀u : Plane, TangentSpace 𝓘(ℝ, Plane) u :=
    fun u => (NormedSpace.fromTangentSpace u).symm (a.tangentChart.coefficient s u)
  have hv : ContMDiffOn 𝓘(ℝ, Plane) 𝓘(ℝ, Plane).tangent ∞
      (tangentSectionMap V) a.1.target := by
    apply contMDiffOn_vectorSpace_iff_contDiffOn.mpr
    convert! hs
  have ht := (contMDiffOn_symm_of_mem_maximalAtlas a.2).contMDiffOn_tangentMapWithin
    (m := ∞) (by simp) a.1.open_target.uniqueMDiffOn
  have hc := ht.comp hv (fun u hu => hu)
  have hc' := hc.comp (contMDiffOn_of_mem_maximalAtlas a.2) a.1.mapsTo
  refine hc'.congr ?_
  intro y hy
  change (⟨y, s y⟩ : TangentBundle 𝓘(ℝ, Plane) M) =
    ⟨a.1.symm (a.1 y), mfderivWithin 𝓘(ℝ, Plane) 𝓘(ℝ, Plane)
      a.1.symm a.1.target (a.1 y) (V (a.1 y))⟩
  rw [mfderivWithin_of_isOpen a.1.open_target (a.1.map_source hy)]
  change (⟨y, s y⟩ : TangentBundle 𝓘(ℝ, Plane) M) =
    ⟨a.1.symm (a.1 y), mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Plane) a.1.symm (a.1 y)
      ((a.tangentFrame (a.1.symm (a.1 y))) (s (a.1.symm (a.1 y))))⟩
  rw [a.1.left_inv hy, ← a.tangentFrame_symm_eq hy]
  simp
  exact ((a.tangentFrame y).symm_apply_apply (s y)).symm

/-- Smoothness in the actual chart-derivative frames is native smoothness of the tangent section. -/
theorem PositiveBaseAtlas.contMDiff_section (A : PositiveBaseAtlas M)
    (s : ∀y : M, TangentSpace 𝓘(ℝ, Plane) y) (hs : A.tangentAtlas.Smooth s) :
    ContMDiff 𝓘(ℝ, Plane) 𝓘(ℝ, Plane).tangent ∞ (tangentSectionMap s) := by
  intro y
  obtain ⟨i, hi⟩ := mem_iUnion.mp (A.cover (mem_univ y))
  exact ((A.chart i).contMDiffOn_section s (hs i)).contMDiffAt
    ((A.chart i).1.open_source.mem_nhds hi)

theorem orientedTangentAtlas_contMDiff_section (O : SmoothOrientation (n := 2) M)
    (s : ∀y : M, TangentSpace 𝓘(ℝ, Plane) y) (hs : (orientedTangentAtlas O).Smooth s) :
    ContMDiff 𝓘(ℝ, Plane) 𝓘(ℝ, Plane).tangent ∞ (tangentSectionMap s) :=
  (positiveBaseAtlas O).contMDiff_section s hs

end KnotHolonomy.ContractRevision20261117.SourceForward0306.TE09

#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.TE09.orientedTangentAtlas_contMDiff_section
