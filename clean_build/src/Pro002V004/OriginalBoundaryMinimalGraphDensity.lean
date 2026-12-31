import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002NativeEndCore
import Mathlib.Analysis.Normed.Operator.Extend

noncomputable section
open Set Function
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development
open KnotHolonomy.Dots.Development.SingularAnalysis
open scoped Topology
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes true

namespace Pro002V004.OriginalBoundaryMinimalGraphDensity
universe u

/-- The unchanged compact boundary Hessian core parameterizes a dense
linear subspace of the very same minimal Hessian graph. Both graph entries
are its original L2 coefficient maps, with no new boundary domain. -/
theorem same_original_compact_boundary_graph_has_its_dense_literal_parameterization
    {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk nu omega) (hNu : 0 < (nu : ℝ))
    (side : Bool) (anchor : Circle) :
    let Kb := ASDGeometry.endKnot (K := K) side
    let Core := FixedCone.compactSmoothCore Kb (nu : ℝ) anchor
    let H := FixedCone.H Kb (nu : ℝ)
    let T : H →ₗ.[ℝ] H := FixedCone.minimalHessian Kb hNu anchor
      (S.boundary side).val (S.boundary side).property.1 (S.boundary side).property.2
    let read := FixedCone.compactCoreToH Kb anchor hNu
    let B := FixedCone.compactCoreHessian Kb anchor hNu
      (S.boundary side).val (S.boundary side).property.1 (S.boundary side).property.2
    ∃ e : Core →ₗ[ℝ] T.graph,
      DenseRange e ∧ ∀ u : Core, (e u : H × H) = (read u,read (B u)) := by
  intro Kb Core H T read B
  let g : Core →ₗ[ℝ] (H × H) := read.prod (read.comp B)
  have hClosure : T.graph = (LinearMap.range g).topologicalClosure :=
    FixedCone.minimalHessian_graph_submodule Kb hNu anchor
      (S.boundary side).val (S.boundary side).property.1 (S.boundary side).property.2
  have hMem (u : Core) : g u ∈ T.graph := by
    rw [hClosure]
    exact (LinearMap.range g).le_topologicalClosure (LinearMap.mem_range_self g u)
  let e : Core →ₗ[ℝ] T.graph := g.codRestrict T.graph hMem
  refine ⟨e,?_,fun _ => rfl⟩
  change Dense (Set.range e)
  rw [Subtype.dense_iff]
  intro x hx
  have hCoreClosure : x ∈ (LinearMap.range g).topologicalClosure := by
    rw [← hClosure]
    exact hx
  change x ∈ closure (Set.range g) at hCoreClosure
  apply (closure_mono ?_) hCoreClosure
  rintro y ⟨u,rfl⟩
  exact ⟨e u,⟨u,rfl⟩,rfl⟩

end Pro002V004.OriginalBoundaryMinimalGraphDensity
