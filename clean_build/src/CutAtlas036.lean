import P053NativeCutoffWithin
import P053E28CoarseCutoff

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2200000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology CategoryTheory CategoryTheory.Limits
open scoped Topology Simplicial ContDiff
namespace Knot036.Box
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.Dots.SharedGeometry
open DifferentialGeometry.Topology
open scoped Manifold

open P038.Cutoffs P053E28

theorem coarse_cut {M : Type} [TopologicalSpace M] [T2Space M]
    (N : NativeAtlasData M) (B : NativeAtlasLaws N) (p : M) (U : Set M)
    (hU : IsOpen U) (hp : p ∈ U) :
    ∃ χ : M → ℝ, (∀ i, ContDiffOn ℝ ∞ (χ ∘ N.projection i) (N.domain i)) ∧
      (∀ x, 0 ≤ χ x ∧ χ x ≤ 1) ∧ (∀ x, x ∉ U → χ x = 0) ∧
        ∀ᶠ x in 𝓝 p, χ x = 1 := by
  obtain ⟨i, z, hz, hproj⟩ := N.covers p
  let V : Set N.Model := N.domain i ∩ N.projection i ⁻¹' U
  have hV : IsOpen V := by
    apply isOpen_iff_mem_nhds.mpr
    intro y hy
    have hDom := (N.domain_open i).mem_nhds hy.1
    have hAt := (N.projection_continuous i).continuousAt hDom
    have hPre := hAt.preimage_mem_nhds (hU.mem_nhds hy.2)
    exact inter_mem hDom hPre
  have hSub : V ⊆ N.domain i := fun _ hy => hy.1
  have hStable (k : ZMod (N.order i)) (y : N.Model) (hy : y ∈ V) : N.deck i k y ∈ V := by
    refine ⟨N.deck_mem i k y hy.1, ?_⟩
    change N.projection i (N.deck i k y) ∈ U
    rw [N.deck_projection i k y hy.1]
    exact hy.2
  have hzV : z ∈ V := ⟨hz, show N.projection i z ∈ U from hproj.symm ▸ hp⟩
  have hKV : ({z} : Set N.Model) ⊆ V := by
    intro y hy
    rw [Set.mem_singleton_iff.mp hy]
    exact hzV
  obtain ⟨c, hcV⟩ := P053.NativeCutoffWithin.exists_cutoff N i V hV hSub hStable
    {z} isCompact_singleton hKV
  have hLift : NativeLiftComplete N := B.lift_complete
  refine ⟨coarseCutoff c, coarseCutoff_native_smooth hLift c, coarseCutoff_range c, ?_, ?_⟩
  · intro x hx
    apply coarseCutoff_zero_outside c
    rintro ⟨y, hy, rfl⟩
    exact hx (hcV hy).2
  · have hPlateau : c.plateau ⊆ N.domain i := c.plateau_subset.trans c.carrier_subset
    have hOpen : IsOpen (N.projection i '' c.plateau) :=
      N.projection_open i c.plateau c.open_plateau hPlateau
    have hCenter : p ∈ N.projection i '' c.plateau :=
      ⟨z, c.contains (by simp), hproj⟩
    filter_upwards [hOpen.eventually_mem hCenter] with x hx
    obtain ⟨y, hy, rfl⟩ := hx
    exact (coarseCutoff_on c y (hPlateau hy)).trans (c.one y hy)

#print axioms coarse_cut

end Knot036.Box
end
