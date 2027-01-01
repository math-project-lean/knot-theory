import Watching036

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option quotPrecheck false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2700000
set_option maxRecDepth 13300
set_option synthInstance.maxHeartbeats 420000

namespace Knot036.Tail
open Set
open Filter
open Function
open Topology
open scoped Topology ContDiff
open KnotHolonomy.ContractRevision20261117.SourceForward0306

theorem descend_continuous {M : Type*} [TopologicalSpace M]
    (A : NativeAtlasData M) (L : NativeAtlasLaws A) (u : ℕ → M → ℝ)
    (f : A.Chart → A.Model → ℝ) (hf : ∀ i, ContinuousOn (f i) (A.domain i))
    (hw : ∀ i, watched (A.domain i) (fun k => u k ∘ A.projection i) (f i)) :
    ∃ g : M → ℝ, Continuous g ∧ ∀ i z, z ∈ A.domain i → g (A.projection i z) = f i z := by
  classical
  have hArrow (a : A.Arrow) :
      EqOn (f (A.sourceChart a)) (f (A.targetChart a) ∘ A.arrow a) (A.arrowDomain a) := by
    have hm : MapsTo (A.arrow a) (A.arrowDomain a) (A.domain (A.targetChart a)) :=
      fun _ hz => A.arrow_mem a _ hz
    have hPull := watch_pull (hw (A.targetChart a)) (A.domain_open _) (A.arrowDomain_open a)
      (A.arrow a) (A.arrow (L.inverse a)) hm (fun z hz => L.inverse_apply a z hz)
      (A.arrowDomain (L.inverse a)) (A.arrowDomain_open _) (fun _ hz => L.inverse_mem a _ hz)
      (A.arrow_smooth _)
    have hSource := watch_mono (hw (A.sourceChart a)) (A.arrowDomain_subset a)
    exact watch_identity hSource hPull (A.arrowDomain_open a) (fun _ t => t)
      ((hf _).mono (A.arrowDomain_subset a))
      ((hf _).comp (A.arrow_smooth a).continuousOn hm)
      (fun _ _ => continuous_id)
      (fun n z hz => congrArg (u n) (A.arrow_projection a z hz).symm)
  have hFibre (i j : A.Chart) (z y : A.Model) (hz : z ∈ A.domain i) (hy : y ∈ A.domain j)
      (he : A.projection i z = A.projection j y) : f i z = f j y := by
    obtain ⟨a, hi, hj, ha, hay⟩ := L.lift_complete i j z y hz hy he
    simpa only [Function.comp_apply, hi, hj, hay] using hArrow a ha
  choose i₀ z₀ hz₀ hproj using A.covers
  let g (p : M) : ℝ := f (i₀ p) (z₀ p)
  have hRead (i : A.Chart) (z : A.Model) (hz : z ∈ A.domain i) :
      g (A.projection i z) = f i z :=
    hFibre (i₀ (A.projection i z)) i (z₀ (A.projection i z)) z
      (hz₀ (A.projection i z)) hz (hproj (A.projection i z))
  refine ⟨g, ?_, hRead⟩
  rw [continuous_def]
  intro V hV
  apply isOpen_iff_mem_nhds.mpr
  intro p hp
  obtain ⟨i, z, hz, rfl⟩ := A.covers p
  let W := A.domain i ∩ (f i) ⁻¹' V
  have hW : IsOpen W := (continuousOn_open_iff (A.domain_open i)).mp (hf i) V hV
  have hImage : IsOpen (A.projection i '' W) := A.projection_open i W hW inter_subset_left
  have hzW : z ∈ W := by
    refine ⟨hz, ?_⟩
    change f i z ∈ V
    rw [← hRead i z hz]
    exact hp
  refine mem_of_superset (hImage.mem_nhds (mem_image_of_mem (A.projection i) hzW)) ?_
  rintro _ ⟨y, hy, rfl⟩
  change g (A.projection i y) ∈ V
  rw [hRead i y hy.1]
  exact hy.2

#print axioms descend_continuous

end Knot036.Tail
end
