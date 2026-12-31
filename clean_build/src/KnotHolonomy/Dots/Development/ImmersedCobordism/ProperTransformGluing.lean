import KnotHolonomy.Dots.Development.ImmersedCobordism.ProperTransformPatches
import Mathlib.Topology.ContinuousMap.Basic

/-! # The actual smooth proper-transform map on the unchanged punctured source

This is ordinary gluing of the concrete old exterior map and signed actual axis
lifts over a proved open cover. Pairwise agreement is proved before the map is
defined; the source, its topology and its existing half-space atlas are unchanged.
-/
noncomputable section
open Set Function Filter Manifold Topology
open scoped Topology ContDiff Manifold NNReal
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.SharedGeometry

abbrev ProperTransformPatchIndex (d : ImmersedDisk K) := Option (ActualDoublePoint d × Bool)

def properTransformPatchOpen (d : ImmersedDisk K) :
    ProperTransformPatchIndex d → TopologicalSpace.Opens (PuncturedSource d)
  | none => properTransformExteriorOpen d
  | some a => properTransformSheetOpen d a

def properTransformPatchMap (d : ImmersedDisk K) (i : ProperTransformPatchIndex d) :
    properTransformPatchOpen d i → GlobalBlowup d :=
  match i with
  | none => properTransformExteriorMap d
  | some a => properTransformSheetMap d a

theorem properTransformPatchMap_smooth (d : ImmersedDisk K) (i : ProperTransformPatchIndex d) :
    ContMDiff (𝓡∂ 2) (𝓡∂ 4) ∞ (properTransformPatchMap d i) := by
  cases i with
  | none => exact properTransformExteriorMap_smooth d
  | some a => exact properTransformSheetMap_smooth d a

theorem properTransformPatch_agreement (d : ImmersedDisk K) (i j : ProperTransformPatchIndex d)
    (q : PuncturedSource d) (hi : q ∈ properTransformPatchOpen d i) (hj : q ∈ properTransformPatchOpen d j) :
    properTransformPatchMap d i ⟨q, hi⟩ = properTransformPatchMap d j ⟨q, hj⟩ := by
  cases i with
  | none =>
    cases j with
    | none => rfl
    | some a => exact properTransform_exterior_sheet_agree d a q hi hj
  | some a =>
    cases j with
    | none => exact (properTransform_exterior_sheet_agree d a q hj hi).symm
    | some b =>
      by_cases hab : a = b
      · subst b; rfl
      · exact (Set.disjoint_left.mp (properTransformSheetOpen_pairwise d hab) hi hj).elim

theorem properTransformPatch_cover (d : ImmersedDisk K) (q : PuncturedSource d) :
    ∃ i : ProperTransformPatchIndex d, (properTransformPatchOpen d i : Set (PuncturedSource d)) ∈ 𝓝 q := by
  rcases properTransform_source_cover d q with he | ⟨a, ha⟩
  · exact ⟨none, (properTransformExteriorOpen d).isOpen.mem_nhds he⟩
  · exact ⟨some a, (properTransformSheetOpen d a).isOpen.mem_nhds ha⟩

/-- The actual map, obtained by gluing concrete continuous maps with proved overlap equality. -/
def globalProperTransform (d : ImmersedDisk K) : C(PuncturedSource d, GlobalBlowup d) :=
  ContinuousMap.liftCover (fun i => (properTransformPatchOpen d i : Set (PuncturedSource d)))
    (fun i => ⟨properTransformPatchMap d i, (properTransformPatchMap_smooth d i).continuous⟩)
    (properTransformPatch_agreement d) (properTransformPatch_cover d)

theorem globalProperTransform_on_patch (d : ImmersedDisk K) (i : ProperTransformPatchIndex d)
    (q : properTransformPatchOpen d i) :
    globalProperTransform d q.val = properTransformPatchMap d i q :=
  ContinuousMap.liftCover_coe (S := fun i => (properTransformPatchOpen d i : Set (PuncturedSource d)))
    (φ := fun i => ⟨properTransformPatchMap d i, (properTransformPatchMap_smooth d i).continuous⟩)
    (hφ := properTransformPatch_agreement d) (hS := properTransformPatch_cover d) q

theorem globalProperTransform_on_exterior (d : ImmersedDisk K) (q : properTransformExteriorOpen d) :
    globalProperTransform d q.val = properTransformExteriorMap d q := globalProperTransform_on_patch d none q

theorem globalProperTransform_on_sheet (d : ImmersedDisk K) (a : ActualDoublePoint d × Bool)
    (q : properTransformSheetOpen d a) :
    globalProperTransform d q.val = properTransformSheetMap d a q := globalProperTransform_on_patch d (some a) q

/-- Genuine global smoothness follows locally from the actual smooth patch maps. -/
theorem globalProperTransform_smooth (d : ImmersedDisk K) :
    ContMDiff (𝓡∂ 2) (𝓡∂ 4) ∞ (globalProperTransform d) := by
  intro q
  obtain ⟨i, hi⟩ := properTransformPatch_cover d q
  let x : properTransformPatchOpen d i := ⟨q, mem_of_mem_nhds hi⟩
  apply (contMDiffAt_subtype_iff (U := properTransformPatchOpen d i) (x := x)).mp
  have heq : (fun z : properTransformPatchOpen d i => globalProperTransform d z.val) =
      properTransformPatchMap d i := funext (globalProperTransform_on_patch d i)
  rw [heq]
  exact properTransformPatchMap_smooth d i x

/-- The entire original punctured disk map factors through the actual blowdown. -/
theorem globalProperTransform_blowdown (d : ImmersedDisk K) (q : PuncturedSource d) :
    globalBlowdownToShell d (globalProperTransform d q) = puncturedMap d q := by
  rcases properTransform_source_cover d q with he | ⟨a, ha⟩
  · rw [globalProperTransform_on_exterior d ⟨q, he⟩]
    exact properTransformExteriorMap_blowdown d _
  · rw [globalProperTransform_on_sheet d a ⟨q, ha⟩]
    exact properTransformSheetMap_blowdown d a _

/-- Exact intrinsic-boundary preimage; the source and its old boundary are unchanged. -/
theorem globalProperTransform_boundary_preimage (d : ImmersedDisk K) :
    globalProperTransform d ⁻¹' (𝓡∂ 4).boundary (GlobalBlowup d) = (𝓡∂ 2).boundary (PuncturedSource d) := by
  ext q
  change (𝓡∂ 4).IsBoundaryPoint (globalProperTransform d q) ↔ _
  rw [globalBlowdown_boundary_iff, globalProperTransform_blowdown]
  exact Set.ext_iff.mp (puncturedMap_boundary_preimage d) q

end KnotHolonomy.Dots.Development.ImmersedCobordism
