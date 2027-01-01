import KnotHolonomy.ContractRevision20261026.NativeActualOriginalRadialWall

/-!
The actual relative target for the original full surface and the entire
original open-radius nonnegative ends. Remove precisely the two ORIGINAL
radial walls from the original ambient space. The original surface and both
full original open-end images lie in this open complement.

Each open-end branch is closed RELATIVE TO THIS COMPLEMENT: its inverse image
there is exactly the inverse image of the original closed end. The resulting
surface/end union is therefore closed in the same open ambient subspace.
No compactness of EndTime, smaller radius, positive-time restriction, new
normal lift, flow, normal map, or target conclusion is assumed.

These target-set facts do not themselves supply a normal inverse or an
injective shrinking. Those require the actual inverse gluing and local
invertibility of the SAME normal map on all original zero and end parameters.
Candidate source; no native execution or adoption is asserted here.
-/

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

open Set Function Topology
open scoped Topology
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 Completion
open KnotHolonomy.ContractRevision20261025.NativeActualClosedEndTubeRegion
open KnotHolonomy.ContractRevision20261026.NativeActualOriginalRadialWall

run_cmd do
  let env ← Lean.getEnv
  for name in #[
    `KnotHolonomy.ContractRevision20261026.NativeActualRelativeNormalTarget.originalWallComplement,
    `KnotHolonomy.ContractRevision20261026.NativeActualRelativeNormalTarget.mem_originalWallComplement,
    `KnotHolonomy.ContractRevision20261026.NativeActualRelativeNormalTarget.originalSurface_subset_wallComplement,
    `KnotHolonomy.ContractRevision20261026.NativeActualRelativeNormalTarget.originalOpenEnd_subset_wallComplement,
    `KnotHolonomy.ContractRevision20261026.NativeActualRelativeNormalTarget.originalRelativeSurfaceBranch,
    `KnotHolonomy.ContractRevision20261026.NativeActualRelativeNormalTarget.originalRelativeEndBranch,
    `KnotHolonomy.ContractRevision20261026.NativeActualRelativeNormalTarget.originalRelativeEndBranch_eq_closedEnd_preimage,
    `KnotHolonomy.ContractRevision20261026.NativeActualRelativeNormalTarget.originalRelativeSurfaceBranch_isClosed,
    `KnotHolonomy.ContractRevision20261026.NativeActualRelativeNormalTarget.originalRelativeEndBranch_isClosed,
    `KnotHolonomy.ContractRevision20261026.NativeActualRelativeNormalTarget.originalRelativeEndBranches_disjoint,
    `KnotHolonomy.ContractRevision20261026.NativeActualRelativeNormalTarget.originalRelativeTargetCore,
    `KnotHolonomy.ContractRevision20261026.NativeActualRelativeNormalTarget.originalRelativeTargetCore_eq_branches,
    `KnotHolonomy.ContractRevision20261026.NativeActualRelativeNormalTarget.originalRelativeTargetCore_eq_closed_union_preimage,
    `KnotHolonomy.ContractRevision20261026.NativeActualRelativeNormalTarget.originalRelativeTargetCore_isClosed,
    `KnotHolonomy.ContractRevision20261026.NativeActualRelativeNormalTarget.originalRelativeTargetCore_subtype_isClosedEmbedding
  ] do
    if env.contains name then
      throwError "Actual relative normal target declaration already has an owner: {name}"

namespace KnotHolonomy.ContractRevision20261026.NativeActualRelativeNormalTarget

variable {K : Representative} {d : ImmersedDisk K}

/-- The original ambient open subspace obtained by deleting exactly both
original radial walls. No normal-map image is used to define this set. -/
def originalWallComplement (d : ImmersedDisk K) : TopologicalSpace.Opens (Ambient d) :=
  ⟨(actualOriginalRadialWall d false ∪ actualOriginalRadialWall d true)ᶜ,
    ((actualOriginalRadialWall_isClosed d false).union
      (actualOriginalRadialWall_isClosed d true)).isOpen_compl⟩

theorem mem_originalWallComplement (d : ImmersedDisk K) (x : Ambient d) :
    x ∈ originalWallComplement d ↔
      x ∉ actualOriginalRadialWall d false ∧ x ∉ actualOriginalRadialWall d true := by
  change (¬ (x ∈ actualOriginalRadialWall d false ∨ x ∈ actualOriginalRadialWall d true)) ↔ _
  constructor
  · intro h
    exact ⟨fun hf => h (Or.inl hf), fun ht => h (Or.inr ht)⟩
  · rintro ⟨hf, ht⟩ (hwf | hwt)
    · exact hf hwf
    · exact ht hwt

/-- The ENTIRE original surface lies in the wall complement. -/
theorem originalSurface_subset_wallComplement (G : Geometry d) :
    range (surfaceMap d) ⊆ (originalWallComplement d : Set (Ambient d)) := by
  intro x hx
  apply (mem_originalWallComplement d x).mpr
  constructor
  · intro hw
    exact Set.disjoint_left.mp (actualOriginalRadialWall_disjoint_surface G false) hw hx
  · intro hw
    exact Set.disjoint_left.mp (actualOriginalRadialWall_disjoint_surface G true) hw hx

/-- Every original open-radius end point at EVERY original EndTime, including
zero, lies in that same complement. -/
theorem originalOpenEnd_subset_wallComplement (G : Geometry d) (side : Bool) :
    actualOriginalOpenEndTube d side ⊆ (originalWallComplement d : Set (Ambient d)) := by
  intro x hx
  rw [actualOriginalOpenEndTube_eq_closed_diff_bothWalls G side] at hx
  change x ∉ (actualOriginalRadialWall d false ∪ actualOriginalRadialWall d true)
  exact hx.2

/-- Literal original surface preimage under the subspace inclusion. -/
def originalRelativeSurfaceBranch (d : ImmersedDisk K) : Set (originalWallComplement d) :=
  (Subtype.val : originalWallComplement d → Ambient d) ⁻¹' range (surfaceMap d)

/-- Literal original full open-end preimage under the SAME inclusion. -/
def originalRelativeEndBranch (d : ImmersedDisk K) (side : Bool) :
    Set (originalWallComplement d) :=
  (Subtype.val : originalWallComplement d → Ambient d) ⁻¹' actualOriginalOpenEndTube d side

/-- Within the original wall complement, the open end has exactly the same
preimage as its original closed end. This equality supplies relative closedness. -/
theorem originalRelativeEndBranch_eq_closedEnd_preimage (G : Geometry d) (side : Bool) :
    originalRelativeEndBranch d side =
      (Subtype.val : originalWallComplement d → Ambient d) ⁻¹' actualClosedEndTube d side := by
  ext x
  change x.val ∈ actualOriginalOpenEndTube d side ↔ x.val ∈ actualClosedEndTube d side
  rw [actualOriginalOpenEndTube_eq_closed_diff_bothWalls G side]
  constructor
  · exact fun h => h.1
  · intro h
    have hx : x.val ∉ (actualOriginalRadialWall d false ∪ actualOriginalRadialWall d true) :=
      x.property
    exact ⟨h, hx⟩

theorem originalRelativeSurfaceBranch_isClosed (G : Geometry d) :
    IsClosed (originalRelativeSurfaceBranch d) :=
  G.surfaceClosed.preimage continuous_subtype_val

theorem originalRelativeEndBranch_isClosed (G : Geometry d) (side : Bool) :
    IsClosed (originalRelativeEndBranch d side) := by
  rw [originalRelativeEndBranch_eq_closedEnd_preimage G side]
  exact (actualClosedEndTube_isClosed d side).preimage continuous_subtype_val

/-- The two relative original end branches remain disjoint. -/
theorem originalRelativeEndBranches_disjoint (G : Geometry d) :
    Disjoint (originalRelativeEndBranch d false) (originalRelativeEndBranch d true) := by
  rw [originalRelativeEndBranch_eq_closedEnd_preimage G false,
    originalRelativeEndBranch_eq_closedEnd_preimage G true]
  apply Set.disjoint_left.mpr
  intro x hf ht
  have hf' : x.val ∈ actualClosedEndTube d false := hf
  have ht' : x.val ∈ actualClosedEndTube d true := ht
  exact Set.disjoint_left.mp (actualClosedEndTube_disjoint G) ht' hf'

/-- The exact target core in the wall complement: original surface plus both
entire original open-radius end images. -/
def originalRelativeTargetCore (d : ImmersedDisk K) : Set (originalWallComplement d) :=
  (Subtype.val : originalWallComplement d → Ambient d) ⁻¹'
    (range (surfaceMap d) ∪
      (actualOriginalOpenEndTube d false ∪ actualOriginalOpenEndTube d true))

theorem originalRelativeTargetCore_eq_branches (d : ImmersedDisk K) :
    originalRelativeTargetCore d =
      originalRelativeSurfaceBranch d ∪
        (originalRelativeEndBranch d false ∪ originalRelativeEndBranch d true) := rfl

/-- Exact equality with a closed ambient union AFTER restriction to the fixed
wall complement; no global closedness of an open-end image is asserted. -/
theorem originalRelativeTargetCore_eq_closed_union_preimage (G : Geometry d) :
    originalRelativeTargetCore d =
      (Subtype.val : originalWallComplement d → Ambient d) ⁻¹'
        (range (surfaceMap d) ∪ (actualClosedEndTube d false ∪ actualClosedEndTube d true)) := by
  rw [originalRelativeTargetCore_eq_branches,
    originalRelativeEndBranch_eq_closedEnd_preimage G false,
    originalRelativeEndBranch_eq_closedEnd_preimage G true]
  rfl

theorem originalRelativeTargetCore_isClosed (G : Geometry d) :
    IsClosed (originalRelativeTargetCore d) := by
  rw [originalRelativeTargetCore_eq_branches]
  exact (originalRelativeSurfaceBranch_isClosed G).union
    ((originalRelativeEndBranch_isClosed G false).union
      (originalRelativeEndBranch_isClosed G true))

/-- This is the closed target inclusion. A closed embedding of the original
normal parameter union still requires its separately proved homeomorphism
with this exact core, using the same normal map and actual glued inverse. -/
theorem originalRelativeTargetCore_subtype_isClosedEmbedding (G : Geometry d) :
    IsClosedEmbedding (Subtype.val : ↥(originalRelativeTargetCore d) → originalWallComplement d) :=
  (originalRelativeTargetCore_isClosed G).isClosedEmbedding_subtypeVal

end KnotHolonomy.ContractRevision20261026.NativeActualRelativeNormalTarget
end
