import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG18OverlapMaps
noncomputable section
set_option autoImplicit false
open Set
open scoped Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG18
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Family KnotTubularNeighborhood KnotTubeMap

def puncturedDomain (K : Representative) : Set Source :=
  {y | ‖y.2‖ < tubeRadius K ∧ y.2 ≠ 0}

/-- The actual S3 cover intersection and its exact punctured tube coordinates,
with both inverse readbacks, rather than an abstract homotopy type assertion. -/
def overlapHomeomorph (K : Representative) : Overlap K ≃ₜ ↑(puncturedDomain K) where
  toFun x := ⟨overlapCoordinates K x,
    (tubeCoordinates K (overlapToTube K x)).property,overlapCoordinates_nonzero K x⟩
  invFun y := ⟨((tubeHomeomorph K) ⟨y.val,y.property.1⟩).val,by
    constructor
    · change ((tubeHomeomorph K) ⟨y.val,y.property.1⟩).val ∉ Set.range K
      rw [tubeHomeomorph_apply]
      exact tubePoint_not_knot K y.val y.property.1 y.property.2
    · exact ((tubeHomeomorph K) ⟨y.val,y.property.1⟩).property⟩
  left_inv x := by
    apply Subtype.ext
    change ((tubeHomeomorph K) ((tubeHomeomorph K).symm (overlapToTube K x))).val = x.val
    exact congrArg Subtype.val ((tubeHomeomorph K).apply_symm_apply (overlapToTube K x))
  right_inv y := by
    apply Subtype.ext
    change ((tubeHomeomorph K).symm ((tubeHomeomorph K) ⟨y.val,y.property.1⟩)).val = y.val
    rw [(tubeHomeomorph K).symm_apply_apply]
  continuous_toFun := (overlapCoordinates_continuous K).subtype_mk _
  continuous_invFun := (continuous_subtype_val.comp
    ((tubeHomeomorph K).continuous.comp (continuous_subtype_val.subtype_mk _))).subtype_mk _

theorem overlapHomeomorph_torus (K : Representative) (p : KnotBoundaryTorus.TorusSource) :
    ((overlapHomeomorph K) (torusInOverlap K p)).val =
      (p.1,overlapRadius K • KnotBoundaryTorus.circleCoordinates p.2) :=
  overlapCoordinates_torus K p

end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG18
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG18.overlapHomeomorph
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG18.overlapHomeomorph_torus
