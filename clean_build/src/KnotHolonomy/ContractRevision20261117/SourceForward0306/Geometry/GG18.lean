import KnotHolonomy.Family.KnotExteriorPeripheralLoops
noncomputable section
set_option autoImplicit false
open Set
open scoped Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG18
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Family
open KnotTubularNeighborhood KnotTubeMap KnotBoundaryTorus

/-- The open exterior-side of the S3 MV cover is the actual knot complement.
Its retained deformation retract to the compact exterior is kept explicitly,
not replaced by any homology rank assertion. -/
def exteriorOpen (K : Representative) : TopologicalSpace.Opens S3 := KnotComplement.complementOpen K

def tubularOpen (K : Representative) : TopologicalSpace.Opens S3 := tubeImageOpen K

abbrev ExteriorOpen (K : Representative) := ↑(exteriorOpen K)
abbrev TubeOpen (K : Representative) := ↑(tubularOpen K)
abbrev Overlap (K : Representative) := ↑((exteriorOpen K : Set S3) ∩ tubularOpen K)

theorem actual_open_cover (K : Representative) :
    (exteriorOpen K : Set S3) ∪ tubularOpen K = Set.univ := by
  apply Set.eq_univ_of_forall
  intro x
  by_cases hx : x ∈ Set.range K
  · exact Or.inr (knotImage_subset_tubeImage K hx)
  · exact Or.inl hx

/-- Actual inverse of the previously constructed tube of this same knot. -/
def tubeCoordinates (K : Representative) (x : TubeOpen K) : ↑(tubeDomainOpen K) :=
  (tubeHomeomorph K).symm x

theorem tubeCoordinates_readback (K : Representative) (x : TubeOpen K) :
    tubeMap K (tubeCoordinates K x).val = x.val := by
  have h := congrArg Subtype.val ((tubeHomeomorph K).apply_symm_apply x)
  simpa only [tubeCoordinates,tubeHomeomorph_apply] using h

/-- Longitudinal circle projection on the actual S3 tube. -/
def tubeProjection (K : Representative) : C(TubeOpen K,Circle) where
  toFun x := (tubeCoordinates K x).val.1
  continuous_toFun := continuous_fst.comp
    (continuous_subtype_val.comp (tubeHomeomorph K).symm.continuous)

/-- The actual given knot, as a section into its tube, not a new embedding. -/
def tubeCore (K : Representative) : C(Circle,TubeOpen K) where
  toFun s := (tubeHomeomorph K) ⟨(s,0), by
    change ‖(0 : KnotNormalTwoFrame.E2)‖ < tubeRadius K
    simpa using tubeRadius_pos K⟩
  continuous_toFun := (tubeHomeomorph K).continuous.comp
    ((continuous_id.prodMk continuous_const).subtype_mk _)

theorem tubeCore_same_original_knot (K : Representative) (s : Circle) :
    (tubeCore K s).val = K s := by
  change ((tubeHomeomorph K) _).val = _
  rw [tubeHomeomorph_apply,tubeMap_zero]

theorem tubeProjection_core (K : Representative) (s : Circle) :
    tubeProjection K (tubeCore K s) = s := by
  change (((tubeHomeomorph K).symm ((tubeHomeomorph K) _)).val).1 = s
  rw [(tubeHomeomorph K).symm_apply_apply]

/-- Literal compact-exterior homotopy retained on the open exterior side. -/
def actualExteriorHomotopyEquiv (K : Representative) :
    ContinuousMap.HomotopyEquiv (KnotExterior.Exterior K) (ExteriorOpen K) :=
  KnotExteriorRetraction.exteriorHomotopyEquiv K

end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG18
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG18.actual_open_cover
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG18.tubeCore_same_original_knot
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG18.tubeProjection_core
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG18.actualExteriorHomotopyEquiv
