import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG20
import KnotHolonomy.ContractRevision20261020.NativeEndParameterGeometry
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG20
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ContractRevision20261020 NativeEndParameterGeometry PositiveWeightSupply
open KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG18
variable {K : Representative} {d : ImmersedDisk K}

theorem actual_openEnd_surface_iff (G : Completion.Geometry d) (side : Bool)
    (p : UnitS3 × Completion.PositiveTime) :
    ASDGeometry.openEndMap side p ∈ Set.range (Completion.surfaceMap d) ↔
      p.1 ∈ Set.range (ASDGeometry.endKnot (K := K) side) := by
  cases side
  · exact Set.ext_iff.mp G.innerOpenEnd_surface_preimage p
  · exact Set.ext_iff.mp G.outerOpenEnd_surface_preimage p

abbrev ActualPuncturedEndSource (side : Bool) :=
  ExteriorOpen (ASDGeometry.endKnot (K := K) side) × Completion.PositiveTime

def physicalEndFromProduct (G : Completion.Geometry d) (side : Bool)
    (p : ActualPuncturedEndSource (K := K) side) : physicalEndOpen G side :=
  ⟨⟨ASDGeometry.openEndMap side (p.1.val,p.2),by
    intro h
    exact p.1.property ((actual_openEnd_surface_iff G side (p.1.val,p.2)).mp h)⟩,
    ⟨(p.1.val,p.2),rfl⟩⟩

def physicalEndToProduct (G : Completion.Geometry d) (side : Bool)
    (q : physicalEndOpen G side) : ActualPuncturedEndSource (K := K) side :=
  (physicalEndBoundary G side q,(physicalEndParameter G side q).2)

theorem physicalEndFromProduct_continuous (G : Completion.Geometry d) (side : Bool) :
    Continuous (physicalEndFromProduct G side) := by
  have h : Continuous (fun p : ActualPuncturedEndSource (K := K) side =>
      ASDGeometry.openEndMap side (p.1.val,p.2)) :=
    (actualOpenEnd_isOpenEmbedding G side).continuous.comp
    ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
  exact (h.subtype_mk _).subtype_mk _

theorem physicalEndToProduct_continuous (G : Completion.Geometry d) (side : Bool) :
    Continuous (physicalEndToProduct G side) := by
  have hc : Continuous (physicalEndParameter G side) :=
    (actualEndHomeomorph G side).symm.continuous.comp
      ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _)
  exact (hc.fst.subtype_mk _).prodMk hc.snd

theorem physicalEndToFrom (G : Completion.Geometry d) (side : Bool)
    (p : ActualPuncturedEndSource (K := K) side) :
    physicalEndToProduct G side (physicalEndFromProduct G side p)=p := by
  have he : physicalEndAmbientPoint G side (physicalEndFromProduct G side p) =
      actualEndHomeomorph G side (p.1.val,p.2) := by
    apply Subtype.ext
    rfl
  have hp : physicalEndParameter G side (physicalEndFromProduct G side p)=(p.1.val,p.2) := by
    unfold physicalEndParameter
    rw [he,Homeomorph.symm_apply_apply]
  apply Prod.ext
  · apply Subtype.ext
    exact congrArg Prod.fst hp
  · exact congrArg (fun z : UnitS3 × Completion.PositiveTime => z.2) hp

theorem physicalEndFromTo (G : Completion.Geometry d) (side : Bool) (q : physicalEndOpen G side) :
    physicalEndFromProduct G side (physicalEndToProduct G side q)=q := by
  apply Subtype.ext
  apply Subtype.ext
  exact physicalEndParameter_base G side q

/-- Literal original 4D physical punctured end, not merely the abstract knot
complement. The inverse is the retained actual end inverse and excludes the
original completed surface by the original geometry fields. -/
def actualPhysicalEndProduct (G : Completion.Geometry d) (side : Bool) :
    physicalEndOpen G side ≃ₜ ActualPuncturedEndSource (K := K) side where
  toFun := physicalEndToProduct G side
  invFun := physicalEndFromProduct G side
  left_inv := physicalEndFromTo G side
  right_inv := physicalEndToFrom G side
  continuous_toFun := physicalEndToProduct_continuous G side
  continuous_invFun := physicalEndFromProduct_continuous G side

end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG20
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG20.actual_openEnd_surface_iff
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG20.actualPhysicalEndProduct
