import KnotHolonomy.Dots.Development.ImmersedCobordism.GlobalBlowupRelation

/-! # Open transfer sets across the actual annulus attachments

The difficult direction uses the genuine nonexceptional attaching partial
homeomorphism. The exterior exclusion of centers supplies its nonzero hypothesis.
-/
noncomputable section
open Set Function Filter Manifold Topology
open scoped Topology ContDiff Manifold NNReal ComplexConjugate
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.SharedGeometry

def globalExteriorTransfer (d : ImmersedDisk K) (U : Set (GlobalLocalPieces d)) : Set (globalExteriorOpen d) :=
  {q | ∃ x ∈ U, (q.val : E4) = globalLocalMap d x}

def globalLocalTransfer (d : ImmersedDisk K) (U : Set (globalExteriorOpen d)) : Set (GlobalLocalPieces d) :=
  {x | ∃ q ∈ U, (q.val : E4) = globalLocalMap d x}

/-- The actual local map lands in the old shell, including before removing inner sites. -/
def globalLocalShellMap (d : ImmersedDisk K) (x : GlobalLocalPieces d) : PuncturedSpace d :=
  ⟨globalLocalMap d x, interior_subset (globalLocalMap_mem_shell_interior d x)⟩

theorem globalLocalShellMap_continuous (d : ImmersedDisk K) : Continuous (globalLocalShellMap d) :=
  (globalLocalMap_continuous d).subtype_mk _

theorem globalLocalTransfer_isOpen (d : ImmersedDisk K) (U : Set (globalExteriorOpen d)) (hU : IsOpen U) :
    IsOpen (globalLocalTransfer d U) := by
  have heq : globalLocalTransfer d U = globalLocalShellMap d ⁻¹' (Subtype.val '' U) := by
    ext x
    constructor
    · rintro ⟨q, hq, he⟩
      exact ⟨q, hq, Subtype.ext he⟩
    · rintro ⟨q, hq, he⟩
      exact ⟨q, hq, congrArg Subtype.val he⟩
  rw [heq]
  exact ((globalExteriorOpen d).isOpen.isOpenMap_subtype_val U hU).preimage (globalLocalShellMap_continuous d)

/-- A point over the exterior is in the source of the already constructed attaching diffeomorphism. -/
theorem globalLocal_mem_attachment_source (d : ImmersedDisk K) (q : globalExteriorOpen d)
    (x : GlobalLocalPieces d) (h : (q.val : E4) = globalLocalMap d x) :
    x.2.val ∈ (blowupAttachment (normalizedSiteChart (disjointDoublePointSites d x.1))).source :=
  ⟨globalLocal_nonexceptional_over_exterior d q x h, globalLocal_real_mem_chart d x.1 x.2⟩

def globalLocalOpenImage (d : ImmersedDisk K) (U : Set (GlobalLocalPieces d)) (y : ActualDoublePoint d) :
    Set LocalBlowup := Subtype.val '' ((fun x : globalLocalOpen d y => (⟨y, x⟩ : GlobalLocalPieces d)) ⁻¹' U)

theorem globalLocalOpenImage_isOpen (d : ImmersedDisk K) (U : Set (GlobalLocalPieces d)) (hU : IsOpen U)
    (y : ActualDoublePoint d) : IsOpen (globalLocalOpenImage d U y) :=
  (globalLocalOpen d y).isOpen.isOpenMap_subtype_val _ (hU.preimage continuous_sigmaMk)

/-- Transfer to the exterior is an explicit union of images under the actual attachment maps. -/
theorem globalExteriorTransfer_eq (d : ImmersedDisk K) (U : Set (GlobalLocalPieces d)) :
    globalExteriorTransfer d U =
      (fun q : globalExteriorOpen d => (q.val : E4)) ⁻¹'
        (⋃ y : ActualDoublePoint d,
          blowupAttachment (normalizedSiteChart (disjointDoublePointSites d y)) ''
            ((blowupAttachment (normalizedSiteChart (disjointDoublePointSites d y))).source ∩
              globalLocalOpenImage d U y)) := by
  ext q
  constructor
  · rintro ⟨⟨y, x⟩, hx, he⟩
    refine mem_iUnion.mpr ⟨y, x.val, ⟨globalLocal_mem_attachment_source d q ⟨y, x⟩ he, ⟨x, hx, rfl⟩⟩, ?_⟩
    exact he.symm
  · intro h
    obtain ⟨y, z, ⟨hz, x, hx, hxx⟩, he⟩ := mem_iUnion.mp h
    subst z
    exact ⟨⟨y, x⟩, hx, he.symm⟩

theorem globalExteriorTransfer_isOpen (d : ImmersedDisk K) (U : Set (GlobalLocalPieces d)) (hU : IsOpen U) :
    IsOpen (globalExteriorTransfer d U) := by
  rw [globalExteriorTransfer_eq]
  exact (isOpen_iUnion (fun y =>
    (blowupAttachment (normalizedSiteChart (disjointDoublePointSites d y))).isOpen_image_source_inter
      (globalLocalOpenImage_isOpen d U hU y))).preimage
        (continuous_subtype_val.comp continuous_subtype_val)

end KnotHolonomy.Dots.Development.ImmersedCobordism
