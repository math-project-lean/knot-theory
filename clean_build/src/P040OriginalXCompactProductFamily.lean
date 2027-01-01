import P040OriginalXPositiveSupport
import P040OriginalCompactProductFamily

universe uRaw36

/-! Actual PD05 compact product support families for every compact C in
the same original tube. H9 uniqueness is recorded independently of DG04
chain-representative independence, and different families agree on Delta(C). -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option maxRecDepth 8000
open Set Function CategoryTheory
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P040OriginalXGeometry
open KnotHolonomy.FullContracts20261013 FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open DG01 DG01.RationalCap DG07 PD05 P040DG03 P040DG06Product
attribute [local instance] GP031045V2.quotientTopology

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
variable (raw : ASDSetup.Raw.{uRaw36} d.disk n x.omega)
local notation "Y" => originalXTop x d n raw
local notation "T" => originalXTube x d n raw
local instance : T2Space Y := (actualGP02 x d n raw).hausdorff

theorem originalXCompactDiagonal_inside_tube (C : Set Y) : compactDiagonal C ⊆ T := by
  rintro _ ⟨p,_,rfl⟩
  exact originalXTube_diagonal x d n raw p

abbrev OriginalXCompactProductFamily (C : Set Y) :=
  PositiveCompactProductFamily (TopCat.of (Y × Y)) (compactDiagonal C) T
    (originalXProductOrientation x d n raw)

def originalXCompactProductFamily (C : Set Y) (hC : IsCompact C) :
    OriginalXCompactProductFamily x d n raw C :=
  Classical.choice (by
    obtain ⟨L,cov,hL,sub,h9,h8,z,hz⟩ := originalX_positive_product_support x d n raw
      (compactDiagonal C) T (compactDiagonal_isCompact C hC)
      (originalXTube_open x d n raw) (originalXCompactDiagonal_inside_tube x d n raw C)
    exact ⟨⟨L,cov,hL,sub,h9,h8,z,hz⟩⟩)

variable {x d n raw}

theorem OriginalXCompactProductFamily.H9_unique
    {C : Set (originalXTop x d n raw)} (F : OriginalXCompactProductFamily x d n raw C)
    (a b : supportH 9 F.carrier) : a = b :=
  F.higher_unique.elim a b

def OriginalXCompactProductFamily.onDiagonal
    {C : Set (originalXTop x d n raw)} (F : OriginalXCompactProductFamily x d n raw C) :
    supportH 8 (compactDiagonal C) :=
  supportRestriction 8 (F.covers.trans interior_subset) F.fundamental

/-- Two independently selected original finite families have an actual
common positive refinement, also with H9 uniqueness, inside their interiors. -/
theorem originalXCompactProductFamily_common_refinement
    {C : Set (originalXTop x d n raw)} (hC : IsCompact C)
    (F G : OriginalXCompactProductFamily x d n raw C) :
    ∃ H : OriginalXCompactProductFamily x d n raw C,
      H.carrier ⊆ F.carrier ∧ H.carrier ⊆ G.carrier := by
  let O := interior F.carrier ∩ interior G.carrier ∩ originalXTube x d n raw
  have ho : IsOpen O := (isOpen_interior.inter isOpen_interior).inter (originalXTube_open x d n raw)
  have hko : compactDiagonal C ⊆ O := fun q hq =>
    ⟨⟨F.covers hq,G.covers hq⟩,originalXCompactDiagonal_inside_tube x d n raw C hq⟩
  obtain ⟨L,cov,hL,sub,h9,h8,z,hz⟩ := originalX_positive_product_support x d n raw
    (compactDiagonal C) O (compactDiagonal_isCompact C hC) ho hko
  refine ⟨⟨L,cov,hL,fun q hq => (sub hq).2,h9,h8,z,hz⟩,?_,?_⟩
  · exact fun q hq => interior_subset (sub hq).1.1
  · exact fun q hq => interior_subset (sub hq).1.2

theorem OriginalXCompactProductFamily.onDiagonal_independent
    {C : Set (originalXTop x d n raw)} (hC : IsCompact C)
    (F G : OriginalXCompactProductFamily x d n raw C) :
    F.onDiagonal = G.onDiagonal := by
  obtain ⟨H,hHF,hHG⟩ := originalXCompactProductFamily_common_refinement hC F G
  have hf := restricted_positiveReadback 8 (originalXProductOrientation x d n raw) hHF F.positive
  have hg := restricted_positiveReadback 8 (originalXProductOrientation x d n raw) hHG G.positive
  have eq : supportRestriction 8 hHF F.fundamental = supportRestriction 8 hHG G.fundamental :=
    H.point_separates _ _ (fun p => (hf p).trans (hg p).symm)
  have r := congrArg (supportRestriction 8 (H.covers.trans interior_subset)) eq
  rw [supportRestriction_comp,supportRestriction_comp] at r
  exact r

#print axioms originalXCompactProductFamily
#print axioms OriginalXCompactProductFamily.H9_unique
#print axioms originalXCompactProductFamily_common_refinement
#print axioms OriginalXCompactProductFamily.onDiagonal_independent
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P040OriginalXGeometry
