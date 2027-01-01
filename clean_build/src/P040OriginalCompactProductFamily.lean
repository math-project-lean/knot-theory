import P040ProductPositiveSupport
import P040OriginalCompactIndependence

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
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P040DG06Product
open KnotHolonomy.FullContracts20261013 FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open DG01 DG01.RationalCap DG07 PD05 P040DG03

def compactDiagonal {Y : Type} (C : Set Y) : Set (Y × Y) :=
  (fun p : Y => (p,p)) '' C

theorem compactDiagonal_isCompact {Y : Type} [TopologicalSpace Y]
    (C : Set Y) (hC : IsCompact C) : IsCompact (compactDiagonal C) :=
  hC.image (continuous_id.prodMk continuous_id)

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)
variable (raw : ASDSetup.Raw.{uRaw36} d.disk n x.omega)
local notation "Y" => doubleTop x d n hn
local notation "T" => originalTube x d n hn raw
local instance : T2Space Y := GC01.actualAuxiliaryDouble_hausdorff x d n hn

def originalProductOrientation : ∀ q : Y × Y, supportH 8 ({q} : Set (Y × Y)) :=
  primitivePointOrientation 8 PD04.literalEightClass
    (originalPositiveProductChart x d n hn) (originalPositiveProductChart_mem x d n hn)

theorem compactDiagonal_inside_tube (C : Set Y) : compactDiagonal C ⊆ T := by
  rintro _ ⟨p,_,rfl⟩
  exact originalTube_diagonal x d n hn raw p

structure PositiveCompactProductFamily (Z : TopCat.{0}) (K O : Set Z)
    (orientation : ∀ q : Z, supportH 8 ({q} : Set Z)) where
  carrier : Set Z
  covers : K ⊆ interior carrier
  compact : IsCompact carrier
  inside : carrier ⊆ O
  higher_unique : Subsingleton (supportH 9 carrier)
  point_separates : allPointRestrictionInjective 8 carrier
  fundamental : supportH 8 carrier
  positive : positiveReadback (X:=Z) 8 orientation (K:=carrier) fundamental

abbrev OriginalCompactProductFamily (C : Set Y) :=
  PositiveCompactProductFamily (TopCat.of (Y × Y)) (compactDiagonal C) T
    (originalProductOrientation x d n hn)

def originalCompactProductFamily (C : Set Y) (hC : IsCompact C) :
    OriginalCompactProductFamily x d n hn raw C :=
  Classical.choice (by
    obtain ⟨L,cov,hL,sub,h9,h8,z,hz⟩ := originalPositiveSupportFamily x d n hn raw
      (compactDiagonal C) T (compactDiagonal_isCompact C hC)
      (originalTube_open x d n hn raw) (compactDiagonal_inside_tube x d n hn raw C)
    exact ⟨⟨L,cov,hL,sub,h9,h8,z,hz⟩⟩)

variable {x d n hn raw}

theorem OriginalCompactProductFamily.H9_unique
    {C : Set (doubleTop x d n hn)} (F : OriginalCompactProductFamily x d n hn raw C)
    (a b : supportH 9 F.carrier) : a = b :=
  F.higher_unique.elim a b

def OriginalCompactProductFamily.onDiagonal
    {C : Set (doubleTop x d n hn)} (F : OriginalCompactProductFamily x d n hn raw C) :
    supportH 8 (compactDiagonal C) :=
  supportRestriction 8 (F.covers.trans interior_subset) F.fundamental

/-- Two independently selected original finite families have an actual
common positive refinement, also with H9 uniqueness, inside their interiors. -/
theorem originalCompactProductFamily_common_refinement
    {C : Set (doubleTop x d n hn)} (hC : IsCompact C)
    (F G : OriginalCompactProductFamily x d n hn raw C) :
    ∃ H : OriginalCompactProductFamily x d n hn raw C,
      H.carrier ⊆ F.carrier ∧ H.carrier ⊆ G.carrier := by
  let O := interior F.carrier ∩ interior G.carrier ∩ originalTube x d n hn raw
  have ho : IsOpen O := (isOpen_interior.inter isOpen_interior).inter (originalTube_open x d n hn raw)
  have hko : compactDiagonal C ⊆ O := fun q hq =>
    ⟨⟨F.covers hq,G.covers hq⟩,compactDiagonal_inside_tube x d n hn raw C hq⟩
  obtain ⟨L,cov,hL,sub,h9,h8,z,hz⟩ := originalPositiveSupportFamily x d n hn raw
    (compactDiagonal C) O (compactDiagonal_isCompact C hC) ho hko
  refine ⟨⟨L,cov,hL,fun q hq => (sub hq).2,h9,h8,z,hz⟩,?_,?_⟩
  · exact fun q hq => interior_subset (sub hq).1.1
  · exact fun q hq => interior_subset (sub hq).1.2

theorem OriginalCompactProductFamily.onDiagonal_independent
    {C : Set (doubleTop x d n hn)} (hC : IsCompact C)
    (F G : OriginalCompactProductFamily x d n hn raw C) :
    F.onDiagonal = G.onDiagonal := by
  obtain ⟨H,hHF,hHG⟩ := originalCompactProductFamily_common_refinement hC F G
  have hf := restricted_positiveReadback 8 (originalProductOrientation x d n hn) hHF F.positive
  have hg := restricted_positiveReadback 8 (originalProductOrientation x d n hn) hHG G.positive
  have eq : supportRestriction 8 hHF F.fundamental = supportRestriction 8 hHG G.fundamental :=
    H.point_separates _ _ (fun p => (hf p).trans (hg p).symm)
  have r := congrArg (supportRestriction 8 (H.covers.trans interior_subset)) eq
  rw [supportRestriction_comp,supportRestriction_comp] at r
  exact r

#print axioms originalCompactProductFamily
#print axioms OriginalCompactProductFamily.H9_unique
#print axioms originalCompactProductFamily_common_refinement
#print axioms OriginalCompactProductFamily.onDiagonal_independent
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P040DG06Product
