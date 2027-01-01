import P040SigmaOriginalProductSupport
import P040OriginalCompactProductFamily

universe uRaw36

/-! Actual PD05 compact product support families for every compact C in
the same original Sigma tube. H5 uniqueness is recorded independently of DG04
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
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P040Sigma
open KnotHolonomy.FullContracts20261013 FloerObjects Completion
open KnotHolonomy.ContractRevision20261109 KnotHolonomy.ContractRevision20261110
open SourceEndpointContracts SourceActualCapAttachment SourceActualTwoCapGluing001
open Geometry.GP01 Geometry.GP02 Geometry.GP03 DG01 DG01.RationalCap DG07 PD05 PD06
open P040DG06Product
attribute [local instance] quotientTopology

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
variable (raw : ASDSetup.Raw.{uRaw36} d.disk n x.omega)
local notation "Y" => sigmaTop x d n raw
local notation "T" => originalSigmaTube x d n raw
local instance : T2Space (OriginalSigma x d raw.completion) :=
  originalSigmaHausdorff x d raw.completion

theorem compactDiagonal_inside_tube (C : Set Y) : compactDiagonal C ⊆ T := by
  rintro _ ⟨p,_,rfl⟩
  exact originalSigmaTube_diagonal x d n raw p

structure PositiveCompactProductFamily (Z : TopCat.{0}) (K O : Set Z)
    (orientation : ∀ q : Z, supportH 4 ({q} : Set Z)) where
  carrier : Set Z
  covers : K ⊆ interior carrier
  compact : IsCompact carrier
  inside : carrier ⊆ O
  higher_unique : Subsingleton (supportH 5 carrier)
  point_separates : allPointRestrictionInjective 4 carrier
  fundamental : supportH 4 carrier
  positive : positiveReadback (X:=Z) 4 orientation (K:=carrier) fundamental

abbrev OriginalCompactProductFamily (C : Set Y) :=
  PositiveCompactProductFamily (TopCat.of (Y × Y)) (compactDiagonal C) T
    (originalSigmaProductOrientation x d n raw)

def originalCompactProductFamily (C : Set Y) (hC : IsCompact C) :
    OriginalCompactProductFamily x d n raw C :=
  Classical.choice (by
    obtain ⟨L,cov,hL,sub,h9,h8,z,hz⟩ := originalSigma_positive_product_support x d n raw
      (compactDiagonal C) T (compactDiagonal_isCompact C hC)
      (originalSigmaTube_open x d n raw) (compactDiagonal_inside_tube x d n raw C)
    exact ⟨⟨L,cov,hL,sub,h9,h8,z,hz⟩⟩)

variable {x d n raw}

theorem OriginalCompactProductFamily.H5_unique
    {C : Set (sigmaTop x d n raw)} (F : OriginalCompactProductFamily x d n raw C)
    (a b : supportH 5 F.carrier) : a = b :=
  F.higher_unique.elim a b

def OriginalCompactProductFamily.onDiagonal
    {C : Set (sigmaTop x d n raw)} (F : OriginalCompactProductFamily x d n raw C) :
    supportH 4 (compactDiagonal C) :=
  supportRestriction 4 (F.covers.trans interior_subset) F.fundamental

/-- Two independently selected original finite families have an actual
common positive refinement, also with H5 uniqueness, inside their interiors. -/
theorem originalCompactProductFamily_common_refinement
    {C : Set (sigmaTop x d n raw)} (hC : IsCompact C)
    (F G : OriginalCompactProductFamily x d n raw C) :
    ∃ H : OriginalCompactProductFamily x d n raw C,
      H.carrier ⊆ F.carrier ∧ H.carrier ⊆ G.carrier := by
  let O := interior F.carrier ∩ interior G.carrier ∩ originalSigmaTube x d n raw
  have ho : IsOpen O := (isOpen_interior.inter isOpen_interior).inter (originalSigmaTube_open x d n raw)
  have hko : compactDiagonal C ⊆ O := fun q hq =>
    ⟨⟨F.covers hq,G.covers hq⟩,compactDiagonal_inside_tube x d n raw C hq⟩
  obtain ⟨L,cov,hL,sub,h9,h8,z,hz⟩ := originalSigma_positive_product_support x d n raw
    (compactDiagonal C) O (compactDiagonal_isCompact C hC) ho hko
  refine ⟨⟨L,cov,hL,fun q hq => (sub hq).2,h9,h8,z,hz⟩,?_,?_⟩
  · exact fun q hq => interior_subset (sub hq).1.1
  · exact fun q hq => interior_subset (sub hq).1.2

theorem OriginalCompactProductFamily.onDiagonal_independent
    {C : Set (sigmaTop x d n raw)} (hC : IsCompact C)
    (F G : OriginalCompactProductFamily x d n raw C) :
    F.onDiagonal (x:=x) (d:=d) (n:=n) (raw:=raw) (C:=C) =
      G.onDiagonal (x:=x) (d:=d) (n:=n) (raw:=raw) (C:=C) := by
  obtain ⟨H,hHF,hHG⟩ := originalCompactProductFamily_common_refinement (x:=x) (d:=d) (n:=n) (raw:=raw) (C:=C) hC F G
  have hf := restricted_positiveReadback 4 (originalSigmaProductOrientation x d n raw) hHF F.positive
  have hg := restricted_positiveReadback 4 (originalSigmaProductOrientation x d n raw) hHG G.positive
  have eq : supportRestriction 4 hHF F.fundamental = supportRestriction 4 hHG G.fundamental :=
    H.point_separates _ _ (fun p => (hf p).trans (hg p).symm)
  have r := congrArg (supportRestriction 4 (H.covers.trans interior_subset)) eq
  rw [supportRestriction_comp,supportRestriction_comp] at r
  exact r

#print axioms originalCompactProductFamily
#print axioms OriginalCompactProductFamily.H5_unique
#print axioms originalCompactProductFamily_common_refinement
#print axioms OriginalCompactProductFamily.onDiagonal_independent
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P040Sigma
