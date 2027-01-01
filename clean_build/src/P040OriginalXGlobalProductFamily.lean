import P040OriginalXCompactProductFamily
import P040SigmaOriginalProductCycle
import P040OriginalProductCycle

universe uRaw36

/-! An independent actual PD05 family around the whole original-X
diagonal, excised into the same DG02 tube with exact cycle readback. -/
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
local instance : CompactSpace Y := (actualGP02 x d n raw).compact

abbrev originalXDiagonal : Set (Y × Y) := P040Sigma.diagonalSupport Y

theorem originalXDiagonal_compact : IsCompact (originalXDiagonal x d n raw) :=
  (P040Sigma.diagonalSupport_closed Y).isCompact

theorem originalXTube_diagonal_subset : originalXDiagonal x d n raw ⊆ T := by
  rintro ⟨p,q⟩ hpq
  change p=q at hpq
  subst q
  exact originalXTube_diagonal x d n raw p

abbrev OriginalXGlobalProductFamily :=
  PositiveCompactProductFamily (TopCat.of (Y × Y)) (originalXDiagonal x d n raw) T
    (originalXProductOrientation x d n raw)

def originalXGlobalProductFamily : OriginalXGlobalProductFamily x d n raw :=
  Classical.choice (by
    obtain ⟨L,cov,hL,sub,h9,h8,z,hz⟩ := originalX_positive_product_support x d n raw
      (originalXDiagonal x d n raw) T (originalXDiagonal_compact x d n raw)
      (originalXTube_open x d n raw) (originalXTube_diagonal_subset x d n raw)
    exact ⟨⟨L,cov,hL,sub,h9,h8,z,hz⟩⟩)

def OriginalXGlobalProductFamily.atCompact
    (F : OriginalXGlobalProductFamily x d n raw) (C : Set Y) :
    OriginalXCompactProductFamily x d n raw C where
  carrier := F.carrier
  covers := by
    rintro q ⟨p,_,rfl⟩
    exact F.covers rfl
  compact := F.compact
  inside := F.inside
  higher_unique := F.higher_unique
  point_separates := F.point_separates
  fundamental := F.fundamental
  positive := F.positive

def originalXGlobalTubeClass (F : OriginalXGlobalProductFamily x d n raw) :
    (relQ (tubeDiagonalPair T)).homology 8 :=
  (P040Sigma.tubeToDiagonalIso Y T (originalXTube_open x d n raw)
    (originalXTube_diagonal_subset x d n raw) 8).inv.hom
      (supportRestriction 8 (F.covers.trans interior_subset) F.fundamental)

theorem originalXGlobalTubeClass_ambient (F : OriginalXGlobalProductFamily x d n raw) :
    (TopPair.singularHomologyMap (P040Sigma.tubeToDiagonalPair Y T) coeff 8).hom
      (originalXGlobalTubeClass x d n raw F) =
        supportRestriction 8 (F.covers.trans interior_subset) F.fundamental :=
  ConcreteCategory.congr_hom
    (P040Sigma.tubeToDiagonalIso Y T (originalXTube_open x d n raw)
      (originalXTube_diagonal_subset x d n raw) 8).inv_hom_id _

theorem originalXGlobalTubeClass_positive
    (F : OriginalXGlobalProductFamily x d n raw) (p : Y) :
    (P040Sigma.tubePointRestriction Y T p 8).hom (originalXGlobalTubeClass x d n raw F) =
      originalXProductOrientation x d n raw (p,p) := by
  rw [P040Sigma.tubePointRestriction_factor]
  change supportRestriction 8 (P040Sigma.diagonalPointSubset Y p)
    ((TopPair.singularHomologyMap (P040Sigma.tubeToDiagonalPair Y T) coeff 8).hom
      (originalXGlobalTubeClass x d n raw F)) = _
  rw [originalXGlobalTubeClass_ambient]
  exact (restricted_positiveReadback 8 (originalXProductOrientation x d n raw)
    (F.covers.trans interior_subset) F.positive) ⟨(p,p),rfl⟩

def originalXGlobalProductCycle (F : OriginalXGlobalProductFamily x d n raw) :
    (relQ (tubeDiagonalPair T)).cycles 8 :=
  Classical.choose (homologyCycle_exists (tubeDiagonalPair T) (originalXGlobalTubeClass x d n raw F))

theorem originalXGlobalProductCycle_class (F : OriginalXGlobalProductFamily x d n raw) :
    ((relQ (tubeDiagonalPair T)).homologyπ 8).hom (originalXGlobalProductCycle x d n raw F) =
      originalXGlobalTubeClass x d n raw F :=
  Classical.choose_spec (homologyCycle_exists (tubeDiagonalPair T) (originalXGlobalTubeClass x d n raw F))

def originalXGlobalProductRepresentative (F : OriginalXGlobalProductFamily x d n raw) :
    (awQChains (TopCat.of T)).X 8 :=
  Classical.choose (absoluteRepresentative_exists (tubeDiagonalPair T) (originalXGlobalProductCycle x d n raw F))

theorem originalXGlobalProductRepresentative_readback (F : OriginalXGlobalProductFamily x d n raw) :
    (pairπ (tubeDiagonalPair T) 8).hom (originalXGlobalProductRepresentative x d n raw F) =
      ((relQ (tubeDiagonalPair T)).iCycles 8).hom (originalXGlobalProductCycle x d n raw F) :=
  Classical.choose_spec (absoluteRepresentative_exists (tubeDiagonalPair T) (originalXGlobalProductCycle x d n raw F))

#print axioms originalXGlobalProductFamily
#print axioms originalXGlobalTubeClass_positive
#print axioms originalXGlobalProductRepresentative_readback
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P040OriginalXGeometry
