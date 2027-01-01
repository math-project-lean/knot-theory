import P040OriginalXProjectedCap
import P040CompactTubeExcision

universe uRaw36
/-! Every compact support in the original closed X, on the same actual
DG02 tube and the same constructed Thom cochain. Arbitrary original finite
positive families agree by actual PD05 common refinements, while H9 and
DG04 representative independence are recorded separately. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000
set_option maxRecDepth 8000
open Set CategoryTheory
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P040OriginalXGeometry
open KnotHolonomy.FullContracts20261013 FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open DG01 DG01.RationalCap DG07 P040DG03 P040DG06 P040DG06Glue P040DG06Product PD05 PD03Reentry1024
attribute [local instance] GP031045V2.quotientTopology
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
variable (raw : ASDSetup.Raw.{uRaw36} d.disk n x.omega)
local notation "Y" => originalXTop x d n raw
local notation "T" => originalXTube x d n raw
local instance : T2Space Y := (actualGP02 x d n raw).hausdorff
variable (C : Set (originalXTop x d n raw)) (hC : IsCompact C)

theorem originalXCompactDiagonal_subset : compactDiagonal C ⊆ originalXDiagonal x d n raw := by
  rintro _ ⟨p,_,rfl⟩
  rfl

theorem originalXTubeSupportAmbient_factor :
    tubeRelativeToSupport Y T C ≫ tubeSupportAmbient Y T C =
      P040Sigma.tubeToDiagonalPair Y T ≫ supportRestrictPair (originalXCompactDiagonal_subset x d n raw C) := by
  apply TopPair.hom_ext_of_fst
  rfl

def originalXCompactFamilyTubeClass (F : OriginalXCompactProductFamily x d n raw C) :
    (relQ (tubeFullSupportPair Y T C)).homology 8 :=
  (tubeSupportIso Y T C (originalXTube_open x d n raw) hC
    (originalXCompactDiagonal_inside_tube x d n raw C) 8).inv.hom
      (F.onDiagonal (x:=x) (d:=d) (n:=n) (raw:=raw) (C:=C))

theorem originalXCompactFamilyTubeClass_ambient (F : OriginalXCompactProductFamily x d n raw C) :
    (TopPair.singularHomologyMap (tubeSupportAmbient Y T C) coeff 8).hom
      (originalXCompactFamilyTubeClass x d n raw C hC F) =
        F.onDiagonal (x:=x) (d:=d) (n:=n) (raw:=raw) (C:=C) :=
  ConcreteCategory.congr_hom
    (tubeSupportIso Y T C (originalXTube_open x d n raw) hC
      (originalXCompactDiagonal_inside_tube x d n raw C) 8).inv_hom_id _

theorem originalXGlobalTubeClass_restrict
    (G : OriginalXGlobalProductFamily x d n raw)
    (F : OriginalXCompactProductFamily x d n raw C) :
    (TopPair.singularHomologyMap (tubeRelativeToSupport Y T C) coeff 8).hom
      (originalXGlobalTubeClass x d n raw G) =
        originalXCompactFamilyTubeClass x d n raw C hC F := by
  letI := tubeSupportAmbient_isIso Y T C (originalXTube_open x d n raw) hC
    (originalXCompactDiagonal_inside_tube x d n raw C) 8
  apply (ModuleCat.mono_iff_injective
    (TopPair.singularHomologyMap (tubeSupportAmbient Y T C) coeff 8)).mp inferInstance
  have h := congrArg (TopPair.singularHomologyFunctor coeff 8).map
    (originalXTubeSupportAmbient_factor x d n raw C)
  rw [Functor.map_comp,Functor.map_comp] at h
  have hv := ConcreteCategory.congr_hom h (originalXGlobalTubeClass x d n raw G)
  change (TopPair.singularHomologyMap (tubeSupportAmbient Y T C) coeff 8).hom
    ((TopPair.singularHomologyMap (tubeRelativeToSupport Y T C) coeff 8).hom
      (originalXGlobalTubeClass x d n raw G)) =
    supportRestriction 8 (originalXCompactDiagonal_subset x d n raw C)
      ((TopPair.singularHomologyMap (P040Sigma.tubeToDiagonalPair Y T) coeff 8).hom
        (originalXGlobalTubeClass x d n raw G)) at hv
  have hr := congrArg (supportRestriction 8 (originalXCompactDiagonal_subset x d n raw C))
    (originalXGlobalTubeClass_ambient x d n raw G)
  have hi : supportRestriction 8 (originalXCompactDiagonal_subset x d n raw C)
      (supportRestriction 8 (G.covers.trans interior_subset) G.fundamental) =
        F.onDiagonal (x:=x) (d:=d) (n:=n) (raw:=raw) (C:=C) := by
    rw [supportRestriction_comp]
    exact OriginalXCompactProductFamily.onDiagonal_independent
      (x:=x) (d:=d) (n:=n) (raw:=raw) (C:=C) hC
      (G.atCompact x d n raw C) F
  exact hv.trans (hr.trans (hi.trans (originalXCompactFamilyTubeClass_ambient x d n raw C hC F).symm))

def originalXCompactCapMap :
    (relQ (tubeFullSupportPair Y T C)).homology 8 →ₗ[ℚ] supportH (X:=Y) 4 C :=
  (TopPair.singularHomologyMap (tubeFirstSupportPair Y T C) coeff 4).hom.comp
    (publicHomologyCap (TopCat.of T) (tubeOffDiagonal Y T) (tubeBaseSupport Y T C)ᶜ
      SC20.actual PD01Data.actual PD02Data.actual 4 (originalXTubeThomCochain x d n raw)
      (originalXTubeThomCochain_closed x d n raw) (tubeOffDiagonal_open Y T)
      (tubeBaseSupport_closed Y T C hC.isClosed).isOpen_compl 4).hom

/-- The same original Thom cap on every compact C, independent of the
finite positive family and of the whole-diagonal family used to compute it. -/
theorem originalXCompactThomCap_normalization
    (G : OriginalXGlobalProductFamily x d n raw)
    (F : OriginalXCompactProductFamily x d n raw C) :
    originalXCompactCapMap x d n raw C hC (originalXCompactFamilyTubeClass x d n raw C hC F) =
      (PD06.absoluteRestriction Y 4 C).hom (originalXProjectedCapClass x d n raw G) := by
  let f := originalXCompactCapMap x d n raw C hC
  have hrestrict := originalXGlobalTubeClass_restrict x d n raw C hC G F
  have hcycle := congrArg (fun v : (relQ (tubeDiagonalPair T)).homology 8 =>
    f ((TopPair.singularHomologyMap (tubeRelativeToSupport Y T C) coeff 8).hom v))
      (originalXGlobalProductCycle_class x d n raw G)
  have hcap := projectedRelativeCap_support_readback Y T
    (originalXTubeThomCochain x d n raw) (originalXTubeThomCochain_closed x d n raw)
    (originalXGlobalProductCycle x d n raw G) (originalXGlobalProductRepresentative x d n raw G)
    (originalXGlobalProductRepresentative_readback x d n raw G) C hC.isClosed
  exact (congrArg f hrestrict).symm.trans (hcycle.symm.trans hcap)

theorem originalXAllCompactThomCap :
    originalXCompactCapMap x d n raw C hC
      (originalXCompactFamilyTubeClass x d n raw C hC (originalXCompactProductFamily x d n raw C hC)) =
      (PD06.absoluteRestriction Y 4 C).hom
        (originalXProjectedCapClass x d n raw (originalXGlobalProductFamily x d n raw)) :=
  originalXCompactThomCap_normalization x d n raw C hC _ _

/-- DG04 simultaneous degree-three gauge and degree-nine representative
independence for the actual projection on the same compact support. -/
theorem originalXCompact_representative_independence :
    TubeProjectedRepresentatives Y T C hC.isClosed 4 :=
  tubeProjectedRepresentatives Y T C hC.isClosed 4 (Or.inr rfl)

/-- PD05 H9 uniqueness is separate from the DG04 chain statement. -/
theorem originalXCompact_H9_unique
    (F : OriginalXCompactProductFamily x d n raw C) (a b : supportH 9 F.carrier) : a = b :=
  F.higher_unique.elim a b

/-- The actual excised input is also independent of the finite cover. -/
theorem originalXCompactFamilyTubeClass_independent
    (F G : OriginalXCompactProductFamily x d n raw C) :
    originalXCompactFamilyTubeClass x d n raw C hC F =
      originalXCompactFamilyTubeClass x d n raw C hC G := by
  exact (originalXGlobalTubeClass_restrict x d n raw C hC
    (originalXGlobalProductFamily x d n raw) F).symm.trans
      (originalXGlobalTubeClass_restrict x d n raw C hC (originalXGlobalProductFamily x d n raw) G)

#print axioms originalXGlobalTubeClass_restrict
#print axioms originalXCompactThomCap_normalization
#print axioms originalXAllCompactThomCap
#print axioms originalXCompact_representative_independence
#print axioms originalXCompact_H9_unique
#print axioms originalXCompactFamilyTubeClass_independent
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P040OriginalXGeometry
