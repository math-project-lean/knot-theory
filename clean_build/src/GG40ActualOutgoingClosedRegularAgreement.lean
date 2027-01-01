import GG40ActualOutgoingClosedRegularLift
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
open Set Function Filter Topology
open scoped Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GG40OutgoingAuxiliary
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
open SourceActualSeifertCap SourceActualCapCyclicCover SourceCapBranchedTopology
open SourceActualCapSphereCoordinates SourceActualCapSphereRegularity SourceActualCapInteriorCollar
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment
open Geometry.GG25Canonical Geometry.GG01 KnotHolonomy.Family.KnotComplement

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)

def originalClosedRegularLiftSlice (z : ActualClosedRegularCapBase x d n) :
    C(unitInterval,CapCyclicComplementCover x d n) :=
  (originalClosedRegularActualLift x d n).comp
    ((ContinuousMap.id _).prodMk (ContinuousMap.const _ z))

theorem originalClosedRegularLiftSlice_zero (z : ActualClosedRegularCapBase x d n) :
    originalClosedRegularLiftSlice x d n z (0:unitInterval) =
      originalClosedRegularInitial x d n z :=
  (capCyclicCoverProjection_isCovering x d n).liftHomotopy_zero
    (originalClosedRegularCapTrace x d n) (originalClosedRegularInitial x d n)
    (originalClosedRegularCapTrace_zero x d n) z

theorem originalClosedRegularEnd_at_zero (z : ActualClosedRegularCapBase x d n)
    (hz : z.2.val = 0) :
    capCoverInclusion x d n (originalClosedRegularEnd x d n z) = z.1.val.val.1 := by
  let cov := capCyclicCoverProjection_isCovering x d n
  let gamma : C(unitInterval,SourceCapComplement x d) :=
    ContinuousMap.const _ (originalClosedRegularCapTrace x d n (0,z))
  have h0 : gamma (0:unitInterval) = capCyclicCoverProjection x d n
      (originalClosedRegularInitial x d n z) := originalClosedRegularCapTrace_zero x d n z
  have hl :
      originalClosedRegularLiftSlice x d n z =
        cov.liftPath gamma (originalClosedRegularInitial x d n z) h0 := by
    apply (cov.eq_liftPath_iff' h0).mpr
    refine ⟨?_,originalClosedRegularLiftSlice_zero x d n z⟩
    funext u
    change capCyclicCoverProjection x d n (originalClosedRegularActualLift x d n (u,z)) =
      originalClosedRegularCapTrace x d n (0,z)
    rw [originalClosedRegularActualLift_proj]
    apply Subtype.ext
    apply Subtype.ext
    change capSphereTimeMap x d (z.1.val.val.2,(u:ℝ)*z.2.val) =
      capSphereTimeMap x d (z.1.val.val.2,(0:ℝ)*z.2.val)
    rw [hz,mul_zero,zero_mul]
  have he := hl.trans (cov.liftPath_const h0)
  have hev : originalClosedRegularEnd x d n z = originalClosedRegularInitial x d n z :=
    DFunLike.congr_fun he (1:unitInterval)
  rw [hev,originalClosedRegularInitial_is_boundary]

def originalClosedRegularOldInput (z : ActualClosedRegularCapBase x d n)
    (hp : 0 < z.2.val) (hb : z.2.val < capAttachmentWidth x d) :
    regularCylinder x d n :=
  ⟨(z.1.val,⟨z.2.val,hp,hb⟩),z.1.property⟩

theorem originalClosedRegularInitial_agrees_old (z : ActualClosedRegularCapBase x d n)
    (hp : 0 < z.2.val) (hb : z.2.val < capAttachmentWidth x d) :
    originalClosedRegularInitial x d n z =
      (cylinderRegPoint x d n (originalClosedRegularOldInput x d n z hp hb)).val.1 := by
  apply capCoverInclusion_injective x d n
  rw [originalClosedRegularInitial_is_boundary]
  let v := originalClosedRegularOldInput x d n z hp hb
  let q : trueCapParam x d := (⟨v.val.1.val.2,v.property⟩,v.val.2)
  let a : capBranchedProjection x d n ⁻¹' {(sourceCapBoundaryInclusion x d q.1).val} :=
    ⟨v.val.1.val.1,Subtype.ext v.val.1.property⟩
  exact (congrArg Subtype.val ((regularFullCapFibre x d n
    (sourceCapBoundaryInclusion x d q.1)).apply_symm_apply a)).symm

theorem originalClosedRegularEnd_agrees_old (hn : 0<n) (z : ActualClosedRegularCapBase x d n)
    (hp : 0 < z.2.val) (hb : z.2.val < capAttachmentWidth x d) :
    capCoverInclusion x d n (originalClosedRegularEnd x d n z) =
      (actualFullCollarHomeomorph x d n hn (originalClosedRegularOldInput x d n z hp hb).val).val.2 := by
  let cov := capCyclicCoverProjection_isCovering x d n
  let A := actualBoundarySheetTotal x d n
  let pr : C(A,trueCapParam x d) := ⟨fun e=>e.val.2,continuous_snd.comp continuous_subtype_val⟩
  let f₀ : C(A,CapCyclicComplementCover x d n) :=
    ⟨fun e=>e.val.1,continuous_fst.comp continuous_subtype_val⟩
  let H : C(unitInterval × A,SourceCapComplement x d) := (actualCollarToBoundary x d).toContinuousMap.comp
    (ContinuousMap.fst.prodMk (pr.comp ContinuousMap.snd))
  have h0 (e : A) : H (0,e)=capCyclicCoverProjection x d n (f₀ e) :=
    ((actualCollarToBoundary x d).map_zero_left _).trans e.property.symm
  let L := cov.liftHomotopy H f₀ h0
  let v := originalClosedRegularOldInput x d n z hp hb
  let e : A := cylinderRegPoint x d n v
  let gamma : C(unitInterval,SourceCapComplement x d) :=
    H.comp ((ContinuousMap.id _).prodMk (ContinuousMap.const _ e))
  have hg0 : gamma (0:unitInterval) = capCyclicCoverProjection x d n (f₀ e) := h0 e
  let oldSlice : C(unitInterval,CapCyclicComplementCover x d n) :=
    L.comp ((ContinuousMap.id _).prodMk (ContinuousMap.const _ e))
  have old_eq : oldSlice = cov.liftPath gamma (f₀ e) hg0 := by
    apply (cov.eq_liftPath_iff' hg0).mpr
    refine ⟨?_,cov.liftHomotopy_zero H f₀ h0 e⟩
    funext u
    exact congrFun (cov.liftHomotopy_lifts H f₀ h0) (u,e)
  have new_eq : originalClosedRegularLiftSlice x d n z = cov.liftPath gamma (f₀ e) hg0 := by
    apply (cov.eq_liftPath_iff' hg0).mpr
    refine ⟨?_, (originalClosedRegularLiftSlice_zero x d n z).trans
      (originalClosedRegularInitial_agrees_old x d n z hp hb)⟩
    funext u
    change capCyclicCoverProjection x d n (originalClosedRegularActualLift x d n (u,z)) =
      gamma u
    rw [originalClosedRegularActualLift_proj]
    rfl
  have hEnd : originalClosedRegularEnd x d n z = L (1,e) :=
    DFunLike.congr_fun (new_eq.trans old_eq.symm) (1:unitInterval)
  have oldEnd : L (1,e) = (boundaryToInterior x d n e).val.1 := by
    rw [show L (1,e) = _ from cov.liftHomotopy_apply H f₀ h0 (1,e)]
    rfl
  change capCoverInclusion x d n (originalClosedRegularEnd x d n z) =
    (originalFullCollarForward x d n v.val).val.2
  rw [hEnd,oldEnd,actualForward_regular_cap x d n v]

end KnotHolonomy.ContractRevision20261117.SourceForward0306.GG40OutgoingAuxiliary
set_option pp.universes true
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.GG40OutgoingAuxiliary.originalClosedRegularLiftSlice
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.GG40OutgoingAuxiliary.originalClosedRegularLiftSlice_zero
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.GG40OutgoingAuxiliary.originalClosedRegularEnd_at_zero
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.GG40OutgoingAuxiliary.originalClosedRegularOldInput
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.GG40OutgoingAuxiliary.originalClosedRegularInitial_agrees_old
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.GG40OutgoingAuxiliary.originalClosedRegularEnd_agrees_old
