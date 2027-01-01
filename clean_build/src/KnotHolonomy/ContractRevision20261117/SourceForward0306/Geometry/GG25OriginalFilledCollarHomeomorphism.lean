import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25TwoSidedRegularSheetPosting
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25ActualAllBranchCollarLimits
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25Canonical
open KnotHolonomy.FullContracts20261013 FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceActualSeifertCap SourceActualCapCyclicCover SourceCapBranchedCarrier
open SourceCapBranchedTopology SourceActualCapInteriorCollar
open KnotHolonomy.ContractRevision20261110.SourceActualCapAttachment
open KnotHolonomy.Geometry.SeifertRadialPushIn (ClosedBall4)
open KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Family.KnotComplement GG01 GG22
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
open Filter
open scoped _root_.Topology
theorem cylinderReg_cont : Continuous (cylinderRegPoint x d n) := by
  let f (v : regularCylinder x d n) := v.val.1.val.1
  have cf : Continuous f := continuous_fst.comp (continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val))
  have noB (v : regularCylinder x d n) : f v∉range (capBranchInclusion x d n) := by
    intro h; have hd := (capBranchedProjection_divisor_iff x d n (f v)).mpr h
    have eq : (capBranchedProjection x d n (f v)).val=v.val.1.val.2.val := v.val.1.property
    rw [eq] at hd; exact v.property ((sphereKnot_divisor x d _).mp hd)
  have c1 : Continuous (fun v : regularCylinder x d n=>(cylinderRegPoint x d n v).val.1) :=
    (capUnfill_cont x d n f cf noB).congr (fun v => (regularFullCapFibre_inverse x d n (sourceCapBoundaryInclusion x d ⟨v.val.1.val.2,v.property⟩) ⟨v.val.1.val.1,Subtype.ext v.val.1.property⟩ (noB v)).symm)
  have c2 : Continuous (fun v : regularCylinder x d n=>(cylinderRegPoint x d n v).val.2) :=
    (((continuous_snd.comp (continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val))).subtype_mk _).prodMk
     (continuous_snd.comp continuous_subtype_val))
  exact (c1.prodMk c2).subtype_mk _
theorem interiorReg_cont : Continuous (interiorRegPoint x d n) := by
  let f (v : regularInterior x d n) := v.val.val.2
  have cf : Continuous f := continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val)
  have noB (v : regularInterior x d n) : f v∉range (capBranchInclusion x d n) := by
    intro h; have hd := (capBranchedProjection_divisor_iff x d n (f v)).mpr h
    have eq : (capBranchedProjection x d n (f v)).val=(capOrdinaryBall x d v.val.val.1).val := v.val.property
    rw [eq] at hd; exact v.property ((collarKnot_divisor x d _).mp hd)
  have c1 : Continuous (fun v : regularInterior x d n=>(interiorRegPoint x d n v).val.1) :=
    (capUnfill_cont x d n f cf noB).congr (fun v => (regularFullCapFibre_inverse x d n (trueCapInterior x d (⟨v.val.val.1.1,v.property⟩,v.val.val.1.2)) ⟨v.val.val.2,Subtype.ext (v.val.property.trans (actualInteriorPosting x d (⟨v.val.val.1.1,v.property⟩,v.val.val.1.2)).symm)⟩ (noB v)).symm)
  have c : Continuous (fun v : regularInterior x d n => v.val.val.1) := continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val)
  have c2 : Continuous (fun v : regularInterior x d n=>(interiorRegPoint x d n v).val.2) := (c.fst.subtype_mk _).prodMk c.snd
  exact (c1.prodMk c2).subtype_mk _
theorem fullForward_cont (hn : 0<n) : Continuous (originalFullCollarForward x d n) := by
  rw [continuous_iff_continuousAt]; intro v; by_cases h : v.1.val.2∈range d.representative
  · exact fullCollar_forward_axis_continuous x d n hn v h
  let O : Set (boundaryCylinder x d n) := {b | b.1.val.2∉range d.representative}
  have op : IsOpen O := (complementOpen d.representative).isOpen.preimage (continuous_snd.comp (continuous_subtype_val.comp continuous_fst))
  have c : Continuous (fun b : O=>originalFullCollarForward x d n b.val) := by
    have ccap := (capCoverInclusion_continuous x d n).comp ((continuous_fst.comp continuous_subtype_val).comp
      ((boundaryToInterior_continuous x d n).comp (cylinderReg_cont x d n)))
    have cr := ccap.congr (fun b=>(actualForward_regular_cap x d n b).symm)
    exact (((continuous_snd.comp (continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val))).prodMk
      (continuous_snd.comp continuous_subtype_val)).prodMk cr).subtype_mk _
  exact (continuousOn_iff_continuous_restrict.mpr c).continuousAt (op.mem_nhds h)
theorem fullBackward_cont (hn : 0<n) : Continuous (originalFullCollarBackward x d n) := by
  rw [continuous_iff_continuousAt]; intro v; by_cases h : v.val.1.1∈range d.representative
  · exact fullCollar_backward_axis_continuous x d n hn v h
  let O : Set (ActualOutgoingFilledSeam x d n) := {b | b.val.1.1∉range d.representative}
  have op : IsOpen O := (complementOpen d.representative).isOpen.preimage (continuous_fst.comp (continuous_fst.comp continuous_subtype_val))
  have c : Continuous (fun b : O=>originalFullCollarBackward x d n b.val) := by
    have ccap := (capCoverInclusion_continuous x d n).comp ((continuous_fst.comp continuous_subtype_val).comp
      ((interiorToBoundary_continuous x d n).comp (interiorReg_cont x d n)))
    have cr := ccap.congr (fun b=>(actualBackward_regular_cap x d n b).symm)
    have cq : Continuous (fun b : O=>b.val.val.1) := continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val)
    exact ((cr.prodMk cq.fst).subtype_mk _).prodMk cq.snd
  exact (continuousOn_iff_continuous_restrict.mpr c).continuousAt (op.mem_nhds h)
def actualFullCollarHomeomorph (hn : 0<n) : boundaryCylinder x d n ≃ₜ ActualOutgoingFilledSeam x d n where
  toEquiv := actualFullCollarBijection x d n
  continuous_toFun := fullForward_cont x d n hn
  continuous_invFun := fullBackward_cont x d n hn
#print axioms actualFullCollarHomeomorph
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25Canonical
