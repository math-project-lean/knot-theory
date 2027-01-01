import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25ActualCapCollarSheetTransport
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25Canonical
open KnotHolonomy.FullContracts20261013 FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceActualSeifertCap
open SourceActualCapCyclicCover SourceActualCapCyclicFibers SourceCapPositiveDeckMonodromy
open SourceActualCapPositiveDeck SourceActualCapPositiveMeridian
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open GG20 GG22 GG01
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
abbrev actualInteriorSheetTotal := Function.Pullback (capCyclicCoverProjection x d n) (trueCapInterior x d)
abbrev actualBoundarySheetTotal := Function.Pullback (capCyclicCoverProjection x d n) ((sourceCapBoundaryInclusion x d).comp ContinuousMap.fst : C(trueCapParam x d,SourceCapComplement x d))
def interiorToBoundary (v : actualInteriorSheetTotal x d n) : actualBoundarySheetTotal x d n :=
  ⟨(((actualCollarSheetEquiv x d n v.val.2).symm ⟨v.val.1,v.property⟩).val,v.val.2),
    ((actualCollarSheetEquiv x d n v.val.2).symm ⟨v.val.1,v.property⟩).property⟩
def boundaryToInterior (v : actualBoundarySheetTotal x d n) : actualInteriorSheetTotal x d n :=
  ⟨(((actualCollarSheetEquiv x d n v.val.2) ⟨v.val.1,v.property⟩).val,v.val.2),
    ((actualCollarSheetEquiv x d n v.val.2) ⟨v.val.1,v.property⟩).property⟩
theorem boundaryToInterior_continuous : Continuous (boundaryToInterior x d n) := by
  let cov := capCyclicCoverProjection_isCovering x d n
  let pr : C(actualBoundarySheetTotal x d n,trueCapParam x d) := ⟨fun e=>e.val.2,continuous_snd.comp continuous_subtype_val⟩
  let f₀ : C(actualBoundarySheetTotal x d n,CapCyclicComplementCover x d n) := ⟨fun e=>e.val.1,continuous_fst.comp continuous_subtype_val⟩
  let H : C(unitInterval × actualBoundarySheetTotal x d n,SourceCapComplement x d) := (actualCollarToBoundary x d).toContinuousMap.comp
    (ContinuousMap.fst.prodMk (pr.comp ContinuousMap.snd))
  have h0 (e : actualBoundarySheetTotal x d n) : H (0,e)=capCyclicCoverProjection x d n (f₀ e) :=
    ((actualCollarToBoundary x d).map_zero_left _).trans e.property.symm
  let L := cov.liftHomotopy H f₀ h0
  have c : Continuous (fun e : actualBoundarySheetTotal x d n=>L (1,e)) := L.continuous.comp (continuous_const.prodMk continuous_id)
  have eq (e : actualBoundarySheetTotal x d n) : L (1,e)=(boundaryToInterior x d n e).val.1 := by
    rw [show L (1,e)=_ from cov.liftHomotopy_apply H f₀ h0 (1,e)]; rfl
  have d := (c.congr eq).prodMk pr.continuous
  exact d.subtype_mk _
theorem interiorToBoundary_continuous : Continuous (interiorToBoundary x d n) := by
  let cov := capCyclicCoverProjection_isCovering x d n
  let pr : C(actualInteriorSheetTotal x d n,trueCapParam x d) := ⟨fun e=>e.val.2,continuous_snd.comp continuous_subtype_val⟩
  let f₀ : C(actualInteriorSheetTotal x d n,CapCyclicComplementCover x d n) := ⟨fun e=>e.val.1,continuous_fst.comp continuous_subtype_val⟩
  let H : C(unitInterval × actualInteriorSheetTotal x d n,SourceCapComplement x d) := (actualCollarToBoundary x d).symm.toContinuousMap.comp
    (ContinuousMap.fst.prodMk (pr.comp ContinuousMap.snd))
  have h0 (e : actualInteriorSheetTotal x d n) : H (0,e)=capCyclicCoverProjection x d n (f₀ e) :=
    ((actualCollarToBoundary x d).symm.map_zero_left _).trans e.property.symm
  let L := cov.liftHomotopy H f₀ h0
  have c : Continuous (fun e : actualInteriorSheetTotal x d n=>L (1,e)) := L.continuous.comp (continuous_const.prodMk continuous_id)
  have eq (e : actualInteriorSheetTotal x d n) : L (1,e)=(interiorToBoundary x d n e).val.1 := by
    rw [show L (1,e)=_ from cov.liftHomotopy_apply H f₀ h0 (1,e)]; rfl
  have d := (c.congr eq).prodMk pr.continuous
  exact d.subtype_mk _
def actualSheetCollarHomeomorph : actualBoundarySheetTotal x d n ≃ₜ actualInteriorSheetTotal x d n where
  toFun := boundaryToInterior x d n
  invFun := interiorToBoundary x d n
  left_inv e := Subtype.ext (Prod.ext (congrArg Subtype.val ((actualCollarSheetEquiv x d n e.val.2).symm_apply_apply ⟨e.val.1,e.property⟩)) rfl)
  right_inv e := Subtype.ext (Prod.ext (congrArg Subtype.val ((actualCollarSheetEquiv x d n e.val.2).apply_symm_apply ⟨e.val.1,e.property⟩)) rfl)
  continuous_toFun := boundaryToInterior_continuous x d n
  continuous_invFun := interiorToBoundary_continuous x d n
#print axioms actualSheetCollarHomeomorph
#print axioms boundaryToInterior_continuous
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25Canonical
