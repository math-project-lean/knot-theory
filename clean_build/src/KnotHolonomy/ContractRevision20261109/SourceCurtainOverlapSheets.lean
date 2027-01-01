import KnotHolonomy.ContractRevision20261109.SourceCurtainSlitBaseRetraction
import KnotHolonomy.ContractRevision20261109.SourceCurtainFilledOpenCover

/-!
The actual U intersection V of the SAME filled cap is exactly the product
of the literal original slit fibre with the actual slit part of V_base.
Every sheet and every original physical projection is retained.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
open Set Function Manifold Filter Topology Metric
open scoped Topology Manifold ContDiff

namespace KnotHolonomy.ContractRevision20261109.SourceCurtainOverlapSheets
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013.FloerObjects KnotHolonomy.Geometry
open SourceEndpointContracts SourceActualSeifertCap SourceActualCapNormalCharts
open SourceActualCapRadialCurtain SourceActualCapSlitContraction SourceActualCapCyclicCover
open SourceActualCapSlitSheets SourceCapBranchedCarrier SourceCapBranchedTopology SourceCapFilledSlitHomology
open SourceCurtainPolarNeighborhood SourceCurtainFilledOpenCover SourceCurtainSlitBaseRetraction

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)

def filledSlitProductHomeomorph (n : ℕ) :
    CapSlitCoverFiber x d n × SourceCapSlit x d≃ₜcapFilledSlitSet x d n :=
  (capSlitSheetsHomeomorph x d n).trans (capFilledSlitHomeomorph x d n)

theorem filledSlitProductHomeomorph_value (n : ℕ)
    (q : CapSlitCoverFiber x d n × SourceCapSlit x d) :
    (filledSlitProductHomeomorph x d n q).val=
      capCoverInclusion x d n (capSlitSheet x d n q.1 q.2) := rfl

theorem filledSlitProductHomeomorph_projection (n : ℕ)
    (q : CapSlitCoverFiber x d n × SourceCapSlit x d) :
    (capBranchedProjection x d n (filledSlitProductHomeomorph x d n q).val).val=q.2.val := by
  change (capCyclicCoverProjection x d n (capSlitSheet x d n q.1 q.2)).val.val=q.2.val
  exact congrArg (fun z : SourceCapComplement x d=>z.val.val)
    (congrFun (capSlitSheet_projection x d n q.1) q.2)

def slitBaseToSlit : C(CurtainSlitBase x d,SourceCapSlit x d) where
  toFun y := ⟨y.val.val.val,y.val.val.property,y.property⟩
  continuous_toFun := (continuous_subtype_val.comp
    (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _

def overlapRawForward (n : ℕ) :
    C(CapSlitCoverFiber x d n × CurtainSlitBase x d,capFilledSlitSet x d n) :=
  ⟨fun q=>filledSlitProductHomeomorph x d n (q.1,slitBaseToSlit x d q.2),
    (filledSlitProductHomeomorph x d n).continuous.comp
      (continuous_fst.prodMk ((slitBaseToSlit x d).continuous.comp continuous_snd))⟩

theorem overlapRawForward_projection (n : ℕ) (q : CapSlitCoverFiber x d n × CurtainSlitBase x d) :
    (capBranchedProjection x d n (overlapRawForward x d n q).val).val=q.2.val.val.val :=
  filledSlitProductHomeomorph_projection x d n (q.1,slitBaseToSlit x d q.2)

def curtainOverlapSet (n : ℕ) : Set (CapFilledCarrier x d n) :=
  capFilledSlitSet x d n ∩ curtainFilledNeighborhood x d n

abbrev CurtainOverlap (n : ℕ) := curtainOverlapSet x d n

def overlapForward (n : ℕ) :
    C(CapSlitCoverFiber x d n × CurtainSlitBase x d,CurtainOverlap x d n) where
  toFun q := ⟨(overlapRawForward x d n q).val,(overlapRawForward x d n q).property,by
    change (capBranchedProjection x d n (overlapRawForward x d n q).val).val∈curtainAmbientNeighborhood x d
    rw [overlapRawForward_projection]
    exact q.2.val.property⟩
  continuous_toFun := (continuous_subtype_val.comp (overlapRawForward x d n).continuous).subtype_mk _

def overlapRawInverse (n : ℕ) :
    C(CurtainOverlap x d n,CapSlitCoverFiber x d n × SourceCapSlit x d) :=
  ⟨fun q=>(filledSlitProductHomeomorph x d n).symm ⟨q.val,q.property.1⟩,
    (filledSlitProductHomeomorph x d n).symm.continuous.comp (continuous_subtype_val.subtype_mk _)⟩

theorem overlapRawInverse_projection (n : ℕ) (q : CurtainOverlap x d n) :
    (overlapRawInverse x d n q).2.val=(capBranchedProjection x d n q.val).val := by
  have h := filledSlitProductHomeomorph_projection x d n (overlapRawInverse x d n q)
  have he := congrArg (fun z : capFilledSlitSet x d n=>(capBranchedProjection x d n z.val).val)
    ((filledSlitProductHomeomorph x d n).apply_symm_apply ⟨q.val,q.property.1⟩)
  exact h.symm.trans he

def overlapInverseBase (n : ℕ) (q : CurtainOverlap x d n) : CurtainSlitBase x d :=
  ⟨⟨⟨(overlapRawInverse x d n q).2.val,(overlapRawInverse x d n q).2.property.1⟩,by
    change (overlapRawInverse x d n q).2.val∈curtainAmbientNeighborhood x d
    rw [overlapRawInverse_projection]
    exact q.property.2⟩,(overlapRawInverse x d n q).2.property.2⟩

theorem overlapInverseBase_continuous (n : ℕ) : Continuous (overlapInverseBase x d n) :=
  (((continuous_subtype_val.comp (overlapRawInverse x d n).continuous.snd).subtype_mk _).subtype_mk _).subtype_mk _

def overlapInverse (n : ℕ) :
    C(CurtainOverlap x d n,CapSlitCoverFiber x d n × CurtainSlitBase x d) :=
  ⟨fun q=>((overlapRawInverse x d n q).1,overlapInverseBase x d n q),
    (overlapRawInverse x d n).continuous.fst.prodMk (overlapInverseBase_continuous x d n)⟩

def curtainOverlapSheetsHomeomorph (n : ℕ) :
    CapSlitCoverFiber x d n × CurtainSlitBase x d≃ₜCurtainOverlap x d n where
  toFun := overlapForward x d n
  invFun := overlapInverse x d n
  left_inv q := by
    have h : overlapRawInverse x d n (overlapForward x d n q)=(q.1,slitBaseToSlit x d q.2) :=
      (filledSlitProductHomeomorph x d n).symm_apply_apply (q.1,slitBaseToSlit x d q.2)
    apply Prod.ext
    · change (overlapRawInverse x d n (overlapForward x d n q)).1=q.1
      exact congrArg Prod.fst h
    · apply Subtype.ext
      apply Subtype.ext
      apply Subtype.ext
      exact congrArg (fun z : CapSlitCoverFiber x d n × SourceCapSlit x d=>z.2.val) h
  right_inv q := by
    apply Subtype.ext
    have hp : ((overlapInverse x d n q).1,slitBaseToSlit x d (overlapInverse x d n q).2)=
        overlapRawInverse x d n q := Prod.ext rfl (Subtype.ext rfl)
    change (filledSlitProductHomeomorph x d n
      ((overlapInverse x d n q).1,slitBaseToSlit x d (overlapInverse x d n q).2)).val=q.val
    rw [hp]
    exact congrArg Subtype.val
      ((filledSlitProductHomeomorph x d n).apply_symm_apply ⟨q.val,q.property.1⟩)
  continuous_toFun := (overlapForward x d n).continuous
  continuous_invFun := (overlapInverse x d n).continuous

theorem curtainOverlapSheetsHomeomorph_value (n : ℕ)
    (q : CapSlitCoverFiber x d n × CurtainSlitBase x d) :
    (curtainOverlapSheetsHomeomorph x d n q).val=
      capCoverInclusion x d n (capSlitSheet x d n q.1 (slitBaseToSlit x d q.2)) := rfl

theorem curtainOverlapSheetsHomeomorph_projection (n : ℕ)
    (q : CapSlitCoverFiber x d n × CurtainSlitBase x d) :
    (capBranchedProjection x d n (curtainOverlapSheetsHomeomorph x d n q).val).val=q.2.val.val.val :=
  overlapRawForward_projection x d n q

#print axioms curtainOverlapSheetsHomeomorph
#print axioms curtainOverlapSheetsHomeomorph_value
#print axioms curtainOverlapSheetsHomeomorph_projection
end KnotHolonomy.ContractRevision20261109.SourceCurtainOverlapSheets
