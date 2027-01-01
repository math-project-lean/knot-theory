import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25AllPointTrueCollarEquivalence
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
open SourceActualCapPositiveDeck SourceCapFullDiskTransition SourceActualCapCyclicFibers SourceCapPositiveDeckMonodromy SourceActualCapPositiveMeridian
def capDeckAt (s : ClosedBall4) (a : capBranchedProjection x d n ⁻¹' {s}) : capBranchedProjection x d n ⁻¹' {s} :=
  ⟨capFilledPositiveDeck x d n a.val,(actualFullCapPositiveDeck_projection x d n a.val).trans a.property⟩
theorem capDeck_cast {s t : ClosedBall4} (h : s=t) (a : capBranchedProjection x d n ⁻¹' {s}) :
    Equiv.cast (congrArg (fun q : ClosedBall4=> ↥(capBranchedProjection x d n ⁻¹' {q})) h) (capDeckAt x d n s a) =
    capDeckAt x d n t (Equiv.cast (congrArg (fun q : ClosedBall4=> ↥(capBranchedProjection x d n ⁻¹' {q})) h) a) := by cases h; rfl
theorem regularFullCapFibre_clock (q : SourceCapComplement x d) (a : capCyclicCoverProjection x d n ⁻¹' {q}) :
    regularFullCapFibre x d n q (capPositiveDeckOnFiber x d n q a)=capDeckAt x d n q.val (regularFullCapFibre x d n q a) := rfl
theorem regularSphereCapFibre_clock (q : trueCapParam x d) (b : capBranchedProjection x d n ⁻¹' {sphereBall q.1.val}) :
    regularSphereCapFibre x d n q (capDeckAt x d n _ b)=capDeckAt x d n _ (regularSphereCapFibre x d n q b) := by
  let e := regularFullCapFibre x d n (sourceCapBoundaryInclusion x d q.1)
  obtain ⟨u,rfl⟩ := e.surjective b
  let m := actualCollarSheetEquiv x d n q
  have hm : m (capPositiveDeckOnFiber x d n _ u)=capPositiveDeckOnFiber x d n _ (m u) := actualCollarSheetEquiv_clock x d n q 1 u
  have he : capDeckAt x d n _ (e u)=e (capPositiveDeckOnFiber x d n _ u) := rfl
  have h : (trueCapInterior x d q).val=capOrdinaryBall x d (q.1.val,q.2) := Subtype.ext (actualInteriorPosting x d q)
  let C := Equiv.cast (congrArg (fun z : ClosedBall4=> ↥(capBranchedProjection x d n ⁻¹' {z})) h)
  let f := regularFullCapFibre x d n (trueCapInterior x d q)
  have post (z) : regularSphereCapFibre x d n q (e z)=C (f (m z)) := by
    change C (f (m (e.symm (e z))))=C (f (m z)); rw [e.symm_apply_apply]
  calc
    _ = regularSphereCapFibre x d n q (e (capPositiveDeckOnFiber x d n _ u)) := congrArg _ he
    _ = C (f (m (capPositiveDeckOnFiber x d n _ u))) := post _
    _ = C (capDeckAt x d n _ (f (m u))) := congrArg (fun z=>C (f z)) hm
    _ = capDeckAt x d n _ (C (f (m u))) := capDeck_cast x d n h _
    _ = _ := congrArg _ (post u).symm
theorem allOriginalCollarFibres_clock (q : UnitS3 × capAttachmentTimeOpen x d)
    (b : capBranchedProjection x d n ⁻¹' {sphereBall q.1}) :
    allOriginalCollarFibres x d n q (capDeckAt x d n _ b)=capDeckAt x d n _ (allOriginalCollarFibres x d n q b) := by
  classical
  by_cases h : q.1∈range d.representative
  · letI := uniqueOriginalAxisFibre x d n _ ((collarKnot_divisor x d q).mpr h)
    exact Subsingleton.elim _ _
  · unfold allOriginalCollarFibres; rw [dif_neg h]; exact regularSphereCapFibre_clock x d n (⟨q.1,h⟩,q.2) _
theorem actualFullCylinder_clock (hn : 0<n) (v : boundaryCylinder x d n) :
    originalFullCollarForward x d n (originalFullBoundaryDeck x d n hn v.1,v.2)=
      actualOutgoingFilledDeckHomeomorph x d n hn (originalFullCollarForward x d n v) := by
  let q := (v.1.val.2,v.2)
  let b : capBranchedProjection x d n ⁻¹' {sphereBall q.1} := ⟨v.1.val.1,Subtype.ext v.1.property⟩
  exact Subtype.ext (Prod.ext rfl (congrArg Subtype.val (allOriginalCollarFibres_clock x d n q b)))
#print axioms actualFullCylinder_clock
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25Canonical
