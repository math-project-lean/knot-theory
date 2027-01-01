import ActualIncoming767SignedFibres
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Function
open scoped Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG01
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SingularAnalysis NormalCone
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier SourceUnknotNormalCoordinates
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment SourceActualTwoCapGluing001 SourceActualIncomingAttachment001
open GG25Canonical GP01 GG13
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) 
open GG17
open SourceNativeDiskWinding SourceNativeDiskRadial SourceNativeProductAngleCover SourceCapLocalNativeLift
variable (n : ℕ) (hn : 0<n)
open SourceActualSeifertCap SourceActualCapCyclicCover
open KnotHolonomy.Geometry.SeifertRadialPushIn (ClosedBall4)
open SourceNativeDiskPositiveLift SourceActualCapPositiveDeck SourceActualCapCyclicFibers
open SourceCapPointMeridianCharacter SourceCapBranchedTopology
universe u
open ASDNormalConventions
variable (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hPositive : PositiveNormalConvention S) (p : Completion.Surface d.disk)
set_option quotPrecheck false
local notation "C" => (S.atlas.charts p).chart
local notation "G" => S.completion
set_option allowUnsafeReducibility true in
attribute [local reducible] IncomingNativeFilledSeam punctBox axisPlane
set_option warn.classDefReducibility false in
attribute [local instance] incomingNativeSeamTopology

open SourceCapFullDiskTransition SourceActualCapNativeCoverTransition



include hn hS hPositive in
theorem incoming767_actual_active_window_saturated (a : axisPlane) (ha : a.val∈(C).chart.source)
    (hp : (C).chart a.val∈range (originalCollarAmbient x d G false)) :
    ∃ r : ℝ,0<r ∧ ∃ U : Set (IncomingNativeFilledSeam x d n),IsOpen U ∧
      ∃ E : punctBox (a:=a) (R:=r) ≃ₜ U,
      (∀ q,(E q).val.val.2≠0 ∧ origPunctPos q∈OffAxisSource n C ∧
        originalCollarAmbient x d G false (E q).val.val.1=uniformizingMap G n C (origPunctPos q)) ∧
      (∀ k q,(E ((origPositive n)^[k] q)).val.val.1=(E q).val.val.1 ∧
        (E ((origPositive n)^[k] q)).val.val.2=
          (nativeNormalRotation (SourceFiniteFourier.deckRoot n))^[k] (E q).val.val.2) ∧
      (∀ q w,(E q).val.val.1=(E w).val.val.1 ↔ ∃ j : Fin n,q=(origPositive n)^[j.val] w) ∧
      ∀ β : ℝ,
        let W : Set (IncomingNativeFilledSeam x d n) :=
          (fun q => (E q).val) '' {q | (E q).val.val.1.2.val < β}
        (fun z : IncomingNativeFilledSeam x d n=>z.val.1) ⁻¹'
          ((fun z : IncomingNativeFilledSeam x d n=>z.val.1) '' W)=W := by
  obtain ⟨r,hr,U,hU,E,H,iter,fibre,sat⟩ := incoming767_actual_signed_finite_fibres x d n hn S hS hPositive p a ha hp
  refine ⟨r,hr,U,hU,E,H,iter,fibre,?_⟩
  intro β W
  apply Set.Subset.antisymm _ (Set.subset_preimage_image _ _)
  rintro z ⟨w,⟨q,hq,rfl⟩,hz⟩
  have mem : z∈U := sat z ⟨E q,hz.symm⟩
  let q' := E.symm ⟨z,mem⟩
  have eq : E q'=⟨z,mem⟩ := E.apply_symm_apply _
  refine ⟨q',?_,?_⟩
  · change (E q').val.val.1.2.val < β
    rw [eq]
    change z.val.1.2.val < β
    change (E q).val.val.1=z.val.1 at hz
    rw [←hz]
    exact hq
  · change (E q').val=z
    rw [eq]
#print axioms incoming767_actual_active_window_saturated
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG01
