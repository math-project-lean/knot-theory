import ActualOutgoingSignedFibres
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
attribute [local reducible] ActualOutgoingFilledSeam punctBox axisPlane
set_option warn.classDefReducibility false in
attribute [local instance] incomingNativeSeamTopology

open SourceCapFullDiskTransition


include hn hS hPositive in
theorem outgoing758_actual_active_window_saturated (a : axisPlane) (ha : a.val∈(C).chart.source)
    (hp : (C).chart a.val∈range (originalCollarAmbient x d G true)) :
    ∃ r : ℝ,0<r ∧ ∃ U : Set (ActualOutgoingFilledSeam x d n),IsOpen U ∧
      ∃ E : punctBox (a:=a) (R:=r) ≃ₜ U,
      (∀ q, originalCollarAmbient x d G true (E q).val.val.1 = uniformizingMap G n C (origPunctPos q)) ∧
      (∀ k q, (E ((origPositive n)^[k] q)).val.val.2 =
        (capFilledPositiveDeck x d n)^[k] (E q).val.val.2) ∧
      (∀ q w, capBranchedProjection x d n (E q).val.val.2 =
        capBranchedProjection x d n (E w).val.val.2 ↔
        ∃ j : Fin n,q=(origPositive n)^[j.val] w) ∧
      (∀ k q,(E ((origPositive n)^[k] q)).val.val.1=(E q).val.val.1) ∧
      ∀ β : ℝ,
        let W : Set (CapFilledCarrier x d n) :=
          (fun q => (E q).val.val.2) '' {q | (E q).val.val.1.2.val < β}
        capBranchedProjection x d n ⁻¹' (capBranchedProjection x d n '' W)=W := by
  obtain ⟨r,hr,U,hU,E,post,iter,fibre,sat⟩ := outgoing758_actual_signed_finite_fibres x d n hn S hS hPositive p a ha hp
  refine ⟨r,hr,U,hU,E,post,iter,fibre,?_,?_⟩
  · intro k q
    apply outgoing758_parameter_of_projection x d n
    rw [iter]
    exact GG02.originalFullCapProjection_iterate x d n _ k
  · intro β W
    apply Set.Subset.antisymm _ (Set.subset_preimage_image _ _)
    rintro z ⟨w,⟨q,hq,rfl⟩,hz⟩
    let z' : ActualOutgoingFilledSeam x d n :=
      ⟨((E q).val.val.1,z), (congrArg Subtype.val hz.symm).trans (E q).val.property⟩
    have mem : z'∈U := sat z' ⟨E q,hz.symm⟩
    let q' := E.symm ⟨z',mem⟩
    have eq : E q'=⟨z',mem⟩ := E.apply_symm_apply _
    refine ⟨q',?_,?_⟩
    · change (E q').val.val.1.2.val < β
      rw [eq]
      exact hq
    · change (E q').val.val.2=z
      rw [eq]
#print axioms outgoing758_actual_active_window_saturated
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG01
