import Incoming804RootContinuityV2
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology
open scoped Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG01
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 FloerObjects ASDAdjoint
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceUnknotNormalCoordinates
open KnotHolonomy.ContractRevision20261110
open SourceActualCapAttachment SourceActualIncomingUnknotCollar001 SourceActualIncomingAttachment001
open SourceActualIncomingBallNative001 SourceActualIncomingMetricDeck001 SourceNativeComplexCover
open KnotHolonomy.Dots.Development.ReferenceConnection (normalComplexCLM)
open KnotHolonomy.Dots.Development.SingularAnalysis.NormalCone
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
set_option allowUnsafeReducibility true in
attribute [local reducible] IncomingNativeFilledSeam



open SourceActualTwoCapComplement SourceActualIncomingNativeCapGauge001

open SourceActualIncomingAttachmentSmooth001
set_option warn.classDefReducibility false in
attribute [local instance] incomingNativeSeamTopology

open GG25Canonical
set_option allowUnsafeReducibility true in
attribute [local reducible] axisPlane punctBox


open GG02
set_option allowUnsafeReducibility true in
attribute [local reducible] axisBox fullDisk
set_option maxHeartbeats 500000


open KnotHolonomy.Dots.Development.SingularAnalysis NormalCone
open ASDGeometry ASDAdjoint GG13
open SourceNativeDiskRadial SourceNativeProductAngleCover

theorem incoming804_given_signed_full_extension
    (G : Completion.Geometry d.disk) (C : AdaptedNormalChart G)
    (hn : 0<n) (a : axisPlane) (ha : a.val∈C.chart.source)
    (hp : C.chart a.val∈range (originalCollarAmbient x d G false))
    (r : ℝ) (hr : 0<r) (U : Set (IncomingNativeFilledSeam x d n))
    (E : punctBox (a:=a) (R:=r) ≃ₜ U)
    (post : ∀ q,originalCollarAmbient x d G false (E q).val.val.1 =
      uniformizingMap G n C (origPunctPos q)) :
    ∃ ρ : ℝ,0<ρ ∧ ∃ hρ : ρ≤r,
    ∃ Z : C(axisBox a ρ,IncomingNativeFilledSeam x d n),
      (∀ (q : axisBox a ρ) (hq : q.2.val≠0),Z q=(E (punct778_fromFull hρ q hq)).val) ∧
      (∀ q,originalCollarAmbient x d G false (Z q).val.1 =
        uniformizingMap G n C (originalBoxPos q)) ∧
      (∀ q,(Z q).val.2=0 ↔ q.2.val=0) ∧
      (∀ q : axisBox a ρ,originalBoxPos q∈uniformizingSource G n C) := by
  obtain ⟨R,hR,H⟩ := actualIncomingWholeLift x d G C n hn a ha hp
  let δ := min r R / 2
  have hδ : 0<δ := half_pos (lt_min hr hR)
  have δr : δ<r := lt_of_lt_of_le (half_lt_self (lt_min hr hR)) (min_le_left r R)
  have δR : δ<R := lt_of_lt_of_le (half_lt_self (lt_min hr hR)) (min_le_right r R)
  let z := polarPoint (δ,0)
  have hz : ‖z‖=δ := by rw [show z=polarPoint (δ,0) from rfl,polarPoint_norm,abs_of_pos hδ]
  have nz : z≠0 := norm_pos_iff.mp (hz ▸ hδ)
  let v : puncturedNativeDisk R := ⟨z,nz,hz ▸ δR⟩
  let q : punctBox (a:=a) (R:=r) := (⟨a,Metric.mem_ball_self hr⟩,⟨z,nz,hz ▸ δr⟩)
  obtain ⟨L,eL,hL⟩ := H v (E q).val (post q)
  let ρ := min r R
  have hρ : ρ≤r := min_le_left _ _
  have hRρ : ρ≤R := min_le_right _ _
  let J := full778_shrink (a:=a) hRρ
  let F : C(axisBox a ρ,IncomingNativeFilledSeam x d n) :=
    ⟨fun q=>L (J q),L.continuous.comp (full778_shrink_continuous hRρ)⟩
  have param (q : axisBox a ρ) (hq : q.2.val≠0) :
      (E (punct778_fromFull hρ q hq)).val.val.1=(F q).val.1 :=
    (originalCollar_embedding x d G false).injective
      ((post (punct778_fromFull hρ q hq)).trans (hL (J q)).2.1.symm)
  have axis (q : axisBox a ρ) (hq : q.2.val=0) : (F q).val.2=0 := (hL (J q)).2.2.mpr hq
  let X := incoming804Root x d n hρ E F
  have cX : Continuous X := incoming804Root_continuous x d n hρ E F axis param
  have matching (q : axisBox a ρ) : coverMap n (X q)=unknotNormalReadout (incomingAttachmentCapPoint x d (F q).val.1).val := by
    by_cases hq : q.2.val=0
    · change coverMap n (incoming804Root x d n hρ E F q)=_
      rw [incoming804Root,dite_eq_left hq]
      exact (F q).property
    · change coverMap n (incoming804Root x d n hρ E F q)=_
      rw [incoming804Root,dite_eq_right hq,(E (punct778_fromFull hρ q hq)).val.property,param q hq]
  have cK : Continuous (fun q : axisBox a ρ=>(F q).val.1) :=
    continuous_fst.comp (continuous_subtype_val.comp F.continuous)
  let Z : C(axisBox a ρ,IncomingNativeFilledSeam x d n) :=
    ⟨fun q=>⟨((F q).val.1,X q),matching q⟩,(cK.prodMk cX).subtype_mk _⟩
  have agree (q : axisBox a ρ) (hq : q.2.val≠0) : Z q=(E (punct778_fromFull hρ q hq)).val := by
    apply Subtype.ext
    apply Prod.ext
    · exact (param q hq).symm
    · exact dite_eq_right hq
  refine ⟨ρ,lt_min hr hR,hρ,Z,agree,fun q=>(hL (J q)).2.1,?_,fun q=>(hL (J q)).1⟩
  intro q
  by_cases hq : q.2.val=0
  · change X q=0 ↔ _
    have eqzero : X q=0 := by
      change incoming804Root x d n hρ E F q=0
      rw [incoming804Root,dite_eq_left hq,axis q hq]
    exact iff_of_true eqzero hq
  · rw [agree q hq]
    have nn : (E (punct778_fromFull hρ q hq)).val.val.2≠0 := by
      intro hzero
      have eq : coverMap n (E (punct778_fromFull hρ q hq)).val.val.2=coverMap n (F q).val.2 := by
        rw [(E (punct778_fromFull hρ q hq)).val.property,(F q).property,param q hq]
      have ez : (F q).val.2=0 := by
        apply (actualNormalCover_eq_zero_iff n _).mp
        rw [←eq,hzero]; simp [coverMap]
      exact hq ((hL (J q)).2.2.mp ez)
    exact iff_of_false nn hq
#print axioms incoming804_given_signed_full_extension
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG01
