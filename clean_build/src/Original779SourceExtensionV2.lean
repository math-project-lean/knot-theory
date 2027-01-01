import Original778ActualSignedExtension
noncomputable section
set_option autoImplicit false
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology MeasureTheory Manifold Bundle
open scoped Topology ENNReal Manifold ContDiff

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
open KnotHolonomy.ContractRevision20261111.SourceActualTwoCapMetricMeasure013
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects
open KnotHolonomy.Geometry.SeifertRadialPushIn (ClosedBall4)
open KnotHolonomy.ContractRevision20261109
open SourceEndpointContracts SourceOpenCollarGluing
open SourceCapBranchedCarrier SourceCapFullDiskTransition SourceCapFilledChartedSpace SourceCapFilledSmoothManifold
open SourceCapFilledDeckSmooth SourceCapMetricBoundaryCoverage
open SourceFiniteCoverQuotientMeasure SourceCornerChartMeasure SourceCapMatchedCollarMetric
open SourceActualCapQuotientNeighborhood
open KnotHolonomy.ContractRevision20261110
open SourceActualCapAttachment SourceActualIncomingUnknotCollar001
open SourceActualTwoCapGluing001 SourceActualTwoCapShrunkCover SourceActualTwoCapComplement
open SourceActualTwoCapMeasurePartition SourceActualIncomingMetricWindows001
open SourceActualIncomingPhysicalMeasure001 SourceActualIncomingMetricDescent001
open SourceActualTwoCapMetricPieces001 SourceActualCapOrdinaryMetric001
open SourceActualTwoCapMetricRefinement002
open KnotHolonomy.ContractRevision20261111
open SourceActualTwoCapMeasureTransport001 SourceActualOutgoingMeasureSeam004
open SourceActualIncomingMeasureSeam005 SourceActualTwoCapDirectFiniteMeasure001
open SourceActualTwoCapActualPhysicalMeasure006 SourceActualTwoCapPieceDiffeomorph001

universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n (x.omega : ℝ))
local instance : MeasurableSpace (CapFilledCarrier x d n) := borel _
local instance : BorelSpace (CapFilledCarrier x d n) := ⟨rfl⟩

open KnotHolonomy.Dots.Development.SingularAnalysis NormalCone
open ASDGeometry ASDAdjoint
open SourceActualSeifertCap
open GG01 GG25Canonical ASDNormalConventions
open SourceCapBranchedTopology SourceActualCapNormalCharts SourceActualCapLocalNativeTube
open SourceCapNativeTubeDiffeomorph SourceCapHalfspaceModel SourceActualCapContractibleCharts
set_option maxHeartbeats 2500000
set_option allowUnsafeReducibility true in
attribute [local reducible] ActualOutgoingFilledSeam punctBox axisPlane axisBox fullDisk
set_option warn.classDefReducibility false in
attribute [local instance] incomingNativeSeamTopology

theorem outgoing779_actual_full_seam_extension_source
    (hn : 0<n) (p : Completion.Surface d.disk) (a : axisPlane)
    (ha : a.val∈(S.atlas.charts p).chart.chart.source)
    (hp : (S.atlas.charts p).chart.chart a.val∈range (originalCollarAmbient x d S.completion true))
    (r : ℝ) (hr : 0<r) (U : Set (ActualOutgoingFilledSeam x d n))
    (E : punctBox (a:=a) (R:=r) ≃ₜ U)
    (reg : ∀ q,(E q).val.val.2∉range (capBranchInclusion x d n))
    (post : ∀ q,originalCollarAmbient x d S.completion true (E q).val.val.1 =
      uniformizingMap S.completion n (S.atlas.charts p).chart (origPunctPos q)) :
    ∃ ρ : ℝ,0<ρ ∧ ∃ hρ : ρ≤r,
    ∃ Z : C(axisBox a ρ,ActualOutgoingFilledSeam x d n),
      (∀ (q : axisBox a ρ) (hq : q.2.val≠0),Z q=(E (punct778_fromFull hρ q hq)).val) ∧
      (∀ q,originalCollarAmbient x d S.completion true (Z q).val.1 =
        uniformizingMap S.completion n (S.atlas.charts p).chart (originalBoxPos q)) ∧
      (∀ q,(Z q).val.2∈range (capBranchInclusion x d n) ↔ q.2.val=0) ∧
      (∀ q : axisBox a ρ,originalBoxPos q∈uniformizingSource S.completion n (S.atlas.charts p).chart) := by
  obtain ⟨R,hR,c,k,L,H⟩ := actualOutgoingFilledNative x d S.completion (S.atlas.charts p).chart n hn a ha hp
  let ρ := min r R
  have hρ : ρ≤r := min_le_left _ _
  have hRρ : ρ≤R := min_le_right _ _
  let J := full778_shrink (a:=a) hRρ
  let F (q : axisBox a ρ) := capFullChartMap x d n c (L (J q))
  let K (q : axisBox a ρ) := k (boxPower n (J q))
  have cF : Continuous F := (capFullChartMap_continuous x d n c).comp
    (L.continuous.comp (full778_shrink_continuous hRρ))
  have cK : Continuous K := k.continuous.comp ((boxPower_continuous n).comp (full778_shrink_continuous hRρ))
  have ax (q : axisBox a ρ) (hq : q.2.val=0) : F q∈range (capBranchInclusion x d n) := by
    have hz : (L (J q)).2.val=0 := (H (J q)).2.2.2.mpr hq
    exact ⟨(L (J q)).1.val,by simp only [F,capFullChartMap,dite_eq_left hz]⟩
  have param (q : axisBox a ρ) (hq : q.2.val≠0) :
      (E (punct778_fromFull hρ q hq)).val.val.1=K q :=
    (originalCollar_embedding x d S.completion true).injective
      ((post (punct778_fromFull hρ q hq)).trans (H (J q)).2.1.symm)
  have proj (q : axisBox a ρ) (hq : q.2.val≠0) :
      capBranchedProjection x d n (E (punct778_fromFull hρ q hq)).val.val.2=capBranchedProjection x d n (F q) := by
    have e : capBranchedProjection x d n (E (punct778_fromFull hρ q hq)).val.val.2=
        capOrdinaryBall x d (E (punct778_fromFull hρ q hq)).val.val.1 :=
      Subtype.ext (E (punct778_fromFull hρ q hq)).val.property
    rw [e,param q hq]
    exact (H (J q)).2.2.1.symm
  let X := outgoing778_extension x d n hρ E F
  have cX : Continuous X := outgoing778_extension_continuous x d n hn hρ E F cF ax proj
  have matching (q : axisBox a ρ) : capBranchedProjection x d n (X q)=capOrdinaryBall x d (K q) := by
    by_cases hq : q.2.val=0
    · change capBranchedProjection x d n (outgoing778_extension x d n hρ E F q)=_
      rw [outgoing778_extension,dite_eq_left hq]
      exact (H (J q)).2.2.1
    · change capBranchedProjection x d n (outgoing778_extension x d n hρ E F q)=_
      rw [outgoing778_extension,dite_eq_right hq,proj q hq]
      exact (H (J q)).2.2.1
  let Z : C(axisBox a ρ,ActualOutgoingFilledSeam x d n) :=
    ⟨fun q=>⟨(K q,X q),congrArg Subtype.val (matching q)⟩,(cK.prodMk cX).subtype_mk _⟩
  have agree (q : axisBox a ρ) (hq : q.2.val≠0) : Z q=(E (punct778_fromFull hρ q hq)).val := by
    apply Subtype.ext
    apply Prod.ext
    · exact (param q hq).symm
    · exact dite_eq_right hq
  refine ⟨ρ,lt_min hr hR,hρ,Z,agree,?_,?_⟩
  · intro q
    exact (H (J q)).2.1
  · constructor
    · intro q
      by_cases hq : q.2.val=0
      · simp only [hq,iff_true]
        change X q∈_
        simpa only [X,outgoing778_extension,dite_eq_left hq] using ax q hq
      · rw [agree q hq]
        exact iff_of_false (reg (punct778_fromFull hρ q hq)) hq
    · intro q
      exact (H (J q)).1
#print axioms outgoing779_actual_full_seam_extension_source
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
