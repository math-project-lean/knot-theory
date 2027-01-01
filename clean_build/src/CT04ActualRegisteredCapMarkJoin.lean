import CT04ActualGP02CapPatches
import CT04ActualExtendedRetainedMarkPatch
import CT04PostedSignedTransitionDerivative
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option quotPrecheck false
set_option maxHeartbeats 90000
open Set Topology Function CategoryTheory Manifold AlgebraicTopology DifferentialGeometry.Topology
open scoped Manifold ContDiff unitInterval
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.CT04ActualRegisteredCapMarkJoin
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects Completion ExceptionalPairing
open KnotHolonomy.ContractRevision20261109 KnotHolonomy.ContractRevision20261110
open SourceEndpointContracts SourceActualCapAttachment SourceActualTwoCapGluing001
open SourceActualIncomingAttachment001 SourceOpenCollarGluing SourceTruncatedCollarGluing
open GP031045V2 GP031047 GP031048 GP031049 GP031050 GP031053 GP031055 GP031058
open CT01CurrentActualAmbientOpenCover CT01CurrentAmbientRetainedOpenSDR
open CT01OutgoingSameSeamSupportedChain CT01OutgoingCutSignedClosure
open CT01ActualIntegralWToClosedH2 CT09ActualPositiveCapEndpoint
open CategoryTheory.Limits
attribute [local instance] quotientTopology

open CT09SamePrismNaturality
open CT09ActualCapResidualBounds CT01LiteralRetainedW
open CT09SignedActualResidualPrism CT09ActualThetaClip CT09RetainedCappingBoundary
open CT09ActualPositiveCapEndpoint CT09ActualSignedSeamReadback CT09ActualBoundaryCancel
open CT09ExactHsCoreReadback CT01OriginalRetainedSignedSuppliers CT01OriginalRetainedCylinderRestriction
open CT01OriginalClockPrismLocalization CT01OriginalIncomingExactSeamFill
open EndpointIndexContracts

open CT09ActualPrismAbsoluteChain CT04ActualPositiveCapFilling
open CT01ActualOutgoingAbsCoordinate CT01LiteralIntegralRationalAbsolute
open KnotHolonomy.ContractRevision20261026 NativeActualOriginalSourceFundamentalCycle
open KnotHolonomy.Handoff20261011.IntegralHurewiczTorusLocalCycle
open KnotHolonomy.Handoff20261011.IntegralHurewiczCircle

open CT04OriginalSignedCubeCallsite
open KnotHolonomy.Geometry.SurfaceLocalGeometry

open KnotHolonomy.ContractRevision20261029.ActualAmbientCoreTopology
open KnotHolonomy.ContractRevision20261020.PositiveWeightSupply
open CT01CurrentFixedClockSeamHomeomorph





open KnotHolonomy.ContractRevision20261027.NativeActualAmbientRelativeFourClass
open KnotHolonomy.ContractRevision20261027.NativeActualRelativeFourChainRepresentatives
open KnotHolonomy.ContractRevision20261027.NativeActualAmbientInteriorCharts
open KnotHolonomy.ContractRevision20261027.NativeActualAmbientCubeBall
open KnotHolonomy.ContractRevision20261027.NativeActualAmbientClassNormalization
open KnotHolonomy.ContractRevision20261027.NativeActualAmbientChartRegularComparison
open CT04PhysicalCubeCarrierTransport CT04ActualPhysicalFrozenCube
open CT04OriginalPointExcision CT04ActualXSamePointH4Injectivity CT04ActualSamePointAbsoluteCalibration
open CT04ActualOriginalWRegularPointInjection CT04ActualOriginalWAllPointInjection
open CT04OriginalCubeNativePrimitive CT04SharedLocalAndRelativePrimal
open CT05Packet CT06NativeCapHomology CT06OriginalCapNaturality CT06OriginalFrontCap24
open KnotHolonomy.Unknotting.KnotType


open Metric
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open CT04ActualGP02MarkPatchGlue CT04ActualGP02CenteredMarkCompatibility
open CT04PostedSignedTransitionDerivative
open CT04ActualExtendedRetainedMarkPatch CT04ActualOriginalAmbientSmoothMarks
open CT04ActualOriginalAmbientSmoothMarkCoherence
open CT04ActualRetainedSmoothMarkWindows CT04ActualGP02CapPatches
open CT04CanonicalActualReflectedCollar CT04CanonicalActualCollarDet
open CT04ExactActualXChartPropagation CT01IntegralPhysicalChartCompatibility
open GP031042Band GP031043Outgoing GP031043OverlapV2 GP031044Record
local notation "I4" => 𝓘(ℝ,E4)

section Registered
variable {B C Y : Type} [TopologicalSpace B] [TopologicalSpace C]
  [ChartedSpace E4 B] [ChartedSpace E4 C] [TopologicalSpace Y] [T2Space Y]

private theorem actualSignedCollar_hasFDerivAt_pos
    (D : Diffeomorph I4 I4 B C ∞) (u : B) (r s : Bool)
    (h : 0 < (if s then (-1:ℝ) else 1) * (if r then (-1:ℝ) else 1) *
      LinearMap.det (mfderiv I4 I4 D u).toLinearMap) :
    ∃ L : E4 →L[ℝ] E4, HasFDerivAt (signedCollar D u r s) L 0 ∧
      0 < LinearMap.det L.toLinearMap := by
  let M : E4 →L[ℝ] E4 := mfderiv I4 I4 D u
  let L := (correction s).comp (M.comp (correction r))
  have der : HasFDerivAt (signedCollar D u r s) L 0 :=
    signedCentered_derivative _ _ r s (rawCollar_derivative D u)
  refine ⟨L,der,?_⟩
  change 0 < LinearMap.det ((correction s).toLinearMap.comp
    (M.toLinearMap.comp (correction r).toLinearMap))
  rw [LinearMap.det_comp,LinearMap.det_comp,correction_det,correction_det]
  have eq : (if s then (-1:ℝ) else 1) *
      (LinearMap.det M.toLinearMap * (if r then (-1:ℝ) else 1)) =
      (if s then (-1:ℝ) else 1) * (if r then (-1:ℝ) else 1) *
        LinearMap.det M.toLinearMap := by ring
  rw [eq]
  exact h

/-- Literal center formula at the genuine posted band identifies the
two independently marked chart classes. We consume the verified integral
action of the ORIGINAL registered signed transition, not a sign chosen
from comparison with the absolute class. -/
theorem originalRegisteredBand_marks_agree
    (D : Diffeomorph I4 I4 B C ∞) (u : B) (r s : Bool)
    (post : B → Y) (postOpen : IsOpenEmbedding post)
    (e f : OpenPartialHomeomorph Y E4)
    (he : post u ∈ e.source) (hf : post u ∈ f.source)
    (V : Set B) (Vo : IsOpen V) (uV : u ∈ V)
    (inE : V ⊆ (chartAt E4 u).source)
    (readE : ∀ v ∈ V, e (post v) = correction r (chartAt E4 u v))
    (readF : ∀ v ∈ V, f (post v) = correction s (chartAt E4 (D u) (D v)))
    (pos : 0 < (if s then (-1:ℝ) else 1) * (if r then (-1:ℝ) else 1) *
      LinearMap.det (mfderiv I4 I4 D u).toLinearMap)
    (mu : integralLocalHomology 4 (0:E4)) :
    (actualNativeChartAtPointEquiv f (post u) hf).symm mu =
      (actualNativeChartAtPointEquiv e (post u) he).symm mu := by
  let p := post u
  let g := signedCollar D u r s
  let e0 := recenteredLocalChart e p
  let f0 := recenteredLocalChart f p
  let U := post '' V
  have Up : p ∈ U := ⟨u,uV,rfl⟩
  have Uo : IsOpen U := postOpen.isOpenMap V Vo
  have reg : EqOn (e0.trans g) f0 U := by
    intro x xU
    obtain ⟨v,hv,rfl⟩ := xU
    let a := chartAt E4 u
    let b := chartAt E4 (D u)
    have ERead : e0 (post v) = correction r (a v) - correction r (a u) := by
      rw [recenteredLocalChart_apply,readE v hv,readE u uV]
    have FRead : f0 (post v) = correction s (b (D v)) - correction s (b (D u)) := by
      rw [recenteredLocalChart_apply,readF v hv,readF u uV]
    have ce : correction r (e0 (post v)) + a u = a v := by
      rw [ERead,←map_sub,correction_twice,sub_add_cancel]
    have raw (w : B) (hw : w ∈ V) : rawCollarTransition D u (a w) = b (D w) := by
      change b (D (a.symm (a w))) = b (D w)
      rw [a.left_inv (inE hw)]
    change signedCenteredTransition (rawCollarTransition D u) (a u) r s (e0 (post v)) = f0 (post v)
    rw [signedCentered_apply,ce,raw v hv,raw u uV,FRead,map_sub]
  obtain ⟨L,hL,posL⟩ := actualSignedCollar_hasFDerivAt_pos D u r s pos
  have hdf := actualRelativeChartOverlap_deriv_of_registered_centered_germ e f p he g U Uo Up reg hL
  exact nativeFourChartMarks_eq_of_positive_overlap e f p he hf hdf.differentiableAt
    (by rw [hdf.fderiv]; exact posL) mu

#print axioms originalRegisteredBand_marks_agree
end Registered


section Realized
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (G : Geometry d.disk)
variable (P : GP01Data x d G)
local notation "XX" => ActualTwoCapAttachment x d G
local notation "AA" => Completion.Ambient d.disk
local notation "gg" => actualTwoCapOverlap x d G
local notation "RR" => actualCollarCorrectionLinearEquiv true

private theorem rrdet : (RR).toContinuousLinearMap.det = -1 :=
  actualCollarCorrectionLinearEquiv_det true

private theorem correctedActualSmooth_self_read
    {Y : Type} [TopologicalSpace Y] [ChartedSpace E4 Y] [IsManifold I4 ∞ Y] [T2Space Y]
    (O : SmoothOrientation (n:=4) Y) (a y : Y) :
    actualPositiveSmoothPointChart RR O a y =
      correction (decide (¬ 0 < O.topForm a b4)) (chartAt E4 a y) := by
  have hcoef : actualSmoothFourCoefficient O a a = O.topForm a b4 :=
    actualSmoothFourCoefficient_at_own_chart O a
  change actualSmoothFourCorrection RR O a (chartAt E4 a y) = _
  unfold actualSmoothFourCorrection
  rw [hcoef]
  let t : ℝ := O.topForm a b4
  let z : E4 := chartAt E4 a y
  change (if 0 < t then ContinuousLinearEquiv.refl ℝ E4 else RR) z =
    correction (decide (¬ 0 < t)) z
  by_cases h : 0 < t
  · have hd : decide (¬ 0 < t) = false := decide_eq_false (not_not.mpr h)
    rw [ite_eq_left h,hd]
    rfl
  · have hd : decide (¬ 0 < t) = true := decide_eq_true h
    rw [ite_eq_right h,hd]
    rfl

private theorem original_retainedPatch_read_as_composed_chart
    (p : XX) (a : AA)
    (e : OpenPartialHomeomorph XX AA) (hChart : e = actualOriginalRetainedProjectionOpenChart x d G)
    (hp : p ∈ e.source) (hpa : e p = a) :
    let := actualTwoCapAttachment_t2Space x d G
    let := G.ambientCharts
    let := G.ambientManifold
    let := G.ambientT2
    let f := actualPositiveSmoothPointChart RR G.ambientOrientation a
    ∀ (hf : p ∈ (e.trans f).source)
      (hr : p ∈ (actualOriginalExtendedRetainedMarkPatch x d G RR rrdet).region),
      (actualOriginalExtendedRetainedMarkPatch x d G RR rrdet).mark p hr =
        (actualNativeChartAtPointEquiv (e.trans f) p hf).symm actualOriginalCubeFourLocalClass := by
  let := actualTwoCapAttachment_t2Space x d G
  let := G.ambientCharts
  let := G.ambientManifold
  let := G.ambientT2
  dsimp only
  intro hf hr
  subst a
  subst e
  let F := actualPositiveSmoothPointChart RR G.ambientOrientation
    (actualOriginalRetainedProjectionOpenChart x d G p)
  let m := actualOriginalAmbientIndependentSmoothMark x d G RR
  apply (actualNativeChartAtPointEquiv _ p hf).injective
  rw [LinearEquiv.apply_symm_apply]
  have read := pullNativePointMark_coordinate (actualOriginalRetainedProjectionOpenChart x d G) F m
    p hp hf.2
  have toCube : actualMarkedChartFourCoordinate F
      (actualOriginalRetainedProjectionOpenChart x d G p) hf.2
      (m (actualOriginalRetainedProjectionOpenChart x d G p)) = actualOriginalCubeFourLocalClass := by
    change (actualNativeChartAtPointEquiv F
      (actualOriginalRetainedProjectionOpenChart x d G p) hf.2)
      ((actualNativeChartAtPointEquiv F
        (actualOriginalRetainedProjectionOpenChart x d G p) hf.2).symm
          actualOriginalCubeFourLocalClass) = _
    exact LinearEquiv.apply_symm_apply _ _
  exact read.trans toCube


#check correctedActualSmooth_self_read
#check original_retainedPatch_read_as_composed_chart

include P

/-- Exact same-point physical mark equality across the registered outgoing
native collar, on the same original two-cap quotient. -/
theorem actual_CT04_original_outgoing_posted_band_marks_agree
    (u : actualOutgoingCapBand x d) :
    let := actualTwoCapAttachment_t2Space x d G
    let p := actualCapPosting x d G true u.val
    ∀ (hr : p ∈ (actualOriginalExtendedRetainedMarkPatch x d G RR rrdet).region)
      (hc : p ∈ (actualCanonicalGP02CapMarkPatch x d G true).region),
      (actualOriginalExtendedRetainedMarkPatch x d G RR rrdet).mark p hr =
        (actualCanonicalGP02CapMarkPatch x d G true).mark p hc := by
  let := actualTwoCapAttachment_t2Space x d G
  let := G.ambientCharts
  let := G.ambientManifold
  let := G.ambientT2
  dsimp only
  intro hr hc
  let post : actualOutgoingCapBand x d → XX := fun v => actualCapPosting x d G true v.val
  have postOpen : IsOpenEmbedding post :=
    (actualCapPosting_open x d G true).comp ((actualOutgoingCapBand x d).isOpen.isOpenEmbedding_subtypeVal)
  let D := P.outgoing
  let p := post u
  let e := actualCapCalibratedGlobalChart x d G actualCollarCorrectionLinearEquiv true
  let E := actualOriginalRetainedProjectionOpenChart x d G
  let a : AA := (D u).val.val
  let F := actualPositiveSmoothPointChart RR G.ambientOrientation a
  let f := E.trans F
  let s := decide (¬ 0 < G.ambientOrientation.topForm a b4)
  have re (v : actualOutgoingCapBand x d) : post v = rightInclusion gg (D v).val := by
    apply (left_right_eq_iff gg _ _).mpr
    exact ⟨(P.outgoing_source v.val).mpr v.property,(P.outgoing_forward v).symm⟩
  have Epost (v : actualOutgoingCapBand x d) : E (post v) = (D v).val.val := by
    rw [re v]
    exact actualOriginalRetainedProjectionOpenChart_post x d G (D v).val
  have ha : E p = a := Epost u
  have Ehp : p ∈ E.source := hr
  have ehp : p ∈ e.source := hc
  have fhp : p ∈ f.source := by
    refine ⟨Ehp,?_⟩
    change E p ∈ F.source
    rw [ha]
    exact actualPositiveSmoothPointChart_source RR G.ambientOrientation a
  let V : Set (actualOutgoingCapBand x d) := (chartAt E4 u).source
  have Vo : IsOpen V := (chartAt E4 u).open_source
  have uv : u ∈ V := mem_chart_source _ _
  have e_read (v : actualOutgoingCapBand x d) (_hv : v ∈ V) :
      e (post v) = correction true (chartAt E4 u v) := by
    let bv : NativeCapUnitBall := v.val
    have h := actualCapCalibratedGlobalChart_at_post x d G actualCollarCorrectionLinearEquiv true bv
    exact h
  have f_read (v : actualOutgoingCapBand x d) (_hv : v ∈ V) :
      f (post v) = correction s (chartAt E4 (D u) (D v)) := by
    change F (E (post v)) = _
    rw [Epost]
    exact correctedActualSmooth_self_read G.ambientOrientation a (D v).val.val
  have hs : (if s then (-1:ℝ) else 1) =
      retainedCoordinateSign (G.ambientOrientation.topForm a) := by
    let t : ℝ := G.ambientOrientation.topForm a b4
    change (if decide (¬ 0 < t) then (-1:ℝ) else 1) = if 0 < t then 1 else -1
    by_cases hh : 0 < t
    · have hd : decide (¬ 0 < t) = false := decide_eq_false (not_not.mpr hh)
      rw [hd,ite_eq_left hh]
      rfl
    · have hd : decide (¬ 0 < t) = true := decide_eq_true hh
      rw [hd,ite_eq_right hh]
      rfl
  have mark_eq := originalRegisteredBand_marks_agree D u true s post postOpen e f ehp fhp
    V Vo uv (fun _ hv => hv) e_read f_read
      (by rw [hs]; exact (actual_CT04_outgoing_collar_corrected_det x d G P u).2)
      actualOriginalCubeFourLocalClass
  have rmark := original_retainedPatch_read_as_composed_chart x d G p a E rfl Ehp ha fhp hr
  exact rmark.trans mark_eq


#print axioms actual_CT04_original_outgoing_posted_band_marks_agree

/-- Exact same-point physical mark equality across the registered incoming
native collar, on the same original two-cap quotient. -/
theorem actual_CT04_original_incoming_posted_band_marks_agree
    (u : actualIncomingCapBand x d) :
    let := actualTwoCapAttachment_t2Space x d G
    let p := actualCapPosting x d G false u.val
    ∀ (hr : p ∈ (actualOriginalExtendedRetainedMarkPatch x d G RR rrdet).region)
      (hc : p ∈ (actualCanonicalGP02CapMarkPatch x d G false).region),
      (actualOriginalExtendedRetainedMarkPatch x d G RR rrdet).mark p hr =
        (actualCanonicalGP02CapMarkPatch x d G false).mark p hc := by
  let := actualTwoCapAttachment_t2Space x d G
  let := G.ambientCharts
  let := G.ambientManifold
  let := G.ambientT2
  dsimp only
  intro hr hc
  let post : actualIncomingCapBand x d → XX := fun v => actualCapPosting x d G false v.val
  have postOpen : IsOpenEmbedding post :=
    (actualCapPosting_open x d G false).comp ((actualIncomingCapBand x d).isOpen.isOpenEmbedding_subtypeVal)
  let D := P.incoming
  let p := post u
  let e := actualCapCalibratedGlobalChart x d G actualCollarCorrectionLinearEquiv false
  let E := actualOriginalRetainedProjectionOpenChart x d G
  let a : AA := (D u).val.val
  let F := actualPositiveSmoothPointChart RR G.ambientOrientation a
  let f := E.trans F
  let s := decide (¬ 0 < G.ambientOrientation.topForm a b4)
  have re (v : actualIncomingCapBand x d) : post v = rightInclusion gg (D v).val := by
    apply (left_right_eq_iff gg _ _).mpr
    exact ⟨(P.incoming_source v.val).mpr v.property,(P.incoming_forward v).symm⟩
  have Epost (v : actualIncomingCapBand x d) : E (post v) = (D v).val.val := by
    rw [re v]
    exact actualOriginalRetainedProjectionOpenChart_post x d G (D v).val
  have ha : E p = a := Epost u
  have Ehp : p ∈ E.source := hr
  have ehp : p ∈ e.source := hc
  have fhp : p ∈ f.source := by
    refine ⟨Ehp,?_⟩
    change E p ∈ F.source
    rw [ha]
    exact actualPositiveSmoothPointChart_source RR G.ambientOrientation a
  let V : Set (actualIncomingCapBand x d) := (chartAt E4 u).source
  have Vo : IsOpen V := (chartAt E4 u).open_source
  have uv : u ∈ V := mem_chart_source _ _
  have e_read (v : actualIncomingCapBand x d) (_hv : v ∈ V) :
      e (post v) = correction false (chartAt E4 u v) := by
    let bv : NativeCapUnitBall := v.val
    have h := actualCapCalibratedGlobalChart_at_post x d G actualCollarCorrectionLinearEquiv false bv
    exact h
  have f_read (v : actualIncomingCapBand x d) (_hv : v ∈ V) :
      f (post v) = correction s (chartAt E4 (D u) (D v)) := by
    change F (E (post v)) = _
    rw [Epost]
    exact correctedActualSmooth_self_read G.ambientOrientation a (D v).val.val
  have hs : (if s then (-1:ℝ) else 1) =
      retainedCoordinateSign (G.ambientOrientation.topForm a) := by
    let t : ℝ := G.ambientOrientation.topForm a b4
    change (if decide (¬ 0 < t) then (-1:ℝ) else 1) = if 0 < t then 1 else -1
    by_cases hh : 0 < t
    · have hd : decide (¬ 0 < t) = false := decide_eq_false (not_not.mpr hh)
      rw [hd,ite_eq_left hh]
      rfl
    · have hd : decide (¬ 0 < t) = true := decide_eq_true hh
      rw [hd,ite_eq_right hh]
      rfl
  have mark_eq := originalRegisteredBand_marks_agree D u false s post postOpen e f ehp fhp
    V Vo uv (fun _ hv => hv) e_read f_read
      (by rw [hs]; exact (actual_CT04_incoming_collar_corrected_det x d G P u).2)
      actualOriginalCubeFourLocalClass
  have rmark := original_retainedPatch_read_as_composed_chart x d G p a E rfl Ehp ha fhp hr
  exact rmark.trans mark_eq


#print axioms actual_CT04_original_incoming_posted_band_marks_agree

/-- Compatibility on the full exact open-cover overlaps follows point by
point from the original quotient relation and the two registered bands. -/
theorem actual_CT04_original_GP02_open_piece_marks_compatible :
    let := actualTwoCapAttachment_t2Space x d G
    ActualMarkPatchOverlapCompatible
      (actualOriginalGP02ThreePatches x d G (actualOriginalExtendedRetainedMarkPatch x d G RR rrdet)) := by
  let := actualTwoCapAttachment_t2Space x d G
  let R := actualOriginalExtendedRetainedMarkPatch x d G RR rrdet
  apply actualOriginalGP02ThreePatches_compatible x d G R
  · intro p hr hc
    have r : p ∈ ambientRetainedOpen x d G :=
      (actualOriginalExtendedRetainedMarkPatch_region x d G RR rrdet) ▸ hr
    have c : p ∈ range (actualCapPosting x d G true) :=
      (actualCanonicalGP02CapMarkPatch_region x d G true) ▸ hc
    obtain ⟨b,bp⟩ := c
    obtain ⟨a,ap⟩ := r
    have h := (left_right_eq_iff gg (Sum.inl b) a).mp (bp.trans ap.symm)
    let u : actualOutgoingCapBand x d := ⟨b,(P.outgoing_source b).mp h.1⟩
    subst p
    exact actual_CT04_original_outgoing_posted_band_marks_agree x d G P u hr hc
  · intro p hr hc
    have r : p ∈ ambientRetainedOpen x d G :=
      (actualOriginalExtendedRetainedMarkPatch_region x d G RR rrdet) ▸ hr
    have c : p ∈ range (actualCapPosting x d G false) :=
      (actualCanonicalGP02CapMarkPatch_region x d G false) ▸ hc
    obtain ⟨b,bp⟩ := c
    obtain ⟨a,ap⟩ := r
    have h := (left_right_eq_iff gg (Sum.inr b) a).mp (bp.trans ap.symm)
    let u : actualIncomingCapBand x d := ⟨b,(P.incoming_source b).mp h.1⟩
    subst p
    exact actual_CT04_original_incoming_posted_band_marks_agree x d G P u hr hc

#print axioms actual_CT04_original_GP02_open_piece_marks_compatible
end Realized

end KnotHolonomy.ContractRevision20261117.SourceForward0306.CT04ActualRegisteredCapMarkJoin
