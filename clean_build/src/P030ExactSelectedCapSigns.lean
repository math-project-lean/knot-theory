import P026OriginalContext

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false

open Set Function Filter
open scoped Topology ContDiff Manifold

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P030ExactHodge
open Geometry.GG02 Geometry.GG02.Outgoing809 Geometry.GG02.OriginalWeight809
open Geometry.GG02.OriginalWeight809.Native911 Geometry.GG02.OriginalFrame809
open Geometry.GG02.NormalizedFamily809 Geometry.GG02.Reentry983 Geometry.GG02.Reentry984
open Geometry.GG02.Reentry1002 Incoming809 Geometry.GG06.Rescue809
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
open SourceCapFilledChartedSpace SourceCapBranchedTopology SourceActualCapCyclicCover
open SourceActualCapInteriorModel SourceActualCapInteriorMembership
open SourceUnknotNormalCoordinates
open KnotHolonomy.ContractRevision20261110 SourceActualTwoCapGluing001
open SourceActualIncomingBallNative001 SourceActualIncomingBallCover001
open SourceActualIncomingUnknotCollar001 SourceActualCapAttachment
open P026OriginalContext GC03
universe u

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hn : 0 < n)

local instance : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion

private def outgoingFixedGauge (q : actual962FullPiece x d n) : E4 ≃L[ℝ] E4 :=
  retained950NativeGauge (actual950OutgoingWeight x d n hn q
    (outgoing809SignData x d n S hn q).center)

/-- This is the literal outgoing registered physical cap preprojection,
before the actual sum injection. Never differentiate it on a branched axis. -/
def outgoingCapAmbient (q : actual962FullPiece x d n) (v : E4) : E4 :=
  (capBranchedProjection x d n
    (actual962Chart x d n hn q ((outgoingFixedGauge x d n S hn q).symm v))).val

/-- Exact recorded outgoing native chart satisfies negative ordinary physical
Jacobian before the GP01 minus volume calibration, and only off the branch. -/
theorem outgoingCapAmbient_regular_neg (q : actual962FullPiece x d n) (z : E4)
    (hz : z ∈ (outgoing809NormalizedChart x d n S hn q).domain)
    (hoff : actual962Chart x d n hn q ((outgoingFixedGauge x d n S hn q).symm z) ∉
      Set.range (capBranchInclusion x d n)) :
    DifferentiableAt ℝ (outgoingCapAmbient x d n S hn q) z ∧
      (fderiv ℝ (outgoingCapAmbient x d n S hn q) z).det < 0 := by
  let D := outgoing809SignData x d n S hn q
  let a := actual950OutgoingWeight x d n hn q D.center
  let L := retained950NativeGauge a
  let v := L.symm z
  let r := actual962Interior x d n hn q
  let e := Geometry.GG02.original891SourceFrame
  let j := outgoing877CoordinateChart x d n hn r e
  let w : E4 → ℝ := actual950OutgoingWeight x d n hn q
  let W : E4 → E4 := fun u => (capBranchedProjection x d n (j (e.symm u))).val
  have hv : v ∈ (actual962Chart x d n hn q).source :=
    actual973_chart_source_subset x d n S hn q (show v ∈ (actual966ChartAt x d n S hn q).domain from hz.1)
  have hej (u : E4) : j (e.symm u) = actual962Chart x d n hn q u := by
    change actual962Chart x d n hn q (e (e.symm u)) = _
    rw [e.apply_symm_apply]
  have hj : e.symm v ∈ j.source := by
    refine ⟨Set.mem_univ _, ?_⟩
    change e (e.symm v) ∈ (actual962Chart x d n hn q).source
    simpa only [e.apply_symm_apply] using hv
  have hjo : j (e.symm v) ∉ Set.range (capBranchInclusion x d n) := by
    rw [hej v]
    exact hoff
  obtain ⟨s,b,_,_,_,_,_,_,_,hW,_⟩ :=
    outgoing914_every_original_regular x d n hn r e (e.symm v) hj hjo
  have hd : DifferentiableAt ℝ W v := by
    simpa only [e.apply_symm_apply] using hW
  have hraw := outgoing914_actual_projection_sign x d n hn r e (e.symm v) hj hjo
  have hweight : w v = -Geometry.GG02.Native911.sc02ChartSign x d n hn r v := by
    unfold w Geometry.GG02.OriginalWeight809.actual950OutgoingWeight
      Geometry.GG02.OriginalWeight809.Native911.sc02ChartSign Geometry.GG02.Native911.sc02ChartSign
    rfl
  have hneg : w v * (fderiv ℝ W v).det < 0 := by
    rw [hweight]
    simpa only [W, j, r, e.apply_symm_apply] using hraw
  have hpos : 0 < axis953Sign a * w v :=
    outgoing809_normalized_positive x d n S hn q z hz
  have hsq : w v * w v = 1 := by
    rw [hweight]
    have h := Geometry.GG02.Native911.sc02ChartSign_square x d n hn r v
    nlinarith only [h]
  have heq : outgoingCapAmbient x d n S hn q = W ∘ L.symm := by
    funext u
    change _ = (capBranchedProjection x d n (j (e.symm (L.symm u)))).val
    rw [hej (L.symm u)]
    rfl
  have hder := hd.hasFDerivAt.comp z L.symm.hasFDerivAt
  rw [heq]
  refine ⟨hder.differentiableAt,?_⟩
  rw [hder.fderiv]
  change LinearMap.det ((fderiv ℝ W v).toLinearMap.comp L.symm.toLinearMap) < 0
  rw [LinearMap.det_comp, native950_gauge_symm_det a]
  have hp := mul_neg_of_pos_of_neg hpos hneg
  have hr :
      (axis953Sign a * w v) * (w v * (fderiv ℝ W v).det) =
        (fderiv ℝ W v).det * axis953Sign a := by
    calc
      _ = (w v * w v) * ((fderiv ℝ W v).det * axis953Sign a) := by ring
      _ = _ := by rw [hsq,one_mul]
  exact hr ▸ hp

variable {anchor : Circle} (Q : C0 x d n S hn anchor)

/-- The exact original Q.D7 selected outgoing component, with its real open
chart and registered projection. This is a same-native readback, not a lift
through another cap or an alternate chart. -/
theorem selectedOutgoingLiteral (i : Q.D7.native.Chart) (q : actual962FullPiece x d n)
    (hi : Q.D7.charts.finite.index i = .inl q) (z : E4) :
    Q.D7.native.projection i z =
      Geometry.GP942.Rescue809.outgoingInclusion x d S.completion
        (actual962PiecePoint x d n q
          ((actual962Chart x d n hn q) ((outgoingFixedGauge x d n S hn q).symm z))) := by
  rw [GG07Data.literal_projection]
  change (normalized809Family x d n S hn Q.D7.charts.beta (Q.D7.charts.finite.index i)).projection z = _
  rw [hi]
  change (actual966ChartAt x d n S hn q).projection ((outgoingFixedGauge x d n S hn q).symm z) = _
  rcases q with ⟨q,hq⟩
  cases q <;> rfl

/-- Outgoing GP01 ordinary volume has the minus sign; this is its strictly
positive normalized coefficient on the actual selected regular lifts. -/
theorem selectedOutgoingCalibratedScalar (i : Q.D7.native.Chart)
    (q : actual962FullPiece x d n) (hi : Q.D7.charts.finite.index i = .inl q) (z : E4)
    (hz : z ∈ Q.D7.native.domain i)
    (hoff : actual962Chart x d n hn q ((outgoingFixedGauge x d n S hn q).symm z) ∉
      Set.range (capBranchInclusion x d n)) :
    DifferentiableAt ℝ (outgoingCapAmbient x d n S hn q) z ∧
      0 < -(fderiv ℝ (outgoingCapAmbient x d n S hn q) z).det := by
  rw [GG07Data.literal_domain] at hz
  change z ∈ (normalized809Family x d n S hn Q.D7.charts.beta (Q.D7.charts.finite.index i)).domain at hz
  rw [hi] at hz
  obtain ⟨hd,hneg⟩ := outgoingCapAmbient_regular_neg x d n S hn q z hz hoff
  exact ⟨hd,neg_pos.mpr hneg⟩

/-- The literal selected incoming chart likewise has the original injection
and original covering value, with no outgoing gauge sign. -/
theorem selectedIncomingLiteral (i : Q.D7.native.Chart) (c : incomingCapBall)
    (hi : Q.D7.charts.finite.index i = .inr (.inl c)) (z : E4) (hz : z ∈ Q.D7.native.domain i) :
    Q.D7.native.projection i z =
        Geometry.GP942.Rescue809.incomingInclusion x d S.completion
          (incomingNativeBallMap n (incoming863InverseChart c z)) ∧
      (incomingNativeBallMap n (incoming863InverseChart c z)).val = incomingNativeCover n z := by
  have hs : z ∈ (incoming863InverseChart c).source := by
    rw [GG07Data.literal_domain] at hz
    change z ∈ (normalized809Family x d n S hn Q.D7.charts.beta (Q.D7.charts.finite.index i)).domain at hz
    rwa [hi] at hz
  constructor
  · rw [GG07Data.literal_projection]
    change (normalized809Family x d n S hn Q.D7.charts.beta (Q.D7.charts.finite.index i)).projection z = _
    rw [hi]
    rfl
  · change incomingNativeCover n (incoming863InverseChart c z).val = incomingNativeCover n z
    rw [(incoming949_chart_exact c).2.2 z hs]

/-- Positive ordinary incoming scalar on the exact selected normal sheet.
No asserted differentiability on the actual axis. -/
theorem selectedIncomingCalibratedScalar (i : Q.D7.native.Chart) (c : incomingCapBall)
    (hi : Q.D7.charts.finite.index i = .inr (.inl c)) (z : E4) (hz : z ∈ Q.D7.native.domain i)
    (hoff : unknotNormalReadout z ≠ 0) :
    Q.D7.native.projection i z =
      Geometry.GP942.Rescue809.incomingInclusion x d S.completion
        (incomingNativeBallMap n (incoming863InverseChart c z)) ∧
    (incomingNativeBallMap n (incoming863InverseChart c z)).val = incomingNativeCover n z ∧
    (fderiv ℝ (incomingNativeCover n) z).toLinearMap.det = (n : ℝ) ∧
    0 < (fderiv ℝ (incomingNativeCover n) z).toLinearMap.det := by
  rcases selectedIncomingLiteral x d n S hn Q i c hi z hz with ⟨hp,hv⟩
  refine ⟨hp,hv,incoming909_actual_cover_det n z hoff,?_⟩
  rw [incoming909_actual_cover_det n z hoff]
  exact_mod_cast hn

/-- Exact original retained normal raw-orientation coefficient, with literal
normalized selection. The genuine signed physical volume comparison is a
separate old pullback, not the coarse derivative at an axis point. -/
theorem selectedRetainedNormalCalibratedScalar (i : Q.D7.native.Chart)
    (p : Completion.Surface d.disk) (bp : retained949Domain x d n S p)
    (hi : Q.D7.charts.finite.index i = .inr (.inr (.inl ⟨p,bp⟩)))
    (z : E4) (hz : z ∈ Q.D7.native.domain i) :
    let a := retained984Weight x d n S p bp.val
    0 < axis953Sign a * retained984Weight x d n S p ((retained950NativeGauge a).symm z) := by
  rw [GG07Data.literal_domain] at hz
  change z ∈ (normalized809Family x d n S hn Q.D7.charts.beta (Q.D7.charts.finite.index i)).domain at hz
  rw [hi] at hz
  exact retained809_normalized_positive x d n S hn Q.D7.charts.beta p bp z hz

/-- Real ordinary retained parameter sign, on the identical original D7
fourth finite chart case (no fictitious normal-to-ordinary coordinate map). -/
theorem selectedRetainedOrdinaryCalibratedScalar (i : Q.D7.native.Chart)
    (q : capAttachmentOriginalPiece x d S.completion)
    (c : (retained949RegularChart x d n S q).domain)
    (hi : Q.D7.charts.finite.index i = .inr (.inr (.inr ⟨q,c⟩)))
    (z : E4) (hz : z ∈ Q.D7.native.domain i) :
    let a := retained809OrdinaryWeight x d n S q c.val
    0 < axis953Sign a * retained809OrdinaryWeight x d n S q ((retained950NativeGauge a).symm z) := by
  rw [GG07Data.literal_domain] at hz
  change z ∈ (normalized809Family x d n S hn Q.D7.charts.beta (Q.D7.charts.finite.index i)).domain at hz
  rw [hi] at hz
  exact retained809_ordinary_normalized_positive x d n S Q.D7.charts.beta q c z hz

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P030ExactHodge
