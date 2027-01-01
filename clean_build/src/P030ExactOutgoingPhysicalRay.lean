import P030ExactSelectedCapSigns

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Manifold
open scoped Topology Manifold ContDiff

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P030ExactHodge
open P026OriginalContext Geometry.GG02 Geometry.GG02.NormalizedFamily809
open Geometry.GG02.Outgoing809 Geometry.GG02.OutgoingFields809
open Geometry.GG02.OriginalWeight809 Geometry.GG02.OriginalFrame809
open Geometry.GG02.Reentry983 Geometry.GG02.Reentry1002 Geometry.GG02.FieldTransport809
open Geometry.GP01 Incoming809
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
open SourceCapBranchedTopology SourceActualCapCyclicCover SourceUnknotNormalCoordinates
open KnotHolonomy.ContractRevision20261110 SourceActualTwoCapGluing001
open SourceActualTwoCapComplement SourceActualTwoCapDivisor001
open SourceActualIncomingBallNative001 SourceActualIncomingBallCover001
universe u

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hn : 0 < n) (anchor : Circle)

local instance : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion

variable (Q : C0 x d n S hn anchor)

/-- The correct original regular locus of the selected outgoing quotient
projection implies the genuine upstairs off-branch clause used before
differentiation. No stronger domain premise is introduced in the result. -/
theorem outgoingExactPhysicalRay
    (i : Q.D7.native.Chart) (q : actual962FullPiece x d n)
    (hi : Q.D7.charts.finite.index i = .inl q) (z : E4)
    (hz : z ∈ Q.D7.native.domain i)
    (hr : Q.D7.native.projection i z ∉ actualTwoCapDivisor x d S.completion) :
    DifferentiableAt ℝ (outgoingCapAmbient x d n S hn q) z ∧
      0 < physicalCalibratedVolume true
        (fun k => (fderiv ℝ (outgoingCapAmbient x d n S hn q) z) (incoming909PhysicalBasis k)) := by
  let a := actual950OutgoingWeight x d n hn q (outgoing809SignData x d n S hn q).center
  let L := retained950NativeGauge a
  let u := L.symm z
  have hnz : z ∈ (outgoing809NormalizedChart x d n S hn q).domain := by
    rw [GG07Data.literal_domain] at hz
    change z ∈ (normalized809Family x d n S hn Q.D7.charts.beta (Q.D7.charts.finite.index i)).domain at hz
    rwa [hi] at hz
  have hsrc : u ∈ (actual966ChartAt x d n S hn q).domain := hnz.1
  have hpiece : actual962Chart x d n hn q u ∈ actual962FullPiece x d n := by
    rcases q with ⟨v|v,hq⟩
    · exact hsrc.2.1
    · exact ((actual962_window_data x d n hn ⟨.inr v,hq⟩ rfl).2.2.1 hsrc.2).2
  have hsame := selectedOutgoingLiteral x d n S hn Q i q hi z
  change Q.D7.native.projection i z = actual962SameX x d n S hn q u at hsame
  have hregular : actual962SameX x d n S hn q u ∉ actualTwoCapDivisor x d S.completion := by
    simpa only [hsame] using hr
  have hup := (actual966_nondivisor_iff x d n S hn q u hpiece).mp hregular
  have hnonbranch : actual962Chart x d n hn q u ∉ Set.range (capBranchInclusion x d n) := by
    obtain ⟨v,hv⟩ := hup
    rintro ⟨w,hw⟩
    have hh := hv.trans hw.symm
    change Sum.inl v = Sum.inr w at hh
    cases hh
  obtain ⟨hd, hpositive⟩ := selectedOutgoingCalibratedScalar x d n S hn Q i q hi z hz hnonbranch
  refine ⟨hd,?_⟩
  change 0 < ((-1 : ℝ) • physicalFourVolume)
    (fun k => (fderiv ℝ (outgoingCapAmbient x d n S hn q) z) (incoming909PhysicalBasis k))
  rw [ContinuousAlternatingMap.smul_apply, smul_eq_mul, neg_one_mul, incoming909_frame_jacobian]
  exact hpositive

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P030ExactHodge
