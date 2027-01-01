import P030OutgoingNativeHodgeContinuation
import P030ExactSelectedHodgeSeamJets

/-! Full-axis outgoing coefficients in the exact original piece metric,
and equality of every finite jet in the fixed genuine cap fibre. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096
open Set Function
open scoped Topology ContDiff

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P030ExactHodge
open P026OriginalContext Geometry.GG02 Geometry.GG02.NormalizedFamily809
open Geometry.GG02.Outgoing809 Geometry.GG26CanonicalFibre
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects ASDAdjoint ASDGeometry
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
open KnotHolonomy.ContractRevision20261110 SourceActualTwoCapGluing001 SourceActualTwoCapDivisor001
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open GG28Construction GG29Construction P026Hodge

universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hn : 0 < n) (anchor : Circle)
local instance p030OutgoingAllAxisHodgeInst1 : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion

variable (Q : C0 x d n S hn anchor) (hS : S.GeometryConditions)
  (hAb : EndpointIndexContracts.AbelianBoundary S)
local notation "Fi" => selectedFibre x d n S hS hAb anchor hn Q.D7
local notation "Vcap" => V S hS hAb anchor
local notation "H" => originalSelectedHodge x d n S hS hAb anchor hn Q
local notation "e" => selectedBasis x d n S hn Q.D7

/-- The original outgoing1031 metric, without a regular-locus restriction.
The fixed initial fibre and both native tangent slots include the axis. -/
theorem outgoing_full_original_native_coefficients (i : Q.D7.native.Chart)
    (q : actual962FullPiece x d n) (hi : Q.D7.charts.finite.index i = .inl q)
    (z : E4) (U : NativeAlternating 4 2 (Fi i)) :
    actualTwoFormFrameCoefficient
      (outgoingNativeHodgeContinuation x d n S hn anchor Q hS hAb i z U) e =
      tensorHodgeCoefficients e (GG08Reentry1031.outgoing1031Tensor x d n S hn Q.g q z)
        (outgoingNativeFrameTensor x d n S hn anchor Q hS hAb i U) := by
  have h := outgoingNativeHodgeContinuation_full_coefficients x d n S hn anchor Q hS hAb i z U
  have hm : GG08Reentry1034.selected1034Tensor x d n S hn Q.g Q.D7 i z =
      GG08Reentry1031.outgoing1031Tensor x d n S hn Q.g q z := by
    simp only [GG08Reentry1034.selected1034Tensor, hi]
  exact h.trans (congrArg (fun g : E4 →L[ℝ] E4 →L[ℝ] ℝ =>
    tensorHodgeCoefficients e g
      (outgoingNativeFrameTensor x d n S hn anchor Q hS hAb i U)) hm)

/-- A fixed-target continuous reading of the actual regular physical values
has the same full native germ and every finite jet, including at each axis.
This uses actual regular density, never a derivative of the coarse quotient. -/
theorem outgoing_full_native_finite_jets (i : Q.D7.native.Chart)
    (q : actual962FullPiece x d n) (hi : Q.D7.charts.finite.index i = .inl q)
    (U : E4 → NativeAlternating 4 2 (Fi i)) (W : E4 → NativeAlternating 4 2 Vcap)
    (hU : ContDiffOn ℝ ∞ U (Q.D7.native.domain i))
    (hW : ContinuousOn W (Q.D7.native.domain i))
    (hr : EqOn W (fun z => outgoingNativeHodgeContinuation x d n S hn anchor Q hS hAb i z (U z))
      (Q.D7.native.domain i ∩
        {z | Q.D7.native.projection i z ∉ actualTwoCapDivisor x d S.completion})) :
    OpenTransportJets (Q.D7.native.domain i) W
      (fun z => outgoingNativeHodgeContinuation x d n S hn anchor Q hS hAb i z (U z)) := by
  have hEq := outgoingNativeHodgeContinuation_unique x d n S hn anchor Q hS hAb i q hi U W hU hW hr
  refine ⟨hEq, ?_, ?_, ?_⟩
  · exact outgoingNativeHodgeContinuation_germ x d n S hn anchor Q hS hAb i q hi U W hU hW hr
  · intro z hz m
    exact iteratedFDerivWithin_congr hEq hz m
  · intro z hz m
    calc
      iteratedFDeriv ℝ m W z = iteratedFDerivWithin ℝ m W (Q.D7.native.domain i) z :=
        (iteratedFDerivWithin_of_isOpen (f := W) m (Q.D7.native.domain_open i) hz).symm
      _ = _ := iteratedFDerivWithin_congr hEq hz m
      _ = _ := iteratedFDerivWithin_of_isOpen
        (f := fun t => outgoingNativeHodgeContinuation x d n S hn anchor Q hS hAb i t (U t))
        m (Q.D7.native.domain_open i) hz

#print axioms outgoing_full_original_native_coefficients
#print axioms outgoing_full_native_finite_jets
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P030ExactHodge
