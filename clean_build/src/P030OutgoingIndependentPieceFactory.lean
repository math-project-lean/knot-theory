import P030OutgoingAllAxisHodge
import KnotHolonomy.ContractRevision20261109.SourceOrientedHodgeModel

/-! Independent original outgoing piece factory. Its value is rebuilt
from the literal outgoing1031 metric and the original six-pair coefficient
formula in the genuine cap initial fibre. Comparison with the selected
operator supplies proofs of continuity, smoothness and full native jets. -/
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
open KnotHolonomy.ContractRevision20261109 SourceOrientedHodgeModel SourceActualEndHodgeTransport

universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hn : 0 < n) (anchor : Circle)
local instance p030OutgoingIndependentPieceFactoryInst1 : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion

variable (Q : C0 x d n S hn anchor) (hS : S.GeometryConditions)
  (hAb : EndpointIndexContracts.AbelianBoundary S)
local notation "Fi" => selectedFibre x d n S hS hAb anchor hn Q.D7
local notation "Vcap" => V S hS hAb anchor
local notation "H" => originalSelectedHodge x d n S hS hAb anchor hn Q
local notation "e" => selectedBasis x d n S hn Q.D7

/-- This literal piece value contains only the original outgoing metric,
its inverse-Gram coefficient formula and the actual native fibre frame. -/
def outgoingIndependentPieceValue (i : Q.D7.native.Chart)
    (q : actual962FullPiece x d n) (z : E4)
    (U : NativeAlternating 4 2 (Fi i)) : NativeAlternating 4 2 Vcap :=
  formOfCoefficients e
    (tensorHodgeCoefficients e (GG08Reentry1031.outgoing1031Tensor x d n S hn Q.g q z)
      (outgoingNativeFrameTensor x d n S hn anchor Q hS hAb i U))

theorem outgoingIndependentPieceValue_coefficients (i : Q.D7.native.Chart)
    (q : actual962FullPiece x d n) (z : E4)
    (U : NativeAlternating 4 2 (Fi i)) :
    actualTwoFormFrameCoefficient
      (outgoingIndependentPieceValue x d n S hn anchor Q hS hAb i q z U) e =
      tensorHodgeCoefficients e (GG08Reentry1031.outgoing1031Tensor x d n S hn Q.g q z)
        (outgoingNativeFrameTensor x d n S hn anchor Q hS hAb i U) :=
  formOfCoefficients_readback e _

/-- Independent coefficient reconstruction agrees with the full native
continuation at every point, including every true source axis. -/
theorem outgoingIndependentPieceValue_eq_continuation (i : Q.D7.native.Chart)
    (q : actual962FullPiece x d n) (hi : Q.D7.charts.finite.index i = .inl q)
    (z : E4) (U : NativeAlternating 4 2 (Fi i)) :
    outgoingIndependentPieceValue x d n S hn anchor Q hS hAb i q z U =
      outgoingNativeHodgeContinuation x d n S hn anchor Q hS hAb i z U := by
  apply actualTwoFormFrameCoefficient_injective e
  rw [outgoingIndependentPieceValue_coefficients]
  exact (outgoing_full_original_native_coefficients x d n S hn anchor Q hS hAb i q hi z U).symm

/-- Continuous linear factory with the independent original piece formula
as its actual `toFun`. The selected operator occurs only in the proofs. -/
def outgoingIndependentPieceFactory (i : Q.D7.native.Chart)
    (q : actual962FullPiece x d n) (hi : Q.D7.charts.finite.index i = .inl q)
    (z : E4) : NativeAlternating 4 2 (Fi i) →L[ℝ] NativeAlternating 4 2 Vcap where
  toFun := fun U => formOfCoefficients e
    (tensorHodgeCoefficients e (GG08Reentry1031.outgoing1031Tensor x d n S hn Q.g q z)
      (outgoingNativeFrameTensor x d n S hn anchor Q hS hAb i U))
  map_add' := by
    intro U W
    change outgoingIndependentPieceValue x d n S hn anchor Q hS hAb i q z (U + W) =
      outgoingIndependentPieceValue x d n S hn anchor Q hS hAb i q z U +
        outgoingIndependentPieceValue x d n S hn anchor Q hS hAb i q z W
    rw [outgoingIndependentPieceValue_eq_continuation x d n S hn anchor Q hS hAb i q hi,
      outgoingIndependentPieceValue_eq_continuation x d n S hn anchor Q hS hAb i q hi,
      outgoingIndependentPieceValue_eq_continuation x d n S hn anchor Q hS hAb i q hi]
    exact map_add ((outgoingNativeFrameTensor x d n S hn anchor Q hS hAb i).comp ((H).star i z)) U W
  map_smul' := by
    intro r U
    change outgoingIndependentPieceValue x d n S hn anchor Q hS hAb i q z (r • U) =
      r • outgoingIndependentPieceValue x d n S hn anchor Q hS hAb i q z U
    rw [outgoingIndependentPieceValue_eq_continuation x d n S hn anchor Q hS hAb i q hi,
      outgoingIndependentPieceValue_eq_continuation x d n S hn anchor Q hS hAb i q hi]
    exact map_smul ((outgoingNativeFrameTensor x d n S hn anchor Q hS hAb i).comp ((H).star i z)) r U
  cont := by
    change Continuous (outgoingIndependentPieceValue x d n S hn anchor Q hS hAb i q z)
    let L : NativeAlternating 4 2 (Fi i) →L[ℝ] NativeAlternating 4 2 Vcap :=
      (outgoingNativeFrameTensor x d n S hn anchor Q hS hAb i).comp ((H).star i z)
    have heq : outgoingIndependentPieceValue x d n S hn anchor Q hS hAb i q z =
        (fun U => L U) := by
      funext U
      exact outgoingIndependentPieceValue_eq_continuation x d n S hn anchor Q hS hAb i q hi z U
    rw [heq]
    exact L.continuous

/-- Literal actual value: no chosen extension or selected Hodge appears. -/
theorem outgoingIndependentPieceFactory_literal (i : Q.D7.native.Chart)
    (q : actual962FullPiece x d n) (hi : Q.D7.charts.finite.index i = .inl q)
    (z : E4) (U : NativeAlternating 4 2 (Fi i)) :
    outgoingIndependentPieceFactory x d n S hn anchor Q hS hAb i q hi z U =
      formOfCoefficients e
        (tensorHodgeCoefficients e (GG08Reentry1031.outgoing1031Tensor x d n S hn Q.g q z)
          (outgoingNativeFrameTensor x d n S hn anchor Q hS hAb i U)) := rfl

theorem outgoingIndependentPieceFactory_eq_continuation (i : Q.D7.native.Chart)
    (q : actual962FullPiece x d n) (hi : Q.D7.charts.finite.index i = .inl q)
    (z : E4) (U : NativeAlternating 4 2 (Fi i)) :
    outgoingIndependentPieceFactory x d n S hn anchor Q hS hAb i q hi z U =
      outgoingNativeHodgeContinuation x d n S hn anchor Q hS hAb i z U :=
  outgoingIndependentPieceValue_eq_continuation x d n S hn anchor Q hS hAb i q hi z U

theorem outgoingIndependentPieceFactory_eq_composition (i : Q.D7.native.Chart)
    (q : actual962FullPiece x d n) (hi : Q.D7.charts.finite.index i = .inl q)
    (z : E4) :
    outgoingIndependentPieceFactory x d n S hn anchor Q hS hAb i q hi z =
      (outgoingNativeFrameTensor x d n S hn anchor Q hS hAb i).comp ((H).star i z) := by
  apply ContinuousLinearMap.ext
  intro U
  exact outgoingIndependentPieceFactory_eq_continuation x d n S hn anchor Q hS hAb i q hi z U

/-- Full operator-valued smoothness on the unchanged native open chart. -/
theorem outgoingIndependentPieceFactory_smooth (i : Q.D7.native.Chart)
    (q : actual962FullPiece x d n) (hi : Q.D7.charts.finite.index i = .inl q) :
    ContDiffOn ℝ ∞ (outgoingIndependentPieceFactory x d n S hn anchor Q hS hAb i q hi)
      (Q.D7.native.domain i) := by
  have heq : outgoingIndependentPieceFactory x d n S hn anchor Q hS hAb i q hi =
      fun z => (outgoingNativeFrameTensor x d n S hn anchor Q hS hAb i).comp ((H).star i z) :=
    funext (outgoingIndependentPieceFactory_eq_composition x d n S hn anchor Q hS hAb i q hi)
  rw [heq]
  exact contDiffOn_const.clm_comp ((H).smooth i)

theorem outgoingIndependentPieceFactory_smooth_apply (i : Q.D7.native.Chart)
    (q : actual962FullPiece x d n) (hi : Q.D7.charts.finite.index i = .inl q)
    (U : E4 → NativeAlternating 4 2 (Fi i))
    (hU : ContDiffOn ℝ ∞ U (Q.D7.native.domain i)) :
    ContDiffOn ℝ ∞
      (fun z => outgoingIndependentPieceFactory x d n S hn anchor Q hS hAb i q hi z (U z))
      (Q.D7.native.domain i) :=
  (outgoingIndependentPieceFactory_smooth x d n S hn anchor Q hS hAb i q hi).clm_apply hU

/-- Every within and ambient finite jet compares the independently
constructed full piece value with the selected continuation. The actual
regular density theorem supplies the full native germ, including axes. -/
theorem outgoingIndependentPieceFactory_finite_jets (i : Q.D7.native.Chart)
    (q : actual962FullPiece x d n) (hi : Q.D7.charts.finite.index i = .inl q)
    (U : E4 → NativeAlternating 4 2 (Fi i))
    (hU : ContDiffOn ℝ ∞ U (Q.D7.native.domain i)) :
    OpenTransportJets (Q.D7.native.domain i)
      (fun z => outgoingIndependentPieceFactory x d n S hn anchor Q hS hAb i q hi z (U z))
      (fun z => outgoingNativeHodgeContinuation x d n S hn anchor Q hS hAb i z (U z)) := by
  exact outgoing_full_native_finite_jets x d n S hn anchor Q hS hAb i q hi U
    (fun z => outgoingIndependentPieceFactory x d n S hn anchor Q hS hAb i q hi z (U z)) hU
    (outgoingIndependentPieceFactory_smooth_apply x d n S hn anchor Q hS hAb i q hi U hU).continuousOn
    (fun z _ => outgoingIndependentPieceFactory_eq_continuation x d n S hn anchor Q hS hAb i q hi z (U z))

#print axioms outgoingIndependentPieceFactory_literal
#print axioms outgoingIndependentPieceFactory_eq_continuation
#print axioms outgoingIndependentPieceFactory_smooth
#print axioms outgoingIndependentPieceFactory_finite_jets
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P030ExactHodge
