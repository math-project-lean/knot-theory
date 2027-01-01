import P030ExactSelectedHodgeLaws

/-! CP035 A: same-native-coordinate continuation, using the original cap
initial fibre on the exact selected chart. A does not import the held
negative-determinant algebra or the unverified CP034 ordinary files. -/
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
local instance p030OutgoingNativeHodgeContinuationInst1 : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion

variable (Q : C0 x d n S hn anchor) (hS : S.GeometryConditions)
  (hAb : EndpointIndexContracts.AbelianBoundary S)
local notation "Fi" => selectedFibre x d n S hS hAb anchor hn Q.D7
local notation "Vcap" => V S hS hAb anchor
local notation "H" => originalSelectedHodge x d n S hS hAb anchor hn Q
local notation "e" => selectedBasis x d n S hn Q.D7

/-- Frame from the already genuine P026 selected fibre to the actual original
cap initial fibre. It is the very coordinate pair used by outgoing CapReadout
on the regular locus. No norm is installed on the cyclic set quotient. -/
def outgoingNativeInitialFrame (i : Q.D7.native.Chart) : Fi i ≃ₗᵢ[ℝ] Vcap :=
  (selectedCoordinates x d n S hS hAb anchor hn Q.D7 i).trans (initialFrame S hS hAb anchor)

def outgoingNativeFrameTensor (i : Q.D7.native.Chart) :
    NativeAlternating 4 2 (Fi i) →L[ℝ] NativeAlternating 4 2 Vcap :=
  alternatingTransport 2 (ContinuousLinearEquiv.refl ℝ E4)
    (outgoingNativeInitialFrame x d n S hn anchor Q hS hAb i).toContinuousLinearEquiv

theorem outgoingNativeFrameTensor_apply (i : Q.D7.native.Chart)
    (U : NativeAlternating 4 2 (Fi i)) (a : Fin 2 → E4) :
    outgoingNativeFrameTensor x d n S hn anchor Q hS hAb i U a =
      outgoingNativeInitialFrame x d n S hn anchor Q hS hAb i (U a) := rfl

/-- Put the same original full-native star into the one genuine cap fibre
before taking any limit. No ordinary derivative, ordinary fibre, or inverse
branching map is evaluated at an axis point. -/
def outgoingNativeHodgeContinuation (i : Q.D7.native.Chart) (z : E4)
    (U : NativeAlternating 4 2 (Fi i)) : NativeAlternating 4 2 Vcap :=
  outgoingNativeFrameTensor x d n S hn anchor Q hS hAb i ((H).star i z U)

theorem outgoingNativeHodgeContinuation_full_coefficients (i : Q.D7.native.Chart)
    (z : E4) (U : NativeAlternating 4 2 (Fi i)) :
    actualTwoFormFrameCoefficient
        (outgoingNativeHodgeContinuation x d n S hn anchor Q hS hAb i z U) e =
      tensorHodgeCoefficients e
        (GG08Reentry1034.selected1034Tensor x d n S hn Q.g Q.D7 i z)
        (outgoingNativeFrameTensor x d n S hn anchor Q hS hAb i U) := by
  let L : Fi i →L[ℝ] Vcap :=
    (outgoingNativeInitialFrame x d n S hn anchor Q hS hAb i).toContinuousLinearEquiv.toContinuousLinearMap
  have coeff (W : NativeAlternating 4 2 (Fi i)) :
      actualTwoFormFrameCoefficient (outgoingNativeFrameTensor x d n S hn anchor Q hS hAb i W) e =
        fun k => L (actualTwoFormFrameCoefficient W e k) := by
    funext k
    rfl
  have hNative :
      actualTwoFormFrameCoefficient ((H).star i z U) e =
        tensorHodgeCoefficients e (Q.D8.metric.tensor i z) U :=
    selectedStar_coefficients x d n S hn Q.g Q.D7 Q.D8 Fi i z U
  change actualTwoFormFrameCoefficient
    (outgoingNativeFrameTensor x d n S hn anchor Q hS hAb i ((H).star i z U)) e = _
  rw [coeff, hNative]
  have hmetric : Q.D8.metric.tensor i z =
      GG08Reentry1034.selected1034Tensor x d n S hn Q.g Q.D7 i z :=
    congrFun (congrFun Q.D8.actualTensor i) z
  calc
    _ = tensorHodgeCoefficients e (Q.D8.metric.tensor i z)
        (outgoingNativeFrameTensor x d n S hn anchor Q hS hAb i U) := by
      unfold tensorHodgeCoefficients
      rw [coeff U, inverseGramHodge_map]
    _ = _ := congrArg (fun g : E4 →L[ℝ] E4 →L[ℝ] ℝ =>
      tensorHodgeCoefficients e g
        (outgoingNativeFrameTensor x d n S hn anchor Q hS hAb i U)) hmetric

theorem outgoingNativeHodgeContinuation_smooth
    (i : Q.D7.native.Chart) (U : E4 → NativeAlternating 4 2 (Fi i))
    (hU : ContDiffOn ℝ ∞ U (Q.D7.native.domain i)) :
    ContDiffOn ℝ ∞ (fun z => outgoingNativeHodgeContinuation x d n S hn anchor Q hS hAb i z (U z))
      (Q.D7.native.domain i) := by
  let L := outgoingNativeFrameTensor x d n S hn anchor Q hS hAb i
  have hStar := ((H).smooth i).clm_apply hU
  exact L.contDiff.comp_contDiffOn hStar

/-- Actual outgoing chart density, not an assumption about an auxiliary
regular domain or a statement about the coarse branch derivative. -/
theorem outgoingNativeRegularDense (i : Q.D7.native.Chart)
    (q : actual962FullPiece x d n) (hi : Q.D7.charts.finite.index i = .inl q) :
    Q.D7.native.domain i ⊆ closure (Q.D7.native.domain i ∩
      {z | Q.D7.native.projection i z ∉ actualTwoCapDivisor x d S.completion}) := by
  have hs : Q.D7.native.domain i ⊆
      (normalized809Family x d n S hn Q.D7.charts.beta (.inl q)).domain := by
    intro z hz
    rw [GG07Data.literal_domain] at hz
    change z ∈ (normalized809Family x d n S hn Q.D7.charts.beta
      (Q.D7.charts.finite.index i)).domain at hz
    simpa only [hi] using hz
  have hr : {z | P026FullRegularity.Regular x d n S hn Q.D7.charts.beta (.inl q) z} =
      {z | Q.D7.native.projection i z ∉ actualTwoCapDivisor x d S.completion} := by
    ext z
    change P026FullRegularity.Regular x d n S hn Q.D7.charts.beta (.inl q) z ↔
      Q.D7.native.projection i z ∉ actualTwoCapDivisor x d S.completion
    unfold P026FullRegularity.Regular
    rw [GG07Data.literal_projection]
    change _ ↔ (normalized809Family x d n S hn Q.D7.charts.beta
      (Q.D7.charts.finite.index i)).projection z ∉ actualTwoCapDivisor x d S.completion
    rw [hi]
  rw [← hr]
  exact P026FullRegularity.closure_regular x d n S hn Q.D7.charts.beta (.inl q)
    (Q.D7.native.domain i) (Q.D7.native.domain_open i) hs

/-- Uniqueness in the fixed normed cap fibre, not in the varying ordinary
or raw quotient fibre. Any independently supplied continuous native
normalized read of the regular physical values agrees at every axis. -/
theorem outgoingNativeHodgeContinuation_unique (i : Q.D7.native.Chart)
    (q : actual962FullPiece x d n) (hi : Q.D7.charts.finite.index i = .inl q)
    (U : E4 → NativeAlternating 4 2 (Fi i)) (W : E4 → NativeAlternating 4 2 Vcap)
    (hU : ContDiffOn ℝ ∞ U (Q.D7.native.domain i))
    (hW : ContinuousOn W (Q.D7.native.domain i))
    (hr : EqOn W (fun z => outgoingNativeHodgeContinuation x d n S hn anchor Q hS hAb i z (U z))
      (Q.D7.native.domain i ∩
        {z | Q.D7.native.projection i z ∉ actualTwoCapDivisor x d S.completion})) :
    EqOn W (fun z => outgoingNativeHodgeContinuation x d n S hn anchor Q hS hAb i z (U z))
      (Q.D7.native.domain i) :=
  hr.of_subset_closure hW
    (outgoingNativeHodgeContinuation_smooth x d n S hn anchor Q hS hAb i U hU).continuousOn
    inter_subset_left (outgoingNativeRegularDense x d n S hn anchor Q i q hi)

/-- Equality on the exact open chart gives the full native germ at every
point. Any within/ordinary finite-jet comparison uses this germ, not a
derivative of the varying ordinary complement fields across the divisor. -/
theorem outgoingNativeHodgeContinuation_germ (i : Q.D7.native.Chart)
    (q : actual962FullPiece x d n) (hi : Q.D7.charts.finite.index i = .inl q)
    (U : E4 → NativeAlternating 4 2 (Fi i)) (W : E4 → NativeAlternating 4 2 Vcap)
    (hU : ContDiffOn ℝ ∞ U (Q.D7.native.domain i))
    (hW : ContinuousOn W (Q.D7.native.domain i))
    (hr : EqOn W (fun z => outgoingNativeHodgeContinuation x d n S hn anchor Q hS hAb i z (U z))
      (Q.D7.native.domain i ∩
        {z | Q.D7.native.projection i z ∉ actualTwoCapDivisor x d S.completion}))
    (z : E4) (hz : z ∈ Q.D7.native.domain i) :
    W =ᶠ[𝓝 z] (fun v => outgoingNativeHodgeContinuation x d n S hn anchor Q hS hAb i v (U v)) := by
  filter_upwards [(Q.D7.native.domain_open i).mem_nhds hz] with v hv
  exact outgoingNativeHodgeContinuation_unique
    x d n S hn anchor Q hS hAb i q hi U W hU hW hr hv

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P030ExactHodge

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P026GG28CyclicAssociated
universe u v
variable {n : ℕ} {Y : Type u} {W : Type v}
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  (D : CyclicAction n Y) (ρ : ZMod n →+ Additive (W ≃ₗᵢ[ℝ] W))

/-- Exact discriminator for the old associated pointwise quotient. A
descended faithful comparison into it needs trivial fibre stabilizer
action, not just a proof of norm preservation. Covers all actions and
can be specialized to the literal outgoing axis. -/
theorem represented_injective_iff_stabilizer_trivial_action (p : Y) :
    Function.Injective (represented D ρ p) ↔
      ∀ k, D.act k p = p → ∀ a : W, Additive.toMul (ρ k) a = a := by
  constructor
  · intro h k hk a
    have hq := represented_deck D ρ k p a
    rw [hk] at hq
    exact h hq
  · intro h a b hab
    obtain ⟨k, hk, hv⟩ := (represented_eq_iff D ρ p p a b).mp hab
    exact (h k hk a).symm.trans hv

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P026GG28CyclicAssociated
