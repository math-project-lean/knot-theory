import P030OutgoingNativeHodgeContinuation

/-! CP036: same selected Hodge, genuine SD fibre and actual downstream
GG37 pointwise normalization. The outbound A07/GG42 whole-paper ports
are separate. No topology on an ordinary complement fibre at an axis. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096
open Set Function MeasureTheory
open scoped BigOperators

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P030ExactHodge
open P026OriginalContext Geometry.GG02 Geometry.GG02.Outgoing809
open Geometry.GG26CanonicalFibre
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects ASDAdjoint ASDGeometry
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
open KnotHolonomy.ContractRevision20261110 SourceActualTwoCapGluing001
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open ASDNormalConventions ASDCharacteristicNumbers GG28Construction

universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hn : 0 < n) (anchor : Circle)
local instance p030ExactOutgoingActualGG37PortInst1 : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
local instance p030ExactOutgoingActualGG37PortInst2 : MeasurableSpace (ActualTwoCapAttachment x d S.completion) := borel _
local instance p030ExactOutgoingActualGG37PortInst3 : BorelSpace (ActualTwoCapAttachment x d S.completion) := ⟨rfl⟩

variable (Q : C0 x d n S hn anchor)
  (hS : S.GeometryConditions) (hAb : EndpointIndexContracts.AbelianBoundary S)

local notation "A" => Q.D7.native
local notation "C" => selectedFibre x d n S hS hAb anchor hn Q.D7
local notation "H" => originalSelectedHodge x d n S hS hAb anchor hn Q
local notation "L" => outgoingNativeInitialFrame x d n S hn anchor Q hS hAb
local notation "read" => outgoingNativeFrameTensor x d n S hn anchor Q hS hAb
local notation "continued" => outgoingNativeHodgeContinuation x d n S hn anchor Q hS hAb

/-- The literal continuation comparison recognizes membership of the real
GG37 star-fixed submodule. No pointwise value in the old set quotient is
used. The result also applies at the native axis of every outgoing chart. -/
theorem outgoingCP035_nativeFixed_iff_actualGG37
    (i : (A).Chart) (z : E4) (U : NativeAlternating 4 2 (C i)) :
    continued i z U = read i U ↔ U ∈ Geometry.GG37.selfDualAt A C H i z := by
  constructor
  · intro h
    change (H).star i z U = U
    apply ContinuousAlternatingMap.ext
    intro w
    apply (L i).injective
    have hv := congrArg (fun W : NativeAlternating 4 2 (V S hS hAb anchor) => W w) h
    change L i ((H).star i z U w) = L i (U w) at hv
    exact hv
  · intro h
    change (H).star i z U = U at h
    change read i ((H).star i z U) = read i U
    rw [h]

variable (pos : PositiveNormalConvention S)
  (hR : ReductionEndCondition S.bundle S.normalReduction)
local notation "D28" => (P026Original.ofOriginal x d n S hS hAb pos anchor hn Q hR).D28
local notation "g" => Q.D8.metric
local notation "B" => (D28).native

/-- Actual historical GG37 invocation with the same original D8 metric,
D28 fibre and SAME (H). The premise is membership of the genuine SD
pointwise domain in the fixed CP035 read, not a geometry compatibility
premise. This produces the actual exterior member, not a new _Data hook. -/
theorem outgoingCP035_actualGG37_apply_energy
    (i : (A).Chart) (z : E4) (hz : z ∈ (A).domain i)
    (f : C i) (U : NativeAlternating 4 2 (C i)) (hU : continued i z U = read i U) :
    let m := Geometry.GG37.nativeMetricFrameCLE A g i z hz
    let c := Geometry.GG37.nativeColour A C B i
    let T : Geometry.GG37.GenuineSDMetric A C H i z m c :=
      ⟨U, (outgoingCP035_nativeFixed_iff_actualGG37 x d n S hn anchor Q hS hAb i z U).mp hU⟩
    let p := WithLp.toLp 2 (f,T)
    let N := Geometry.GG37.actualPointwiseMetricNormalization A C H g B i z hz p
    N.1 = -f ∧ N.2.val = Real.sqrt 2 • U ∧
      ‖N.1‖^2 + ‖N.2‖^2 / 2 =
        ‖f‖^2 + ∑ s : Fin 2 → Fin (A).dimension,
          ‖U (fun j => Geometry.GG37.nativeMetricFrame A g i z (s j))‖^2 := by
  let m := Geometry.GG37.nativeMetricFrameCLE A g i z hz
  let c := Geometry.GG37.nativeColour A C B i
  let T : Geometry.GG37.GenuineSDMetric A C H i z m c :=
    ⟨U, (outgoingCP035_nativeFixed_iff_actualGG37 x d n S hn anchor Q hS hAb i z U).mp hU⟩
  let p := WithLp.toLp 2 (f,T)
  let N := Geometry.GG37.actualPointwiseMetricNormalization A C H g B i z hz p
  change N.1 = -f ∧ N.2.val = Real.sqrt 2 • U ∧ _
  refine ⟨rfl, rfl, ?_⟩
  have hNorm : ‖N.1‖^2 + ‖N.2‖^2 / 2 = ‖f‖^2 + ‖T‖^2 :=
    Geometry.GG37.pointwiseMetricNormalization_energy A C H i z m c p
  rw [hNorm, Geometry.GG37.actualGenuineMetric_norm_sq A C H g B i z hz T] <;> rfl

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P030ExactHodge
