import P026OriginalOutputs
import P026GG29Whole
import P026GG33Whole

/-! Entire original P026, from the unchanged physical C0 before the original
late reduction hypothesis. Every field below has the same D7, D8, D11,
initial cap fibre, original reference connection, and actual transitions. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 250000
set_option synthInstance.maxHeartbeats 15000
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false
open Set Function MeasureTheory
open scoped Topology ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P026Original
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.ContractRevision20261110 SourceActualTwoCapGluing001
open ASDNormalConventions ASDCharacteristicNumbers
open P026OriginalContext GG28Construction
universe u

/-- Generic storage keeps the complete dependent packet small to elaborate.
The original specialization and closed supplier below fix every input. -/
structure WholeOutputShape (T28 : Type*) (T29 T30 T31 T32 : T28 → Type*)
    (T33 : (D28 : T28) → T32 D28 → Prop) where
  D28 : T28
  D29 : T29 D28
  D30 : T30 D28
  D31 : T31 D28
  D32 : T32 D28
  D33 : T33 D28 D32

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : EndpointIndexContracts.AbelianBoundary S)
  (pos : PositiveNormalConvention S) (anchor : Circle) (hn : 0 < n)
local instance : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
local instance : MeasurableSpace (ActualTwoCapAttachment x d S.completion) := borel _
local instance : BorelSpace (ActualTwoCapAttachment x d S.completion) := ⟨rfl⟩
variable (Q : C0 x d n S hn anchor)

/-- The complete six outputs. GG29 uses exactly D28, GG30/GG31/GG32 use
its exact model, and GG33 uses exactly this D32 curvature. -/
abbrev Data := WholeOutputShape
  (GG28Data x d n S hS hAb anchor hn Q.D7)
  (fun D28 => GG29Data x d n S hS hAb anchor hn Q.D7 D28)
  (fun D28 => GG30Data x d n S hS hAb anchor hn Q.D7 D28.model)
  (fun D28 => GG31Data x d n S hS hAb anchor hn Q.g Q.D7 Q.D8 D28.model)
  (fun D28 => GG32Data x d S hS hAb anchor hn Q.g Q.D7 Q.D8
    Q.nu Q.beta Q.mu Q.D11 D28.model)
  (fun D28 D32 => GG33Data x d S hS hAb anchor hn Q.g Q.D7 Q.D8
    Q.nu Q.beta Q.mu Q.D11 D28.model D32)

/-- Closed full construction. The sole late input is the original
hReduction, after Q; no Ttop, solution, new source, desired law or chosen
transition/curvature/axis fixedness is accepted as an additional premise. -/
def ofOriginal (hReduction : ReductionEndCondition S.bundle S.normalReduction) :
    Data x d n S hS hAb anchor hn Q := by
  letI : NeZero n := ⟨Nat.ne_of_gt hn⟩
  exact {
  D28 := bundle x d n S hS hAb pos anchor hn Q hReduction
  D29 := GG29Data.ofOriginal Q.D7 Q.g Q.D5 hS hAb pos anchor hReduction
    (originalD20 x d n S anchor)
  D30 := connection x d n S hS hAb pos anchor hn Q hReduction
  D31 := covariant x d n S hS hAb pos anchor hn Q hReduction
  D32 := curvature x d n S hS hAb pos anchor hn Q hReduction
  D33 := GG33Data.ofGG32 x d S hS hAb anchor hn Q.g Q.D7 Q.D8
    Q.nu Q.beta Q.mu Q.D11
    (bundle x d n S hS hAb pos anchor hn Q hReduction).model
    (curvature x d n S hS hAb pos anchor hn Q hReduction) }

omit Q in
include pos in
/-- Original quantifier order: choose the one physical C0 first, then
produce the entire packet for each late hReduction, before any Ttop/a. -/
theorem exists_original_P026 (hInput : SourceEndpointContracts.Task0306.Input) :
    ∃ Q : C0 x d n S hn anchor,
      ∀ hReduction : ReductionEndCondition S.bundle S.normalReduction,
        Nonempty (Data x d n S hS hAb anchor hn Q) := by
  refine ⟨originalC0 x d n S hn anchor hS hInput hAb pos, ?_⟩
  intro hReduction
  exact ⟨ofOriginal x d n S hS hAb pos anchor hn _ hReduction⟩

#print axioms ofOriginal
#print axioms exists_original_P026
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P026Original
