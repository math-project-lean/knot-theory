import P026OriginalContext
import P026GG28GG30Data
import P026GG31Whole
import P026GG32Whole

/-! The four material outputs below use ONE already selected original C0.
The reduction hypothesis occurs only after that context; no output takes a
terminal time, solution, second metric/measure, replacement cover, or frame. -/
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
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : EndpointIndexContracts.AbelianBoundary S)
  (pos : PositiveNormalConvention S) (anchor : Circle) (hn : 0 < n)
variable [NeZero n]
local instance : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
local instance : MeasurableSpace (ActualTwoCapAttachment x d S.completion) := borel _
local instance : BorelSpace (ActualTwoCapAttachment x d S.completion) := ⟨rfl⟩

variable (Q : C0 x d n S hn anchor)
  (hReduction : ReductionEndCondition S.bundle S.normalReduction)

/-- The actual rank-three metric Lie bundle on the fixed original atlas. -/
def bundle : GG28Data x d n S hS hAb anchor hn Q.D7 :=
  GG28Data.ofOriginal Q.D7 Q.g Q.D5 hS hAb pos anchor hReduction
    (originalD20 x d n S anchor)

/-- The literal original reference connection, with zero coefficients on
the two caps, on exactly the preceding actual bundle. -/
def connection : GG30Data x d n S hS hAb anchor hn Q.D7
    (bundle x d n S hS hAb pos anchor hn Q hReduction).model :=
  GG30Data.ofOriginal Q.D7 Q.g Q.D5 hS hAb pos anchor hReduction
    (originalD20 x d n S anchor)

/-- All ordered and exterior first derivatives, with the original GG08
metric and the same fixed connection and actual bundle. -/
def covariant : GG31Data x d n S hS hAb anchor hn Q.g Q.D7 Q.D8
    (bundle x d n S hS hAb pos anchor hn Q hReduction).model :=
  GG31Data.ofOriginal (x := x) (d := d) (n := n) (S := S)
    (hS := hS) (hAb := hAb) (anchor := anchor) (hn := hn)
    (gcap := Q.g) (D7 := Q.D7) (D8 := Q.D8) (D5 := Q.D5)
    (pos := pos) (hR := hReduction) (D20 := originalD20 x d n S anchor)

/-- One curvature tensor from the actual GG30 output. Its operator, true
two-slot covariance, six components, metric and measure all use this C0. -/
def curvature : GG32Data x d S hS hAb anchor hn Q.g Q.D7 Q.D8
    Q.nu Q.beta Q.mu Q.D11
    (bundle x d n S hS hAb pos anchor hn Q hReduction).model :=
  GG32Data.ofGG30 x d S hS hAb anchor hn Q.g Q.D7 Q.D8
    Q.nu Q.beta Q.mu Q.D11
    (bundle x d n S hS hAb pos anchor hn Q hReduction).model
    (connection x d n S hS hAb pos anchor hn Q hReduction)

theorem bundle_is_original :
    bundle x d n S hS hAb pos anchor hn Q hReduction =
      GG28Data.ofOriginal Q.D7 Q.g Q.D5 hS hAb pos anchor hReduction
        (originalD20 x d n S anchor) := rfl

theorem connection_is_original :
    connection x d n S hS hAb pos anchor hn Q hReduction =
      GG30Data.ofOriginal Q.D7 Q.g Q.D5 hS hAb pos anchor hReduction
        (originalD20 x d n S anchor) := rfl

#print axioms bundle
#print axioms connection
#print axioms covariant
#print axioms curvature
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P026Original
