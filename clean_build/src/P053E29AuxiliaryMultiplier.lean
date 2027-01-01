import P053E29AuxiliaryGeometry
import P053SignedGlobalMultiplier
import P053AuxiliaryDeckProjection

/-! Multiplication by the given original physical scalar, on each of
the four unchanged global signed cores. Chart smoothness is the original
primitive weight/cutoff datum; equivariance is proved by the actual quotient. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 4096
open Set Function Manifold
open scoped ContDiff Topology Manifold

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P053E29Cap
open Geometry Geometry.GG26CanonicalFibre Geometry.GG26 Geometry.GG17
open GG41Original GG41Product P037OriginalFlat P037ActualNative
open GG40OutgoingAuxiliary Geometry.GG40OutgoingAuxiliary P037IncomingAuxiliary
open KnotHolonomy.ContractRevision20261110.SourceActualIncomingPhysicalMeasure001
open KnotHolonomy.ContractRevision20261110.SourceActualIncomingBallNative001
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceActualCapSphereRegularity
open KnotHolonomy.ContractRevision20261020 NativeEndParameterGeometry PositiveWeightSupply

universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) {n : ℕ}
  (S : ASDSetup.Raw.{u} d.disk n x.omega) [NeZero n]
  (hS : S.GeometryConditions) (hAb : AbelianBoundary S) (anchor : Circle)
  (D26 : GG26Data x d S hS hAb anchor) (hn : 0 < n)
  (G : GG41OriginalSelection x d n S hn anchor) (part : AuxiliaryComponent)
local notation "A" => atlas x d S hS anchor hn G part
local notation "π" => physicalProjection x d hn part

variable (φ : PhysicalCarrier x d part → ℝ)
  (hφ : ∀ i, ContDiffOn ℝ ∞
    (fun z => φ (physicalProjection x d hn part ((atlas x d S hS anchor hn G part).projection i z)))
    ((atlas x d S hS anchor hn G part).domain i))

include hφ

def auxiliaryScalarMultiplication (q : ℕ) :
    Core x d S hS hAb anchor D26 hn G part q →ₗ[ℝ]
      Core x d S hS hAb anchor D26 hn G part q := by
  have hdeck : ∀ (k : ZMod n) p,
      φ (π (auxiliaryGlobalDeck x d S hS anchor hn G part k p)) = φ (π p) := by
    intro k p
    rw [physicalProjection_globalDeck]
  cases part with
  | outgoingCap =>
      letI : T2Space (ActualOutgoingAuxiliaryNativeCap x d n hn) := outgoingNativeAuxiliary_hausdorff x d n hn
      letI := P037OutgoingAtlas.chartedSpace x d n hn S anchor G
      exact physicalScalarMultiplication x d S hS hAb anchor D26 (𝓡 4)
        (outgoingMatchedCharts x d S hS anchor hn G)
        (P037OutgoingAtlas.charts_cover x d n hn S anchor G)
        (outgoingCapFiniteDiffeomorph x d S hS anchor hn G)
        (fun p => φ (physicalProjection x d hn .outgoingCap p)) hφ hdeck q
  | incomingCap =>
      letI : T2Space (ActualIncomingNativeCap x d) := P037IncomingGeometry.actualIncoming_t2Space x d
      letI := P037IncomingShort.chartedSpace x d G.gamma G.gamma_pos G.gamma_lt_width.le
      exact physicalScalarMultiplication x d S hS hAb anchor D26 (𝓡 4)
        (incomingMatchedCharts x d S anchor hn G)
        (P037IncomingShort.charts_cover x d G.gamma G.gamma_pos G.gamma_lt_width.le)
        (P037IncomingGeometry.shortFiniteDiffeomorph x d G.gamma G.gamma_pos G.gamma_lt_width.le n)
        (fun p => φ (physicalProjection x d hn .incomingCap p)) hφ hdeck q
  | outgoingCylinder =>
      letI : T2Space (SourceCapBranchedCarrier.CapFilledCarrier x d n) := SourceCapFilledHausdorff.capFilled_t2Space x d n
      letI := outgoingBoundaryChartedSpace x d n hn
      exact physicalScalarMultiplication x d S hS hAb anchor D26 OutgoingNativeProductModel
        (outgoingCylinderChartE4 x d n hn) (outgoingCylinderCharts_cover x d hn)
        (outgoingCylinderFiniteDiffeomorph x d n hn)
        (fun p => φ (physicalProjection x d hn .outgoingCylinder p)) hφ hdeck q
  | incomingCylinder =>
      exact physicalScalarMultiplication x d S hS hAb anchor D26 SphereTimeModel
        incomingCylinderChartE4 incomingCylinderCharts_cover (incomingCylinderFiniteDiffeomorph n)
        (fun p => φ (physicalProjection x d hn .incomingCylinder p)) hφ hdeck q

theorem auxiliaryScalarMultiplication_read (q : ℕ)
    (a : Core x d S hS hAb anchor D26 hn G part q) (i : (A).Chart) (z : (A).Model) :
    (auxiliaryScalarMultiplication x d S hS hAb anchor D26 hn G part φ hφ q a).val.val i z =
      φ (π ((A).projection i z)) • a.val.val i z := by
  cases part <;> rfl

/-- The original `BaseWeight` of I13, with its literal physical pullback. -/
def auxiliaryBaseWeight (hpos : ∀ p, 0 < φ p) : NativePositiveWeights.BaseWeight A where
  val := fun p => φ (π p)
  pos := fun p => hpos (π p)
  smooth := hφ

#print axioms auxiliaryScalarMultiplication
#print axioms auxiliaryScalarMultiplication_read
#print axioms auxiliaryBaseWeight
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P053E29Cap
