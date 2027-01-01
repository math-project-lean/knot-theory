import P053N12OriginalCylinderGenuineCore
import P053N12OriginalCylinderPairing
import P053E29AuxiliaryI13
import P053RefinedScalarCore
set_option linter.unusedSectionVars false
set_option quotPrecheck false

/-! The literal original N01 physical cylinder weight is shared by the
original quotient I13 channel and its original raw signed-core realization.
The full native core maps commute with that same multiplier in all degrees.
No equality of an arbitrary chosen weight is an input. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 2900000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 8192
open Set Function Manifold MeasureTheory
open scoped Topology Manifold ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P053N12OriginalCylinderWeight
open scoped P053E29Cap
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects ASDAdjoint
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapFilledHausdorff
open SourceActualCapSphereRegularity
open Geometry.GG41Original Geometry.GG41Product
open P037NativeAtlas P037OriginalFlat P037ActualNative P037ProductCalibration
open NativeFiniteJets NativeTargetJets NativePositiveWeights
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions) [NeZero n]
  (hAb : AbelianBoundary S) (anchor : Circle)
  (G : GG41OriginalSelection x d n S hn anchor)
  (D26 : GG26Data x d S hS hAb anchor) (delta mu : ℝ)

namespace Incoming
local notation "C" => P043IncomingCylinderChannel.channel x d n hn S hS hAb anchor G D26 delta mu
local notation "A" => P053E29Cap.atlas x d S hS anchor hn G .incomingCylinder
local notation "pi" => P053E29Cap.physicalProjection x d hn .incomingCylinder
local notation "Raw" q => P053E29Cap.Core x d S hS hAb anchor D26 hn G .incomingCylinder q
local notation "Hraw" => P053E29Cap.originalHodgeTwo x d S hS hAb anchor hn G .incomingCylinder
local notation "RawTarget" => P053E29Cap.GenuineCore x d S hS hAb anchor D26 hn G .incomingCylinder Hraw
local notation "LS" => P053N12OriginalCylinderGenuineCore.Incoming.sourceEquivalence
  x d n hn S hS hAb anchor G D26 delta mu
local notation "LT" => P053N12OriginalCylinderGenuineCore.Incoming.targetEquivalence
  x d n hn S hS hAb anchor G D26 delta mu
local notation "ord" q => P053N12OriginalCylinderPairing.Incoming.ordered
  x d n hn S hS hAb anchor G D26 delta mu q

def physicalWeight : P053E29Cap.PhysicalCarrier x d .incomingCylinder → ℝ :=
  fun p => P043N01.signedCylinderValue G.gamma delta mu p.2

local notation "phi" => physicalWeight x d n hn S anchor G delta mu

theorem physicalWeight_positive : ∀ p, 0 < phi p :=
  fun p => P043N01.signedCylinderValue_positive G.gamma delta mu p.2

theorem physicalWeight_smooth : ∀ i, ContDiffOn ℝ ∞
    (fun z => phi (pi ((A).projection i z))) ((A).domain i) := by
  intro i
  change ContDiffOn ℝ ∞
    (fun z => P043N01.signedCylinderValue G.gamma delta mu ((incomingCylinderChartE4 i).symm z).2)
    (incomingCylinderChartE4 i).target
  exact (((P043N01.signedCylinderValue_smooth G.gamma delta mu).contMDiff.comp contMDiff_snd).comp_contMDiffOn
    (incomingCylinderChartE4 i).contMDiffOn_invFun).contDiffOn

/-- The whole physical scalar, not only its common-band value. -/
theorem physicalWeight_original (p : (C).Base) : phi p = (C).weight.val p := rfl

local notation "hphi" => physicalWeight_smooth x d n hn S hS anchor G delta mu
local notation "W" q => P053E29Cap.auxiliaryScalarMultiplication
  x d S hS hAb anchor D26 hn G .incomingCylinder phi hphi q
local notation "WT" => P053E29Cap.genuineScalarMultiplication
  x d S hS hAb anchor D26 hn G .incomingCylinder Hraw phi hphi

theorem ordered_weight (q : ℕ) (a : Raw q) :
    (ord q) ((W q) a) = coreEquiv ((C).ordered q).toNativeLinearTransport (C).weight ((ord q) a) := by
  apply NativeCompactCore.ext_on
  intro p z hz
  apply ContinuousMultilinearMap.ext
  intro v
  have hLeftMap := P053N12OriginalCylinderPairing.Incoming.ordered_value
    x d n hn S hS hAb anchor G D26 delta mu q ((W q) a) p z hz
  have hRightMap := P053N12OriginalCylinderPairing.Incoming.ordered_value
    x d n hn S hS hAb anchor G D26 delta mu q a p z hz
  have hLeft := DFunLike.congr_fun hLeftMap v
  have hRight := DFunLike.congr_fun hRightMap v
  have hzo := P043QuotientAtlasAllRefinement.charts_target_subset SphereTimeModel
    P043IncomingCylinderAtlas.oldCharts
    (incomingCylinderFiniteDiffeomorph n)
    (P043PhysicalCylinderProjection.Incoming.action_zero n)
    (P043PhysicalCylinderProjection.Incoming.action_add n)
    (P043PhysicalCylinderProjection.Incoming.orbit_type n) p hz
  have hRefinedLeft := P053RefinedCore.refineCore_readback x d S hS hAb anchor SphereTimeModel
    incomingCylinderChartE4 incomingCylinderCharts_cover incomingCylinderData q ((W q) a).val p.1 z hzo v
  have hRefinedRight := P053RefinedCore.refineCore_readback x d S hS hAb anchor SphereTimeModel
    incomingCylinderChartE4 incomingCylinderCharts_cover incomingCylinderData q a.val p.1 z hzo v
  let e := P037OrientedCharts.signEquiv (m := 4) p.1.2
  let y := e.symm z
  let u : Fin q → NativeE 4 := fun j => e.symm (v j)
  have hRawMap := P053E29Cap.auxiliaryScalarMultiplication_read
    x d S hS hAb anchor D26 hn G .incomingCylinder phi hphi q a p.1.1 y
  have hRaw := DFunLike.congr_fun hRawMap u
  have hWeight : phi (pi ((A).projection p.1.1 y)) =
      (C).weight.val ((C).atlas.projection p z) := rfl
  have hReplace := congrArg (fun c : ℝ => c • a.val.val p.1.1 y u) hWeight
  exact hLeft.trans (hRefinedLeft.trans (hRaw.trans
    (hReplace.trans (congrArg (fun b => (C).weight.val ((C).atlas.projection p z) • b)
      (hRight.trans hRefinedRight).symm))))

theorem source_weight (a : Raw 1) :
    LS ((W 1) a) = coreEquiv ((C).ordered 1).toNativeLinearTransport (C).weight (LS a) :=
  ordered_weight x d n hn S hS hAb anchor G D26 delta mu 1 a

theorem target_weight (a : RawTarget) :
    LT (WT a) = targetEquiv ((C).ordered 0) (C).alternating2 (C).hodge (C).weight (LT a) := by
  apply Prod.ext
  · exact ordered_weight x d n hn S hS hAb anchor G D26 delta mu 0 a.1
  · apply Subtype.ext
    apply NativeCompactCore.ext_on
    intro i z hz
    apply ContinuousAlternatingMap.ext
    intro v
    exact congrArg
      (fun s : NativeCompactCore.Core (C).atlas
        (fun j => NativeOrdered (C).atlas.dimension 2 ((C).colour j))
        ((C).ordered 2).toNativeLinearTransport => s.val i z v)
      (ordered_weight x d n hn S hS hAb anchor G D26 delta mu 2 a.2.val)

#print axioms physicalWeight
#print axioms physicalWeight_positive
#print axioms physicalWeight_smooth
#print axioms physicalWeight_original
#print axioms ordered_weight
#print axioms source_weight
#print axioms target_weight
end Incoming

namespace Outgoing
local instance : T2Space (OutgoingBoundary x d n) := by
  letI := capFilled_t2Space x d n
  exact (outgoingBoundaryHomeomorph x d n (NeZero.pos n)).t2Space
local instance : ChartedSpace BoundaryCoord (OutgoingBoundary x d n) :=
  outgoingBoundaryChartedSpace x d n (NeZero.pos n)
local notation "C" => P043OutgoingCylinderChannel.channel x d n hn S hS hAb anchor G D26 delta mu
local notation "A" => P053E29Cap.atlas x d S hS anchor hn G .outgoingCylinder
local notation "pi" => P053E29Cap.physicalProjection x d hn .outgoingCylinder
local notation "Raw" q => P053E29Cap.Core x d S hS hAb anchor D26 hn G .outgoingCylinder q
local notation "Hraw" => P053E29Cap.originalHodgeTwo x d S hS hAb anchor hn G .outgoingCylinder
local notation "RawTarget" => P053E29Cap.GenuineCore x d S hS hAb anchor D26 hn G .outgoingCylinder Hraw
local notation "LS" => P053N12OriginalCylinderGenuineCore.Outgoing.sourceEquivalence
  x d n hn S hS hAb anchor G D26 delta mu
local notation "LT" => P053N12OriginalCylinderGenuineCore.Outgoing.targetEquivalence
  x d n hn S hS hAb anchor G D26 delta mu
local notation "ord" q => P053N12OriginalCylinderPairing.Outgoing.ordered
  x d n hn S hS hAb anchor G D26 delta mu q

def physicalWeight : P053E29Cap.PhysicalCarrier x d .outgoingCylinder → ℝ :=
  fun p => P043N01.signedCylinderValue G.gamma delta mu p.2

local notation "phi" => physicalWeight x d n hn S anchor G delta mu

theorem physicalWeight_positive : ∀ p, 0 < phi p :=
  fun p => P043N01.signedCylinderValue_positive G.gamma delta mu p.2

theorem physicalWeight_smooth : ∀ i, ContDiffOn ℝ ∞
    (fun z => phi (pi ((A).projection i z))) ((A).domain i) := by
  intro i
  change ContDiffOn ℝ ∞
    (fun z => P043N01.signedCylinderValue G.gamma delta mu (((outgoingCylinderChartE4 x d n hn) i).symm z).2)
    ((outgoingCylinderChartE4 x d n hn) i).target
  exact (((P043N01.signedCylinderValue_smooth G.gamma delta mu).contMDiff.comp contMDiff_snd).comp_contMDiffOn
    ((outgoingCylinderChartE4 x d n hn) i).contMDiffOn_invFun).contDiffOn

/-- The whole physical scalar, not only its common-band value. -/
theorem physicalWeight_original (p : (C).Base) : phi p = (C).weight.val p := rfl

local notation "hphi" => physicalWeight_smooth x d n hn S hS anchor G delta mu
local notation "W" q => P053E29Cap.auxiliaryScalarMultiplication
  x d S hS hAb anchor D26 hn G .outgoingCylinder phi hphi q
local notation "WT" => P053E29Cap.genuineScalarMultiplication
  x d S hS hAb anchor D26 hn G .outgoingCylinder Hraw phi hphi

theorem ordered_weight (q : ℕ) (a : Raw q) :
    (ord q) ((W q) a) = coreEquiv ((C).ordered q).toNativeLinearTransport (C).weight ((ord q) a) := by
  apply NativeCompactCore.ext_on
  intro p z hz
  apply ContinuousMultilinearMap.ext
  intro v
  have hLeftMap := P053N12OriginalCylinderPairing.Outgoing.ordered_value
    x d n hn S hS hAb anchor G D26 delta mu q ((W q) a) p z hz
  have hRightMap := P053N12OriginalCylinderPairing.Outgoing.ordered_value
    x d n hn S hS hAb anchor G D26 delta mu q a p z hz
  have hLeft := DFunLike.congr_fun hLeftMap v
  have hRight := DFunLike.congr_fun hRightMap v
  have hzo := P043QuotientAtlasAllRefinement.charts_target_subset OutgoingNativeProductModel
    (P043OutgoingCylinderAtlas.oldCharts x d n hn)
    (outgoingCylinderFiniteDiffeomorph x d n hn)
    (P043PhysicalCylinderProjection.Outgoing.action_zero x d n hn)
    (P043PhysicalCylinderProjection.Outgoing.action_add x d n hn)
    (P043PhysicalCylinderProjection.Outgoing.orbit_type x d n hn) p hz
  have hRefinedLeft := P053RefinedCore.refineCore_readback x d S hS hAb anchor OutgoingNativeProductModel
    (outgoingCylinderChartE4 x d n hn) (outgoingCylinderCharts_cover x d hn) (outgoingCylinderData x d n hn) q ((W q) a).val p.1 z hzo v
  have hRefinedRight := P053RefinedCore.refineCore_readback x d S hS hAb anchor OutgoingNativeProductModel
    (outgoingCylinderChartE4 x d n hn) (outgoingCylinderCharts_cover x d hn) (outgoingCylinderData x d n hn) q a.val p.1 z hzo v
  let e := P037OrientedCharts.signEquiv (m := 4) p.1.2
  let y := e.symm z
  let u : Fin q → NativeE 4 := fun j => e.symm (v j)
  have hRawMap := P053E29Cap.auxiliaryScalarMultiplication_read
    x d S hS hAb anchor D26 hn G .outgoingCylinder phi hphi q a p.1.1 y
  have hRaw := DFunLike.congr_fun hRawMap u
  have hWeight : phi (pi ((A).projection p.1.1 y)) =
      (C).weight.val ((C).atlas.projection p z) := rfl
  have hReplace := congrArg (fun c : ℝ => c • a.val.val p.1.1 y u) hWeight
  exact hLeft.trans (hRefinedLeft.trans (hRaw.trans
    (hReplace.trans (congrArg (fun b => (C).weight.val ((C).atlas.projection p z) • b)
      (hRight.trans hRefinedRight).symm))))

theorem source_weight (a : Raw 1) :
    LS ((W 1) a) = coreEquiv ((C).ordered 1).toNativeLinearTransport (C).weight (LS a) :=
  ordered_weight x d n hn S hS hAb anchor G D26 delta mu 1 a

theorem target_weight (a : RawTarget) :
    LT (WT a) = targetEquiv ((C).ordered 0) (C).alternating2 (C).hodge (C).weight (LT a) := by
  apply Prod.ext
  · exact ordered_weight x d n hn S hS hAb anchor G D26 delta mu 0 a.1
  · apply Subtype.ext
    apply NativeCompactCore.ext_on
    intro i z hz
    apply ContinuousAlternatingMap.ext
    intro v
    exact congrArg
      (fun s : NativeCompactCore.Core (C).atlas
        (fun j => NativeOrdered (C).atlas.dimension 2 ((C).colour j))
        ((C).ordered 2).toNativeLinearTransport => s.val i z v)
      (ordered_weight x d n hn S hS hAb anchor G D26 delta mu 2 a.2.val)

#print axioms physicalWeight
#print axioms physicalWeight_positive
#print axioms physicalWeight_smooth
#print axioms physicalWeight_original
#print axioms ordered_weight
#print axioms source_weight
#print axioms target_weight
end Outgoing

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P053N12OriginalCylinderWeight
