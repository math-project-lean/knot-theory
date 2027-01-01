import P026GG29PhysicalReadout
import P026GG29TensorData
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 220000
set_option linter.style.haveILetI false
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology MeasureTheory
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
open KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.G5R812
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109
open SourceEndpointContracts SourceActualSeifertCap SourceCapBranchedCarrier SourceActualCollarIdentification
open KnotHolonomy.ContractRevision20261110
open SourceActualCapAttachment SourceActualIncomingUnknotCollar001 SourceActualIncomingAttachment001 SourceActualTwoCapGluing001
open SourceActualTwoCapComplement SourceActualTwoCapShrunkCover
open GG01
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (G : Completion.Geometry d.disk) (n : ℕ)
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDGeometry
open KnotHolonomy.ContractRevision20261110.SourceActualTwoCapDivisor001
open KnotHolonomy.ContractRevision20261109.SourceOpenCollarGluing
open KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GP01
open KnotHolonomy.Geometry KnotHolonomy.ContractRevision20261020.PositiveWeightSupply Completion
open Manifold
open scoped ContDiff Manifold
open KnotHolonomy.ContractRevision20261020 NativeEndParameterGeometry
open KnotHolonomy.Dots.Development.SingularAnalysis NormalCone
open GG13 GG17
open MeasureTheory
universe u
variable (S : ASDSetup.Raw.{u} d.disk n x.omega)
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.Dots.Development ReferenceConnection SingularAnalysis.NormalCone
open GG13CoverNative GG17 GG20 GG24 GG25Canonical
open KnotHolonomy.ContractRevision20261109.SourceNativeProductAngleCover
open KnotHolonomy.ContractRevision20261020 NativeOriginalConeCoverMetric NativeNormalCoverMetricRegularity
open ASDNormalConventions SourceCapBranchedCarrier SourceActualSeifertCap

open KnotHolonomy.ContractRevision20261110.SourceActualTwoCapMetricPieces001
open GG06 GG25Canonical
open SourceCapFullDiskTransition SourceCapFilledChartedSpace SourceCapFilledSmoothManifold
open KnotHolonomy.ContractRevision20261111.SourceActualTwoCapMetricMeasure013
open KnotHolonomy.ContractRevision20261110.SourceActualCapOrdinaryMetric001
open scoped BigOperators
open SourceActualTwoCapMeasurePartition SourceActualIncomingMetricWindows001
open SourceActualIncomingPhysicalMeasure001 SourceActualIncomingMetricDescent001
open SourceActualTwoCapMetricPieces001 SourceActualCapOrdinaryMetric001
open SourceActualTwoCapMetricRefinement002
open KnotHolonomy.ContractRevision20261111
open SourceActualTwoCapMeasureTransport001 SourceActualOutgoingMeasureSeam004
open SourceActualIncomingMeasureSeam005 SourceActualTwoCapDirectFiniteMeasure001
open SourceActualTwoCapActualPhysicalMeasure006 SourceActualTwoCapPieceDiffeomorph001

open KnotHolonomy.Geometry.SeifertRadialPushIn (ClosedBall4)
local instance : MeasurableSpace (CapFilledCarrier x d n) := borel _
local instance : BorelSpace (CapFilledCarrier x d n) := ⟨rfl⟩
open SourceUnknotNormalCoordinates SourceCapBranchedTopology SourceNativeDiskPositiveLift
open SourceNativeDiskWinding SourceNativeDiskRadial SourceNativeProductAngleCover
set_option allowUnsafeReducibility true in
attribute [local reducible] axisBox fullDisk
open SourceCapFilledDeckSmooth SourceCapFilledDeckPeriod
open SourceActualCapInteriorModel SourceActualCapInteriorMembership

open SourceOpenInclusionSmooth001

open SourceCapFilledCompact SourceCapFilledHausdorff

local instance (G:Completion.Geometry d.disk) : TopologicalSpace (ActualTwoCapAttachment x d G) := originalNativeFilledAttachmentTopology x d G


open Geometry.GG02 SourceActualCapEvenlyCovered
open scoped ENNReal
open SourceActualIncomingBallNative001
local instance : MeasurableSpace incomingCapBall := borel _
local instance : BorelSpace incomingCapBall := ⟨rfl⟩


open GG09Selected1061
local instance : MeasurableSpace (ActualTwoCapAttachment x d S.completion) := borel _
local instance : BorelSpace (ActualTwoCapAttachment x d S.completion) := ⟨rfl⟩

open Geometry.GG02.Outgoing809 Geometry.GG02.OriginalWeight809

open SourceCornerChartMeasure

open GG08Reentry1031

open Geometry.GG06.Rescue809 Geometry.GG02.OriginalFrame809
open Geometry.GG02.Reentry983 Geometry.GG02.Reentry984 Geometry.GG02.Reentry987
open Geometry.GG02.OriginalBeta809 GG08Reentry1029

open Geometry.GG02.Reentry996 Geometry.GG13 Geometry.GG17
open KnotHolonomy.ContractRevision20261109 SourceFiniteFourier SourceActualCapNativeCoverTransition
open KnotHolonomy.Dots.Development.SingularAnalysis.CompatibleCover
open KnotHolonomy.Dots.Development.SingularAnalysis.NormalCone
open KnotHolonomy.Dots.Development.ReferenceConnection (normalComplexCLM)





set_option maxRecDepth 4096







open GG28Construction P026FullBundle P026FullFamilyGroupoid
open P026FullOriginalRead P026GG29Ordinary P026GG29Physical
open ASDCharacteristicNumbers Geometry.GG02.NormalizedFamily809

/-- Output packaging only; the literal constructor below builds both parts. -/
structure OriginalTensorOutputShape (T O : Type*) where
  tensor : T
  ordinary : O

/-- The completed ordinary comparison carries its constructed full family,
its exact selected-arrow binding, and the original physical frame/deck reads. -/
structure OriginalOrdinaryOutputShape (Fam : Type*) (Reduction : Prop)
    (FrameRead : Fam → Reduction → Prop) (SelectedRead CapsRead : Fam → Prop) where
  family : Fam
  lateReduction : Reduction
  frame_prescribed : FrameRead family lateReduction
  selected_prescribed : SelectedRead family
  caps_prescribed : CapsRead family

variable (hS : S.GeometryConditions) (hAb : EndpointIndexContracts.AbelianBoundary S)
  (anchor : Circle) (hn : 0 < n) (D7 : GG07Data x d n S hn)

private def gg29FrameRead (D : Family x d n S hn D7.charts.beta)
    (hR : ReductionEndCondition S.bundle S.normalReduction) : Prop :=
  D.frame = P026FullTransition.commonFrame hS hAb anchor hR hn

private def gg29SelectedRead (D28 : GG28Data x d n S hS hAb anchor hn D7)
    (D : Family x d n S hn D7.charts.beta) : Prop :=
  ∀ a : D7.native.Arrow, ∀ u : E4,
    D.E (selectedArrow x d n S hn D7 a
      (D7.charts.finite.index (D7.native.sourceChart a))
      (D7.charts.finite.index (D7.native.targetChart a)) rfl rfl) u = D28.model.transition a u

private def gg29CapsRead (D : Family x d n S hn D7.charts.beta) : Prop :=
  (∀ {a b : incomingCapBall}
    (A : Arrow x d n S hn D7.charts.beta (.inr (.inl a)) (.inr (.inl b))) (u : E4),
    D.E A u = P026FullModelPieces.capAction (S := S) anchor (A.incoming.index u)) ∧
  (∀ {a b : actual962FullPiece x d n}
    (A : Arrow x d n S hn D7.charts.beta (.inl a) (.inl b)) (u : E4),
    D.E A u = P026FullModelPieces.capAction (S := S) anchor (A.outgoing.index u))

/-- Whole original GG29: calibrated finite ordered/alternating tensors and
the constructed smooth ordinary-complement bundle with exact original reads.
No compact-support section space, Sobolev completion, or auxiliary axis bundle
is supplied or assumed. -/
abbrev GG29Data (D28 : GG28Data x d n S hS hAb anchor hn D7) :=
  OriginalTensorOutputShape
    (GG29Construction.TensorData D7.native D7.laws
      (selectedFibre x d n S hS hAb anchor hn D7) D28.native)
    (OriginalOrdinaryOutputShape (Family x d n S hn D7.charts.beta)
      (ReductionEndCondition S.bundle S.normalReduction)
      (gg29FrameRead x d n S hS hAb anchor hn D7)
      (gg29SelectedRead x d n S hS hAb anchor hn D7 D28)
      (gg29CapsRead x d n S anchor hn D7))

section Actual
variable {x d n S hn} [NeZero n]
  (D7 : GG07Data x d n S hn)
  (g : ∀ _z : CapFilledCarrier x d n, E4 →L[ℝ] E4 →L[ℝ] ℝ)
  (D5 : GG05Data x d n S hn g D7.charts.beta)
  (hS : S.GeometryConditions) (hAb : EndpointIndexContracts.AbelianBoundary S)
  (pos : PositiveNormalConvention S) (anchor : Circle)
  (hR : ReductionEndCondition S.bundle S.normalReduction) (D20 : GG20Data x d S anchor)

/-- The actual original constructor: the same GG28 native bundle, the same
literal selected atlas, the original late reduction, and the already proved
physical retained/cap transitions determine every output. -/
def GG29Data.ofOriginal : GG29Data x d n S hS hAb anchor hn D7
    (GG28Data.ofOriginal D7 g D5 hS hAb pos anchor hR D20) where
  tensor := GG29Construction.TensorData.ofNative D7.native D7.laws
    (selectedFibre x d n S hS hAb anchor hn D7)
    (GG28Data.ofOriginal D7 g D5 hS hAb pos anchor hR D20).native
    (GG28Data.ofOriginal D7 g D5 hS hAb pos anchor hR D20).laws
  ordinary := {
    family := P026FullTransition.family g D5 hS hAb pos anchor hR D20
    lateReduction := hR
    frame_prescribed := rfl
    selected_prescribed := by intro a u; rfl
    caps_prescribed := ⟨by intro a b A u; rfl, by intro a b A u; rfl⟩ }
end Actual

namespace GG29Data
variable {x d n S hS hAb anchor hn D7}
  {D28 : GG28Data x d n S hS hAb anchor hn D7}
  (D : GG29Data x d n S hS hAb anchor hn D7 D28)

abbrev ordered (r : ℕ) := D.tensor.ordered r
abbrev alternating (r : ℕ) := D.tensor.alternating r

/-- This is the newly constructed ordinary vector bundle, with genuine
Mathlib local trivializations; it is not the older coarse-axis bundle. -/
abbrev ordinaryBundle := P026GG29Ordinary.ordinaryCore D.ordinary.family

abbrev ordinaryLocalTrivialization (P : Patch D7) :=
  P026GG29Ordinary.ordinaryTrivialization D.ordinary.family P

theorem ordinary_smooth :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    D.ordinaryBundle.IsContMDiff (𝓡 4) ∞ :=
  P026GG29Ordinary.ordinaryCore_smooth D.ordinary.family

abbrev ordinaryFibreReadout (P : Patch D7)
    (y : ActualTwoCapComplement x d S.completion) :=
  P026GG29Ordinary.fibreReadout D.ordinary.family hS hAb anchor P y

theorem ordinaryFibreReadout_coordinates (P : Patch D7)
    (y : ActualTwoCapComplement x d S.completion) (hy : y ∈ P.map.target)
    (v : selectedFibre x d n S hS hAb anchor hn D7 P.index) :
    (D.ordinaryLocalTrivialization P ⟨y,D.ordinaryFibreReadout P y v⟩).2 =
      selectedCoordinates x d n S hS hAb anchor hn D7 P.index v :=
  P026GG29Ordinary.fibreReadout_coordinates D.ordinary.family hS hAb anchor P y hy v

theorem selected_model_read (a : D7.native.Arrow) (u : E4) :
    D.ordinary.family.E (selectedArrow x d n S hn D7 a
      (D7.charts.finite.index (D7.native.sourceChart a))
      (D7.charts.finite.index (D7.native.targetChart a)) rfl rfl) u = D28.model.transition a u :=
  D.ordinary.selected_prescribed a u

/-- Actual ordinary readout respects EVERY genuine full arrow.  The preceding
selected equation identifies this same map with the native GG28 transition. -/
theorem ordinaryFibreReadout_arrow (P Q : Patch D7)
    (A : Arrow x d n S hn D7.charts.beta
      (D7.charts.finite.index P.index) (D7.charts.finite.index Q.index))
    (u : E4) (hu : u ∈ A.base.source) (hP : u ∈ P.map.source)
    (hQ : A.base u ∈ Q.map.source)
    (v : selectedFibre x d n S hS hAb anchor hn D7 P.index) :
    D.ordinaryFibreReadout Q (P.map u)
      ((selectedCoordinates x d n S hS hAb anchor hn D7 Q.index).symm
        (D.ordinary.family.E A u (selectedCoordinates x d n S hS hAb anchor hn D7 P.index v))) =
      D.ordinaryFibreReadout P (P.map u) v :=
  P026GG29Ordinary.fibreReadout_actual_arrow D.ordinary.family hS hAb anchor P Q A u hu hP hQ v

abbrev originalFibreRead (i : Normalized809Index x d n S) (u : E4)
    (p : Complement S.completion) :=
  P026GG29Physical.originalModelRead hS hAb anchor D.ordinary.lateReduction (hn := hn) i u p

/-- The same physical original fibre is read in all local ordinary products,
including the cap collar products on their actual original incidence. -/
theorem originalFibreRead_arrow {i j : Normalized809Index x d n S}
    (A : Arrow x d n S hn D7.charts.beta i j) (u : E4) (hu : u ∈ A.base.source)
    (hr : P026FullRegularity.Regular x d n S hn D7.charts.beta i u)
    (p : Complement S.completion)
    (hp : OriginalLift x d n S ((normalized809Family x d n S hn D7.charts.beta i).projection u) p)
    (v : AdjointModel) :
    D.originalFibreRead j (A.base u) p (D.ordinary.family.E A u v) =
      D.originalFibreRead i u p v := by
  let Fs := P026FullTransition.commonFrame hS hAb anchor D.ordinary.lateReduction hn i u
  let Ft := P026FullTransition.commonFrame hS hAb anchor D.ordinary.lateReduction hn j (A.base u)
  have h := D.ordinary.family.factor A u hu hr ⟨p,hp⟩ (Fs.symm v)
  rw [D.ordinary.frame_prescribed] at h
  change D.ordinary.family.E A u (Fs (Fs.symm v)) = Ft (Fs.symm v) at h
  rw [LinearIsometryEquiv.apply_symm_apply] at h
  change P026Ordinary.actualOriginalFrame S.bundle p (Ft.symm (D.ordinary.family.E A u v)) =
    P026Ordinary.actualOriginalFrame S.bundle p (Fs.symm v)
  rw [h, LinearIsometryEquiv.symm_apply_apply]

/-- The actual descended ordinary fibre over an original point is genuinely
isometric to the original physical adjoint fibre, with no auxiliary frame. -/
def originalOrdinaryFibreRead (y : ActualTwoCapComplement x d S.completion)
    (p : Complement S.completion) : D.ordinaryBundle.Fiber y ≃ₗᵢ[ℝ] Fiber S.bundle p :=
  D.originalFibreRead
    (D7.charts.finite.index (D.ordinaryBundle.indexAt y).index)
    ((D.ordinaryBundle.indexAt y).map.symm y) p

/-- The local product trivialization reads the actual original fibre value
on every regular retained, ordinary, or cap-collar branch above this point. -/
theorem originalOrdinaryFibreRead_local (P : Patch D7)
    (y : ActualTwoCapComplement x d S.completion) (hy : y ∈ P.map.target)
    (p : Complement S.completion) (hp : OriginalLift x d n S y.val p)
    (v : selectedFibre x d n S hS hAb anchor hn D7 P.index) :
    D.originalOrdinaryFibreRead y p (D.ordinaryFibreReadout P y v) =
      D.originalFibreRead (D7.charts.finite.index P.index) (P.map.symm y) p
        (selectedCoordinates x d n S hS hAb anchor hn D7 P.index v) := by
  let Q : Patch D7 := D.ordinaryBundle.indexAt y
  have hyQ : y ∈ Q.map.target := D.ordinaryBundle.mem_baseSet_at y
  have hr : P026FullRegularity.Regular x d n S hn D7.charts.beta
      (D7.charts.finite.index P.index) (P.map.symm y) := by
    change D7.native.projection P.index (P.map.symm y) ∉ actualTwoCapDivisor x d S.completion
    rw [P.point_read y hy]
    exact y.property
  have hp' : OriginalLift x d n S
      ((normalized809Family x d n S hn D7.charts.beta
        (D7.charts.finite.index P.index)).projection (P.map.symm y)) p := by
    change OriginalLift x d n S (D7.native.projection P.index (P.map.symm y)) p
    rw [P.point_read y hy]
    exact hp
  have h := D.originalFibreRead_arrow (P.overlap Q) (P.map.symm y)
    (P.overlap_mem Q y hy hyQ) hr p hp'
    (selectedCoordinates x d n S hS hAb anchor hn D7 P.index v)
  rw [P.overlap_apply Q y hy] at h
  exact h

end GG29Data
#print axioms GG29Data.ofOriginal
#print axioms GG29Data.ordinary_smooth
#print axioms GG29Data.ordinaryFibreReadout_arrow
#print axioms GG29Data.originalFibreRead_arrow
end KnotHolonomy.ContractRevision20261117.SourceForward0306
