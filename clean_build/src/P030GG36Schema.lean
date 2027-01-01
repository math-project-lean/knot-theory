import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG35
import P030RetainedFullNativeHodge
import P030RetainedSelfDualReadback
import P030IncomingOriginalHodge
import P030IncomingSelectedOrdinaryHodge
import P030OriginalHodgeOrientationSign
import P030OrdinarySelfDualReadback
import P030OutgoingAllAxisHodge
import P030OutgoingIndependentPieceFactory
import P030OutgoingRegularNativeNormalization
import P030OutgoingOldSamePointMetric

/-! Canonical GG36: exact original piece Hodge on the preceding GG34/GG35
output. Every operation is definitionally fixed by the original C1 input.
The full native coefficient laws include source axes. Physical regular
readback uses true tangent maps and genuine normed fibres. The old SOURCE
hodgeAt remains unchanged; outgoing reversal is explicit in its own field. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxRecDepth 4096
set_option maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory Filter
open scoped Topology Manifold ContDiff BigOperators Matrix

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306
open P026OriginalContext P026Hodge GG28Construction GG29Construction P026GG29Ordinary P026Ordinary
open P030ExactHodge P030Original
open Geometry.GG02 Geometry.GG02.NormalizedFamily809 Geometry.GG02.Outgoing809
open Geometry.GG02.Reentry983 Geometry.GG02.Reentry984 Geometry.GG26CanonicalFibre
open Geometry.GG06.Rescue809 Geometry.GG02.OriginalFrame809 GG08Reentry1032
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry
open ASDNormalConventions ASDCharacteristicNumbers
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Geometry.SeifertRadialPushIn (ClosedBall4)
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
open SourceActualEndHodgeTransport SourceMetricHodgeNaturality SourceOrientedHodgeModel
open KnotHolonomy.ContractRevision20261110 SourceActualTwoCapGluing001 SourceActualCapAttachment
open SourceActualIncomingUnknotCollar001 SourceActualIncomingGlobalMetric001
open SourceActualIncomingMetricDescent001 SourceActualIncomingNativeCapGauge001 SourceActualIncomingBallNative001
open SourceActualTwoCapComplement SourceActualTwoCapDivisor001
open SourceActualCapOrdinaryMetric001 SourceActualCapProjectionMetric001
open KnotHolonomy.ContractRevision20261111 SourceActualTwoCapMetricMeasure013
open SourceActualCapSelectedOverlapHodge001 SourceActualOrdinaryCapHodge001
open KnotHolonomy.ContractRevision20261020 NativeCovariantCalculus NativeMetricCoordinates
open NativeNormalCoverHodge
open KnotHolonomy.ContractRevision20261114.IntrinsicHodgeCoefficients067
open P026GG28CyclicAssociated P026GG28CapAssociated
attribute [local instance]
  KnotHolonomy.ContractRevision20261109.SourceActualBallSmoothAtlas.actualBallChartedSpace
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : EndpointIndexContracts.AbelianBoundary S)
  (pos : PositiveNormalConvention S) (anchor : Circle) (hn : 0 < n)
local instance gg36SchemaTopologicalSpace : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
local instance gg36SchemaMeasurableSpace : MeasurableSpace (ActualTwoCapAttachment x d S.completion) := borel _
local instance gg36SchemaBorelSpace : BorelSpace (ActualTwoCapAttachment x d S.completion) := ⟨rfl⟩
local instance gg36SchemaCapMeasurableSpace : MeasurableSpace (CapFilledCarrier x d n) := borel _
local instance gg36SchemaCapBorelSpace : BorelSpace (CapFilledCarrier x d n) := ⟨rfl⟩
variable (Q : C0 x d n S hn anchor)
  (hReduction : ReductionEndCondition S.bundle S.normalReduction)

/-- Exact public proposition of `incomingSelectedOrdinaryTwoForm_true_slots` on the same original inputs. -/
def GG36Field_incomingOrdinarySlots
  (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : EndpointIndexContracts.AbelianBoundary S)
  (pos : PositiveNormalConvention S) (anchor : Circle) (hn : 0 < n)
  (Q : C0 x d n S hn anchor)
  (hReduction : ReductionEndCondition S.bundle S.normalReduction)
  (D34 : GG34Data x d n S hS hAb anchor hn Q) : Prop :=
  ∀ (i : Q.D7.native.Chart) (center : incomingCapBall)
    (hi : Q.D7.charts.finite.index i = .inr (.inl center))
    (z : E4) (hz : z ∈ Q.D7.native.domain i)
    (hr : Q.D7.native.projection i z ∉ actualTwoCapDivisor x d S.completion)
    (A : TangentSpace (𝓡 4)
      (actualIncomingNativeCapProjection n
        (incomingSelectedRegularPoint x d n S hn anchor Q i center hi z hz hr)) [⋀^Fin 2]→L[ℝ] (V S hS hAb anchor))
    (v : Fin 2 → E4),
    incomingSelectedOrdinaryTwoForm x d n S hS hAb hn anchor Q i center hi z hz hr A v =
      incomingOriginalFibreReadout x d n S hS hAb hn anchor Q i
        (A (fun j => incomingNativeToOrdinary n hn
          (incomingSelectedRegularPoint x d n S hn anchor Q i center hi z hz hr)
          (incomingOriginalTangent center z
            (incomingOriginalChart_source x d n S hn anchor Q i center hi z hz) (v j))))

/-- Exact public proposition of `incoming_selected_exact_old_ordinary_metricHodge` on the same original inputs. -/
def GG36Field_incomingOrdinaryHodge
  (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : EndpointIndexContracts.AbelianBoundary S)
  (pos : PositiveNormalConvention S) (anchor : Circle) (hn : 0 < n)
  (Q : C0 x d n S hn anchor)
  (hReduction : ReductionEndCondition S.bundle S.normalReduction)
  (D34 : GG34Data x d n S hS hAb anchor hn Q) : Prop :=
  ∀ (i : Q.D7.native.Chart) (center : incomingCapBall)
    (hi : Q.D7.charts.finite.index i = .inr (.inl center))
    (z : E4) (hz : z ∈ Q.D7.native.domain i)
    (hr : Q.D7.native.projection i z ∉ actualTwoCapDivisor x d S.completion)
    (A : TangentSpace (𝓡 4)
      (actualIncomingNativeCapProjection n
        (incomingSelectedRegularPoint x d n S hn anchor Q i center hi z hz hr)) [⋀^Fin 2]→L[ℝ] (V S hS hAb anchor)),
    let p := incomingSelectedRegularPoint x d n S hn anchor Q i center hi z hz hr
    D34.hodge.star i z
      (incomingSelectedOrdinaryTwoForm x d n S hS hAb hn anchor Q i center hi z hz hr A) =
    incomingSelectedOrdinaryTwoForm x d n S hS hAb hn anchor Q i center hi z hz hr
      (metricHodge (incomingDownstairsMetric x d S hS hn) (actualIncomingNativeCapProjection n p)
        (actualIncomingOrdinarySignedOrientation (actualIncomingNativeCapProjection n p)) A)

/-- Exact public proposition of `incomingOriginalTwoForm_true_slots` on the same original inputs. -/
def GG36Field_incomingTangentSlots
  (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : EndpointIndexContracts.AbelianBoundary S)
  (pos : PositiveNormalConvention S) (anchor : Circle) (hn : 0 < n)
  (Q : C0 x d n S hn anchor)
  (hReduction : ReductionEndCondition S.bundle S.normalReduction)
  (D34 : GG34Data x d n S hS hAb anchor hn Q) : Prop :=
  ∀ (i : Q.D7.native.Chart) (center : incomingCapBall)
    (z : E4) (hz : z ∈ (incomingOriginalChart center).source)
    (A : TangentSpace (𝓡 4) (incomingOriginalChart center z) [⋀^Fin 2]→L[ℝ] (V S hS hAb anchor))
    (v : Fin 2 → E4),
    incomingOriginalTwoForm x d n S hS hAb hn anchor Q i center z hz A v =
      incomingOriginalFibreReadout x d n S hS hAb hn anchor Q i
        (A (fun j => incomingOriginalTangent center z hz (v j)))

/-- Exact public proposition of `incoming_full_exact_original_metricHodge` on the same original inputs. -/
def GG36Field_incomingHodge
  (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : EndpointIndexContracts.AbelianBoundary S)
  (pos : PositiveNormalConvention S) (anchor : Circle) (hn : 0 < n)
  (Q : C0 x d n S hn anchor)
  (hReduction : ReductionEndCondition S.bundle S.normalReduction)
  (D34 : GG34Data x d n S hS hAb anchor hn Q) : Prop :=
  ∀ (i : Q.D7.native.Chart) (center : incomingCapBall)
    (hi : Q.D7.charts.finite.index i = .inr (.inl center))
    (z : E4) (hz : z ∈ Q.D7.native.domain i)
    (A : TangentSpace (𝓡 4) (incomingOriginalChart center z) [⋀^Fin 2]→L[ℝ] (V S hS hAb anchor)),
    let hz' := incomingOriginalChart_source x d n S hn anchor Q i center hi z hz
    D34.hodge.star i z
      (incomingOriginalTwoForm x d n S hS hAb hn anchor Q i center z hz' A) =
    incomingOriginalTwoForm x d n S hS hAb hn anchor Q i center z hz'
      (metricHodge (incomingGlobalMetric x d S hS hn) (incomingOriginalChart center z)
        (incomingOriginalNativeOrientation (incomingOriginalChart center z)) A)

/-- Exact public proposition of `incoming_full_exact_original_selfDual_iff` on the same original inputs. -/
def GG36Field_incomingSelfDual
  (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : EndpointIndexContracts.AbelianBoundary S)
  (pos : PositiveNormalConvention S) (anchor : Circle) (hn : 0 < n)
  (Q : C0 x d n S hn anchor)
  (hReduction : ReductionEndCondition S.bundle S.normalReduction)
  (D34 : GG34Data x d n S hS hAb anchor hn Q) : Prop :=
  ∀ (i : Q.D7.native.Chart) (center : incomingCapBall)
    (hi : Q.D7.charts.finite.index i = .inr (.inl center))
    (z : E4) (hz : z ∈ Q.D7.native.domain i)
    (A : TangentSpace (𝓡 4) (incomingOriginalChart center z) [⋀^Fin 2]→L[ℝ] (V S hS hAb anchor)),
    let hz' := incomingOriginalChart_source x d n S hn anchor Q i center hi z hz
    D34.hodge.star i z
      (incomingOriginalTwoForm x d n S hS hAb hn anchor Q i center z hz' A) =
      incomingOriginalTwoForm x d n S hS hAb hn anchor Q i center z hz' A ↔
    metricHodge (incomingGlobalMetric x d S hS hn) (incomingOriginalChart center z)
      (incomingOriginalNativeOrientation (incomingOriginalChart center z)) A = A

/-- Exact public proposition of `incoming_full_original_signed_coefficients` on the same original inputs. -/
def GG36Field_incomingSignedCoefficients
  (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : EndpointIndexContracts.AbelianBoundary S)
  (pos : PositiveNormalConvention S) (anchor : Circle) (hn : 0 < n)
  (Q : C0 x d n S hn anchor)
  (hReduction : ReductionEndCondition S.bundle S.normalReduction)
  (D34 : GG34Data x d n S hS hAb anchor hn Q) : Prop :=
  ∀ (i : Q.D7.native.Chart) (center : incomingCapBall)
    (hi : Q.D7.charts.finite.index i = .inr (.inl center))
    (z : E4) (hz : z ∈ Q.D7.native.domain i)
    (A : TangentSpace (𝓡 4) (incomingOriginalChart center z) [⋀^Fin 2]→L[ℝ] (V S hS hAb anchor)),
    let hz' := incomingOriginalChart_source x d n S hn anchor Q i center hi z hz
    let B := incomingOriginalNativeBasis center z hz'
    let G := (actualMetricBilinear (incomingGlobalMetric x d S hS hn)
      (incomingOriginalChart center z)).toMatrix B
    actualTwoFormFrameCoefficient
      (D34.hodge.star i z
        (incomingOriginalTwoForm x d n S hS hAb hn anchor Q i center z hz' A)) (selectedBasis x d n S hn Q.D7) =
      fun k => incomingOriginalFibreReadout x d n S hS hAb hn anchor Q i
        ((nativeScalarOrientationSign
            (incomingOriginalNativeOrientation (incomingOriginalChart center z) B) * Real.sqrt G.det) •
          actualTwoFormCoefficientHodge
            (actualTwoFormCoefficientPullback G⁻¹ (actualTwoFormFrameCoefficient A B)) k)

/-- Exact public proposition of `retainedOriginalTwoForm_true_slots` on the same original inputs. -/
def GG36Field_retainedTangentSlots
  (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : EndpointIndexContracts.AbelianBoundary S)
  (pos : PositiveNormalConvention S) (anchor : Circle) (hn : 0 < n)
  (Q : C0 x d n S hn anchor)
  (hReduction : ReductionEndCondition S.bundle S.normalReduction)
  (D34 : GG34Data x d n S hS hAb anchor hn Q) : Prop :=
  ∀ (i : Q.D7.native.Chart)
    (p : Completion.Surface d.disk) (a : retained949Domain x d n S p)
    (z : OffAxisSource (G := S.completion) n (S.atlas.charts p).chart)
    (A : TangentSpace (𝓡 4) (coverPoint n (S.atlas.charts p).chart z)
      [⋀^Fin 2]→L[ℝ] Fiber S.bundle (coverPoint n (S.atlas.charts p).chart z))
    (v : Fin 2 → E4),
    retainedOriginalTwoForm x d n S hS hAb hn anchor Q i p a z A v =
      retainedOriginalFibreReadout x d n S hS hAb hn anchor Q i p z
        (A (fun j => coverTangent n (S.atlas.charts p).chart z
          ((retained950NativeGauge (retained984Weight x d n S p a.val)).symm (v j))))

/-- Exact public proposition of `retained_exact_original_hodgeAt` on the same original inputs. -/
def GG36Field_retainedHodge
  (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : EndpointIndexContracts.AbelianBoundary S)
  (pos : PositiveNormalConvention S) (anchor : Circle) (hn : 0 < n)
  (Q : C0 x d n S hn anchor)
  (hReduction : ReductionEndCondition S.bundle S.normalReduction)
  (D34 : GG34Data x d n S hS hAb anchor hn Q) : Prop :=
  ∀ (i : Q.D7.native.Chart) (p : Completion.Surface d.disk)
    (a : retained949Domain x d n S p)
    (hi : Q.D7.charts.finite.index i = .inr (.inr (.inl ⟨p,a⟩)))
    (z : OffAxisSource (G := S.completion) n (S.atlas.charts p).chart)
    (hz : retained950NativeGauge (retained984Weight x d n S p a.val) z.val ∈ Q.D7.native.domain i)
    (A : TangentSpace (𝓡 4) (coverPoint n (S.atlas.charts p).chart z)
      [⋀^Fin 2]→L[ℝ] Fiber S.bundle (coverPoint n (S.atlas.charts p).chart z)),
    let L := retained950NativeGauge (retained984Weight x d n S p a.val)
    D34.hodge.star i (L z.val)
      (retainedOriginalTwoForm x d n S hS hAb hn anchor Q i p a z A) =
    retainedOriginalTwoForm x d n S hS hAb hn anchor Q i p a z
      (hodgeAt S.completion S.metricData.metric (coverPoint n (S.atlas.charts p).chart z) A)

/-- Exact public proposition of `retained_full_original_hodge_coefficients` on the same original inputs. -/
def GG36Field_retainedFullCoefficients
  (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : EndpointIndexContracts.AbelianBoundary S)
  (pos : PositiveNormalConvention S) (anchor : Circle) (hn : 0 < n)
  (Q : C0 x d n S hn anchor)
  (hReduction : ReductionEndCondition S.bundle S.normalReduction)
  (D34 : GG34Data x d n S hS hAb anchor hn Q) : Prop :=
  ∀ (i : Q.D7.native.Chart) (p : Completion.Surface d.disk)
    (a : retained949Domain x d n S p)
    (hi : Q.D7.charts.finite.index i = .inr (.inr (.inl ⟨p,a⟩)))
    (z : E4) (hz : z ∈ Q.D7.native.domain i)
    (U : NativeAlternating 4 2 (selectedFibre x d n S hS hAb anchor hn Q.D7 i)),
    let L := (retained950NativeGauge (retained984Weight x d n S p a.val)).symm
    let R := baseMatrix (selectedBasis x d n S hn Q.D7) L
    let C := selectedCoordinates x d n S hS hAb anchor hn Q.D7 i
    let c := actualTwoFormCoefficientPullback R⁻¹
      (fun k => C (actualTwoFormFrameCoefficient U (selectedBasis x d n S hn Q.D7) k))
    actualTwoFormCoefficientPullback R
      (fun k => ∑ l : Fin 6, actualNormalCoverHodgeCoefficient S p (L z) k l • c l) =
      (fun k => C (actualTwoFormFrameCoefficient
        (D34.hodge.star i z U) (selectedBasis x d n S hn Q.D7) k))

/-- Exact public proposition of `retained_exact_original_selfDual_iff` on the same original inputs. -/
def GG36Field_retainedSelfDual
  (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : EndpointIndexContracts.AbelianBoundary S)
  (pos : PositiveNormalConvention S) (anchor : Circle) (hn : 0 < n)
  (Q : C0 x d n S hn anchor)
  (hReduction : ReductionEndCondition S.bundle S.normalReduction)
  (D34 : GG34Data x d n S hS hAb anchor hn Q) : Prop :=
  ∀ (i : Q.D7.native.Chart) (p : Completion.Surface d.disk)
    (a : retained949Domain x d n S p)
    (hi : Q.D7.charts.finite.index i = .inr (.inr (.inl ⟨p,a⟩)))
    (z : OffAxisSource (G := S.completion) n (S.atlas.charts p).chart)
    (hz : retained950NativeGauge (retained984Weight x d n S p a.val) z.val ∈ Q.D7.native.domain i)
    (A : TangentSpace (𝓡 4) (coverPoint n (S.atlas.charts p).chart z)
      [⋀^Fin 2]→L[ℝ] Fiber S.bundle (coverPoint n (S.atlas.charts p).chart z)),
    let L := retained950NativeGauge (retained984Weight x d n S p a.val)
    D34.hodge.star i (L z.val)
      (retainedOriginalTwoForm x d n S hS hAb hn anchor Q i p a z A) =
      retainedOriginalTwoForm x d n S hS hAb hn anchor Q i p a z A ↔
    hodgeAt S.completion S.metricData.metric (coverPoint n (S.atlas.charts p).chart z) A = A

/-- Exact public proposition of `ordinaryOriginalTwoForm_true_slots` on the same original inputs. -/
def GG36Field_ordinaryTangentSlots
  (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : EndpointIndexContracts.AbelianBoundary S)
  (pos : PositiveNormalConvention S) (anchor : Circle) (hn : 0 < n)
  (Q : C0 x d n S hn anchor)
  (hReduction : ReductionEndCondition S.bundle S.normalReduction)
  (D34 : GG34Data x d n S hS hAb anchor hn Q) : Prop :=
  ∀ (i : Q.D7.native.Chart)
    (q : capAttachmentOriginalPiece x d S.completion)
    (a : (retained949RegularChart x d n S q).domain) (z : E4)
    (hz : (retained950NativeGauge (retained809OrdinaryWeight x d n S q a.val)).symm z ∈
      (retained949RegularChart x d n S q).domain)
    (A : TangentSpace (𝓡 4) (ordinaryPoint x d S q a z)
      [⋀^Fin 2]→L[ℝ] Fiber S.bundle (ordinaryPoint x d S q a z)) (v : Fin 2 → E4),
    ordinaryOriginalTwoForm x d n S hS hAb hn anchor Q i q a z hz A v =
      ordinaryOriginalFibreReadout x d n S hS hAb hn anchor Q i q a z
        (A (fun j => ordinaryOriginalTangent x d n S q a z hz (v j)))

/-- Exact public proposition of `ordinary_shared_exact_original_hodgeAt` on the same original inputs. -/
def GG36Field_ordinaryHodge
  (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : EndpointIndexContracts.AbelianBoundary S)
  (pos : PositiveNormalConvention S) (anchor : Circle) (hn : 0 < n)
  (Q : C0 x d n S hn anchor)
  (hReduction : ReductionEndCondition S.bundle S.normalReduction)
  (D34 : GG34Data x d n S hS hAb anchor hn Q) : Prop :=
  ∀ (i : Q.D7.native.Chart)
    (q : capAttachmentOriginalPiece x d S.completion)
    (a : (retained949RegularChart x d n S q).domain)
    (hi : Q.D7.charts.finite.index i = .inr (.inr (.inr ⟨q,a⟩)))
    (z : E4) (hz : z ∈ Q.D7.native.domain i)
    (A : TangentSpace (𝓡 4) (ordinaryPoint x d S q a z)
      [⋀^Fin 2]→L[ℝ] Fiber S.bundle (ordinaryPoint x d S q a z)),
    let hz' := ordinaryOriginalRaw_source x d n S hn anchor Q i q a hi z hz
    D34.hodge.star i z
      (ordinaryOriginalTwoForm x d n S hS hAb hn anchor Q i q a z hz' A) =
    ordinaryOriginalTwoForm x d n S hS hAb hn anchor Q i q a z hz'
      (hodgeAt S.completion S.metricData.metric (ordinaryPoint x d S q a z) A)

/-- Exact public proposition of `ordinary_shared_exact_original_selfDual_iff` on the same original inputs. -/
def GG36Field_ordinarySelfDual
  (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : EndpointIndexContracts.AbelianBoundary S)
  (pos : PositiveNormalConvention S) (anchor : Circle) (hn : 0 < n)
  (Q : C0 x d n S hn anchor)
  (hReduction : ReductionEndCondition S.bundle S.normalReduction)
  (D34 : GG34Data x d n S hS hAb anchor hn Q) : Prop :=
  ∀ (i : Q.D7.native.Chart)
    (q : capAttachmentOriginalPiece x d S.completion)
    (a : (retained949RegularChart x d n S q).domain)
    (hi : Q.D7.charts.finite.index i = .inr (.inr (.inr ⟨q,a⟩)))
    (z : E4) (hz : z ∈ Q.D7.native.domain i)
    (A : TangentSpace (𝓡 4) (ordinaryPoint x d S q a z)
      [⋀^Fin 2]→L[ℝ] Fiber S.bundle (ordinaryPoint x d S q a z)),
    let hz' := ordinaryOriginalRaw_source x d n S hn anchor Q i q a hi z hz
    D34.hodge.star i z
      (ordinaryOriginalTwoForm x d n S hS hAb hn anchor Q i q a z hz' A) =
      ordinaryOriginalTwoForm x d n S hS hAb hn anchor Q i q a z hz' A ↔
    hodgeAt S.completion S.metricData.metric (ordinaryPoint x d S q a z) A = A

/-- Exact public proposition of `outgoingPatchNativeDetNeg` on the same original inputs. -/
def GG36Field_outgoingNegativeJacobian
  (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : EndpointIndexContracts.AbelianBoundary S)
  (pos : PositiveNormalConvention S) (anchor : Circle) (hn : 0 < n)
  (Q : C0 x d n S hn anchor)
  (hReduction : ReductionEndCondition S.bundle S.normalReduction)
  (D34 : GG34Data x d n S hS hAb anchor hn Q) : Prop :=
  ∀ (P : Patch Q.D7) (q : actual962FullPiece x d n)
    (hq : Q.D7.charts.finite.index P.index = .inl q)
    (z : E4) (hzP : z ∈ P.map.source),
    (fderiv ℝ (outgoingCapAmbient x d n S hn q) z).toLinearMap.det < 0

/-- Exact public proposition of `outgoingPostedCoordinates_is_mfderiv` on the same original inputs. -/
def GG36Field_outgoingTangentDifferential
  (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : EndpointIndexContracts.AbelianBoundary S)
  (pos : PositiveNormalConvention S) (anchor : Circle) (hn : 0 < n)
  (Q : C0 x d n S hn anchor)
  (hReduction : ReductionEndCondition S.bundle S.normalReduction)
  (D34 : GG34Data x d n S hS hAb anchor hn Q) : Prop :=
  ∀ (P : Patch Q.D7) (q : actual962FullPiece x d n)
    (hq : Q.D7.charts.finite.index P.index = .inl q)
    (z : E4) (hzP : z ∈ P.map.source),
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    (outgoingPostedCoordinates x d n S hn anchor Q P q hq z hzP).toContinuousLinearMap =
      mfderiv (𝓡 4) (𝓡 4)
        (fun y : ActualTwoCapComplement x d S.completion =>
          outgoingCapAmbient x d n S hn q (P.map.symm y)) (P.map z)

/-- Exact public proposition of `outgoingPostedTwoForm_true_slots` on the same original inputs. -/
def GG36Field_outgoingTangentSlots
  (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : EndpointIndexContracts.AbelianBoundary S)
  (pos : PositiveNormalConvention S) (anchor : Circle) (hn : 0 < n)
  (Q : C0 x d n S hn anchor)
  (hReduction : ReductionEndCondition S.bundle S.normalReduction)
  (D34 : GG34Data x d n S hS hAb anchor hn Q) : Prop :=
  ∀ (P : Patch Q.D7) (q : actual962FullPiece x d n)
    (hq : Q.D7.charts.finite.index P.index = .inl q)
    (z : E4) (hzP : z ∈ P.map.source) (U : NativeAlternating 4 2 (selectedFibre x d n S hS hAb anchor hn Q.D7 P.index))
    (v : Fin 2 → E4),
    outgoingPostedTwoForm x d n S hn anchor Q hS hAb pos hReduction P q hq z hzP U
      (fun j => (outgoingPatchNativeJacobian x d n S hn anchor Q P q hq z hzP) (v j)) = (((P026Original.ofOriginal x d n S hS hAb pos anchor hn Q hReduction).D29)).ordinaryFibreReadout P (P.map z) (U v)

/-- Exact public proposition of `outgoingPostedTwoForm_original_quotient` on the same original inputs. -/
def GG36Field_outgoingOriginalQuotient
  (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : EndpointIndexContracts.AbelianBoundary S)
  (pos : PositiveNormalConvention S) (anchor : Circle) (hn : 0 < n)
  (Q : C0 x d n S hn anchor)
  (hReduction : ReductionEndCondition S.bundle S.normalReduction)
  (D34 : GG34Data x d n S hS hAb anchor hn Q) : Prop :=
  ∀ (P : Patch Q.D7) (q : actual962FullPiece x d n)
    (hq : Q.D7.charts.finite.index P.index = .inl q)
    (z : E4) (hzP : z ∈ P.map.source) (U : NativeAlternating 4 2 (selectedFibre x d n S hS hAb anchor hn Q.D7 P.index))
    (v : Fin 2 → E4),
    letI : NeZero n := ⟨Nat.ne_of_gt hn⟩
    let D20 := originalD20 x d n S anchor
    let y := P.map z
    let hy := P.map.map_source hzP
    (P026GG29CapReadout.outgoingReadout ((P026Original.ofOriginal x d n S hS hAb pos anchor hn Q hReduction).D29) pos D20 P q hq y hy
      (outgoingPostedTwoForm x d n S hn anchor Q hS hAb pos hReduction P q hq z hzP U
        (fun j => (outgoingPatchNativeJacobian x d n S hn anchor Q P q hq z hzP) (v j)))).val =
      represented (outgoingAction x d n hn) (originalRho hS hAb pos anchor D20)
        (P026GG28CapGlobalOutgoing.physicalLift x d n S hn q z)
        (initialFrame S hS hAb anchor
          (selectedCoordinates x d n S hS hAb anchor hn Q.D7 P.index (U v)))

/-- Exact public proposition of `outgoingPostedHodgeCoefficients_exact` on the same original inputs. -/
def GG36Field_outgoingSignedCoefficients
  (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : EndpointIndexContracts.AbelianBoundary S)
  (pos : PositiveNormalConvention S) (anchor : Circle) (hn : 0 < n)
  (Q : C0 x d n S hn anchor)
  (hReduction : ReductionEndCondition S.bundle S.normalReduction)
  (D34 : GG34Data x d n S hS hAb anchor hn Q) : Prop :=
  ∀ (P : Patch Q.D7) (q : actual962FullPiece x d n)
    (hq : Q.D7.charts.finite.index P.index = .inl q)
    (z : E4) (hzP : z ∈ P.map.source) (U : NativeAlternating 4 2 (selectedFibre x d n S hS hAb anchor hn Q.D7 P.index)),
    ∃ (l : E4 → outgoingComplementOpen x d) (T : E4 ≃L[ℝ] E4),
      let b : ClosedBall4 := actualOutgoingClosedBallPoint x d (l z)
      let B : E4 →L[ℝ] E4 →L[ℝ] ℝ := capDownstairsMetric x d n hn Q.g b
      let M : E4 →L[ℝ] E4 →L[ℝ] ℝ :=
        B.bilinearComp T.symm.toContinuousLinearMap T.symm.toContinuousLinearMap
      b = capBranchedProjection x d n (P026GG28CapGlobalOutgoing.physicalLift x d n S hn q z) ∧
      T.toContinuousLinearMap =
        mfderiv (𝓡∂ 4) (𝓡 4) (fun c : ClosedBall4 => c.val) b ∧
      (∀ v w : E4, M ((outgoingPatchNativeJacobian x d n S hn anchor Q P q hq z hzP) v) ((outgoingPatchNativeJacobian x d n S hn anchor Q P q hq z hzP) w) = Q.D8.metric.tensor P.index z v w) ∧
      actualTwoFormFrameCoefficient ((outgoingPostedTwoForm x d n S hn anchor Q hS hAb pos hReduction P q hq z hzP) ((D34.hodge.star P.index z) U)) (selectedBasis x d n S hn Q.D7) =
        (-1 : ℝ) • tensorHodgeCoefficients (selectedBasis x d n S hn Q.D7) M ((outgoingPostedTwoForm x d n S hn anchor Q hS hAb pos hReduction P q hq z hzP) U)

/-- Exact public proposition of `outgoingPosted_exact_old_metricHodge` on the same original inputs. -/
def GG36Field_outgoingOldHodge
  (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : EndpointIndexContracts.AbelianBoundary S)
  (pos : PositiveNormalConvention S) (anchor : Circle) (hn : 0 < n)
  (Q : C0 x d n S hn anchor)
  (hReduction : ReductionEndCondition S.bundle S.normalReduction)
  (D34 : GG34Data x d n S hS hAb anchor hn Q) : Prop :=
  ∀ (P : Patch Q.D7) (q : actual962FullPiece x d n)
    (hq : Q.D7.charts.finite.index P.index = .inl q)
    (z : E4) (hzP : z ∈ P.map.source) (U : NativeAlternating 4 2 (selectedFibre x d n S hS hAb anchor hn Q.D7 P.index)),
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    ∃ (σ : Measure (CapFilledCarrier x d n))
      (W : TopologicalSpace.Opens (CapFilledCarrier x d n))
      (V : TopologicalSpace.Opens ClosedBall4)
      (phys : ActualOutgoingPhysicalTuple x d n S hn anchor Q.g σ Q.nu W V)
      (l : E4 → outgoingComplementOpen x d),
      let p := l z
      let E := actualOutgoingOrdinaryAmbientDerivative x d p
      (P.map : E4 → ActualTwoCapComplement x d S.completion) =ᶠ[𝓝 z]
        outgoingComplementInclusion x d S.completion ∘ l ∧
      fderiv ℝ (outgoingCapAmbient x d n S hn q) z =
        E.toContinuousLinearMap.comp (mfderiv (𝓡 4) (𝓡 4) l z) ∧
      metricHodge (sameWitnessOutgoingMetric x d n S hn anchor Q.g σ Q.nu W V phys) p
        (actualOutgoingOrdinarySignedOrientation x d p)
        (((outgoingPostedTwoForm x d n S hn anchor Q hS hAb pos hReduction P q hq z hzP) U).compContinuousLinearMap E.toContinuousLinearMap) =
        ((outgoingPostedTwoForm x d n S hn anchor Q hS hAb pos hReduction P q hq z hzP) ((D34.hodge.star P.index z) U)).compContinuousLinearMap E.toContinuousLinearMap

/-- Exact public proposition of `outgoingRegularGP01Pullback_agrees_nativeContinuation` on the same original inputs. -/
def GG36Field_outgoingRegularNormalization
  (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : EndpointIndexContracts.AbelianBoundary S)
  (pos : PositiveNormalConvention S) (anchor : Circle) (hn : 0 < n)
  (Q : C0 x d n S hn anchor)
  (hReduction : ReductionEndCondition S.bundle S.normalReduction)
  (D34 : GG34Data x d n S hS hAb anchor hn Q) : Prop :=
  ∀ (P : Patch Q.D7) (q : actual962FullPiece x d n)
    (hq : Q.D7.charts.finite.index P.index = .inl q)
    (z : E4) (hzP : z ∈ P.map.source) (U : NativeAlternating 4 2 (selectedFibre x d n S hS hAb anchor hn Q.D7 P.index)),
    ∃ (l : E4 → outgoingComplementOpen x d) (T : E4 ≃L[ℝ] E4),
      let b : ClosedBall4 := actualOutgoingClosedBallPoint x d (l z)
      let B : E4 →L[ℝ] E4 →L[ℝ] ℝ := capDownstairsMetric x d n hn Q.g b
      let M : E4 →L[ℝ] E4 →L[ℝ] ℝ :=
        B.bilinearComp T.symm.toContinuousLinearMap T.symm.toContinuousLinearMap
      b = capBranchedProjection x d n (P026GG28CapGlobalOutgoing.physicalLift x d n S hn q z) ∧
      (fun k => outgoingOrdinaryInitialRead x d n S hn anchor Q hS hAb pos hReduction P z
        (actualTwoFormCoefficientPullback (baseMatrix (selectedBasis x d n S hn Q.D7) (outgoingPatchNativeJacobian x d n S hn anchor Q P q hq z hzP))
          ((-1 : ℝ) • tensorHodgeCoefficients (selectedBasis x d n S hn Q.D7) M ((outgoingPostedTwoForm x d n S hn anchor Q hS hAb pos hReduction P q hq z hzP) U)) k)) =
        actualTwoFormFrameCoefficient
          (outgoingNativeHodgeContinuation x d n S hn anchor Q hS hAb P.index z U) (selectedBasis x d n S hn Q.D7)

/-- Exact public proposition of `outgoingIndependentPieceFactory_literal` on the same original inputs. -/
def GG36Field_outgoingPieceLiteral
  (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : EndpointIndexContracts.AbelianBoundary S)
  (pos : PositiveNormalConvention S) (anchor : Circle) (hn : 0 < n)
  (Q : C0 x d n S hn anchor)
  (hReduction : ReductionEndCondition S.bundle S.normalReduction)
  (D34 : GG34Data x d n S hS hAb anchor hn Q) : Prop :=
  ∀ (i : Q.D7.native.Chart)
    (q : actual962FullPiece x d n) (hi : Q.D7.charts.finite.index i = .inl q)
    (z : E4) (U : NativeAlternating 4 2 ((selectedFibre x d n S hS hAb anchor hn Q.D7) i)),
    outgoingIndependentPieceFactory x d n S hn anchor Q hS hAb i q hi z U =
      formOfCoefficients (selectedBasis x d n S hn Q.D7)
        (tensorHodgeCoefficients (selectedBasis x d n S hn Q.D7) (GG08Reentry1031.outgoing1031Tensor x d n S hn Q.g q z)
          (outgoingNativeFrameTensor x d n S hn anchor Q hS hAb i U))

/-- Exact public proposition of `outgoingIndependentPieceFactory_eq_composition` on the same original inputs. -/
def GG36Field_outgoingPieceHodge
  (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : EndpointIndexContracts.AbelianBoundary S)
  (pos : PositiveNormalConvention S) (anchor : Circle) (hn : 0 < n)
  (Q : C0 x d n S hn anchor)
  (hReduction : ReductionEndCondition S.bundle S.normalReduction)
  (D34 : GG34Data x d n S hS hAb anchor hn Q) : Prop :=
  ∀ (i : Q.D7.native.Chart)
    (q : actual962FullPiece x d n) (hi : Q.D7.charts.finite.index i = .inl q)
    (z : E4),
    outgoingIndependentPieceFactory x d n S hn anchor Q hS hAb i q hi z =
      (outgoingNativeFrameTensor x d n S hn anchor Q hS hAb i).comp (((D34.hodge)).star i z)

/-- Exact public proposition of `outgoingIndependentPieceFactory_smooth` on the same original inputs. -/
def GG36Field_outgoingPieceSmooth
  (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : EndpointIndexContracts.AbelianBoundary S)
  (pos : PositiveNormalConvention S) (anchor : Circle) (hn : 0 < n)
  (Q : C0 x d n S hn anchor)
  (hReduction : ReductionEndCondition S.bundle S.normalReduction)
  (D34 : GG34Data x d n S hS hAb anchor hn Q) : Prop :=
  ∀ (i : Q.D7.native.Chart)
    (q : actual962FullPiece x d n) (hi : Q.D7.charts.finite.index i = .inl q),
    ContDiffOn ℝ ∞ (outgoingIndependentPieceFactory x d n S hn anchor Q hS hAb i q hi)
      (Q.D7.native.domain i)

/-- Exact public proposition of `outgoingIndependentPieceFactory_finite_jets` on the same original inputs. -/
def GG36Field_outgoingPieceJets
  (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : EndpointIndexContracts.AbelianBoundary S)
  (pos : PositiveNormalConvention S) (anchor : Circle) (hn : 0 < n)
  (Q : C0 x d n S hn anchor)
  (hReduction : ReductionEndCondition S.bundle S.normalReduction)
  (D34 : GG34Data x d n S hS hAb anchor hn Q) : Prop :=
  ∀ (i : Q.D7.native.Chart)
    (q : actual962FullPiece x d n) (hi : Q.D7.charts.finite.index i = .inl q)
    (U : E4 → NativeAlternating 4 2 ((selectedFibre x d n S hS hAb anchor hn Q.D7) i))
    (hU : ContDiffOn ℝ ∞ U (Q.D7.native.domain i)),
    OpenTransportJets (Q.D7.native.domain i)
      (fun z => outgoingIndependentPieceFactory x d n S hn anchor Q hS hAb i q hi z (U z))
      (fun z => outgoingNativeHodgeContinuation x d n S hn anchor Q hS hAb i z (U z))

/-- Exact public proposition of `outgoing_full_original_native_coefficients` on the same original inputs. -/
def GG36Field_outgoingFullCoefficients
  (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : EndpointIndexContracts.AbelianBoundary S)
  (pos : PositiveNormalConvention S) (anchor : Circle) (hn : 0 < n)
  (Q : C0 x d n S hn anchor)
  (hReduction : ReductionEndCondition S.bundle S.normalReduction)
  (D34 : GG34Data x d n S hS hAb anchor hn Q) : Prop :=
  ∀ (i : Q.D7.native.Chart)
    (q : actual962FullPiece x d n) (hi : Q.D7.charts.finite.index i = .inl q)
    (z : E4) (U : NativeAlternating 4 2 ((selectedFibre x d n S hS hAb anchor hn Q.D7) i)),
    actualTwoFormFrameCoefficient
      (outgoingNativeHodgeContinuation x d n S hn anchor Q hS hAb i z U) (selectedBasis x d n S hn Q.D7) =
      tensorHodgeCoefficients (selectedBasis x d n S hn Q.D7) (GG08Reentry1031.outgoing1031Tensor x d n S hn Q.g q z)
        (outgoingNativeFrameTensor x d n S hn anchor Q hS hAb i U)

/-- Exact public proposition of `outgoing_full_native_finite_jets` on the same original inputs. -/
def GG36Field_outgoingFiniteJets
  (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : EndpointIndexContracts.AbelianBoundary S)
  (pos : PositiveNormalConvention S) (anchor : Circle) (hn : 0 < n)
  (Q : C0 x d n S hn anchor)
  (hReduction : ReductionEndCondition S.bundle S.normalReduction)
  (D34 : GG34Data x d n S hS hAb anchor hn Q) : Prop :=
  ∀ (i : Q.D7.native.Chart)
    (q : actual962FullPiece x d n) (hi : Q.D7.charts.finite.index i = .inl q)
    (U : E4 → NativeAlternating 4 2 ((selectedFibre x d n S hS hAb anchor hn Q.D7) i)) (W : E4 → NativeAlternating 4 2 (V S hS hAb anchor))
    (hU : ContDiffOn ℝ ∞ U (Q.D7.native.domain i))
    (hW : ContinuousOn W (Q.D7.native.domain i))
    (hr : EqOn W (fun z => outgoingNativeHodgeContinuation x d n S hn anchor Q hS hAb i z (U z))
      (Q.D7.native.domain i ∩
        {z | Q.D7.native.projection i z ∉ actualTwoCapDivisor x d S.completion})),
    OpenTransportJets (Q.D7.native.domain i) W
      (fun z => outgoingNativeHodgeContinuation x d n S hn anchor Q hS hAb i z (U z))

/-- Exact public proposition of `outgoingNativeRegularDense` on the same original inputs. -/
def GG36Field_outgoingRegularDense
  (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : EndpointIndexContracts.AbelianBoundary S)
  (pos : PositiveNormalConvention S) (anchor : Circle) (hn : 0 < n)
  (Q : C0 x d n S hn anchor)
  (hReduction : ReductionEndCondition S.bundle S.normalReduction)
  (D34 : GG34Data x d n S hS hAb anchor hn Q) : Prop :=
  ∀ (i : Q.D7.native.Chart)
    (q : actual962FullPiece x d n) (hi : Q.D7.charts.finite.index i = .inl q),
    Q.D7.native.domain i ⊆ closure (Q.D7.native.domain i ∩
      {z | Q.D7.native.projection i z ∉ actualTwoCapDivisor x d S.completion})

/-- The literal old positive Hodge formula at the same actual original
physical metric and point. Its outgoing physical normalization is minus
that formula, with no change to the retained SOURCE hodgeAt fields. -/
def GG36Field_outgoingPositivePreserved
  (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : EndpointIndexContracts.AbelianBoundary S)
  (pos : PositiveNormalConvention S) (anchor : Circle) (hn : 0 < n)
  (Q : C0 x d n S hn anchor)
  (hReduction : ReductionEndCondition S.bundle S.normalReduction)
  (D34 : GG34Data x d n S hS hAb anchor hn Q) : Prop :=
  ∀ (P : Patch Q.D7) (z : E4) (_hzP : z ∈ P.map.source)
    (σ : Measure (CapFilledCarrier x d n))
    (W : TopologicalSpace.Opens (CapFilledCarrier x d n))
    (V : TopologicalSpace.Opens ClosedBall4)
    (phys : ActualOutgoingPhysicalTuple x d n S hn anchor Q.g σ Q.nu W V)
    (p : outgoingComplementOpen x d)
    (A : TangentSpace (𝓡 4) p [⋀^Fin 2]→L[ℝ]
      ((P026Original.ofOriginal x d n S hS hAb pos anchor hn Q hReduction).D29.ordinaryBundle.Fiber (P.map z))),
    metricHodge (sameWitnessOutgoingMetric x d n S hn anchor Q.g σ Q.nu W V phys) p
      (actualOutgoingOrdinarySignedOrientation x d p) A =
    - metricHodge (sameWitnessOutgoingMetric x d n S hn anchor Q.g σ Q.nu W V phys) p
      (physicalFourVolume.compContinuousLinearMap
        (actualOutgoingOrdinaryAmbientDerivative x d p).toContinuousLinearMap) A

set_option backward.isDefEq.respectTransparency true

/-- All frozen GG36 requirements, with every preceding operation fixed.
No caller may choose an alternative Hodge operator, output tensor, or
orientation comparison. D35 is the completed predecessor on this D34. -/
structure GG36Data (D34 : GG34Data x d n S hS hAb anchor hn Q)
    (D35 : GG35Data x d n S hS hAb pos anchor hn Q hReduction D34) where
  precedingLaws : GG35Field_laws x d n S hS hAb pos anchor hn Q hReduction D34
  incomingOrdinarySlots : GG36Field_incomingOrdinarySlots x d n S hS hAb pos anchor hn Q hReduction D34
  incomingOrdinaryHodge : GG36Field_incomingOrdinaryHodge x d n S hS hAb pos anchor hn Q hReduction D34
  incomingTangentSlots : GG36Field_incomingTangentSlots x d n S hS hAb pos anchor hn Q hReduction D34
  incomingHodge : GG36Field_incomingHodge x d n S hS hAb pos anchor hn Q hReduction D34
  incomingSelfDual : GG36Field_incomingSelfDual x d n S hS hAb pos anchor hn Q hReduction D34
  incomingSignedCoefficients : GG36Field_incomingSignedCoefficients x d n S hS hAb pos anchor hn Q hReduction D34
  retainedTangentSlots : GG36Field_retainedTangentSlots x d n S hS hAb pos anchor hn Q hReduction D34
  retainedHodge : GG36Field_retainedHodge x d n S hS hAb pos anchor hn Q hReduction D34
  retainedFullCoefficients : GG36Field_retainedFullCoefficients x d n S hS hAb pos anchor hn Q hReduction D34
  retainedSelfDual : GG36Field_retainedSelfDual x d n S hS hAb pos anchor hn Q hReduction D34
  ordinaryTangentSlots : GG36Field_ordinaryTangentSlots x d n S hS hAb pos anchor hn Q hReduction D34
  ordinaryHodge : GG36Field_ordinaryHodge x d n S hS hAb pos anchor hn Q hReduction D34
  ordinarySelfDual : GG36Field_ordinarySelfDual x d n S hS hAb pos anchor hn Q hReduction D34
  outgoingNegativeJacobian : GG36Field_outgoingNegativeJacobian x d n S hS hAb pos anchor hn Q hReduction D34
  outgoingTangentDifferential : GG36Field_outgoingTangentDifferential x d n S hS hAb pos anchor hn Q hReduction D34
  outgoingTangentSlots : GG36Field_outgoingTangentSlots x d n S hS hAb pos anchor hn Q hReduction D34
  outgoingOriginalQuotient : GG36Field_outgoingOriginalQuotient x d n S hS hAb pos anchor hn Q hReduction D34
  outgoingSignedCoefficients : GG36Field_outgoingSignedCoefficients x d n S hS hAb pos anchor hn Q hReduction D34
  outgoingOldHodge : GG36Field_outgoingOldHodge x d n S hS hAb pos anchor hn Q hReduction D34
  outgoingRegularNormalization : GG36Field_outgoingRegularNormalization x d n S hS hAb pos anchor hn Q hReduction D34
  outgoingPieceLiteral : GG36Field_outgoingPieceLiteral x d n S hS hAb pos anchor hn Q hReduction D34
  outgoingPieceHodge : GG36Field_outgoingPieceHodge x d n S hS hAb pos anchor hn Q hReduction D34
  outgoingPieceSmooth : GG36Field_outgoingPieceSmooth x d n S hS hAb pos anchor hn Q hReduction D34
  outgoingPieceJets : GG36Field_outgoingPieceJets x d n S hS hAb pos anchor hn Q hReduction D34
  outgoingFullCoefficients : GG36Field_outgoingFullCoefficients x d n S hS hAb pos anchor hn Q hReduction D34
  outgoingFiniteJets : GG36Field_outgoingFiniteJets x d n S hS hAb pos anchor hn Q hReduction D34
  outgoingRegularDense : GG36Field_outgoingRegularDense x d n S hS hAb pos anchor hn Q hReduction D34
  outgoingPositivePreserved : GG36Field_outgoingPositivePreserved x d n S hS hAb pos anchor hn Q hReduction D34

namespace GG36Data
set_option backward.isDefEq.respectTransparency false
variable {x d n S hS hAb pos anchor hn Q hReduction}
  {D34 : GG34Data x d n S hS hAb anchor hn Q}
  {D35 : GG35Data x d n S hS hAb pos anchor hn Q hReduction D34}

/-- The fixed original operation of the actual preceding output. -/
def hodge (_D36 : GG36Data x d n S hS hAb pos anchor hn Q hReduction D34 D35) := D34.hodge

theorem hodge_exact (D36 : GG36Data x d n S hS hAb pos anchor hn Q hReduction D34 D35) :
    D36.hodge = originalSelectedHodge x d n S hS hAb anchor hn Q := rfl

/-- Independent explicit original outgoing1031 piece operator; its
value is the literal coefficient reconstruction, not an Hodge alias. -/
def outgoingPiece (_D36 : GG36Data x d n S hS hAb pos anchor hn Q hReduction D34 D35)
    (i : Q.D7.native.Chart) (q : actual962FullPiece x d n)
    (hi : Q.D7.charts.finite.index i = .inl q) (z : E4) :
    NativeAlternating 4 2 (selectedFibre x d n S hS hAb anchor hn Q.D7 i) →L[ℝ]
      NativeAlternating 4 2 (V S hS hAb anchor) :=
  outgoingIndependentPieceFactory x d n S hn anchor Q hS hAb i q hi z

/-- Actual data-field consumption for the independent piece operator. -/
theorem outgoingPiece_hodge
    (D36 : GG36Data x d n S hS hAb pos anchor hn Q hReduction D34 D35)
    (i : Q.D7.native.Chart) (q : actual962FullPiece x d n)
    (hi : Q.D7.charts.finite.index i = .inl q) (z : E4) :
    D36.outgoingPiece i q hi z =
      (outgoingNativeFrameTensor x d n S hn anchor Q hS hAb i).comp (D36.hodge.star i z) :=
  D36.outgoingPieceHodge i q hi z

end GG36Data
end KnotHolonomy.ContractRevision20261117.SourceForward0306
