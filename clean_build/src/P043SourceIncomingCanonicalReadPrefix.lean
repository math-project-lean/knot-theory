import P043IncomingCanonicalPoint
section P043SourceLocalInverseAssemblyPart1
set_option maxErrors 1 -- P043_MINIMAL_INVERSE_INSTRUMENTATION

/-! Original helper P043OriginalIncomingCanonicalRead; exact post-import bytes follow. -/
section SourceAssemblyPart12

/-! Concrete incoming specialization of the actual canonical physical
SOURCE reading. The point map and its full neighborhood come from the
preserved original band coordinate, with the literal incoming n-fold
physical posting and its actual derivative. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 380000
set_option maxRecDepth 8192
open Set Function Filter Bundle Manifold
open scoped Topology Manifold ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043OriginalIncomingCanonicalRead
open KnotHolonomy.ContractRevision20261109.SourceActualCapSphereRegularity (SphereTimeModel)
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint ASDCharacteristicNumbers
open KnotHolonomy.FullContracts20261013.ASDNormalConventions
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceOpenCollarGluing
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment SourceActualTwoCapGluing001
open SourceActualIncomingUnknotCollar001 SourceActualIncomingBallNative001
open SourceActualIncomingRadialProjection001
open KnotHolonomy.ContractRevision20261020 PositiveWeightSupply
open Geometry.GG02 Geometry.GG02.Incoming809 Incoming809 Geometry.GG02.NormalizedFamily809
open Geometry.GG41Original Geometry.GG41Product Geometry.GG26CanonicalFibre
open P037SameWitness P037PairedNative P037OriginalSourceSections
open P037BandPoints P037FullOriginalBand P037FullOriginalCapCenters
open P026FullOriginalRead P043OriginalIncomingCylinderTensor
open P026Ordinary Geometry.P012IncomingFrame
open KnotHolonomy.P002I02 KnotHolonomy.P036OriginalNativePhysicalCore
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) [NeZero n]
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hn : 0<n) (anchor : Circle)
  (w : Paired x d n S hn anchor)
local instance incomingFrameReadTopo : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
local notation "L" => P043OriginalIncomingBandParameter.coordinate x d n S hn anchor w.B
p043_incoming_canonical_observe "incoming_coordinate_section_variables"
variable (b : incomingCapBall) (z0 : E4)
  (hp0 : (P043OriginalIncomingBandParameter.coordinate x d n S hn anchor w.B).symm z0∈active)
local notation "G" => P043OriginalIncomingCylinderRegular.chart L z0 hp0
local notation "P" => P043OriginalIncomingCylinderRegular.physicalPoint x d n S L z0 hp0
local notation "U" => (G).source

variable (hS : S.GeometryConditions) (hAb : EndpointIndexContracts.AbelianBoundary S)
  (pos : PositiveNormalConvention S) (hR : ReductionEndCondition S.bundle S.normalReduction)
  (R1 : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S)
    (originalNativeAdjoint S) 1) (s : OriginalCore S 1 R1)

p043_incoming_canonical_observe "incoming_canonical_physical"
include hp0 in
def canonical_physical (z : E4) (hz : z∈U) (v : E4) :=
  P043OriginalCanonicalPhysicalRead.canonical_one_physical_of_lift
    x d n S hS hAb anchor hn w pos hR R1 s z P U (G).open_source hz
    (native_domain x d n S hn anchor w b z hz.1)
    (physical_lift x d n S hn anchor w b z0 hp0)
    (point_piece x d n S hn anchor w b z0 hp0 z hz)
    (point_beta x d n S hn anchor w z0 hp0 z hz) v

variable (tau : capAttachmentTimeOpen x d)
p043_incoming_canonical_observe "incoming_original_fibre_notation"
local notation "V0" => KnotHolonomy.ContractRevision20261117.SourceForward0306.P037OriginalFlat.InitialFibre x d S hS hAb anchor
p043_incoming_canonical_observe "incoming_original_fibre_normed"
local instance : NormedAddCommGroup V0 := P043InitialFibreInstances.normed x d S hS hAb anchor
p043_incoming_canonical_observe "incoming_original_fibre_inner"
local instance : InnerProductSpace ℝ V0 := P043InitialFibreInstances.inner x d S hS hAb anchor

p043_incoming_canonical_observe "incoming_model_cancel"
include hp0 in
def model_cancel (z : E4) (hz : z∈U) (v : AdjointModel) :=
  P043OriginalIncomingClockFrame.normalized_fibre_cancel x d S hS hAb anchor hR hn b z
    (collarParameter x d n S hn anchor w z0 hp0 z hz) tau (P z)
    (collarParameter_cap x d n S hn anchor w b z0 hp0 z hz)
    (physical_lift x d n S hn anchor w b z0 hp0 z hz) v

p043_incoming_canonical_observe "incoming_canonical_native"
include hp0 in
def canonical_native (z : E4) (hz : z∈U) (v : E4) :=
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.completion.ambientT2
  let hc := congrArg (fun a : Fiber S.bundle (P z)=>
    inverseColour x d n S hS hAb anchor hR tau (G z) ((actualOriginalFrame S.bundle (P z)).symm a))
    (canonical_physical x d n S hn anchor w b z0 hp0 hS hAb pos hR R1 s z hz v)
  let hCancel := model_cancel x d n S hn anchor w b z0 hp0 hS hAb hR tau z hz
    (canonicalOne (P043RotationOriginalSource.sourceSection x d n S hn anchor w hS hAb pos hR R1 s)
      (.inr (.inl b)) z v)
  let hFrame := hCancel.symm.trans hc
  let hd := mfderiv_comp z (((point_smooth x d n S) (G z)).mdifferentiableAt (by simp))
    ((G).mdifferentiableAt (by simp) hz)
  let hChart := P043OriginalIncomingCylinderRegular.chart_derivative L z0 hp0 z hz
  let hFullDerivative := hd.trans (congrArg
    (fun D0 : E4 →L[ℝ] (Model 3 × ℝ) =>
      (mfderiv SphereTimeModel (𝓡 4) (point x d n S) (G z)).comp D0) hChart)
  let hReading := congrArg
    (fun A : E4 →L[ℝ] Model 4 =>
      inverseColour x d n S hS hAb anchor hR tau (G z)
        ((actualOriginalFrame S.bundle (P z)).symm
          (physicalTensor S R1 s (P z) (fun _ => A v)))) hFullDerivative
  let hRegular := P043OriginalIncomingCylinderTensor.regularTensor_apply
    x d n S hS hAb anchor hR tau (r := 1) R1 s (G z)
      (fun _ => mfderiv (𝓡 4) SphereTimeModel (L).symm z v)
  hFrame.trans (hReading.trans hRegular.symm)

#print axioms physical_lift
#print axioms canonical_native
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043OriginalIncomingCanonicalRead

end
end SourceAssemblyPart12

end P043SourceLocalInverseAssemblyPart1