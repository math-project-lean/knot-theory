import P043GlobalChannelEnergyAssembly
import P043GlobalOrdinaryMultiplier
import P043RotationOriginalSourceSmooth
import P043OriginalEnergyReadback
import P043GlobalFullCollarMeasure
import P043GlobalRemainingGeometryAssembly
import P043GlobalSeamMeasureTools
import P043GlobalAddedScalarBounds
import P043RotationPhysicalCutoffCover
import P043OrdinaryPhysicalCoverage
import P043GlobalRestrictedEnergyIntegration
import P043N01CompactReceiver
import P043RotationCompactOriginalLinear

/-! Preserved helper: P043GlobalRetainedMeasure. -/
section P043GlobalRetainedEnergyAssemblyPart2


/-! The whole retained restriction of the SAME Q.mu is the actual original
physical measure transported through the literal retained inclusion.
Full-gamma seam equality is proved from the preserved boundary measures. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000
open Set Function MeasureTheory Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043GlobalRetainedMeasure
open KnotHolonomy.FullContracts20261013 FloerObjects
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceOpenCollarGluing
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment
open SourceActualIncomingUnknotCollar001 SourceActualIncomingPhysicalMeasure001
open SourceActualTwoCapGluing001 SourceActualTwoCapShrunkCover SourceActualTwoCapMeasurePartition
open KnotHolonomy.ContractRevision20261111.SourceActualTwoCapMeasureTransport001
open KnotHolonomy.ContractRevision20261111.SourceActualTwoCapDirectFiniteMeasure001
open KnotHolonomy.ContractRevision20261111.SourceActualIncomingMeasureSeam005
open P043CollarMeasurePullbackTools P043GlobalSeamMeasureTools P043OutgoingSameBSeamGeometry
attribute [local instance] KnotHolonomy.P002I02.originalAmbientMeasurableSpace
  KnotHolonomy.P002I02.originalAmbientBorelSpace
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hn : 0<n) (anchor : Circle) (w : P037SameWitness.Paired x d n S hn anchor)
local instance : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
local instance : MeasurableSpace (ActualTwoCapAttachment x d S.completion) := borel _
local instance : BorelSpace (ActualTwoCapAttachment x d S.completion) := ⟨rfl⟩
local instance : MeasurableSpace UnitS3 := borel _
local instance : BorelSpace UnitS3 := ⟨rfl⟩
local instance : MeasurableSpace (capAttachmentBall x d) := borel _
local instance : BorelSpace (capAttachmentBall x d) := ⟨rfl⟩
local instance (epsilon : ℝ) : MeasurableSpace (retainedOriginalOpen x d S.completion epsilon) := borel _
local instance (epsilon : ℝ) : BorelSpace (retainedOriginalOpen x d S.completion epsilon) := ⟨rfl⟩

p043_channel_observe "retained_008_outgoing_seam" -- P043_CP496_ENERGY_OBSERVATION_ONLY
include hS in
def outgoing_seam :=
  seam_from_common_slice (capInclusion x d n S)
    (retainedOriginalInclusion x d S.completion w.B.gamma)
    (compactPoint x d n S w.B.gamma w.B.gamma_lt_width.le)
    (capInclusion_isOpenEmbedding x d n S).measurableEmbedding
    (retainedOriginalInclusion_isOpenEmbedding x d S.completion w.B.gamma).measurableEmbedding
    (compactPoint_isOpenEmbedding x d n S w.B.gamma w.B.gamma_lt_width.le).measurableEmbedding
    (Measure.comap (outgoingAttachmentClosedPoint x d) w.B.nu)
    (retainedOriginalPhysicalMeasure x d S w.B.gamma)
    (P043GlobalRetainedMeasureGeometry.outgoing_intersection x d n S w.B.gamma w.B.gamma_lt_width.le).symm
    ((P043GlobalFullCollarMeasure.outgoing_cap_pullback x d n S hS hn anchor w w.B.gamma le_rfl).trans
    (P043OutgoingOriginalBoundaryMeasure.retained_pullback x d n S w.B.gamma w.B.gamma_lt_width.le).symm)

p043_channel_observe "retained_009_retained" -- P043_CP496_ENERGY_OBSERVATION_ONLY
include hS in
def retained :=
  let hMeasure := w.mu_eq.trans w.B.measure_eq
  let hRestriction := congrArg
    (fun measure : Measure (ActualTwoCapAttachment x d S.completion) =>
      measure.restrict (range (retainedOriginalInclusion x d S.completion w.B.gamma))) hMeasure
  let hPhysical := actualDirectPhysicalMeasure_restrict_original x d S w.B.gamma w.B.gamma_pos w.B.nu
    (incomingActualPhysicalMeasure x d S hn)
    (outgoing_seam x d n S hS hn anchor w)
    (actualIncomingNormalizedMeasure_restrict_samePhysical x d S hS hn w.B.gamma w.B.gamma_le_incoming)
  hRestriction.trans hPhysical

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043GlobalRetainedMeasure

end
end P043GlobalRetainedEnergyAssemblyPart2
