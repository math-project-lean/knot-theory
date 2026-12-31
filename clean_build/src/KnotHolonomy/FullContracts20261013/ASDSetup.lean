import KnotHolonomy.FullContracts20261013.ASDWeightedGauge
import KnotHolonomy.FullContracts20261013.ASDDomainCompletion
import KnotHolonomy.FullContracts20261013.ASDLinearization
import KnotHolonomy.FullContracts20261013.ASDCharacteristicNumbers

/-!
Shared raw geometric data on one literal completed immersed-disk pair.
The carrier and every connection are actual geometric objects. Analytic existence,
Fredholmness, gauge-orbit comparison, integrality and counts are OUTPUT goals,
not fields. This file does not assert the construction of its data.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory
open scoped Topology Manifold ContDiff
namespace KnotHolonomy.FullContracts20261013.ASDSetup
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
universe u

-- Avoid expensive automatic injectivity lemmas for this dependent geometric telescope.
set_option genInjectivity false in
/-- Raw values only, on the actual completion of this very disk. In particular
`ambientReference` is the physical nonsingular Abar, not the separately framed
B0 used for relative characteristic integrals. -/
structure Raw {K : Representative} (d : ImmersedDisk K) (nu : ℕ) (omega : ℝ) where
  completion : Completion.Geometry d
  bundle : ASDSectors.FramedSU2Bundle.{u} d completion
  adjoint : ASDAdjoint.Geometry bundle
  endGeometry : ASDWeightedGauge.EndGeometry bundle
  atlas : ASDAdjoint.OrbifoldAtlas bundle nu omega
  metricData : ASDGeometry.MetricData completion
  measure : ASDGeometry.VolumeMeasure completion
  reference : ASDConfiguration.SmoothSU2Connection bundle
  nativeAdjoint : ASDAdjoint.NativeAdjointConnection bundle adjoint reference.val.val
  nativeEnd : ASDWeightedGauge.NativeEndConnection bundle endGeometry reference.val.val
  order : ℕ
  weight : ASDGeometry.Complement completion → ℝ
  delta : Bool → ℝ
  normalReduction : ASDReference.NormalReduction bundle
  cutoff : ℝ → ℝ
  angularForm : (q : ASDGeometry.Complement completion) → TangentSpace (𝓡 4) q →L[ℝ] ℝ
  ambientReference : ASDReference.AmbientConnection bundle
  boundary : ASDReference.BoundaryConnections (K := K)

namespace Raw
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : Raw.{u} d nu omega)

/-- Geometric compatibility on the chosen values. This proposition is an output
of the joint reference construction; it contains no analytic theorem. -/
structure GeometryConditions : Prop where
  order_admissible : 4 ≤ S.order
  metric : ASDGeometry.MetricConditions S.completion nu S.metricData
  volume : ASDGeometry.MetricVolumeCondition S.completion S.metricData.metric S.measure
  ambient_smooth : letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    CovariantDerivative.ContMDiffCovariantDerivative S.ambientReference ∞
  ambient_su2 : ASDReference.AmbientSU2Condition S.bundle S.ambientReference
  parallelReduction : ASDReference.ParallelReduction S.bundle S.normalReduction S.ambientReference
  angular : ASDReference.AngularModelCondition S.bundle S.metricData S.normalReduction S.cutoff S.angularForm
  normalReference : ASDReference.NormalReferenceEquation S.bundle S.normalReduction omega
    S.angularForm S.ambientReference S.reference
  ends : ASDReference.EndReferenceCondition S.bundle S.boundary S.reference
  atlasReduction : ASDReference.AtlasReductionCondition S.bundle S.metricData S.normalReduction S.atlas
  coverConnection : ∀ p : Completion.Surface d,
    ∃ C : Model 4 → Model 4 →L[ℝ] ASDAdjoint.AdjointModel →L[ℝ] ASDAdjoint.AdjointModel,
      ASDAdjoint.CoverConnectionCondition S.bundle (S.atlas.charts p) S.adjoint
        S.reference.val.val S.nativeAdjoint C

/-- The actual original unweighted nonlinear admission, independent of S.weight. -/
abbrev Configuration := ASDClosedGraph.OriginalConfiguration S.bundle S.adjoint S.atlas
  S.metricData.metric S.measure S.reference S.nativeAdjoint S.order
abbrev Solution := ASDClosedGraph.OriginalSolution S.bundle S.adjoint S.atlas
  S.metricData.metric S.measure S.reference S.nativeAdjoint S.order
abbrev Gauge := ASDWeightedGauge.Gauge S.bundle S.endGeometry S.atlas
  S.metricData.metric S.measure S.reference.val.val S.nativeEnd S.order
abbrev ModuliCoequalizer := ASDWeightedGauge.OriginalModuliCoequalizer S.bundle
  S.endGeometry S.atlas S.metricData.metric S.measure S.order S.adjoint S.reference
  S.nativeAdjoint S.nativeEnd

def Equivalent (a b : S.Configuration) : Prop :=
  ASDWeightedGauge.Equivalent S.bundle S.endGeometry S.atlas S.metricData.metric S.measure
    S.order S.adjoint S.reference S.nativeAdjoint S.nativeEnd (fun _ => 1) a b

def Reducible (a : S.Configuration) : Prop :=
  ASDWeightedGauge.Reducible S.bundle S.endGeometry S.atlas S.metricData.metric S.measure
    S.order S.adjoint S.reference S.nativeAdjoint S.nativeEnd a

/-- Exact ordinary deformation-index relation on the SAME original nonlinear
configuration. The exponential phi enters only this deformation domain. -/
def IndexRelation (a : S.Configuration) (i : ℤ) : Prop :=
  ASDLinearization.CompletedIndexRelation S.bundle S.adjoint S.atlas S.metricData.metric
    S.measure S.reference S.nativeAdjoint S.order S.weight a i

/-- A displayed relation's generated quotient; its identification with the
original gauge-orbit moduli still requires the gauge equivalence supplier. -/
abbrev IndexStratum (i : ℤ) :=
  Quot (fun a b : {a : S.Solution // S.IndexRelation a.val i} => S.Equivalent a.val.val b.val.val)

/-- Pointwise weak intertwining must be an equivalence, and must preserve the
original nonlinear equation. Neither assertion is made by a quotient alias. -/
structure GaugeComparisonOutput : Prop where
  equivalence : ASDWeightedGauge.OrbitEquivalenceGoal S.bundle S.endGeometry S.atlas
    S.metricData.metric S.measure S.order S.adjoint S.reference S.nativeAdjoint S.nativeEnd (fun _ => 1)
  invariant : ASDWeightedGauge.ASDInvariantGoal S.bundle S.endGeometry S.atlas
    S.metricData.metric S.measure S.order S.adjoint S.reference S.nativeAdjoint S.nativeEnd (fun _ => 1)

/-- Identification of one fixed core closure with the original maximal weak
Sobolev space, together with faithful physical tensor realization. This is an
analytic OUTPUT; none of it is assumed by the Raw carrier definition. -/
structure SobolevAdmissionOutput (degree order : ℕ)
    (phi : ASDGeometry.Complement S.completion → ℝ) : Prop where
  completion : ASDDomains.CompletionIdentificationGoal S.bundle S.adjoint S.atlas
    S.metricData.metric S.measure S.reference.val.val S.nativeAdjoint degree order
  maximal : ASDDomains.MaximalWeakIdentificationGoal S.bundle S.adjoint S.atlas
    S.metricData.metric S.measure S.reference.val.val S.nativeAdjoint degree order
  faithful : ASDDomains.ZeroJetFaithfulGoal S.bundle S.adjoint S.atlas
    S.metricData.metric S.measure S.reference.val.val S.nativeAdjoint degree order
  physical : ASDDomains.RealizationGoal S.bundle S.adjoint S.atlas
    S.metricData.metric S.measure S.reference.val.val S.nativeAdjoint degree order phi

/-- Exact original DOMAIN AND GAUGE supplier. This deliberately imposes no
standalone unperturbed-curvature global L2 condition at perturbed critical ends.
Nonlinear configuration/equation carrier orders use phi=1, whereas only the
deformation spaces use S.weight. Every field is an analytic theorem OUTPUT. -/
structure OriginalDomainGaugeAdmissionOutput : Prop where
  configuration : S.SobolevAdmissionOutput 1 (S.order-1) (fun _ => 1)
  equation : S.SobolevAdmissionOutput 2 (S.order-2) (fun _ => 1)
  deformation : S.SobolevAdmissionOutput 1 S.order S.weight
  scalarTarget : S.SobolevAdmissionOutput 0 (S.order-1) S.weight
  selfDualTarget : S.SobolevAdmissionOutput 2 (S.order-1) S.weight
  gauge_maximal : ASDWeightedGauge.OriginalWeakDomainAgreementGoal S.bundle S.endGeometry
    S.atlas S.metricData.metric S.measure S.reference.val.val S.nativeEnd S.order
  gauge_faithful : ASDWeightedGauge.GaugeJetFaithfulGoal S.bundle S.endGeometry
    S.atlas S.metricData.metric S.measure S.reference.val.val S.nativeEnd S.order
  gauge_group : ASDWeightedGauge.GroupAdmissionGoal S.bundle S.endGeometry
    S.atlas S.metricData.metric S.measure S.reference.val.val S.nativeEnd S.order
  gauge_action : ASDWeightedGauge.OriginalActionGoal S.bundle S.endGeometry S.atlas
    S.metricData.metric S.measure S.order S.adjoint S.reference S.nativeAdjoint S.nativeEnd
  original_orbits : ASDWeightedGauge.OrbitEquivalenceGoal S.bundle S.endGeometry S.atlas
    S.metricData.metric S.measure S.order S.adjoint S.reference S.nativeAdjoint S.nativeEnd (fun _ => 1)

def BoundaryIsFlat : Prop :=
  ∀ side : Bool, KnotHolonomy.ProofContracts20261013.ModuliSmoothComplement.IsFlat (S.boundary side)

/-- The unperturbed F+ extension is required ONLY with literal flat ends.
This output must not be used for general perturbed critical ends whose raw F+
stationary tail is nonzero. Those use the combined perturbed graph instead. -/
structure UnperturbedPDEAdmissionOutput : Prop where
  flat_ends : S.BoundaryIsFlat
  extension : ASDClosedGraph.WellPosedExtensionGoal S.bundle S.adjoint S.atlas
    S.metricData.metric S.measure S.reference S.nativeAdjoint S.order (fun _ => 1)
  weakPDE : ASDClosedGraph.OriginalPDEAgreementGoal S.bundle S.adjoint S.atlas
    S.metricData.metric S.measure S.reference S.nativeAdjoint S.order (fun _ => 1)
  invariant : ASDWeightedGauge.ASDInvariantGoal S.bundle S.endGeometry S.atlas
    S.metricData.metric S.measure S.order S.adjoint S.reference S.nativeAdjoint S.nativeEnd (fun _ => 1)

/-- Combined UNPERTURBED admission only. Perturbed count receivers consume
OriginalDomainGaugeAdmissionOutput plus their own combined PDE outputs. -/
structure OriginalAdmissionOutput : Prop where
  domain_gauge : S.OriginalDomainGaugeAdmissionOutput
  unperturbed : S.UnperturbedPDEAdmissionOutput

/-- The reducer predicate must be proved from the actual endpoint stabilizers.
The spectral-gap/Fredholm admissibility of delta is a separate analytic output. -/
def EndWeightConditions (reducibleEnds : Bool → Prop) : Prop :=
  ASDDomains.OriginalEndRescalingCondition S.bundle S.atlas reducibleEnds S.delta S.weight

/-- Same-bundle characteristic reference data. These B0/b0 references are
separate from the physical singularity-removed Abar in S. -/
structure CharacteristicData where
  bulkReference : ASDReference.AmbientConnection S.bundle
  reducedLine : ASDCharacteristicNumbers.ReducedLineGeometry S.bundle S.normalReduction
  reducedFrames : ASDCharacteristicNumbers.ReducedBoundaryFraming S.bundle reducedLine
  lineReference : ASDCharacteristicNumbers.ReducedConnection S.bundle reducedLine

namespace CharacteristicData
variable (C : S.CharacteristicData)

def realK : ℝ := ASDCharacteristicNumbers.ambientRealK S.bundle C.bulkReference
def realL : ℝ := ASDCharacteristicNumbers.surfaceRealL S.bundle C.reducedLine C.lineReference

structure Conditions : Prop where
  reductionEnds : ASDCharacteristicNumbers.ReductionEndCondition S.bundle S.normalReduction
  bulk : ASDCharacteristicNumbers.AmbientFramedReference S.bundle C.bulkReference
  line : ASDCharacteristicNumbers.ReducedFramedReference S.bundle C.reducedLine C.reducedFrames C.lineReference

/-- The integral equalities determine the integers; they are not arbitrary
energy or expected-index labels. Existence is the integrality supplier's output. -/
structure IntegerOutput where
  k : ℤ
  l : ℤ
  k_eq : C.realK = (k : ℝ)
  l_eq : C.realL = (l : ℝ)
  k_integrable : ASDCharacteristicNumbers.KIntegrable S.bundle C.bulkReference
  l_integrable : ASDCharacteristicNumbers.LIntegrable S.bundle C.reducedLine C.lineReference

end CharacteristicData
end Raw
end KnotHolonomy.FullContracts20261013.ASDSetup

