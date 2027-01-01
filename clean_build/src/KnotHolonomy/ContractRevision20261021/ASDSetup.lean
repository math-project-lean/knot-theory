import KnotHolonomy.FullContracts20261013.ASDSetup
import KnotHolonomy.ContractRevision20261021.ASDWeightedGauge
import KnotHolonomy.ContractRevision20261021.ASDDomainCompletion
import KnotHolonomy.ContractRevision20261021.ASDLinearization

/-!
E21 CANDIDATE: actual Borel-coordinate carrier migration from KnotHolonomy.FullContracts20261013.ASDSetup.
All original files remain unchanged. Physical geometry, covariant derivative,
curvature, and scalar weight convention are retained. No analytic output is an
input field, and this declaration module proves no Fredholm or index theorem.
See DEFINITION_MIGRATION_E21.json for the original source hash and exact scope.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold BigOperators
namespace KnotHolonomy.ContractRevision20261021.ASDSetup
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open ASDSectors
universe u
variable {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
export KnotHolonomy.FullContracts20261013.ASDSetup (Raw)
namespace Raw
variable {nu : ℕ} {omega : ℝ} (S : Raw.{u} d nu omega)
export KnotHolonomy.FullContracts20261013.ASDSetup.Raw (GeometryConditions CharacteristicData)

/-- The actual original unweighted nonlinear admission, independent of S.weight. -/
abbrev Configuration := KnotHolonomy.ContractRevision20261021.ASDClosedGraph.OriginalConfiguration S.bundle S.adjoint S.atlas
  S.metricData.metric S.measure S.reference S.nativeAdjoint S.order
abbrev Solution := KnotHolonomy.ContractRevision20261021.ASDClosedGraph.OriginalSolution S.bundle S.adjoint S.atlas
  S.metricData.metric S.measure S.reference S.nativeAdjoint S.order
abbrev Gauge := KnotHolonomy.ContractRevision20261021.ASDWeightedGauge.Gauge S.bundle S.endGeometry S.atlas
  S.metricData.metric S.measure S.reference.val.val S.nativeEnd S.order
abbrev ModuliCoequalizer := KnotHolonomy.ContractRevision20261021.ASDWeightedGauge.OriginalModuliCoequalizer S.bundle
  S.endGeometry S.atlas S.metricData.metric S.measure S.order S.adjoint S.reference
  S.nativeAdjoint S.nativeEnd

def Equivalent (a b : Configuration S) : Prop :=
  KnotHolonomy.ContractRevision20261021.ASDWeightedGauge.Equivalent S.bundle S.endGeometry S.atlas S.metricData.metric S.measure
    S.order S.adjoint S.reference S.nativeAdjoint S.nativeEnd (fun _ => 1) a b

def Reducible (a : Configuration S) : Prop :=
  KnotHolonomy.ContractRevision20261021.ASDWeightedGauge.Reducible S.bundle S.endGeometry S.atlas S.metricData.metric S.measure
    S.order S.adjoint S.reference S.nativeAdjoint S.nativeEnd a

/-- Exact ordinary deformation-index relation on the SAME original nonlinear
configuration. The exponential phi enters only this deformation domain. -/
def IndexRelation (a : Configuration S) (i : ℤ) : Prop :=
  KnotHolonomy.ContractRevision20261021.ASDLinearization.CompletedIndexRelation S.bundle S.adjoint S.atlas S.metricData.metric
    S.measure S.reference S.nativeAdjoint S.order S.weight a i

/-- A displayed relation's generated quotient; its identification with the
original gauge-orbit moduli still requires the gauge equivalence supplier. -/
abbrev IndexStratum (i : ℤ) :=
  Quot (fun a b : {a : Solution S // IndexRelation S a.val i} => Equivalent S a.val.val b.val.val)

/-- Pointwise weak intertwining must be an equivalence, and must preserve the
original nonlinear equation. Neither assertion is made by a quotient alias. -/
structure GaugeComparisonOutput : Prop where
  equivalence : KnotHolonomy.ContractRevision20261021.ASDWeightedGauge.OrbitEquivalenceGoal S.bundle S.endGeometry S.atlas
    S.metricData.metric S.measure S.order S.adjoint S.reference S.nativeAdjoint S.nativeEnd (fun _ => 1)
  invariant : KnotHolonomy.ContractRevision20261021.ASDWeightedGauge.ASDInvariantGoal S.bundle S.endGeometry S.atlas
    S.metricData.metric S.measure S.order S.adjoint S.reference S.nativeAdjoint S.nativeEnd (fun _ => 1)

/-- Identification of one fixed core closure with the original maximal weak
Sobolev space, together with faithful physical tensor realization. This is an
analytic OUTPUT; none of it is assumed by the Raw carrier definition. -/
structure SobolevAdmissionOutput (degree order : ℕ)
    (phi : ASDGeometry.Complement S.completion → ℝ) : Prop where
  completion : KnotHolonomy.ContractRevision20261021.ASDDomains.CompletionIdentificationGoal S.bundle S.adjoint S.atlas
    S.metricData.metric S.measure S.reference.val.val S.nativeAdjoint degree order
  maximal : KnotHolonomy.ContractRevision20261021.ASDDomains.MaximalWeakIdentificationGoal S.bundle S.adjoint S.atlas
    S.metricData.metric S.measure S.reference.val.val S.nativeAdjoint degree order
  faithful : KnotHolonomy.ContractRevision20261021.ASDDomains.ZeroJetFaithfulGoal S.bundle S.adjoint S.atlas
    S.metricData.metric S.measure S.reference.val.val S.nativeAdjoint degree order
  physical : KnotHolonomy.ContractRevision20261021.ASDDomains.RealizationGoal S.bundle S.adjoint S.atlas
    S.metricData.metric S.measure S.reference.val.val S.nativeAdjoint degree order phi

/-- Exact original DOMAIN AND GAUGE supplier. This deliberately imposes no
standalone unperturbed-curvature global L2 condition at perturbed critical ends.
Nonlinear configuration/equation carrier orders use phi=1, whereas only the
deformation spaces use S.weight. Every field is an analytic theorem OUTPUT. -/
structure OriginalDomainGaugeAdmissionOutput : Prop where
  configuration : SobolevAdmissionOutput S 1 (S.order-1) (fun _ => 1)
  equation : SobolevAdmissionOutput S 2 (S.order-2) (fun _ => 1)
  deformation : SobolevAdmissionOutput S 1 S.order S.weight
  scalarTarget : SobolevAdmissionOutput S 0 (S.order-1) S.weight
  selfDualTarget : SobolevAdmissionOutput S 2 (S.order-1) S.weight
  gauge_maximal : KnotHolonomy.ContractRevision20261021.ASDWeightedGauge.OriginalWeakDomainAgreementGoal S.bundle S.endGeometry
    S.atlas S.metricData.metric S.measure S.reference.val.val S.nativeEnd S.order
  gauge_faithful : KnotHolonomy.ContractRevision20261021.ASDWeightedGauge.GaugeJetFaithfulGoal S.bundle S.endGeometry
    S.atlas S.metricData.metric S.measure S.reference.val.val S.nativeEnd S.order
  gauge_group : KnotHolonomy.ContractRevision20261021.ASDWeightedGauge.GroupAdmissionGoal S.bundle S.endGeometry
    S.atlas S.metricData.metric S.measure S.reference.val.val S.nativeEnd S.order
  gauge_action : KnotHolonomy.ContractRevision20261021.ASDWeightedGauge.OriginalActionGoal S.bundle S.endGeometry S.atlas
    S.metricData.metric S.measure S.order S.adjoint S.reference S.nativeAdjoint S.nativeEnd
  original_orbits : KnotHolonomy.ContractRevision20261021.ASDWeightedGauge.OrbitEquivalenceGoal S.bundle S.endGeometry S.atlas
    S.metricData.metric S.measure S.order S.adjoint S.reference S.nativeAdjoint S.nativeEnd (fun _ => 1)

def BoundaryIsFlat : Prop :=
  ∀ side : Bool, KnotHolonomy.ProofContracts20261013.ModuliSmoothComplement.IsFlat (S.boundary side)

/-- The unperturbed F+ extension is required ONLY with literal flat ends.
This output must not be used for general perturbed critical ends whose raw F+
stationary tail is nonzero. Those use the combined perturbed graph instead. -/
structure UnperturbedPDEAdmissionOutput : Prop where
  flat_ends : BoundaryIsFlat S
  extension : KnotHolonomy.ContractRevision20261021.ASDClosedGraph.WellPosedExtensionGoal S.bundle S.adjoint S.atlas
    S.metricData.metric S.measure S.reference S.nativeAdjoint S.order (fun _ => 1)
  weakPDE : KnotHolonomy.ContractRevision20261021.ASDClosedGraph.OriginalPDEAgreementGoal S.bundle S.adjoint S.atlas
    S.metricData.metric S.measure S.reference S.nativeAdjoint S.order (fun _ => 1)
  invariant : KnotHolonomy.ContractRevision20261021.ASDWeightedGauge.ASDInvariantGoal S.bundle S.endGeometry S.atlas
    S.metricData.metric S.measure S.order S.adjoint S.reference S.nativeAdjoint S.nativeEnd (fun _ => 1)

/-- Combined UNPERTURBED admission only. Perturbed count receivers consume
OriginalDomainGaugeAdmissionOutput plus their own combined PDE outputs. -/
structure OriginalAdmissionOutput : Prop where
  domain_gauge : OriginalDomainGaugeAdmissionOutput S
  unperturbed : UnperturbedPDEAdmissionOutput S

/-- The reducer predicate must be proved from the actual endpoint stabilizers.
The spectral-gap/Fredholm admissibility of delta is a separate analytic output. -/
def EndWeightConditions (reducibleEnds : Bool → Prop) : Prop :=
  KnotHolonomy.ContractRevision20261021.ASDDomains.OriginalEndRescalingCondition S.bundle S.atlas reducibleEnds S.delta S.weight


#print axioms KnotHolonomy.ContractRevision20261021.ASDSetup.Raw.Configuration
#print axioms KnotHolonomy.ContractRevision20261021.ASDSetup.Raw.Solution
#print axioms KnotHolonomy.ContractRevision20261021.ASDSetup.Raw.IndexRelation
#print axioms KnotHolonomy.ContractRevision20261021.ASDSetup.Raw.OriginalAdmissionOutput
end Raw
end KnotHolonomy.ContractRevision20261021.ASDSetup
