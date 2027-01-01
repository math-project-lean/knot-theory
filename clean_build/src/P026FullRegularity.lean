import P026FullOriginalRead
noncomputable section
set_option autoImplicit false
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


namespace P026FullRegularity
open Geometry.GG02.NormalizedFamily809 Geometry.GG02.FieldTransport809
open P026FullOriginalRead

/-- Literal regularity in the original coarse carrier, shared by all four
unchanged normalized chart kinds. -/
def Regular (hn : 0 < n) (β : ℝ) (i : Normalized809Index x d n S) (u : E4) : Prop :=
  (normalized809Family x d n S hn β i).projection u ∉ actualTwoCapDivisor x d S.completion

/-- Exactly the two original chart kinds, retained or ordinary. -/
def Noncap (i : Normalized809Index x d n S) : Prop :=
  ∃ j : P026NoncapBundle.Index x d n S, i = .inr (.inr j)

theorem cap_cases (i : Normalized809Index x d n S) (hi : ¬ Noncap x d n S i) :
    (∃ a : actual962FullPiece x d n, i = .inl a) ∨
      (∃ a : incomingCapBall, i = .inr (.inl a)) := by
  rcases i with a | a | i
  · exact Or.inl ⟨a,rfl⟩
  · exact Or.inr ⟨a,rfl⟩
  · exact (hi ⟨i,rfl⟩).elim

theorem closure_regular (hn : 0 < n) (β : ℝ) (i : Normalized809Index x d n S)
    (U : Set E4) (oU : IsOpen U)
    (subU : U ⊆ (normalized809Family x d n S hn β i).domain) :
    U ⊆ closure (U ∩ {u | Regular x d n S hn β i u}) := by
  let C := normalized809Family x d n S hn β i
  have hd := normalized809_all_regular_dense x d n S hn β i
  intro z hz
  rw [mem_closure_iff]
  intro O oO hzO
  let V : Set C.domain := Subtype.val ⁻¹' (O ∩ U)
  have oV : IsOpen V := (oO.inter oU).preimage continuous_subtype_val
  have neV : V.Nonempty := ⟨⟨z,subU hz⟩,hzO,hz⟩
  obtain ⟨v,hv,hreg⟩ := hd.inter_open_nonempty V oV neV
  exact ⟨v.val,hv.1,hv.2,hreg⟩

theorem regular_target {hn : 0 < n} {β : ℝ} {i j : Normalized809Index x d n S}
    (A : P026FullBundle.Arrow x d n S hn β i j)
    (u : E4) (hu : u ∈ A.base.source) (hr : Regular x d n S hn β i u) :
    Regular x d n S hn β j (A.base u) := by
  unfold Regular at *
  rwa [A.projection u hu]

theorem noncap_regular (hn : 0 < n) (β : ℝ) (j : P026NoncapBundle.Index x d n S)
    (u : E4) (hu : u ∈ (P026NoncapBundle.chart x d n S hn β j).domain)
    (hr : Regular x d n S hn β (.inr (.inr j)) u) :
    u ∈ P026NoncapBundle.regularSet x d n S j := by
  rcases j with ⟨p,a⟩ | ⟨p,a⟩
  · intro hzero
    apply hr
    exact (retained996_axis x d n S hn β p a u hu).mpr
      ((GG13.normalProjection_eq_zero_iff _).mp hzero)
  · trivial

theorem noncap_lift (hn : 0 < n) (β : ℝ) (i : Normalized809Index x d n S)
    (hi : Noncap x d n S i) (u : E4)
    (hu : u ∈ (normalized809Family x d n S hn β i).domain)
    (hr : Regular x d n S hn β i u) :
    ∃ q, OriginalLift x d n S ((normalized809Family x d n S hn β i).projection u) q := by
  obtain ⟨j,rfl⟩ := hi
  exact P026FullOriginalRead.noncap_lift x d n S hn β j u hu
    (noncap_regular x d n S hn β j u hu hr)

theorem lift_of_noncap_target {hn : 0 < n} {β : ℝ} {i j : Normalized809Index x d n S}
    (A : P026FullBundle.Arrow x d n S hn β i j) (hj : Noncap x d n S j)
    (u : E4) (hu : u ∈ A.base.source) (hr : Regular x d n S hn β i u) :
    ∃ q, OriginalLift x d n S ((normalized809Family x d n S hn β i).projection u) q := by
  have h := noncap_lift x d n S hn β j hj (A.base u) (A.target (A.base.map_source hu))
    (regular_target x d n S A u hu hr)
  rwa [A.projection u hu] at h

theorem lift_target {hn : 0 < n} {β : ℝ} {i j : Normalized809Index x d n S}
    (A : P026FullBundle.Arrow x d n S hn β i j)
    (u : E4) (hu : u ∈ A.base.source)
    (hr : ∃ q, OriginalLift x d n S ((normalized809Family x d n S hn β i).projection u) q) :
    ∃ q, OriginalLift x d n S ((normalized809Family x d n S hn β j).projection (A.base u)) q := by
  rwa [A.projection u hu]

#print axioms closure_regular
#print axioms noncap_lift
end P026FullRegularity
end KnotHolonomy.ContractRevision20261117.SourceForward0306
