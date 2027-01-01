import OriginalPuncturedWindowFibre
noncomputable section
set_option autoImplicit false
set_option linter.style.haveILetI false
open Set Function Filter Topology MeasureTheory Manifold Bundle
open scoped Topology ENNReal Manifold ContDiff

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
open KnotHolonomy.ContractRevision20261111.SourceActualTwoCapMetricMeasure013
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects
open KnotHolonomy.Geometry.SeifertRadialPushIn (ClosedBall4)
open KnotHolonomy.ContractRevision20261109
open SourceEndpointContracts SourceOpenCollarGluing
open SourceCapBranchedCarrier SourceCapFullDiskTransition SourceCapFilledChartedSpace SourceCapFilledSmoothManifold
open SourceCapFilledDeckSmooth SourceCapMetricBoundaryCoverage
open SourceFiniteCoverQuotientMeasure SourceCornerChartMeasure SourceCapMatchedCollarMetric
open SourceActualCapQuotientNeighborhood
open KnotHolonomy.ContractRevision20261110
open SourceActualCapAttachment SourceActualIncomingUnknotCollar001
open SourceActualTwoCapGluing001 SourceActualTwoCapShrunkCover SourceActualTwoCapComplement
open SourceActualTwoCapMeasurePartition SourceActualIncomingMetricWindows001
open SourceActualIncomingPhysicalMeasure001 SourceActualIncomingMetricDescent001
open SourceActualTwoCapMetricPieces001 SourceActualCapOrdinaryMetric001
open SourceActualTwoCapMetricRefinement002
open KnotHolonomy.ContractRevision20261111
open SourceActualTwoCapMeasureTransport001 SourceActualOutgoingMeasureSeam004
open SourceActualIncomingMeasureSeam005 SourceActualTwoCapDirectFiniteMeasure001
open SourceActualTwoCapActualPhysicalMeasure006

open SourceActualIncomingBallNative001 SourceActualIncomingMetricDeck001 SourceActualIncomingGlobalMetric001
open SourceActualIncomingNativeCapGauge001 SourceActualIncomingNativeDeckIsotropy001
open SourceActualIncomingNativeCapDescent001 SourceActualTwoCapPieceDiffeomorph001
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n (x.omega : ℝ))
local instance : MeasurableSpace (CapFilledCarrier x d n) := borel _
local instance : BorelSpace (CapFilledCarrier x d n) := ⟨rfl⟩

open SourceCapFilledCompact SourceCapFilledHausdorff SourceCapBranchedTopology SourceActualCapEvenlyCovered
open KnotHolonomy.ContractRevision20261110.SourceActualCapProjectionMetric001
open UniformSpace
local instance (G:Completion.Geometry d.disk) : TopologicalSpace (ActualTwoCapAttachment x d G) := originalNativeFilledAttachmentTopology x d G
local instance : MeasurableSpace (ActualTwoCapComplement x d S.completion) :=
  inferInstanceAs (MeasurableSpace ↥(actualTwoCapComplementOpen x d S.completion))
local instance : BorelSpace (ActualTwoCapComplement x d S.completion) :=
  inferInstanceAs (BorelSpace ↥(actualTwoCapComplementOpen x d S.completion))
open SourceActualTwoCapDivisor001

open SourceActualSeifertCap SourceCapPuncturedProjection
open SourceCapFilledDeckPeriod
theorem originalAnyOutgoingQuotientMetric (hn:0<n) (k:Circle)
    (g:∀ _z:CapFilledCarrier x d n,E4→L[ℝ] E4→L[ℝ] ℝ) (sigma:Measure (CapFilledCarrier x d n))
    (nu:Measure ClosedBall4) (W:TopologicalSpace.Opens (CapFilledCarrier x d n)) (V:TopologicalSpace.Opens ClosedBall4)
    (phys:ActualOutgoingPhysicalTuple x d n S hn k g sigma nu W V):
  letI:=capFilledChartedSpace x d n hn
  letI:=capFilledIsManifold x d n hn
  ∃ M:MetricSpace ClosedBall4, M.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace=(inferInstance:TopologicalSpace ClosedBall4) ∧
    (∀ a b,M.toEMetricSpace.edist (capBranchedProjection x d n a) (capBranchedProjection x d n b)=
      finiteDeckDistance n (capFilledPositiveDeck x d n) (ambientIntrinsic (𝓡∂ 4) g univ) a b) ∧
    ∀ u v:outgoingComplementOpen x d, M.toEMetricSpace.edist (actualOutgoingClosedBallPoint x d u) (actualOutgoingClosedBallPoint x d v)=
      ambientIntrinsic (𝓡∂ 4) (capDownstairsMetric x d n hn g) (capPuncturedBallOpen x d) (actualOutgoingClosedBallPoint x d u) (actualOutgoingClosedBallPoint x d v):=by
  letI:=capFilledChartedSpace x d n hn
  letI:=capFilledIsManifold x d n hn
  letI : CompactSpace (CapFilledCarrier x d n):=capFilled_compactSpace x d n hn
  letI : T2Space (CapFilledCarrier x d n):=capFilled_t2Space x d n
  let f:=capBranchedProjection x d n
  let T:=capFilledPositiveDeck x d n
  let ρ:=ambientIntrinsic (𝓡∂ 4) g univ
  let δ:=finiteDeckDistance n T ρ
  have inv : ∀ m a b,ρ (T^[m] a) (T^[m] b)=ρ a b:=fun m a b=>
    ambientIntrinsic_periodic_deck_iterate (𝓡∂ 4) g T
      (capFilledPositiveDeck_smooth x d n hn) phys.2.2.2.1 n hn
      (capFilledPositiveDeck_iterate_period x d n) univ (mapsTo_univ _ _) m a b
  have hz:∀ a b,δ a b=0 ↔ f a=f b:=fun a b=>(finiteDeckDistance_zero_iff n hn T ρ
    (compactPhysicalIntrinsic_eq_zero_iff (𝓡∂ 4) g phys.2.1 phys.2.2.1.continuous) a b).trans
    (originalFullCapProjection_fiber_iff_orbit x d n hn a b).symm
  have sy:=finiteDeckDistance_symm n hn T (capFilledPositiveDeck_iterate_period x d n) ρ (ambientIntrinsic_symm (𝓡∂ 4) g univ) inv
  have tr:=finiteDeckDistance_triangle n hn T (capFilledPositiveDeck_iterate_period x d n) ρ (ambientIntrinsic_triangle (𝓡∂ 4) g univ) inv
  have hf:Surjective f:=SourceCapProjectionMatchingNeighborhood.capBranchedProjection_surjective x d n
  let D:=metricOnFiberImage f hf δ hz sy tr
  have pull:∀a b,D.edist (f a) (f b)=δ a b:=metricOnFiberImage_pullback f hf δ hz sy tr
  have balls:=attainedOrbit_projected_balls f hf n hn T ρ (fun j b=>originalFullCapProjection_iterate x d n b j) D pull
  obtain ⟨_,A,hA,topA,_⟩:=originalFullCap_physicalMetricFinite x d n hn g phys.2.1 phys.2.2.1.continuous
  have topD:=projectedBalls_topology_eq f (originalCapProjection_isQuotientMap x d n hn) (originalOutgoingProjection_openMap x d n hn)
    A.toEMetricSpace D topA (by intro a r; simpa only [hA] using (balls a r).1)
  obtain ⟨M,hM,ht,_⟩:=originalClosedBall_metric_realization D topD
  refine ⟨M,ht,fun a b=>by rw[hM];exact pull a b,?_⟩
  intro u v
  obtain ⟨a,ea⟩:=hf (actualOutgoingClosedBallPoint x d u)
  obtain ⟨b,eb⟩:=hf (actualOutgoingClosedBallPoint x d v)
  have aoff:a∉range (capBranchInclusion x d n):=by apply mt (capBranchedProjection_divisor_iff x d n a).mpr;change (f a).val∉_;rw [ea];exact u.property
  have boff:b∉range (capBranchInclusion x d n):=by apply mt (capBranchedProjection_divisor_iff x d n b).mpr;change (f b).val∉_;rw [eb];exact v.property
  have absEq:=Outgoing717.original_outgoing_global_filled_finite_distance x d n hn g phys.2.1
    (exactR013OutgoingDeck_readback x d n S hn k g sigma nu W V phys) univ isOpen_univ a b aoff boff phys.2.2.1
  simp only [univ_inter,preimage_univ] at absEq
  rw [←ea,←eb,hM,pull]
  exact absEq.symm
#print axioms originalAnyOutgoingQuotientMetric
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
