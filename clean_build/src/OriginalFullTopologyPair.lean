import OriginalPhysicalImageTopology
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
open SourceCapBranchedTopology
open SourceCapBranchedCarrier SourceCapFullDiskTransition SourceCapFilledChartedSpace SourceCapFilledSmoothManifold
open SourceCapFilledCompact SourceCapFilledHausdorff
open SourceCapFilledDeckSmooth SourceCapFilledDeckPeriod SourceCapMetricBoundaryCoverage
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

universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n (x.omega : ℝ))
local instance : MeasurableSpace (capAttachmentBall x d) := borel _
local instance : BorelSpace (capAttachmentBall x d) := ⟨rfl⟩
local instance : MeasurableSpace (CapFilledCarrier x d n) := borel _
local instance : BorelSpace (CapFilledCarrier x d n) := ⟨rfl⟩

theorem physicalTopologyEq {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [T : TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] [CompactSpace M] [T2Space M]
    (G : ∀ p : M,TangentSpace I p →L[ℝ] TangentSpace I p →L[ℝ] ℝ)
    (pos : ∀ p v,v≠0 → 0<G p v v)
    (cg : Continuous (fun z : TangentBundle I M=>G z.proj z.2 z.2)) :
    (compactPhysicalEMetric I G pos cg).toPseudoEMetricSpace.toUniformSpace.toTopologicalSpace=T := by
  apply image_metric_topology_eq_original (id : M→M) ?_ (ambientIntrinsic I G univ) _
    (fun _ _ => le_rfl) _ (originalOpen_isPhysicalEMetricOpen I G pos cg)
  · exact IsQuotientMap.id
  · intro p ε he
    obtain ⟨U,hU,hp,h⟩ := boundaryPhysicalSmallDiameter I G cg p ε he
    exact ⟨U,hU,hp,h p hp⟩

theorem exact013PhysicalTopologyPair (hS : S.GeometryConditions) (hn : 0<n) (k : Circle) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := capFilledChartedSpace x d n hn
    letI := capFilledIsManifold x d n hn
    ∃ (g : ∀ _z : CapFilledCarrier x d n,E4 →L[ℝ] E4 →L[ℝ] ℝ)
      (sigma : Measure (CapFilledCarrier x d n)) (nu : Measure ClosedBall4)
      (W : TopologicalSpace.Opens (CapFilledCarrier x d n)) (V : TopologicalSpace.Opens ClosedBall4)
      (gamma : ℝ) (gX : SmoothMetric (n:=4) (ActualTwoCapComplement x d S.completion))
      (mu : Measure (ActualTwoCapAttachment x d S.completion)),
      ActualOutgoingPhysicalTuple x d n S hn k g sigma nu W V ∧
      0<gamma ∧ gamma<capAttachmentWidth x d ∧ gamma ≤ incomingMetricUniformWidth x d ∧
      ActualSameCapMetricRestrictions x d n S hn g gamma gX ∧
      mu = actualDirectPhysicalMeasure x d S gamma nu (incomingActualPhysicalMeasure x d S hn) ∧
      IsFiniteMeasure mu ∧
      (∀ E : Set ClosedBall4, MeasurableSet E →
        (n : ℝ≥0∞) * nu E = sigma (capBranchedProjection x d n ⁻¹' E)) ∧
      (∀ A : Set (ActualTwoCapAttachment x d S.completion), MeasurableSet A →
        (n : ℝ≥0∞) * (mu.restrict (actualMeasureOutgoing x d S.completion)) A =
          sigma ((capBranchedProjection x d n) ⁻¹' (outgoingAttachmentClosedPoint x d ''
            ((leftInclusion (actualTwoCapOverlap x d S.completion) ∘ Sum.inl) ⁻¹' A))) ∧
        ((mu.restrict (actualMeasureOutgoing x d S.completion)) A = 0 ↔
          sigma ((capBranchedProjection x d n) ⁻¹' (outgoingAttachmentClosedPoint x d ''
            ((leftInclusion (actualTwoCapOverlap x d S.completion) ∘ Sum.inl) ⁻¹' A))) = 0)) ∧
      mu.restrict (actualMeasureOutgoing x d S.completion) = actualOutgoingMeasureOnX x d S.completion nu ∧
      mu.restrict (actualMeasureIncoming x d S.completion) = actualIncomingMeasureOnX x d S.completion (incomingActualPhysicalMeasure x d S hn) ∧
      mu.restrict (range (retainedOriginalInclusion x d S.completion gamma)) = actualRetainedOriginalMeasureOnX x d S gamma ∧
      (∀ (_cA : outgoingComplementOpen x d) (_rA : retainedOriginalComplementOpen x d S.completion gamma)
        (Q : Set (ActualTwoCapComplement x d S.completion)),
        Q ⊆ range (outgoingComplementInclusion x d S.completion) ∩ range (retainedOriginalComplementInclusion x d S.completion gamma) →
        let C := overlapPieceCosts (outgoingComplementInclusion x d S.completion) (actualOutgoingMetricTensor x d n hn g) Q
        let R := overlapPieceCosts (retainedOriginalComplementInclusion x d S.completion gamma) (actualRetainedMetricTensor x d n S gamma) Q
        let X := overlapPieceCosts id gX.tensor Q
        C=X ∧ R=X ∧ ∀ a b,overlapLengthInf (C a b)=overlapLengthInf (R a b)) ∧
      (∀ (_cA : incomingComplementOpen) (_rA : retainedOriginalComplementOpen x d S.completion gamma)
        (Q : Set (ActualTwoCapComplement x d S.completion)),
        Q ⊆ range (incomingComplementInclusion x d S.completion) ∩ range (retainedOriginalComplementInclusion x d S.completion gamma) →
        let C := overlapPieceCosts (incomingComplementInclusion x d S.completion) (incomingDownstairsTensor x d S hn) Q
        let R := overlapPieceCosts (retainedOriginalComplementInclusion x d S.completion gamma) (actualRetainedMetricTensor x d n S gamma) Q
        let X := overlapPieceCosts id gX.tensor Q
        C=X ∧ R=X ∧ ∀ a b,overlapLengthInf (C a b)=overlapLengthInf (R a b)) ∧
      (∀ (p : CapFilledCarrier x d n) (U : Set (CapFilledCarrier x d n)), IsOpen U → p∈U →
        ∃ O : Set (CapFilledCarrier x d n), IsOpen O ∧ p∈O ∧ O⊆U ∧ ∃ eps : ℝ, 0<eps ∧ ∀ a∈O,∀ b,
        let X := ambientIntrinsic (𝓡∂ 4) g univ a b
        let Y := ambientIntrinsic (𝓡∂ 4) g U a b
        min X (ENNReal.ofReal eps)=min Y (ENNReal.ofReal eps) ∧ (X<ENNReal.ofReal eps → X=Y)) ∧
      (∀ (U : Set (CapFilledCarrier x d n)), MapsTo (capFilledPositiveDeck x d n) U U →
        ∀ a b, (∀ l, ambientPathLength (𝓡∂ 4) g U (capFilledPositiveDeck x d n a) (capFilledPositiveDeck x d n b) l ↔
          ambientPathLength (𝓡∂ 4) g U a b l) ∧
          ambientIntrinsic (𝓡∂ 4) g U (capFilledPositiveDeck x d n a) (capFilledPositiveDeck x d n b) =
            ambientIntrinsic (𝓡∂ 4) g U a b) ∧
      (let ρ := ambientIntrinsic (𝓡∂ 4) g univ
       let δ := finiteDeckDistance n (capFilledPositiveDeck x d n) ρ
       (∀ a b, δ a b=0 ↔ ∃ j : Fin n,a=(capFilledPositiveDeck x d n)^[j.val] b) ∧
       (∀ a b, δ a b=δ b a) ∧
       (∀ a b c, δ a c ≤ δ a b+δ b c) ∧
       (∀ a b, δ a b=0 ↔ capBranchedProjection x d n a=capBranchedProjection x d n b) ∧
       (let f := capBranchedProjection x d n
        ∃ D : EMetricSpace ClosedBall4, (∀ a b, D.edist (f a) (f b)=δ a b) ∧
          (∀ a r, f '' {b | ρ a b < r} = {y | D.edist (f a) y < r} ∧
                  f '' {b | ρ a b ≤ r} = {y | D.edist (f a) y ≤ r}) ∧
          (∀ U : Set ClosedBall4, IsOpen U →
            @IsOpen ClosedBall4 D.toPseudoEMetricSpace.toUniformSpace.toTopologicalSpace U) ∧
          D.toPseudoEMetricSpace.toUniformSpace.toTopologicalSpace =
              (inferInstance : TopologicalSpace ClosedBall4) ∧
          (∀ p : CapFilledCarrier x d n, ∀ ε:ℝ,0<ε → ∃ U : Set (CapFilledCarrier x d n),
           IsOpen U ∧ p∈U ∧ ∀ a∈U,∀ b∈U,ρ a b<ENNReal.ofReal ε) ∧
          (∃ A : EMetricSpace (CapFilledCarrier x d n), (∀ a b,A.edist a b=ρ a b) ∧
            A.toPseudoEMetricSpace.toUniformSpace.toTopologicalSpace=(inferInstance : TopologicalSpace (CapFilledCarrier x d n))))) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := capFilledChartedSpace x d n hn
  letI := capFilledIsManifold x d n hn
  obtain ⟨g,sigma,nu,W,V,gamma,gX,mu,phys,hg,hwidth,hb,res,meas,fin,proj,mass,hout,hin,hret,hC,hR,cutoff,deck,orbit⟩ :=
    exact013DownstairsPhysicalTopology x d n S hS hn k
  obtain ⟨D,pull,balls,prior,topD,small⟩ := orbit.2.2.2.2
  refine ⟨g,sigma,nu,W,V,gamma,gX,mu,phys,hg,hwidth,hb,res,meas,fin,proj,mass,hout,hin,hret,hC,hR,cutoff,deck,orbit.1,orbit.2.1,orbit.2.2.1,orbit.2.2.2.1,D,pull,balls,prior,topD,small,?_⟩
  letI : CompactSpace (CapFilledCarrier x d n) := capFilled_compactSpace x d n hn
  letI : T2Space (CapFilledCarrier x d n) := capFilled_t2Space x d n
  exact ⟨compactPhysicalEMetric (𝓡∂ 4) g phys.2.1 phys.2.2.1.continuous,
    fun _ _=>rfl,physicalTopologyEq (𝓡∂ 4) g phys.2.1 phys.2.2.1.continuous⟩
#print axioms exact013PhysicalTopologyPair
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
