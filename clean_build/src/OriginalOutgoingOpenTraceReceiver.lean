import OriginalIncomingTraceOpenReceiver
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
def OutgoingOpenTrace (A:EMetricSpace (ActualTwoCapComplement x d S.completion)) (O:Set (capAttachmentBall x d)):Prop:=
  letI:=A
  ∃ T:O→Completion (ActualTwoCapComplement x d S.completion),
    IsOpenEmbedding T ∧
    (∀ a:(outgoingComplementOpen x d),∀h:a.val∈O,T ⟨a.val,h⟩=(outgoingComplementInclusion x d S.completion a:Completion _)) ∧
    ∀ y:O,Tendsto (fun a:ActualTwoCapComplement x d S.completion=>(a:Completion _))
      (comap Subtype.val (𝓝 (originalFilledOutgoingAttachmentPoint x d S.completion y.val))) (𝓝 (T y))

def OutgoingCompactNeighborhoodSensors :
  letI:=S.completion.ambientCharts
  letI:=S.completion.ambientManifold
  SmoothMetric (n:=4) (ActualTwoCapComplement x d S.completion) → Prop :=
  letI:=S.completion.ambientCharts
  letI:=S.completion.ambientManifold
  fun gX=>∀ y:(capAttachmentBall x d),∀U:Set (capAttachmentBall x d),IsOpen U → y∈U →
      ∃ (H:ActualTwoCapAttachment x d S.completion→ℝ) (K:ℝ) (C:Set (capAttachmentBall x d)),
       Continuous H ∧ 0<K ∧ IsCompact C ∧ C⊆U ∧ H (originalFilledOutgoingAttachmentPoint x d S.completion y)=0 ∧
       (∀ z∉originalFilledOutgoingAttachmentPoint x d S.completion '' C,H z=1) ∧
       (∀ z∉originalFilledOutgoingAttachmentPoint x d S.completion '' U,H z=1) ∧
       ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ (fun z:ActualTwoCapComplement x d S.completion=>H z.val) ∧
       ∀ z v,(abs (α:=ℝ) (mfderiv (𝓡 4) 𝓘(ℝ,ℝ) (fun z:ActualTwoCapComplement x d S.completion=>H z.val) z v))
         ≤K*Real.sqrt (gX.tensor z v v)
theorem originalOutgoingTrace_openEmbedding (hS:S.GeometryConditions) (hn:0<n) (k:Circle) :
    letI:=S.completion.ambientCharts
    letI:=S.completion.ambientManifold
    ∀ (gX:SmoothMetric (n:=4) (ActualTwoCapComplement x d S.completion))
      (_supplier:OutgoingCompactNeighborhoodSensors x d n S gX)
      (A:EMetricSpace (ActualTwoCapComplement x d S.completion))
      (_hm:∀a b,A.edist a b=ambientIntrinsic (𝓡 4) gX.tensor univ a b)
      (O:Set (capAttachmentBall x d)) (_oO:IsOpen O),
      LiteralPhysicalCompletionReadback A (Subtype.val : outgoingComplementOpen x d→capAttachmentBall x d) (outgoingComplementInclusion x d S.completion)
        Subtype.val (originalFilledOutgoingAttachmentPoint x d S.completion) O → OutgoingOpenTrace x d n S A O := by
  letI:=S.completion.ambientCharts
  letI:=S.completion.ambientManifold
  intro gX supplier A hm O oO tr
  letI:=A
  obtain ⟨T,ct,ag,pt⟩:=tr
  have sep:∀ y:O,∀V:Set O,IsOpen V → y∈V → ∃ φ:Completion (ActualTwoCapComplement x d S.completion)→ℝ,
      Continuous φ ∧ φ (T y)=0 ∧ ∀ z∉V,φ (T z)=1 := by
    intro y V oV yV
    obtain ⟨U,oU,uv⟩:=isOpen_induced_iff.mp oV
    obtain ⟨F,K,_,cf,hK,_,_,zero,_,out,sm,bd⟩:=supplier y.val U oU (show y∈Subtype.val ⁻¹' U from uv.symm ▸ yV)
    obtain ⟨φ,cφ,_,read⟩:=originalPhysicalScalarReadsFullTrace x d n S hS hn k gX F cf (sm.of_le (by simp)) K hK bd A hm
    refine ⟨φ,cφ,(read _ _ (pt y)).trans zero,?_⟩
    intro z nz
    apply (read _ _ (pt z)).trans
    apply out
    rintro ⟨w,wu,e⟩
    have hzw:z.val∈U:=((filledOutgoingAttachmentPoint_open x d S.completion).injective e) ▸ wu
    exact nz (uv ▸ hzw)
  have it:Injective T:=by
    intro y z eq
    by_contra ne
    obtain ⟨φ,_,zero,one⟩:=sep y ({z}ᶜ) isClosed_singleton.isOpen_compl (by simpa using ne)
    have h:=one z (by simp)
    rw [←eq,zero] at h
    exact zero_ne_one h
  have embed:=embedding_of_whole_neighborhood_sensors T ct it sep
  refine ⟨T,⟨embed,?_⟩,ag,pt⟩
  apply open_trace_range_of_compact_sensors T embed.continuous (fun r:ActualTwoCapComplement x d S.completion=>(r:Completion _)) Completion.denseRange_coe
  intro y
  obtain ⟨F,K,C,cf,hK,hC,sub,zero,out,_,sm,bd⟩:=supplier y.val O oO y.property
  obtain ⟨φ,cφ,agF,read⟩:=originalPhysicalScalarReadsFullTrace x d n S hS hn k gX F cf (sm.of_le (by simp)) K hK bd A hm
  let j:C→O:=fun c=>⟨c.val,sub c.property⟩
  let : CompactSpace C:=isCompact_iff_compactSpace.mp hC
  have cj:Continuous j:=continuous_subtype_val.subtype_mk _
  refine ⟨φ,range j,cφ,(read _ _ (pt y)).trans zero,isCompact_range cj,?_⟩
  intro r small
  have rin:r.val∈originalFilledOutgoingAttachmentPoint x d S.completion '' C:=by
    by_contra h
    rw [agF,out r.val h] at small
    exact lt_irrefl _ small
  obtain ⟨z,zc,eq⟩:=rin
  obtain ⟨a,az,ar⟩:=filledOutgoingCompletion_regularFibre x d S.completion z r eq
  refine ⟨j ⟨z,zc⟩,⟨⟨z,zc⟩,rfl⟩,?_⟩
  have h:a.val∈O:=az ▸ sub zc
  have e:(j ⟨z,zc⟩:O)=⟨a.val,h⟩:=Subtype.ext az.symm
  rw [e,ag a h,ar]
#print axioms originalOutgoingTrace_openEmbedding
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
