import OriginalIncomingWindowRegularApproach
import OriginalOutgoingAxisJointAttachedZero
import OriginalR013JointCapPhysicalSeams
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
theorem exact013IncomingFilledSeamDownstairsDiameter (hS : S.GeometryConditions) (hn : 0<n) (k : Circle) :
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
      ∀ (beta:ℝ) (y:incomingCapBall),y∈historicalIncomingParameterWindow x d beta gamma →
        ∀ eps:ℝ,0<eps → ∃ C:Set incomingCapBall,IsOpen C ∧ y∈C ∧
        ∀ u v:incomingComplementOpen,u.val∈C → v.val∈C →
          ambientIntrinsic (𝓡 4) gX.tensor univ (incomingComplementInclusion x d S.completion u)
            (incomingComplementInclusion x d S.completion v)<ENNReal.ofReal eps := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := capFilledChartedSpace x d n hn
  letI := capFilledIsManifold x d n hn
  obtain ⟨g,sigma,nu,W,V,gamma,gX,mu,phys,hg,hw,hb,res,meas,fin,ih⟩:=
    exact013IncomingRetainedDistanceEqualsFilledOrbit x d n S hS hn k
  refine ⟨g,sigma,nu,W,V,gamma,gX,mu,phys,hg,hw,hb,res,meas,fin,?_⟩
  intro beta y hy eps he
  let P:=incomingNativeBallMap n
  let G:=incomingGlobalTensor x d S hn
  let D:=incomingMetricDeck n 1
  let O:=historicalIncomingParameterWindow x d beta gamma
  let iC:=incomingComplementInclusion x d S.completion
  let Q:=iC '' (Subtype.val ⁻¹' O)
  let : LocallyCompactSpace incomingCapBall:=incomingCapBall.isOpen.locallyCompactSpace
  obtain ⟨p,rfl⟩:=incomingNativeBallMap_surjective n hn y
  have oo:IsOpen O:=historicalIncomingParameterWindow_open x d beta gamma
  have pos:=incomingGlobalTensor_positive x d S hn
  have cg:=(incomingGlobalTensor_quadratic_smooth x d S hS hn).continuous
  obtain ⟨K,ok,pk,subK,loc⟩:=physicalFiniteOrbit_localEqualsUnrestricted (𝓡 4) G pos cg n hn D p (P ⁻¹' O) (oo.preimage P.continuous) hy
  obtain ⟨L,ol,pl,sm⟩:=boundaryPhysicalSmallDiameter (𝓡 4) G cg p eps he
  refine ⟨P '' (K∩L),actualIncomingFullProjection_openMap n hn _ (ok.inter ol),⟨p,⟨pk,pl⟩,rfl⟩,?_⟩
  rintro u v ⟨a,ha,ea⟩ ⟨b,hb',eb⟩
  obtain ⟨ar,ear,eu⟩:=originalIncomingLiftOfExactProjection n a u ea
  obtain ⟨br,ebr,ev⟩:=originalIncomingLiftOfExactProjection n b v eb
  have arO:incomingNativeBallMap n ar.val∈O:=ear ▸ subK ha.1
  have brO:incomingNativeBallMap n br.val∈O:=ebr ▸ subK hb'.1
  obtain ⟨_,eq⟩:=ih O oo ar br arO brO (historicalIncomingParameterWindow_overlap x d S.completion beta gamma).2
  rw [eu,ev] at eq
  have mono:ambientIntrinsic (𝓡 4) gX.tensor univ (iC u) (iC v)≤ambientIntrinsic (𝓡 4) gX.tensor Q (iC u) (iC v):=by
    apply le_iInf
    intro z
    exact iInf_le (fun j:{l:ℝ // ambientPathLength (𝓡 4) gX.tensor univ (iC u) (iC v) l}=>ENNReal.ofReal j.val)
      ⟨z.val,ambientPathLength_mono (𝓡 4) (subset_univ Q) z.property⟩
  have le0:finiteDeckDistance n D (ambientIntrinsic (𝓡 4) G univ) a b≤ambientIntrinsic (𝓡 4) G univ a b:=by
    simpa only [finiteDeckDistance,Function.iterate_zero_apply] using
      (iInf_le (fun j:Fin n=>ambientIntrinsic (𝓡 4) G univ a (D^[j.val] b)) ⟨0,hn⟩)
  rw [ear,ebr] at eq
  exact (((mono.trans_eq eq).trans_eq (loc a ha.1 b hb'.1)).trans le0).trans_lt (sm a ha.2 b hb'.2)
#print axioms exact013IncomingFilledSeamDownstairsDiameter
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
