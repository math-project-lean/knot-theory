import P026GG28RetainedExact
import P026FoundationGG30

noncomputable section
set_option autoImplicit false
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




namespace P026RetainedFullConnection
open P026GG28RetainedGlobal P026GG28RetainedGlue P026GG28RetainedFibre
open P026GG28RetainedExact P026Connection
open Filter

theorem representative_derivative
    (p q : Completion.Surface d.disk)
    (F : OrbifoldTransition S.bundle (S.atlas.charts p) (S.atlas.charts q))
    (k : ZMod n) (ga : E4 ≃L[ℝ] E4) (z : E4)
    (hz : ga.symm z ∈ F.change.source) (v : E4) (a : AdjointModel) :
    fderiv ℝ (fun u => (representative x d n S p q F k ga u
      ).toContinuousLinearEquiv.toContinuousLinearMap) z v a =
      (S.atlas.charts q).isotropy (k.val : ℤ)
        (fderiv ℝ (fun y => (F.linear y).toContinuousLinearEquiv.toContinuousLinearMap)
          (ga.symm z) (ga.symm v) a) := by
  let rho := ((S.atlas.charts q).isotropy (k.val : ℤ)).toContinuousLinearEquiv.toContinuousLinearMap
  let f := fun y => (F.linear y).toContinuousLinearEquiv.toContinuousLinearMap
  let L : (AdjointModel →L[ℝ] AdjointModel) →L[ℝ] (AdjointModel →L[ℝ] AdjointModel) :=
    ContinuousLinearMap.compL ℝ AdjointModel AdjointModel AdjointModel rho
  have hf : DifferentiableAt ℝ f (ga.symm z) :=
    (F.linear_smooth.contDiffAt (F.change.open_source.mem_nhds hz)).differentiableAt (by simp)
  have h := L.hasFDerivAt.comp z (hf.hasFDerivAt.comp z ga.symm.hasFDerivAt)
  exact congrArg (fun D : E4 →L[ℝ] (AdjointModel →L[ℝ] AdjointModel) => D v a) h.fderiv

variable {x d n S} {hn : 0 < n} {β : ℝ} {p q : Completion.Surface d.disk}
  {bp : retained949Domain x d n S p} {bq : retained949Domain x d n S q}

theorem true_base_derivative (A : FixedArrow x d n S hn β p q bp bq)
    (F : OrbifoldTransition S.bundle (S.atlas.charts p) (S.atlas.charts q))
    (k : ZMod n) (U : Set E4) (oU : IsOpen U)
    (source : ∀ u ∈ U, A.sourceGauge.symm u ∈ F.change.source)
    (base : ∀ u ∈ U, A.targetGauge.symm (A.base u) =
      deckCoordinates n (k.val : ℤ) (F.change (A.sourceGauge.symm u)))
    (z : E4) (hz : z ∈ A.base.source) (hzU : z ∈ U) (v : E4) :
    A.targetGauge.symm (fderiv ℝ A.base z v) =
      deckCoordinateCLM n (k.val : ℤ)
        (fderiv ℝ F.change (A.sourceGauge.symm z) (A.sourceGauge.symm v)) := by
  have hA := (A.smooth.contDiffAt (A.base.open_source.mem_nhds hz)).differentiableAt (by simp)
  have hF := (F.smooth.contDiffAt (F.change.open_source.mem_nhds (source z hzU))).differentiableAt (by simp)
  have left := A.targetGauge.symm.hasFDerivAt.comp z hA.hasFDerivAt
  have right := (deckCoordinateCLM n (k.val : ℤ)).hasFDerivAt.comp z
    (hF.hasFDerivAt.comp z A.sourceGauge.symm.hasFDerivAt)
  have eqnear : (fun u => A.targetGauge.symm (A.base u)) =ᶠ[𝓝 z]
      (fun u => deckCoordinates n (k.val : ℤ) (F.change (A.sourceGauge.symm u))) := by
    filter_upwards [oU.mem_nhds hzU] with u hu
    exact base u hu
  have he := eqnear.fderiv_eq (𝕜 := ℝ)
  have hc := left.fderiv.symm.trans (he.trans right.fderiv)
  exact congrArg (fun D : E4 →L[ℝ] E4 => D v) hc

/-- Full actual retained connection law on EVERY original normalized arrow,
including its entire axis, using the true derivative of that SAME arrow. -/
theorem coefficients_transition (hS : S.GeometryConditions)
    (A : FixedArrow x d n S hn β p q bp bq)
    (z : E4) (hz : z ∈ A.base.source) (v : E4) (a : AdjointModel) :
    retained809Coefficients x d S hS q bq (A.base z) (fderiv ℝ A.base z v)
      (A.transition z a) =
      A.transition z (retained809Coefficients x d S hS p bp z v a) -
      fderiv ℝ (fun u => (A.transition u).toContinuousLinearEquiv.toContinuousLinearMap) z v a := by
  obtain ⟨F,k,U,oU,zU,sub,src,base,fibre⟩ := locally_original A z hz
  have df := true_base_derivative A F k U oU src base z hz zU v
  have eqnear :
      (fun u => (A.transition u).toContinuousLinearEquiv.toContinuousLinearMap) =ᶠ[𝓝 z]
      (fun u => (representative x d n S p q F k A.sourceGauge u
        ).toContinuousLinearEquiv.toContinuousLinearMap) := by
    filter_upwards [oU.mem_nhds zU] with u hu
    rw [fibre u hu]
  have de := congrArg (fun D : E4 →L[ℝ] (AdjointModel →L[ℝ] AdjointModel) => D v a)
    (eqnear.fderiv_eq (𝕜 := ℝ))
  rw [representative_derivative x d n S p q F k A.sourceGauge z (src z zU) v a] at de
  rw [retained809Coefficients_readback,retained809Coefficients_readback]
  change retainedCoefficients x d S hS q (A.targetGauge.symm (A.base z))
    (A.targetGauge.symm (fderiv ℝ A.base z v)) (A.transition z a) = _
  rw [base z zU,df,fibre z zU,de]
  change retainedCoefficients x d S hS q
      (deckCoordinates n (k.val : ℤ) (F.change (A.sourceGauge.symm z)))
      (deckCoordinateCLM n (k.val : ℤ)
        (fderiv ℝ F.change (A.sourceGauge.symm z) (A.sourceGauge.symm v)))
      ((S.atlas.charts q).isotropy (k.val : ℤ) (F.linear (A.sourceGauge.symm z) a)) =
      (S.atlas.charts q).isotropy (k.val : ℤ)
        (F.linear (A.sourceGauge.symm z)
          (retainedCoefficients x d S hS p (A.sourceGauge.symm z) (A.sourceGauge.symm v) a)) -
      (S.atlas.charts q).isotropy (k.val : ℤ)
        (fderiv ℝ (fun y => (F.linear y).toContinuousLinearEquiv.toContinuousLinearMap)
          (A.sourceGauge.symm z) (A.sourceGauge.symm v) a)
  rw [retainedCoefficients_deck x d S hS q (k.val : ℤ) _
    (F.target_subset (F.change.map_source (src z zU))),
    retainedCoefficients_transition x d S hS p q F _ (src z zU),map_sub]

#print axioms representative_derivative
#print axioms true_base_derivative
#print axioms coefficients_transition
end P026RetainedFullConnection
end KnotHolonomy.ContractRevision20261117.SourceForward0306
