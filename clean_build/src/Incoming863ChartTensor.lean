import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG03
import Incoming856Actual844Consumer

noncomputable section
set_option autoImplicit false
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false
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
open SourceActualTwoCapActualPhysicalMeasure006 SourceActualTwoCapPieceDiffeomorph001

universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n (x.omega : ℝ))
local instance : MeasurableSpace (CapFilledCarrier x d n) := borel _
local instance : BorelSpace (CapFilledCarrier x d n) := ⟨rfl⟩

open KnotHolonomy.Dots.Development.SingularAnalysis NormalCone
open ASDGeometry ASDAdjoint
open GG13 GG17 GG13CoverNative
open SourceNativeDiskWinding SourceNativeDiskRadial SourceNativeProductAngleCover SourceCapLocalNativeLift
open SourceActualSeifertCap
open GG01 GG25Canonical ASDNormalConventions
open SourceCapBranchedTopology SourceActualCapNormalCharts SourceActualCapLocalNativeTube
open SourceCapNativeTubeDiffeomorph SourceCapHalfspaceModel SourceActualCapContractibleCharts
set_option maxHeartbeats 500000
set_option allowUnsafeReducibility true in
attribute [local reducible] ActualOutgoingFilledSeam ActualOutgoingFilledSeam punctBox axisPlane axisBox fullDisk
set_option warn.classDefReducibility false in
attribute [local instance] incomingNativeSeamTopology


open SourceActualCapNativeCoverTransition SourceFiniteFourier
open SourceActualIncomingMetricDeck001


open SourceActualIncomingUnknotCollar001





open SourceActualIncomingBallNative001 SourceOpenCollarGluing


open SourceActualIncomingMetricDeck001

open SourceActualIncomingGlobalMetric001
open SourceOpenInclusionSmooth001
open Bundle
open scoped ContDiff
set_option maxHeartbeats 1500000

theorem incoming863_chart_tensor (hn:0<n) (hS:S.GeometryConditions) (center:incomingCapBall) :
 let e:=(openInclusionPartialDiffeomorph 𝓘(ℝ,E4) incomingCapBall center).symm
 let J:E4→E4→L[ℝ] E4:=fun y=>mfderiv 𝓘(ℝ,E4) 𝓘(ℝ,E4) e y
 let G:E4→E4→L[ℝ] E4→L[ℝ] ℝ:=fun y=>((J y).precomp ℝ).comp ((incomingGlobalTensor x d S hn (e y)).comp (J y))
 ContDiffOn ℝ ∞ G e.source := by
 intro e J G
 have ud:=e.open_source.uniqueMDiffOn (I:=𝓘(ℝ,E4))
 have qsm (v:E4) : ContDiffOn ℝ ∞ (fun y=>G y v v) e.source := by
  let eta: E4→TangentBundle 𝓘(ℝ,E4) E4:=fun y=>⟨y,v⟩
  have se:ContMDiff 𝓘(ℝ,E4) (𝓘(ℝ,E4)).tangent ∞ eta := by
   change ContMDiff 𝓘(ℝ,E4) (𝓘(ℝ,E4)).tangent ∞ ((tangentBundleModelSpaceDiffeomorph 𝓘(ℝ,E4) (⊤ : ℕ∞)).symm ∘ (fun y:E4 => (y,v)))
   exact (tangentBundleModelSpaceDiffeomorph 𝓘(ℝ,E4) (⊤ : ℕ∞)).symm.contMDiff.comp
     (contMDiff_id.prodMk_space contMDiff_const)
  have st:=e.contMDiffOn_toFun.contMDiffOn_tangentMapWithin (m:=∞) (by simp) ud
  have ss:ContMDiffOn 𝓘(ℝ,E4) (𝓘(ℝ,E4)).tangent ∞
      (fun y=>tangentMapWithin 𝓘(ℝ,E4) 𝓘(ℝ,E4) e e.source (eta y)) e.source :=
   st.comp se.contMDiffOn (fun y hy=>hy)
  have sq:=(incomingGlobalTensor_quadratic_smooth x d S hS hn).comp_contMDiffOn ss
  apply contMDiffOn_iff_contDiffOn.mp
  apply sq.congr
  intro y hy
  dsimp only [Function.comp_apply]
  rw [tangentMapWithin_eq_tangentMap (ud y hy) (e.mdifferentiableAt (by simp) hy) (p:=eta y)]
  rfl
 apply contDiffOn_clm_apply.mpr
 intro u
 apply contDiffOn_clm_apply.mpr
 intro v
 have hs:=(((qsm (u+v)).sub (qsm u)).sub (qsm v)).div_const 2
 apply hs.congr
 intro y hy
 change G y u v=(G y (u+v) (u+v)-G y u u-G y v v)/2
 have sym:G y v u=G y u v := incomingGlobalTensor_symmetric x d S hn _ _ _
 simp only [map_add, add_apply]
 rw [sym]
 ring
#print axioms incoming863_chart_tensor
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
