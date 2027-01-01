import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG08
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.MFDeriv.Basic
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace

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


local instance : MeasurableSpace (ActualTwoCapAttachment x d S.completion) := borel _
local instance : BorelSpace (ActualTwoCapAttachment x d S.completion) := ⟨rfl⟩

open Geometry.GG02.Outgoing809 Geometry.GG02.OriginalWeight809

open SourceCornerChartMeasure

open GG08Reentry1031

open Geometry.GG06.Rescue809 Geometry.GG02.OriginalFrame809
open Geometry.GG02.Reentry983 Geometry.GG02.Reentry984 Geometry.GG02.Reentry987
open Geometry.GG02.OriginalBeta809 GG08Reentry1029

open GG08Reentry1032 GG08Reentry1034 GG08Reentry1040
open Filter
open scoped Topology
open Geometry.GG02.NormalizedFamily809

/-- The literal selected ordinary metric has the original ambient Gram
slots pulled back by the actual coordinate derivative. No determinant or
volume conclusion is used. -/
theorem selected1103_ordinary_actual_geometric_two_slots (hn : 0 < n)
    (g : ∀ _z : CapFilledCarrier x d n, E4 →L[ℝ] E4 →L[ℝ] ℝ)
    (D : GG07Data x d n S hn) (M : GG08Data x d n S hn g D)
    (i : Fin D.charts.finite.size) (q : capAttachmentOriginalPiece x d S.completion)
    (v : (retained949RegularChart x d n S q).domain)
    (hi : D.charts.finite.index i = Sum.inr (Sum.inr (Sum.inr ⟨q,v⟩))) :
    let := S.completion.ambientCharts
    let := S.completion.ambientManifold
    let := S.completion.ambientT2
    let r := (retained950NativeGauge (retained809OrdinaryWeight x d n S q v.val)).symm
    let P := GG08Reentry1032.ordinary1032Parameter x d n S q v
    let H : E4 → ASDGeometry.Complement S.completion := P ∘ r
    let U := (D.charts.chart i).domain
    ContMDiffOn (𝓡 4) (𝓡 4) ∞ H U ∧ InjOn H U ∧
    ∀ (a : ASDGeometry.Complement S.completion) (t : E4),
      let e := extChartAt (𝓡 4) a
      let φ : E4 → E4 := e ∘ H
      let L : E4 →L[ℝ] E4 := fderiv ℝ φ t
      let T : E4 →L[ℝ] E4 := mfderiv (𝓡 4) (𝓡 4) e.symm (φ t)
      let B := GG08Reentry1029.bilinear1029Pullback T
        (S.metricData.metric.tensor (e.symm (φ t)))
      t ∈ U ∩ H ⁻¹' e.source →
        ∀ u w : E4, M.metric.tensor i t u w = B (L u) (L w) := by
  let := S.completion.ambientCharts
  let := S.completion.ambientManifold
  let := S.completion.ambientT2
  intro _ambientCharts _ambientManifold _ambientT2 r P H U
  have ci : D.charts.chart i = retained809OrdinaryNormalizedChart x d n S D.charts.beta q v := by
    simp only [GG06Data.chart,hi,normalized809Family]
  have ti : M.metric.tensor i = ordinary1032NormalizedTensor x d n S q v := by
    rw [M.actualTensor]
    simp only [GG08Reentry1034.selected1034Tensor,hi]
  have sub : MapsTo r U P.source := by
    intro y hy
    have hy' : y ∈ (retained809OrdinaryNormalizedChart x d n S D.charts.beta q v).domain := by
      simpa only [U, ci] using hy
    exact ordinary1032_source x d n S q v (r y) hy'.1
  have hr : ContMDiff (𝓡 4) (𝓡 4) ∞ (r : E4 → E4) :=
    contMDiff_iff_contDiff.mpr r.toContinuousLinearMap.contDiff
  have hH : ContMDiffOn (𝓡 4) (𝓡 4) ∞ H U :=
    P.contMDiffOn_toFun.comp hr.contMDiffOn sub
  have hInj : InjOn H U := by
    intro x hx y hy heq
    exact r.injective (P.toOpenPartialHomeomorph.injOn (sub hx) (sub hy) heq)
  refine ⟨hH,hInj,?_⟩
  intro a t e φ L T B ht u w
  have oU : IsOpen U := (D.charts.chart i).domain_open
  let V : Set E4 := U ∩ H ⁻¹' e.source
  have oV : IsOpen V := hH.continuousOn.isOpen_inter_preimage oU (isOpen_extChartAt_source a)
  have hdH : MDifferentiableAt (𝓡 4) (𝓡 4) H t :=
    (hH.contMDiffAt (oU.mem_nhds ht.1)).mdifferentiableAt (by simp)
  have smoothE : ContMDiffOn (𝓡 4) (𝓡 4) ∞ e e.source := by
    change ContMDiffOn (𝓡 4) (𝓡 4) ∞ (extChartAt (𝓡 4) a) (extChartAt (𝓡 4) a).source
    simp only [extChartAt_source]
    exact contMDiffOn_extChartAt (I := 𝓡 4) (x := a) (n := ∞)
  have hdE : MDifferentiableAt (𝓡 4) (𝓡 4) e (H t) :=
    (smoothE.contMDiffAt ((isOpen_extChartAt_source a).mem_nhds ht.2)).mdifferentiableAt (by simp)
  have hdφ : MDifferentiableAt (𝓡 4) (𝓡 4) φ t := hdE.comp t hdH
  have htT : φ t ∈ e.target := e.map_source ht.2
  have smoothInv : ContMDiffOn (𝓡 4) (𝓡 4) ∞ e.symm e.target :=
    contMDiffOn_extChartAt_symm a
  have hdInv : MDifferentiableAt (𝓡 4) (𝓡 4) e.symm (φ t) :=
    (smoothInv.contMDiffAt
      ((isOpen_extChartAt_target a).mem_nhds htT)).mdifferentiableAt (by simp)
  have germ : H =ᶠ[𝓝 t] e.symm ∘ φ := by
    filter_upwards [oV.mem_nhds ht] with y hy
    exact (e.left_inv hy.2).symm
  have hg : mfderiv (𝓡 4) (𝓡 4) H t =
      mfderiv (𝓡 4) (𝓡 4) (e.symm ∘ φ) t := germ.mfderiv_eq (I := 𝓡 4) (I' := 𝓡 4)
  have hc : mfderiv (𝓡 4) (𝓡 4) (e.symm ∘ φ) t =
      (mfderiv (𝓡 4) (𝓡 4) e.symm (φ t)).comp (mfderiv (𝓡 4) (𝓡 4) φ t) :=
    mfderiv_comp t hdInv hdφ
  have hf : mfderiv (𝓡 4) (𝓡 4) φ t = fderiv ℝ φ t := mfderiv_eq_fderiv
  have chain : mfderiv (𝓡 4) (𝓡 4) H t = T.comp L :=
    hg.trans (hc.trans (congrArg (fun K => (mfderiv (𝓡 4) (𝓡 4) e.symm (φ t)).comp K) hf))
  have hp : MDifferentiableAt (𝓡 4) (𝓡 4) P (r t) :=
    (P.contMDiffOn_toFun.contMDiffAt
      (P.open_source.mem_nhds (sub ht.1))).mdifferentiableAt (by simp)
  have germP : H =ᶠ[𝓝 t] P ∘ r := Filter.Eventually.of_forall (fun _ => rfl)
  have point : e.symm (φ t) = H t := e.left_inv ht.2
  change M.metric.tensor i t u w =
    S.metricData.metric.tensor (e.symm (φ t)) (T (L u)) (T (L w))
  rw [ti, point]
  have slots : ordinary1032NormalizedTensor x d n S q v t u w =
      S.metricData.metric.tensor (H t) (mfderiv (𝓡 4) (𝓡 4) H t u)
        (mfderiv (𝓡 4) (𝓡 4) H t w) :=
    (ordinary1040_tensor_apply x d n S q v t u w).trans
      (ordinary1040_germ_slots S.metricData.metric.tensor H P r t hp germP u w).symm
  exact slots.trans (congrArg (fun K : E4 →L[ℝ] E4 =>
    S.metricData.metric.tensor (H t) (K u) (K w)) chain)

#print axioms selected1103_ordinary_actual_geometric_two_slots
end KnotHolonomy.ContractRevision20261117.SourceForward0306
