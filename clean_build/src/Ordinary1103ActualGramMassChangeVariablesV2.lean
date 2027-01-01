import Ordinary1103ActualSelectedGramDetV2
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import Mathlib.Analysis.Real.Sqrt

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

/-- Actual change of variables for the literal ordinary selected Gram density
on a Borel part of one original ambient coordinate window. -/
theorem selected1103_ordinary_actual_gram_mass_change_variables (hn : 0 < n)
    (g : ∀ _z : CapFilledCarrier x d n, E4 →L[ℝ] E4 →L[ℝ] ℝ)
    (D : GG07Data x d n S hn) (M : GG08Data x d n S hn g D)
    (i : Fin D.charts.finite.size) (q : capAttachmentOriginalPiece x d S.completion)
    (v : (retained949RegularChart x d n S q).domain)
    (hi : D.charts.finite.index i = Sum.inr (Sum.inr (Sum.inr ⟨q,v⟩))) :
    let := S.completion.ambientCharts
    let := S.completion.ambientManifold
    let := S.completion.ambientT2
    let r := (retained950NativeGauge (retained809OrdinaryWeight x d n S q v.val)).symm
    let H : E4 → ASDGeometry.Complement S.completion := GG08Reentry1032.ordinary1032Parameter x d n S q v ∘ r
    let U := (D.charts.chart i).domain
    ∀ (a : ASDGeometry.Complement S.completion) (K : Set E4), MeasurableSet K →
      let e := extChartAt (𝓡 4) a
      let φ : E4 → E4 := e ∘ H
      K ⊆ U ∩ H ⁻¹' e.source →
      (∫⁻ t : E4 in K, gg09_1048GramDensity (M.metric.tensor i) t) =
        ∫⁻ y : E4 in φ '' K, ENNReal.ofReal (Real.sqrt
          (ASDGeometry.chartMetricGram S.completion S.metricData.metric a y).det) := by
  let := S.completion.ambientCharts
  let := S.completion.ambientManifold
  let := S.completion.ambientT2
  intro _ambientCharts _ambientManifold _ambientT2 r H U a K mK e φ hKV
  let V := U ∩ H ⁻¹' e.source
  obtain ⟨hH, injH, _⟩ :=
    selected1103_ordinary_actual_geometric_two_slots x d n S hn g D M i q v hi
  have oU : IsOpen U := (D.charts.chart i).domain_open
  have smoothE : ContMDiffOn (𝓡 4) (𝓡 4) ∞ e e.source := by
    change ContMDiffOn (𝓡 4) (𝓡 4) ∞ (extChartAt (𝓡 4) a) (extChartAt (𝓡 4) a).source
    simp only [extChartAt_source]
    exact contMDiffOn_extChartAt (I := 𝓡 4) (x := a) (n := ∞)
  have hd (t : E4) (ht : t ∈ K) : HasFDerivWithinAt φ (fderiv ℝ φ t) K t := by
    have hv : t ∈ V := hKV ht
    have htH : MDifferentiableAt (𝓡 4) (𝓡 4) H t :=
      (hH.contMDiffAt (oU.mem_nhds hv.1)).mdifferentiableAt (by simp)
    have htE : MDifferentiableAt (𝓡 4) (𝓡 4) e (H t) :=
      (smoothE.contMDiffAt ((isOpen_extChartAt_source a).mem_nhds hv.2)).mdifferentiableAt (by simp)
    exact (mdifferentiableAt_iff_differentiableAt.mp (htE.comp t htH)).hasFDerivAt.hasFDerivWithinAt
  have hInj : InjOn φ K := by
    intro t ht z hz eq
    have hte := hKV ht
    have hze := hKV hz
    have eEq : e (H t) = e (H z) := eq
    exact injH hte.1 hze.1 ((e.left_inv hte.2).symm.trans
      ((congrArg (fun y : E4 => e.symm y) eEq).trans (e.left_inv hze.2)))
  symm
  rw [lintegral_image_eq_lintegral_abs_det_fderiv_mul volume mK hd hInj]
  apply setLIntegral_congr_fun mK
  intro t ht
  let T : E4 →L[ℝ] E4 →L[ℝ] ℝ := M.metric.tensor i t
  let b := EuclideanSpace.basisFun (Fin 4) ℝ
  let J : ℝ := |(fderiv ℝ φ t).det|
  let R : ℝ := Real.sqrt (ASDGeometry.chartMetricGram S.completion S.metricData.metric a (φ t)).det
  let m : ℝ := Real.sqrt (Matrix.det (fun j k : Fin 4 => T (b j) (b k)))
  have hroot : m = J * R :=
    (selected1103_ordinary_actual_gram_det x d n S hn g D M i q v hi a t (hKV ht)).2
  have hJ : 0 ≤ J := abs_nonneg _
  change ENNReal.ofReal J * ENNReal.ofReal R = ENNReal.ofReal m
  calc
    ENNReal.ofReal J * ENNReal.ofReal R = ENNReal.ofReal (J * R) :=
      (ENNReal.ofReal_mul hJ).symm
    _ = ENNReal.ofReal m := congrArg ENNReal.ofReal hroot.symm

#print axioms selected1103_ordinary_actual_gram_mass_change_variables
end KnotHolonomy.ContractRevision20261117.SourceForward0306
