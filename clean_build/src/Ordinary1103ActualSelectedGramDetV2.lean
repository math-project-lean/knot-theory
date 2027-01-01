import Ordinary1103ActualGeometricTwoSlotsV2
import Gram1097ConjugationV5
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

/-- The exact selected ordinary Gram determinant and its unsigned square-root
comparison on the literal original ambient window. -/
theorem selected1103_ordinary_actual_gram_det (hn : 0 < n)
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
    ∀ (a : ASDGeometry.Complement S.completion) (t : E4),
      let e := extChartAt (𝓡 4) a
      let φ : E4 → E4 := e ∘ H
      let L : E4 →L[ℝ] E4 := fderiv ℝ φ t
      let E : E4 →L[ℝ] E4 := mfderiv (𝓡 4) (𝓡 4) e.symm (φ t)
      let _B := GG08Reentry1029.bilinear1029Pullback E
        (S.metricData.metric.tensor (e.symm (φ t)))
      let b := EuclideanSpace.basisFun (Fin 4) ℝ
      let Gnative : Matrix (Fin 4) (Fin 4) ℝ := fun j k => M.metric.tensor i t (b j) (b k)
      let Gambient := ASDGeometry.chartMetricGram S.completion S.metricData.metric a (φ t)
      t ∈ (D.charts.chart i).domain ∩ H ⁻¹' e.source →
      Gnative.det = L.toLinearMap.det ^ 2 * Gambient.det ∧
        Real.sqrt Gnative.det = |L.toLinearMap.det| * Real.sqrt Gambient.det := by
  let := S.completion.ambientCharts
  let := S.completion.ambientManifold
  let := S.completion.ambientT2
  intro _ambientCharts _ambientManifold _ambientT2 r H a t e φ L E B b Gnative Gambient ht
  obtain ⟨_, _, geometric⟩ :=
    selected1103_ordinary_actual_geometric_two_slots x d n S hn g D M i q v hi
  have hslots (j k : Fin 4) : M.metric.tensor i t (b j) (b k) = B (L (b j)) (L (b k)) :=
    geometric a t ht (b j) (b k)
  let c := b.toBasis
  have hmat := LinearMap.BilinForm.toMatrix_comp c c B.toBilinForm L.toLinearMap L.toLinearMap
  have h := congrArg Matrix.det hmat
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, LinearMap.det_toMatrix] at h
  have hl : (LinearMap.BilinForm.toMatrix c) (B.toBilinForm.comp L.toLinearMap L.toLinearMap) =
      (fun j k : Fin 4 => B (L (c j)) (L (c k))) := by
    ext j k
    rw [LinearMap.BilinForm.toMatrix_apply]
    rfl
  have hr : (LinearMap.BilinForm.toMatrix c) B.toBilinForm =
      (fun j k : Fin 4 => B (c j) (c k)) := by
    ext j k
    rw [LinearMap.BilinForm.toMatrix_apply]
    rfl
  rw [hl, hr] at h
  have hGA : Gambient = (fun j k : Fin 4 => B (c j) (c k)) := rfl
  have hGN : Gnative = (fun j k : Fin 4 => B (L (c j)) (L (c k))) := by
    funext j k
    exact hslots j k
  have hdet : Gnative.det = L.toLinearMap.det ^ 2 * Gambient.det := by
    rw [hGN, hGA, h]
    ring
  refine ⟨hdet, ?_⟩
  rw [hdet, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs]

#print axioms selected1103_ordinary_actual_gram_det
end KnotHolonomy.ContractRevision20261117.SourceForward0306
