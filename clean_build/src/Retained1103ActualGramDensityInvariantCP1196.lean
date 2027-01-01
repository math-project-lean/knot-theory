import Selected1029RetainedTensor
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG08
import Selected1048ActualGramAxisV2
import Gram1097ConjugationV5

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

open GG08Reentry1038


open Geometry.GG02.Reentry986

/-- The Gram determinant algebra needs no inverse, keeping the same lift. -/
private theorem retained1103_cp1196_density_linear_gram_det (M:(Model 4)→L[ℝ](Model 4)→L[ℝ]ℝ) (r:(Model 4)→L[ℝ](Model 4)):
 (Matrix.det (fun i j:Fin 4=>M (r (EuclideanSpace.basisFun (Fin 4) ℝ i))
    (r (EuclideanSpace.basisFun (Fin 4) ℝ j))))=
 r.toLinearMap.det^2 * Matrix.det (fun i j:Fin 4=>M
  (EuclideanSpace.basisFun (Fin 4) ℝ i) (EuclideanSpace.basisFun (Fin 4) ℝ j)) :=by
 let b:=(EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
 have eq:=LinearMap.BilinForm.toMatrix_comp b b M.toBilinForm r.toLinearMap r.toLinearMap
 have h:=congrArg Matrix.det eq
 rw [Matrix.det_mul,Matrix.det_mul,Matrix.det_transpose,LinearMap.det_toMatrix] at h
 have left:(LinearMap.BilinForm.toMatrix b) (M.toBilinForm.comp r.toLinearMap r.toLinearMap)=
   (fun i j:Fin 4=>M (r (b i)) (r (b j))):=by
  ext i j
  rw [LinearMap.BilinForm.toMatrix_apply]
  rfl
 have right:(LinearMap.BilinForm.toMatrix b) M.toBilinForm=
   (fun i j:Fin 4=>M (b i) (b j)):=by
  ext i j
  rw [LinearMap.BilinForm.toMatrix_apply]
  rfl
 rw [left,right] at h
 change Matrix.det (fun i j:Fin 4=>M (r (b i)) (r (b j))) = _
 rw [h]
 have bi (i:Fin 4):b i=EuclideanSpace.basisFun (Fin 4) ℝ i:=by rfl
 simp only [bi]
 ring


/-- Exact pointwise invariance of the original selected Gram density along one
literal retained deck branch, evaluated on the original cut T. -/
theorem selected1103_retained_cp1196_deck_density_invariant
    (hn : 0 < n) (hS : S.GeometryConditions)
    (g : ∀ _z : CapFilledCarrier x d n, E4 →L[ℝ] E4 →L[ℝ] ℝ)
    (D : GG07Data x d n S hn) (M : GG08Data x d n S hn g D)
    (i : Fin D.charts.finite.size) (p : Completion.Surface d.disk)
    (bp : retained949Domain x d n S p)
    (hi : D.charts.finite.index i = Sum.inr (Sum.inr (Sum.inl ⟨p, bp⟩))) :
    let C := D.charts.chart i
    let ρ := gg09_1048GramDensity (M.metric.tensor i)
    ∀ (T : Set E4), T ⊆ C.domain → ∀ k : ZMod C.order, ∀ t ∈ T,
      ρ (C.deck k t) = ρ t := by
  intro C ρ T hT k t ht
  have ci : C = retained809NormalizedChart x d n S hn D.charts.beta p bp :=
    (selected1029_retained_full_tensor x d n S hn hS D i p bp hi).1
  let P : Registry809.Native949ChartData (ActualTwoCapAttachment x d S.completion) → Prop :=
    fun K => ∀ l : ZMod K.order, ∃ E : E4 ≃L[ℝ] E4,
       (∀ v : E4, K.deckDerivative l v = E) ∧ E.toLinearMap.det = 1
  have pNorm : P (retained809NormalizedChart x d n S hn D.charts.beta p bp) := by
    intro l
    let r := (retained950NativeGauge (retained984Weight x d n S p bp.val)).symm
    let E := (r.trans (retained949Deck n l)).trans r.symm
    refine ⟨E,fun _ => rfl,?_⟩
    change (r.symm.toLinearMap.comp ((retained949Deck n l).toLinearMap.comp r.toLinearMap)).det = 1
    exact (LinearMap.det_conj (retained949Deck n l).toLinearMap r.symm.toLinearEquiv).trans
      (retained986_deck_det n l)
  have pActual : P C := Eq.mpr (congrArg P ci) pNorm
  obtain ⟨E,derE,detE⟩ := pActual k
  let b := EuclideanSpace.basisFun (Fin 4) ℝ
  let B : E4 → Matrix (Fin 4) (Fin 4) ℝ :=
    fun v j l => M.metric.tensor i v (b j) (b l)
  have cv (u v : E4) :
      M.metric.tensor i (C.deck k t) (C.deckDerivative k t u) (C.deckDerivative k t v) =
        M.metric.tensor i t u v :=
    M.metric.deck_covariant i k t (hT ht) u v
  have mat : B t =
      (fun j l : Fin 4 => M.metric.tensor i (C.deck k t) (E (b j)) (E (b l))) := by
    funext j l
    have v := cv (b j) (b l)
    rw [derE t] at v
    exact v.symm
  have det : Matrix.det (B t) = Matrix.det (B (C.deck k t)) := by
    calc
      Matrix.det (B t) = _ := congrArg Matrix.det mat
      _ = E.toLinearMap.det ^ 2 * Matrix.det (B (C.deck k t)) :=
        retained1103_cp1196_density_linear_gram_det (M.metric.tensor i (C.deck k t)) E.toContinuousLinearMap
      _ = _ := by rw [detE, one_pow, one_mul]
  change ENNReal.ofReal (Real.sqrt (Matrix.det (B (C.deck k t)))) =
    ENNReal.ofReal (Real.sqrt (Matrix.det (B t)))
  exact congrArg (fun a : ℝ => ENNReal.ofReal (Real.sqrt a)) det.symm

#print axioms selected1103_retained_cp1196_deck_density_invariant
end KnotHolonomy.ContractRevision20261117.SourceForward0306
