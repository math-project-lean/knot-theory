import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25ActualCrossChartFrameGram
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25Canonical
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.ContractRevision20261020 NativeEndParameterGeometry PositiveWeightSupply
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.Development ReferenceConnection SingularAnalysis.NormalCone
open GG17 GG20 GG22 GG24 GG01 GG13CoverNative
universe u


open GG13 GG14
variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) {n : ℕ}
  (S : ASDSetup.Raw.{u} d.disk n x.omega)
  (p₁ p₂ : Completion.Surface d.disk)
local notation "N" => normalUniformizingCoordinates n
set_option quotPrecheck false
local notation "C₁" => (S.atlas.charts p₁).chart
local notation "C₂" => (S.atlas.charts p₂).chart
local notation "F₁" => uniformizingMap S.completion n C₁
local notation "F₂" => uniformizingMap S.completion n C₂

open KnotHolonomy.ContractRevision20261109.SourceNativeProductAngleCover
open KnotHolonomy.ContractRevision20261020 NativeOriginalConeCoverMetric NativeNormalCoverMetricRegularity
local notation "m(" p ")" => actualCoverMetricTensor n (S.metricData.surfaceMetrics p) (S.metricData.normalConnections p)
open MeasureTheory
open GG26CanonicalFibre KnotHolonomy.FullContracts20261013.ASDNormalConventions
variable (hS : S.GeometryConditions) (hAb : AbelianBoundary S) (hPositive : PositiveNormalConvention S)
  (anchor : Circle) (D20 : GG20Data x d S anchor)
variable {a : axisPlane} {r : ℝ} (f : C(axisBox a r,Model 4)) (post : axisBoxPosting x d S p₁ p₂ f)




open GG21AdjointConjugation
local instance seededCompareNormedGroup : NormedAddCommGroup ActualModelEnd := ContinuousLinearMap.toNormedAddCommGroup
local instance seededCompareNormedSpace : NormedSpace ℝ ActualModelEnd := ContinuousLinearMap.toNormedSpace
local instance seededCompareOneNormedGroup : NormedAddCommGroup (Model 4 →L[ℝ] ActualModelEnd) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance seededCompareOneNormedSpace : NormedSpace ℝ (Model 4 →L[ℝ] ActualModelEnd) :=
  ContinuousLinearMap.toNormedSpace
open GG24 GG25Axis GG14 GG16 GG24Overlap
theorem actual_gram_on_specified_ball (P : PhysicalOutgoingWindow x d S p₁ p₂ hS hAb anchor a)
    (A : OriginalColumnSeed x d S hS hAb p₁) (B : OriginalColumnSeed x d S hS hAb p₂)
    (z : Model 4) (r : ℝ) (sub : ∀ q∈Metric.ball z r, q∈P.W ∧ q∈seedBox x d S hS hAb A ∧ boxTotal P.base q∈seedBox x d S hS hAb B)
    (s t : V S hS hAb anchor) (y b : Model 4) (hy : y∈Metric.ball z r) (hb : b∈Metric.ball z r) :
      inner ℝ (P.J y (originalCol x d S hS hAb anchor A s y)) (originalCol x d S hS hAb anchor B t (boxTotal P.base y)) =
      inner ℝ (P.J b (originalCol x d S hS hAb anchor A s b)) (originalCol x d S hS hAb anchor B t (boxTotal P.base b)) := by
  let F := boxTotal P.base
  have oA : IsOpen (seedBox x d S hS hAb A) := fixedNativeBox_isOpen _ _
  have oB : IsOpen (seedBox x d S hS hAb B) := fixedNativeBox_isOpen _ _
  let X := originalCol x d S hS hAb anchor A s
  let Y := originalCol x d S hS hAb anchor B t
  have dx (q) (hq : q∈Metric.ball z r) : DifferentiableAt ℝ X q :=
    ((actualCanonicalFullBoxColumn_smooth x d S hS hAb anchor p₁ A.U A.z A.zin A.off A.out A.c A.strict A.seed A.within s q (sub _ hq).2.1).contDiffAt (oA.mem_nhds (sub _ hq).2.1)).differentiableAt (by simp)
  have dy (q) (hq : q∈Metric.ball z r) : DifferentiableAt ℝ Y (F q) :=
    ((actualCanonicalFullBoxColumn_smooth x d S hS hAb anchor p₂ B.U B.z B.zin B.off B.out B.c B.strict B.seed B.within t (F q) (sub _ hq).2.2).contDiffAt (oB.mem_nhds (sub _ hq).2.2)).differentiableAt (by simp)
  apply two_parallel_gram_constant x d S p₁ p₂ hS hAb anchor P (Metric.ball z r) Metric.isOpen_ball (convex_ball _ _) (fun _ h=>(sub _ h).1)
    (fun q=>P.J q (X q)) (Y ∘ F) _ _ _ _ y hy b hb
  · intro q h; exact (((P.smoothJ q (sub _ h).1).contDiffAt (P.isOpen.mem_nhds (sub _ h).1)).differentiableAt (by simp)).clm_apply (dx q h)
  · intro q h; exact (dy q h).comp q ((P.smooth q (sub _ h).1).differentiableAt (by simp))
  · intro q h w; exact transport_canonical_full_box_column x d S p₁ p₂ hS hAb anchor P A.U A.z A.zin A.off A.out A.c A.strict A.seed A.within s q w (sub _ h).1 (sub _ h).2.1
  · intro q h w; rw [fderiv_comp q (dy q h) ((P.smooth q (sub _ h).1).differentiableAt (by simp))]
    exact actualCanonicalFullBoxColumn_parallel x d S hS hAb anchor p₂ B.U B.z B.zin B.off B.out B.c B.strict B.seed B.within t (F q) _ (sub _ h).2.2
#print axioms actual_gram_on_specified_ball
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25Canonical
