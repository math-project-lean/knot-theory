import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25ActualFullFrameCovariance
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25ParallelFullAxisGram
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
local instance canonGramNormedGroup : NormedAddCommGroup ActualModelEnd := ContinuousLinearMap.toNormedAddCommGroup
local instance canonGramNormedSpace : NormedSpace ℝ ActualModelEnd := ContinuousLinearMap.toNormedSpace
local instance canonGramOneNormedGroup : NormedAddCommGroup (Model 4 →L[ℝ] ActualModelEnd) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance canonGramOneNormedSpace : NormedSpace ℝ (Model 4 →L[ℝ] ActualModelEnd) :=
  ContinuousLinearMap.toNormedSpace
open GG24 GG25Axis GG14 GG16 GG24Overlap
structure OriginalColumnSeed (p : Completion.Surface d.disk) where
  U : Set (Model 4)
  op : IsOpen U
  z : Model 4
  zin : z∈U
  off : U ⊆ OffAxisSource (G:=S.completion) n (S.atlas.charts p).chart
  out : ∀ y : U,(coverPoint n (S.atlas.charts p).chart ⟨y.val,off y.property⟩).val∈actualEndOpen S.completion true
  c : Model 4
  strict : c∈actualStrictTail S p
  seed : Model 4
  within : seed∈fixedNativeBox c (actualFlatMetricRadius S hS hAb p c strict)
def originalCol {p : Completion.Surface d.disk} (A : OriginalColumnSeed x d S hS hAb p) (v : V S hS hAb anchor) :=
  actualCanonicalFullBoxColumn x d S hS hAb anchor p A.U A.z A.zin A.off A.out A.c A.strict A.seed A.within v
def seedBox {p : Completion.Surface d.disk} (A : OriginalColumnSeed x d S hS hAb p) :=
  fixedNativeBox A.c (actualFlatMetricRadius S hS hAb p A.c A.strict)
theorem original_cross_chart_gram (P : PhysicalOutgoingWindow x d S p₁ p₂ hS hAb anchor a)
    (A : OriginalColumnSeed x d S hS hAb p₁) (B : OriginalColumnSeed x d S hS hAb p₂)
    (z : Model 4) (hz : z∈P.W) (ha : z∈seedBox x d S hS hAb A) (hb : boxTotal P.base z∈seedBox x d S hS hAb B) :
    ∃ r>0, ∀ s t, ∀ y∈Metric.ball z r,
      inner ℝ (P.J y (originalCol x d S hS hAb anchor A s y)) (originalCol x d S hS hAb anchor B t (boxTotal P.base y)) =
      inner ℝ (P.J z (originalCol x d S hS hAb anchor A s z)) (originalCol x d S hS hAb anchor B t (boxTotal P.base z)) := by
  let F := boxTotal P.base
  have oA : IsOpen (seedBox x d S hS hAb A) := fixedNativeBox_isOpen _ _
  have oB : IsOpen (seedBox x d S hS hAb B) := fixedNativeBox_isOpen _ _
  obtain ⟨r,hr,sub⟩ := Metric.mem_nhds_iff.mp (inter_mem (P.isOpen.mem_nhds hz)
    (inter_mem (oA.mem_nhds ha) ((P.smooth z hz).continuousAt.preimage_mem_nhds (oB.mem_nhds hb))))
  refine ⟨r,hr,?_⟩; intro s t y hy
  let X := originalCol x d S hS hAb anchor A s
  let Y := originalCol x d S hS hAb anchor B t
  have dx (q) (hq : q∈Metric.ball z r) : DifferentiableAt ℝ X q :=
    ((actualCanonicalFullBoxColumn_smooth x d S hS hAb anchor p₁ A.U A.z A.zin A.off A.out A.c A.strict A.seed A.within s q (sub hq).2.1).contDiffAt (oA.mem_nhds (sub hq).2.1)).differentiableAt (by simp)
  have dy (q) (hq : q∈Metric.ball z r) : DifferentiableAt ℝ Y (F q) :=
    ((actualCanonicalFullBoxColumn_smooth x d S hS hAb anchor p₂ B.U B.z B.zin B.off B.out B.c B.strict B.seed B.within t (F q) (sub hq).2.2).contDiffAt (oB.mem_nhds (sub hq).2.2)).differentiableAt (by simp)
  apply two_parallel_gram_constant x d S p₁ p₂ hS hAb anchor P (Metric.ball z r) Metric.isOpen_ball (convex_ball _ _) (fun _ h=>(sub h).1)
    (fun q=>P.J q (X q)) (Y ∘ F) _ _ _ _ y hy z (Metric.mem_ball_self hr)
  · intro q h; exact (((P.smoothJ q (sub h).1).contDiffAt (P.isOpen.mem_nhds (sub h).1)).differentiableAt (by simp)).clm_apply (dx q h)
  · intro q h; exact (dy q h).comp q ((P.smooth q (sub h).1).differentiableAt (by simp))
  · intro q h w; exact transport_canonical_full_box_column x d S p₁ p₂ hS hAb anchor P A.U A.z A.zin A.off A.out A.c A.strict A.seed A.within s q w (sub h).1 (sub h).2.1
  · intro q h w; rw [fderiv_comp q (dy q h) ((P.smooth q (sub h).1).differentiableAt (by simp))]
    exact actualCanonicalFullBoxColumn_parallel x d S hS hAb anchor p₂ B.U B.z B.zin B.off B.out B.c B.strict B.seed B.within t (F q) _ (sub h).2.2
#print axioms original_cross_chart_gram
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25Canonical
