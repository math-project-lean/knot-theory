import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25ActualTripleAxisCocycle
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25CanonicalFullBoxLaws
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
local instance transferFrameNormedGroup : NormedAddCommGroup ActualModelEnd := ContinuousLinearMap.toNormedAddCommGroup
local instance transferFrameNormedSpace : NormedSpace ℝ ActualModelEnd := ContinuousLinearMap.toNormedSpace
local instance transferOneNormedGroup : NormedAddCommGroup (Model 4 →L[ℝ] ActualModelEnd) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance transferOneNormedSpace : NormedSpace ℝ (Model 4 →L[ℝ] ActualModelEnd) :=
  ContinuousLinearMap.toNormedSpace
open GG24 GG25Axis GG14 GG16 GG24Overlap
theorem full_gauge_pushes_parallel (P : PhysicalOutgoingWindow x d S p₁ p₂ hS hAb anchor a)
    (X : Model 4 → AdjointModel) (t w : Model 4) (ht : t∈P.W) (cd : DifferentiableAt ℝ X t)
    (par : fderiv ℝ X t w + actualReferenceCoverCoefficients S hS p₁ t w (X t)=0) :
    fderiv ℝ (fun y=>P.J y (X y)) t w +
      actualReferenceCoverCoefficients S hS p₂ (boxTotal P.base t) (fderiv ℝ (boxTotal P.base) t w) (P.J t (X t))=0 := by
  have dJ := ((P.smoothJ t ht).contDiffAt (P.isOpen.mem_nhds ht)).differentiableAt (by simp)
  have dyn := congrArg (fun M : Model 4 →L[ℝ] AdjointModel => M w) (dJ.hasFDerivAt.clm_apply cd.hasFDerivAt).fderiv
  have fix := congrArg (fun M : Model 4 →L[ℝ] AdjointModel => M w) (dJ.hasFDerivAt.clm_apply (hasFDerivAt_const (X t) t)).fderiv
  change fderiv ℝ (fun y => P.J y (X y)) t w = P.J t (fderiv ℝ X t w)+(fderiv ℝ P.J t w) (X t) at dyn
  change fderiv ℝ (fun y => P.J y (X t)) t w = P.J t 0+(fderiv ℝ P.J t w) (X t) at fix
  rw [map_zero,zero_add] at fix
  rw [←fix,(P.derivative t ht (X t)).fderiv] at dyn
  rw [dyn,eq_neg_of_add_eq_zero_left par,map_neg]
  simp only [trueGaugeDifferential,ContinuousLinearMap.sub_apply,ContinuousLinearMap.comp_apply,ContinuousLinearMap.apply_apply]
  abel

theorem transport_canonical_full_box_column (P : PhysicalOutgoingWindow x d S p₁ p₂ hS hAb anchor a)
    (U : Set (Model 4)) (z₀ : Model 4) (hz : z₀∈U)
    (offU : U ⊆ OffAxisSource (G:=S.completion) n C₁)
    (endU : ∀ z : U,(coverPoint n C₁ ⟨z.val,offU z.property⟩).val ∈actualEndOpen S.completion true)
    (c : Model 4) (hc : c∈actualStrictTail S p₁) (seed : Model 4)
    (seedIn : seed∈fixedNativeBox c (actualFlatMetricRadius S hS hAb p₁ c hc)) (v : V S hS hAb anchor)
    (t w : Model 4) (ht : t∈P.W) (tb : t∈fixedNativeBox c (actualFlatMetricRadius S hS hAb p₁ c hc)) :
    let X := actualCanonicalFullBoxColumn x d S hS hAb anchor p₁ U z₀ hz offU endU c hc seed seedIn v
    fderiv ℝ (fun y=>P.J y (X y)) t w +
      actualReferenceCoverCoefficients S hS p₂ (boxTotal P.base t) (fderiv ℝ (boxTotal P.base) t w) (P.J t (X t))=0 := by
  intro X
  refine full_gauge_pushes_parallel x d S p₁ p₂ hS hAb anchor P X t w ht ?_ ?_
  · exact ((actualCanonicalFullBoxColumn_smooth x d S hS hAb anchor p₁ U z₀ hz offU endU c hc seed seedIn v t tb).contDiffAt
      ((fixedNativeBox_isOpen _ _).mem_nhds tb)).differentiableAt (by simp)
  · exact actualCanonicalFullBoxColumn_parallel x d S hS hAb anchor p₁ U z₀ hz offU endU c hc seed seedIn v t w tb
#print axioms transport_canonical_full_box_column
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25Canonical
