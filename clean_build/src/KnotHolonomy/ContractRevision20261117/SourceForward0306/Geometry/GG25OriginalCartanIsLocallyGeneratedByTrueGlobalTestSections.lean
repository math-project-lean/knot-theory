import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25ActualEndTestSectionsSpanAtTheSpecifiedPoint
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25GenuineCartanMatrixFeedsOriginalGG27Derivative

set_option maxHeartbeats 8000000
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter
open scoped Topology ContDiff Manifold Matrix.Norms.Elementwise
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
local instance actualMovingEndBasisGNormedGroup : NormedAddCommGroup ActualModelEnd := ContinuousLinearMap.toNormedAddCommGroup
local instance actualMovingEndBasisGNormedSpace : NormedSpace ℝ ActualModelEnd := ContinuousLinearMap.toNormedSpace
local instance actualMovingEndBasisGOneNormedGroup : NormedAddCommGroup (Model 4 →L[ℝ] ActualModelEnd) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance actualMovingEndBasisGOneNormedSpace : NormedSpace ℝ (Model 4 →L[ℝ] ActualModelEnd) :=
  ContinuousLinearMap.toNormedSpace
open GG24 GG25Axis GG14 GG16 GG24Overlap
open GG13StrictEndLocation
variable {p : Completion.Surface d.disk}
open GG21PhysicalCoefficient
open GG21NativeTransportCoefficient GG21PhysicalODEReadback
open GG21ModelDerivative
open GG21EndMatrixDictionary GG21EndAlong GG21EndAdjoint
open KnotHolonomy.Analysis.SU2AngularConnection
open GG21EndFrame
include hPositive D20 in
theorem genuine_Cartan_as_local_smooth_combination [NeZero n] (q : physicalEndOpen S.completion true) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
    ∃ (T : Fin (Module.finrank ℝ AdjointModel) → Section S.bundle)
      (c : Fin (Module.finrank ℝ AdjointModel) → physicalEndOpen S.completion true → ℝ),
      (∀ j,SmoothSection S.bundle S.adjoint (T j)) ∧
      (∀ j,ContMDiffAt (𝓡 4) 𝓘(ℝ,ℝ) ∞ (c j) q) ∧
      ∀ᶠ y in 𝓝 q, (∑ j,c j y • T j y.val)=descendedOriginalCartan x d S hS hAb anchor y := by
  classical
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI : NormedRing (AdjointModel →L[ℝ] AdjointModel) := ContinuousLinearMap.toNormedRing
  let b := Module.finBasis ℝ AdjointModel
  obtain ⟨T,st,values,sm⟩ := actual_smooth_sections_realize_every_original_end_frame x d S true q b
  let L := fun j=>(b.coord j).toContinuousLinearMap
  let K := fun y : physicalEndOpen S.completion true => ∑ j,(L j).smulRight (originalAdjointEndFrame S.bundle true y.val y.property (T j y.val))
  have k1 : K q=1 := by
    apply ContinuousLinearMap.ext; intro v
    change (∑ j,(L j).smulRight (originalAdjointEndFrame S.bundle true q.val q.property (T j q.val))) v=v
    simp only [ContinuousLinearMap.sum_apply,ContinuousLinearMap.smulRight_apply,values]
    exact b.sum_repr v
  have sk : ContMDiffAt (𝓡 4) 𝓘(ℝ,AdjointModel →L[ℝ] AdjointModel) ∞ K q := by
    apply ContMDiffAt.sum; intro j _
    exact ((ContinuousLinearMap.smulRightL ℝ AdjointModel AdjointModel) (L j)).contDiff.comp_contMDiffAt (sm j)
  have si : ContMDiffAt (𝓡 4) 𝓘(ℝ,AdjointModel →L[ℝ] AdjointModel) ∞ (fun y=>Ring.inverse (K y)) q := by
    have hh : ContDiffAt ℝ ∞ (Ring.inverse : (AdjointModel →L[ℝ] AdjointModel) → (AdjointModel →L[ℝ] AdjointModel)) (K q) := by
      rw [k1]; exact contDiffAt_ringInverse ℝ (1 : (AdjointModel →L[ℝ] AdjointModel)ˣ)
    exact hh.comp_contMDiffAt sk
  have hs : ContMDiffAt (𝓡 4) 𝓘(ℝ,AdjointModel) ∞ (actualCartanEndValue x d S hS hAb anchor) q := by
    have dproj := (endBoundary_contMDiffAt S.completion true q q.val q.property).comp q contMDiff_subtype_val.contMDiffAt
    have h := ((original_boundary_Cartan_smooth x d S hS hAb hPositive anchor D20).contMDiffAt).comp q dproj
    apply h.congr_of_eventuallyEq; apply Filter.Eventually.of_forall; intro y
    rw [actual_cartan_product_readback x d S hS hAb hPositive anchor D20,actualPhysicalProjection_originalBoundary S.completion true q y]
    rfl
  let A := actualCartanEndValue x d S hS hAb anchor
  let c := fun j (y : physicalEndOpen S.completion true)=>L j (Ring.inverse (K y) (A y))
  refine ⟨T,c,st,fun j=>(L j).contDiff.comp_contMDiffAt (si.clm_apply hs),?_⟩
  have u0 : IsUnit (K q) := k1 ▸ isUnit_one
  have ou : IsOpen {a : AdjointModel →L[ℝ] AdjointModel | IsUnit a} := Units.isOpen
  have near : ∀ᶠ y in 𝓝 q, IsUnit (K y) := sk.continuousAt (ou.mem_nhds u0)
  filter_upwards [near] with y hy
  apply (originalAdjointEndFrame S.bundle true y.val y.property).injective
  rw [map_sum]
  simp only [map_smul]
  have eq := congrArg (fun f : AdjointModel →L[ℝ] AdjointModel=>f (A y)) (Ring.mul_inverse_cancel (K y) hy)
  change (∑ j,(L j).smulRight (originalAdjointEndFrame S.bundle true y.val y.property (T j y.val))) ((Ring.inverse (K y)) (A y))=A y at eq
  simpa only [c,A,actualCartanEndValue,ContinuousLinearMap.sum_apply,ContinuousLinearMap.smulRight_apply] using eq
#print axioms genuine_Cartan_as_local_smooth_combination
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25Canonical
