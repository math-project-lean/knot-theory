import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25PhysicalLiftAxisSmooth
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25GluedFieldConnection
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
local notation "U" => outgoingPuncture x d S p₁ (a:=a) (r:=r)




open GG21AdjointConjugation
local instance completeCoeffNormedGroup : NormedAddCommGroup ActualModelEnd := ContinuousLinearMap.toNormedAddCommGroup
local instance completeCoeffNormedSpace : NormedSpace ℝ ActualModelEnd := ContinuousLinearMap.toNormedSpace
local instance fullOneNormedGroup : NormedAddCommGroup (Model 4 →L[ℝ] ActualModelEnd) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance fullOneNormedSpace : NormedSpace ℝ (Model 4 →L[ℝ] ActualModelEnd) :=
  ContinuousLinearMap.toNormedSpace
def originalExtendedRHS (J : Model 4 → ActualModelEnd) (t w : Model 4) (l : AdjointModel) :=
  J t (actualReferenceCoverCoefficients S hS p₁ t w l) -
  actualReferenceCoverCoefficients S hS p₂ (boxTotal f t) (fderiv ℝ (boxTotal f) t w) (J t l)
include post in
theorem sameGaugeRHS_continuous (J : Model 4 → ActualModelEnd) (c : Model 4) (fit : boxFits a r c)
    (jc : ContinuousAt J c) (smooth : ContDiffAt ℝ ∞ (boxTotal f) c) (w : Model 4) (l : AdjointModel) :
    ContinuousAt (fun t => originalExtendedRHS x d S p₁ p₂ hS f J t w l) c := by
  have pos := actualBox_post_at x d S p₁ p₂ f post c fit
  have A := (actualReferenceCoverCoefficients_smooth S hS p₁).continuousOn.continuousAt
    ((uniformizingSource_isOpen S.completion n C₁).mem_nhds pos.1.1)
  have B := ((actualReferenceCoverCoefficients_smooth S hS p₂).continuousOn.continuousAt
    ((uniformizingSource_isOpen S.completion n C₂).mem_nhds pos.2.1.1)).comp smooth.continuousAt
  have dw := (smooth.fderiv_right (m:=∞) (by simp)).continuousAt.clm_apply (continuousAt_const (y:=w))
  exact (jc.clm_apply ((A.clm_apply continuousAt_const).clm_apply continuousAt_const)).sub
    ((B.clm_apply dw).clm_apply (jc.clm_apply continuousAt_const))
include hS hAb hPositive D20 post in
theorem sameGaugeRHS_glued (t₀ : Model 4) (h₀ : t₀∈U) :
    ∃ (O : Set (Model 4)) (J : Model 4 → ActualModelEnd), IsOpen O ∧
      (∀ c, boxFits a r c → F₁ c ∈ actualEndOpen S.completion true → c∈O) ∧
      ContinuousOn J O ∧
      (∀ c∈O, boxFits a r c → ContDiffAt ℝ ∞ (boxTotal f) c → ∀ w l,
        ContinuousAt (fun t => originalExtendedRHS x d S p₁ p₂ hS f J t w l) c) ∧
      (∀ t∈U, ∀ w l, fderiv ℝ (fun y => J y l) t w = originalExtendedRHS x d S p₁ p₂ hS f J t w l) ∧
      ∀ t∈O, ∃ E : AdjointModel ≃ₗᵢ[ℝ] AdjointModel, (∀ l, E l=J t l) ∧
        ∀ i j, E (GG16.actualModelBracket i j)=GG16.actualModelBracket (E i) (E j) := by
  obtain ⟨O,J,oo,inside,jc,frame,conn⟩ := actual_glued_original_connection x d S p₁ p₂ hS hAb hPositive anchor D20 f post t₀ h₀
  exact ⟨O,J,oo,inside,jc,fun c co fit sm w l => sameGaugeRHS_continuous x d S p₁ p₂ hS f post J c fit
    (jc.continuousAt (oo.mem_nhds co)) sm w l,fun t ht w l => eq_sub_of_add_eq (conn t ht w l),frame⟩
#print axioms sameGaugeRHS_glued
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25Canonical
