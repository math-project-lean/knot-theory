import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25OriginalCartanSpatialFibreReadbackOnly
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
local instance smoothPhysicalReadbackGNormedGroup : NormedAddCommGroup ActualModelEnd := ContinuousLinearMap.toNormedAddCommGroup
local instance smoothPhysicalReadbackGNormedSpace : NormedSpace ℝ ActualModelEnd := ContinuousLinearMap.toNormedSpace
local instance smoothPhysicalReadbackGOneNormedGroup : NormedAddCommGroup (Model 4 →L[ℝ] ActualModelEnd) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance smoothPhysicalReadbackGOneNormedSpace : NormedSpace ℝ (Model 4 →L[ℝ] ActualModelEnd) :=
  ContinuousLinearMap.toNormedSpace
open GG24 GG25Axis GG14 GG16 GG24Overlap
open GG13StrictEndLocation
variable {p : Completion.Surface d.disk}
open GG21PhysicalCoefficient

open GG21NativeTransportCoefficient GG21PhysicalODEReadback GG21ConjugationFunctor GG21DiagonalAdjoint
open KnotHolonomy.ContractRevision20261114.ActualSmoothScalarPeriod075
include hPositive D20 in
theorem original_boundary_Cartan_smooth [NeZero n] : ContMDiff (𝓡 3) 𝓘(ℝ,AdjointModel) ∞ (actualCartanBoundaryValue x d S hS hAb anchor) := by
  intro y
  let sec := actualPhysicalEndSection S.completion true
  let L := fun b=>actualPhysicalLocalLift x d S.completion n (sec y) (sec b)
  have cl : ContinuousAt L y := (actualPhysicalLocalLift_continuousAt x d S.completion n _).comp sec.continuous.continuousAt
  have pr (b) : actualBoundaryCoverProjection x d n (L b)=b := (actualPhysicalLocalLift_projection x d S.completion n _ _).trans (actualPhysicalEndProjection_section S.completion true _)
  let A := actualInitialCartanColour x d S hS hAb anchor
  let a := L y
  let P := actualSmoothScalarPhaseFamily S hAb true (actualBoundaryCoverProjection x d n a)
  have hp := P.phase_smooth.contMDiffAt (P.domain_isOpen.mem_nhds P.center_mem)
  have hpY : ContMDiffAt (𝓡 3) 𝓘(ℝ,ℝ) ∞ P.phase y :=
    Eq.mp (congrArg (fun z=>ContMDiffAt (𝓡 3) 𝓘(ℝ,ℝ) ∞ P.phase z) (pr y)) hp
  have hc := (actualCartan_exp_smooth A).contDiffAt.contMDiffAt.comp y hpY
  have hs := (actualChosenCoverModelFrame x d S hAb a).toContinuousLinearEquiv.contDiff.contDiffAt.contMDiffAt.comp y hc
  have germ := (actualChosenCoverModelFrame_germ x d S hS hAb hPositive anchor D20 a).comp_tendsto cl
  apply hs.congr_of_eventuallyEq; filter_upwards [germ] with b hb
  have hv := congrArg (fun Q : AdjointModel ≃ₗᵢ[ℝ] AdjointModel=>Q A) hb
  change actualChosenCoverModelFrame x d S hAb (L b) A=actualChosenCoverModelFrame x d S hAb a (cartanAdjoint (Circle.exp (P.phase (actualBoundaryCoverProjection x d n (L b)))) A) at hv
  have h1 := congrArg (actualCartanBoundaryValue x d S hS hAb anchor) (pr b).symm
  have h2 := trueBoundaryCartan_on_each_spatial_lift x d S hS hAb hPositive anchor D20 (L b)
  have h3 := congrArg (fun u=>actualChosenCoverModelFrame x d S hAb a (cartanAdjoint (Circle.exp (P.phase u)) A)) (pr b)
  exact h1.trans (h2.trans (hv.trans h3))
#print axioms original_boundary_Cartan_smooth
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25Canonical
