import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25OffAxisFibre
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
theorem sameFibreIso_of_heq {q q' : Complement S.completion} (e : q=q') (v : Fiber S.bundle q)
    (v' : Fiber S.bundle q') (h : HEq v v') : sameFibreIso x d S e v=v' := by
  subst q'; exact eq_of_heq h
theorem change_of_heq (z : OffAxisSource (G:=S.completion) n C₁) (w : OffAxisSource (G:=S.completion) n C₂)
    (e : coverPoint n C₁ z=coverPoint n C₂ w) (v v' : AdjointModel)
    (h : HEq (((S.atlas.charts p₁).fiberIsometry z).symm v) (((S.atlas.charts p₂).fiberIsometry w).symm v')) :
    nativePhysicalChange x d S p₁ p₂ z w e v=v' := by
  change (S.atlas.charts p₂).fiberIsometry w (sameFibreIso x d S e _)=v'
  exact (congrArg ((S.atlas.charts p₂).fiberIsometry w) (sameFibreIso_of_heq x d S e _ _ h)).trans (((S.atlas.charts p₂).fiberIsometry w).apply_symm_apply v')
variable {a : axisPlane} {r : ℝ} (f : C(axisBox a r,Model 4)) (post : axisBoxPosting x d S p₁ p₂ f)
variable (hS : S.GeometryConditions) (hAb : AbelianBoundary S) (hPositive : PositiveNormalConvention S)
  (anchor : Circle) (D20 : GG20Data x d S anchor)
local notation "U" => outgoingPuncture x d S p₁ (a:=a) (r:=r)
variable (z₀ : Model 4) (hz₀ : z₀∈U)
local notation "g₁" => actualCoordinateTotalizer U z₀
local notation "g₂" => boxTotal f ∘ g₁
local notation "col" => actualLocalCanonicalNativeColumn x d S hS hAb anchor
local notation "R" => rho S hS hAb anchor
structure PairedPosting (g h : Model 4→Model 4) where
  o₁ : ∀ y,g y∈OffAxisSource (G:=S.completion) n C₁
  o₂ : ∀ y,h y∈OffAxisSource (G:=S.completion) n C₂
  e₁ : ∀ y,(coverPoint n C₁ ⟨g y,o₁ y⟩).val∈actualEndOpen S.completion true
  e₂ : ∀ y,(coverPoint n C₂ ⟨h y,o₂ y⟩).val∈actualEndOpen S.completion true
  eq : ∀ y,coverPoint n C₁ ⟨g y,o₁ y⟩=coverPoint n C₂ ⟨h y,o₂ y⟩
include post in
def outgoingPosting (z₀ : Model 4) (ht : z₀ ∈ U) :
    PairedPosting x d S p₁ p₂ (actualCoordinateTotalizer U z₀) (boxTotal f ∘ actualCoordinateTotalizer U z₀) := by
  let g := actualCoordinateTotalizer U z₀
  have hu (y) := actualCoordinateTotalizer_mem U z₀ ht y
  choose o₁ o₂ E using fun y=>actualSeamOffData x d S p₁ p₂ f post (g y) (hu y).1 (hu y).2.1
  have e₁ (y) : (coverPoint n C₁ ⟨g y,o₁ y⟩).val∈actualEndOpen S.completion true := (hu y).2.2
  exact ⟨o₁,o₂,e₁,fun y=>(congrArg (fun q : Complement S.completion => q.val∈actualEndOpen S.completion true)
    (E y)).mp (e₁ y),E⟩
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25Canonical
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25Canonical.outgoingPosting
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25Canonical.change_of_heq
