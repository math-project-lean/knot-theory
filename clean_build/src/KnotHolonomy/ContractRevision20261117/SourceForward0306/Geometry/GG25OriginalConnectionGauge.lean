import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25GaugeDerivative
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
variable (g₁ g₂ : Model 4→Model 4)
variable (hS : S.GeometryConditions) (hAb : AbelianBoundary S) (hPositive : PositiveNormalConvention S)
  (anchor : Circle) (D20 : GG20Data x d S anchor)
local notation "col" => actualLocalCanonicalNativeColumn x d S hS hAb anchor
local notation "R" => rho S hS hAb anchor
variable (dat : PairedPosting x d S p₁ p₂ g₁ g₂)
local notation "J" => fun y=>nativePhysicalChange x d S p₁ p₂ ⟨g₁ y,dat.o₁ y⟩ ⟨g₂ y,dat.o₂ y⟩ (dat.eq y)
local notation "Jrev" => fun y=>nativePhysicalChange x d S p₂ p₁ ⟨g₂ y,dat.o₂ y⟩ ⟨g₁ y,dat.o₁ y⟩ (dat.eq y).symm
local notation "A₁" => col p₁ g₁ dat.o₁ dat.e₁
local notation "A₂" => col p₂ g₂ dat.o₂ dat.e₂
include dat
include hAb hPositive D20 in
theorem originalConnectionGauge (t w : Model 4) (l : AdjointModel)
    (c₁ : ContDiffAt ℝ ∞ g₁ t) (c₂ : ContDiffAt ℝ ∞ g₂ t)
    (ht₁ : 1 < actualAttachedTime d.disk (actualNativeParameterPoint S p₁ g₁ dat.o₁ t).val)
    (ht₂ : 1 < actualAttachedTime d.disk (actualNativeParameterPoint S p₂ g₂ dat.o₂ t).val) :
    fderiv ℝ (fun y=>J y l) t w +
      actualReferenceCoverCoefficients S hS p₂ (g₂ t) (fderiv ℝ g₂ t w) (J t l) =
      J t (actualReferenceCoverCoefficients S hS p₁ (g₁ t) (fderiv ℝ g₁ t w) l) := by
  obtain ⟨v,hv⟩ := (actualColumnIso x d S hS hAb anchor p₁ g₁ dat.o₁ dat.e₁ t t).surjective l
  change A₁ t v t = l at hv
  subst l
  have e (y) := actualOutgoing_sameSeed x d S p₁ p₂ g₁ g₂ hS hAb anchor dat t y v
  have h₁ := actualLocalCanonicalNativeColumn_native_equation x d S hS hAb hPositive anchor D20 p₁ g₁ dat.o₁ dat.e₁ t t w v c₁
    (actualLocalColumnDomain_center x d S p₁ g₁ dat.o₁ dat.e₁ t) ht₁
  have h₂ := actualLocalCanonicalNativeColumn_native_equation x d S hS hAb hPositive anchor D20 p₂ g₂ dat.o₂ dat.e₂ t t w v c₂
    (actualLocalColumnDomain_center x d S p₂ g₂ dat.o₂ dat.e₂ t) ht₂
  have hh := movingGauge_derivative J (A₁ t v) t w
    ((actualOutgoing_gauge_jointSmooth x d S p₁ p₂ hS hAb hPositive anchor D20 g₁ g₂ dat t _ c₁ c₂).differentiableAt (by simp))
    ((actualLocalCanonicalNativeColumn_smoothAt x d S hS hAb hPositive anchor D20 p₁ g₁ dat.o₁ dat.e₁ t v c₁).differentiableAt (by simp))
  rw [funext e,eq_neg_of_add_eq_zero_left h₁,map_neg] at hh
  rw [eq_neg_of_add_eq_zero_left h₂] at hh
  rw [e t]
  abel_nf at *
  grind
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25Canonical
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25Canonical.originalConnectionGauge
