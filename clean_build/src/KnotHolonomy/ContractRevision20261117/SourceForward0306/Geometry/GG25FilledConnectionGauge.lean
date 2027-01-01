import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25OriginalConnectionGauge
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
include hAb hPositive D20 post in
theorem originalOutgoingConnectionOnFilledLift (t₀ : Model 4) (h₀ : t₀∈U) :
    ∃ (u v : Model 4→Model 4) (dat : PairedPosting x d S p₁ p₂ u v), ∀ t∈U,
      u =ᶠ[𝓝 t] id ∧ v =ᶠ[𝓝 t] boxTotal f ∧ ∀ w l,
      fderiv ℝ (fun y=>gaugeAlong x d S p₁ p₂ u v dat y l) t w +
        actualReferenceCoverCoefficients S hS p₂ (boxTotal f t) (fderiv ℝ (boxTotal f) t w)
          (gaugeAlong x d S p₁ p₂ u v dat t l) =
        gaugeAlong x d S p₁ p₂ u v dat t (actualReferenceCoverCoefficients S hS p₁ t w l) := by
  let u := actualCoordinateTotalizer U t₀
  let v := boxTotal f ∘ u
  let dat : PairedPosting x d S p₁ p₂ u v := outgoingPosting x d S p₁ p₂ f post t₀ h₀
  refine ⟨u,v,dat,?_⟩
  intro t ht
  have e₁ := actualCoordinateTotalizer_germ U (outgoingPuncture_open x d S p₁ p₂ f post) t₀ t ht
  have e₂ := e₁.fun_comp (boxTotal f)
  have c₁ : ContDiffAt ℝ ∞ u t := contDiffAt_id.congr_of_eventuallyEq e₁
  have c₂ : ContDiffAt ℝ ∞ v t := (actualBoxLift_punctured_smooth x d S p₁ p₂ hS.metric.1 f post t ht.1 ht.2.1).congr_of_eventuallyEq e₂
  refine ⟨e₁,e₂,?_⟩
  intro w l
  have P := actualBox_post_at x d S p₁ p₂ f post (u t) (actualCoordinateTotalizer_mem U t₀ h₀ t).1
  have H := originalConnectionGauge x d S p₁ p₂ u v hS hAb hPositive anchor D20 dat t w l c₁ c₂ P.1.2 P.2.1.2
  change fderiv ℝ (fun y=>gaugeAlong x d S p₁ p₂ u v dat y l) t w +
    actualReferenceCoverCoefficients S hS p₂ (v t) (fderiv ℝ v t w) (gaugeAlong x d S p₁ p₂ u v dat t l) =
    gaugeAlong x d S p₁ p₂ u v dat t (actualReferenceCoverCoefficients S hS p₁ (u t) (fderiv ℝ u t w) l) at H
  have h1 : u =ᶠ[𝓝 t] id := e₁
  have h2 : v =ᶠ[𝓝 t] boxTotal f := e₂
  rwa [h1.eq_of_nhds,h2.eq_of_nhds,h1.fderiv_eq,h2.fderiv_eq,fderiv_id] at H
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25Canonical
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25Canonical.originalOutgoingConnectionOnFilledLift
