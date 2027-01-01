import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25SmoothFibreEvaluation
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
def gaugeAlong (u v : Model 4 → Model 4) (dat : PairedPosting x d S p₁ p₂ u v) (y : Model 4) :=
  nativePhysicalChange x d S p₁ p₂ ⟨u y,dat.o₁ y⟩ ⟨v y,dat.o₂ y⟩ (dat.eq y)
def reciprocalSignedAt (u v : Model 4 → Model 4) (dat : PairedPosting x d S p₁ p₂ u v)
    (t : Model 4) :=
  ∀ b₁ b₂, t∈actualLocalColumnDomain x d S p₁ u dat.o₁ dat.e₁ b₁ →
  t∈actualLocalColumnDomain x d S p₂ v dat.o₂ dat.e₂ b₂ →
  ∃ k : ℕ,k<n ∧ ∀ᶠ y in 𝓝 t, ∀ l : V S hS hAb anchor,
    gaugeAlong x d S p₁ p₂ u v dat y (actualLocalCanonicalNativeColumn x d S hS hAb anchor p₁ u dat.o₁ dat.e₁ b₁ l y)=
      actualLocalCanonicalNativeColumn x d S hS hAb anchor p₂ v dat.o₂ dat.e₂ b₂ (rho S hS hAb anchor (k:ZMod n) l) y ∧
    nativePhysicalChange x d S p₂ p₁ ⟨v y,dat.o₂ y⟩ ⟨u y,dat.o₁ y⟩ (dat.eq y).symm
      (actualLocalCanonicalNativeColumn x d S hS hAb anchor p₂ v dat.o₂ dat.e₂ b₂ l y)=
      actualLocalCanonicalNativeColumn x d S hS hAb anchor p₁ u dat.o₁ dat.e₁ b₁ (rho S hS hAb anchor (-(k:ZMod n)) l) y
include hPositive D20 post in
theorem originalOutgoingGaugeOnFilledLift [NeZero n] (t₀ : Model 4) (h₀ : t₀∈U) :
    ∃ (u v : Model 4→Model 4) (dat : PairedPosting x d S p₁ p₂ u v), ∀ t∈U,
      u =ᶠ[𝓝 t] id ∧ v =ᶠ[𝓝 t] boxTotal f ∧
      (∀ w : AdjointModel, ContDiffAt ℝ ∞ (fun q : Model 4 × AdjointModel =>
        gaugeAlong x d S p₁ p₂ u v dat q.1 q.2) (t,w)) ∧
      reciprocalSignedAt x d S p₁ p₂ hS hAb anchor u v dat t := by
  let u := actualCoordinateTotalizer U t₀
  let v := boxTotal f ∘ u
  let dat : PairedPosting x d S p₁ p₂ u v := outgoingPosting x d S p₁ p₂ f post t₀ h₀
  refine ⟨u,v,dat,?_⟩
  intro t ht
  have e₁ := actualCoordinateTotalizer_germ U (outgoingPuncture_open x d S p₁ p₂ f post) t₀ t ht
  have e₂ := e₁.fun_comp (boxTotal f)
  have c₁ : ContDiffAt ℝ ∞ u t := contDiffAt_id.congr_of_eventuallyEq e₁
  have c₂ : ContDiffAt ℝ ∞ v t := (actualBoxLift_punctured_smooth x d S p₁ p₂ hS.metric.1 f post t ht.1 ht.2.1).congr_of_eventuallyEq e₂
  refine ⟨e₁,e₂,fun w=>actualOutgoing_gauge_jointSmooth x d S p₁ p₂ hS hAb hPositive anchor D20 u v dat t w c₁ c₂,?_⟩
  intro b₁ b₂ h₁ h₂
  exact actualOutgoing_signedGauge x d S p₁ p₂ u v hS hAb hPositive anchor D20 dat t c₁ b₁ b₂ h₁ h₂
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25Canonical
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25Canonical.originalOutgoingGaugeOnFilledLift
