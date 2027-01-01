import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25ActualOutgoingPosting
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
theorem actualOutgoing_sameSeed (t y : Model 4) (v : V S hS hAb anchor) :
    J y (A₁ t v y)=A₂ t v y := by
  apply change_of_heq
  let Q₁ := actualNativeEndPoint x d S p₁ g₁ dat.o₁ dat.e₁
  let Q₂ := actualNativeEndPoint x d S p₂ g₂ dat.o₂ dat.e₂
  have same (y) : Q₁ y=Q₂ y := Subtype.ext (dat.eq y)
  simp only [actualLocalCanonicalNativeColumn,actualNativeFrameParameter, LinearIsometryEquiv.symm_apply_apply]
  change HEq (actualCanonicalPhysicalFrame x d S hS hAb anchor (actualBranchSheet x d S (Q₁ t) (Q₁ y)) v)
    (actualCanonicalPhysicalFrame x d S hS hAb anchor (actualBranchSheet x d S (Q₂ t) (Q₂ y)) v)
  rw [same t,same y]
include hPositive D20 in
theorem actualOutgoing_signedGauge [NeZero n] (t : Model 4) (hg : ContDiffAt ℝ ∞ g₁ t) (b₁ b₂ : Model 4)
    (h₁ : t∈actualLocalColumnDomain x d S p₁ g₁ dat.o₁ dat.e₁ b₁)
    (h₂ : t∈actualLocalColumnDomain x d S p₂ g₂ dat.o₂ dat.e₂ b₂) :
    ∃ k : ℕ, k<n ∧ ∀ᶠ y in 𝓝 t, ∀ v : V S hS hAb anchor,
        J y (A₁ b₁ v y)=A₂ b₂ (R (k:ZMod n) v) y ∧ Jrev y (A₂ b₂ v y)=A₁ b₁ (R (-(k:ZMod n)) v) y := by
  let Q₁ := actualNativeEndPoint x d S p₁ g₁ dat.o₁ dat.e₁
  let Q₂ := actualNativeEndPoint x d S p₂ g₂ dat.o₂ dat.e₂
  have same (y) : Q₁ y=Q₂ y := Subtype.ext (dat.eq y)
  obtain ⟨k,hk,H⟩ := actualDistinctChart_signedColumnReadback x d S p₁ p₂ g₁ g₂ dat.o₁ dat.o₂ dat.e₁ dat.e₂
    b₁ b₂ t hS hAb hPositive anchor D20 h₁ h₂ hg (Filter.Eventually.of_forall same)
  refine ⟨k,hk,?_⟩
  filter_upwards [H] with y hy
  intro v
  exact ⟨change_of_heq x d S p₁ p₂ _ _ (dat.eq y) _ _ (hy v).1.symm,
    change_of_heq x d S p₂ p₁ _ _ (dat.eq y).symm _ _ (hy v).2.symm⟩
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25Canonical
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25Canonical.actualOutgoing_sameSeed
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25Canonical.actualOutgoing_signedGauge
