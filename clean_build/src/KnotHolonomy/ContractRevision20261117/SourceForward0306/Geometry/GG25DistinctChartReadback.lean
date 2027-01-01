import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25SignedPhysicalOverlap
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter
open scoped Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25Canonical
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.ContractRevision20261020.NativeEndParameterGeometry
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open GG20 GG22 GG24 GG01
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) {n : ℕ}
  (S : ASDSetup.Raw.{u} d.disk n x.omega)
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261020 PositiveWeightSupply GG13CoverNative GG13CoverLift
open scoped ContDiff
variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
variable (p₁ p₂ : Completion.Surface d.disk) (g₁ g₂ : P → Model 4)
  (o₁ : ∀ s,g₁ s∈OffAxisSource (G:=S.completion) n (S.atlas.charts p₁).chart)
  (o₂ : ∀ s,g₂ s∈OffAxisSource (G:=S.completion) n (S.atlas.charts p₂).chart)
  (e₁ : ∀ s,(coverPoint n (S.atlas.charts p₁).chart ⟨g₁ s,o₁ s⟩).val ∈ actualEndOpen S.completion true)
  (e₂ : ∀ s,(coverPoint n (S.atlas.charts p₂).chart ⟨g₂ s,o₂ s⟩).val ∈ actualEndOpen S.completion true)
  (u₁ u₂ t : P)
local notation "Q₁" => actualNativeEndPoint x d S p₁ g₁ o₁ e₁
local notation "Q₂" => actualNativeEndPoint x d S p₂ g₂ o₂ e₂
local notation "L₁" => actualNativeParameterLift x d S p₁ g₁ o₁ e₁
  (actualNativeSpatialBranch x d S p₁ g₁ o₁ e₁ u₁)
  (actualNativeSpatialBranch_projection x d S p₁ g₁ o₁ e₁ u₁)
local notation "L₂" => actualNativeParameterLift x d S p₂ g₂ o₂ e₂
  (actualNativeSpatialBranch x d S p₂ g₂ o₂ e₂ u₂)
  (actualNativeSpatialBranch_projection x d S p₂ g₂ o₂ e₂ u₂)


open KnotHolonomy.FullContracts20261013.ASDNormalConventions
set_option quotPrecheck false
open GG26CanonicalFibre GG21DiagonalAdjoint
variable (hS : S.GeometryConditions) (hAb : AbelianBoundary S)
  (hPositive : PositiveNormalConvention S) (anchor : Circle) (D20 : GG20Data x d S anchor)
local notation "C₁" => actualLocalCanonicalNativeColumn x d S hS hAb anchor p₁ g₁ o₁ e₁ u₁
local notation "C₂" => actualLocalCanonicalNativeColumn x d S hS hAb anchor p₂ g₂ o₂ e₂ u₂
local notation "I₁" => fun s => (S.atlas.charts p₁).fiberIsometry ⟨g₁ s,o₁ s⟩
local notation "I₂" => fun s => (S.atlas.charts p₂).fiberIsometry ⟨g₂ s,o₂ s⟩
local notation "R" => rho S hS hAb anchor
include hPositive D20 in
theorem actualDistinctChart_signedColumnReadback [NeZero n]
    (h₁ : t∈actualLocalColumnDomain x d S p₁ g₁ o₁ e₁ u₁)
    (h₂ : t∈actualLocalColumnDomain x d S p₂ g₂ o₂ e₂ u₂)
    (hg : ContDiffAt ℝ ∞ g₁ t) (hSame : Q₁ =ᶠ[𝓝 t] Q₂) :
    ∃ k : ℕ, k<n ∧ ∀ᶠ s in 𝓝 t, ∀ v : V S hS hAb anchor,
      HEq ((I₂ s).symm (C₂ (R (k : ZMod n) v) s)) ((I₁ s).symm (C₁ v s)) ∧
      HEq ((I₁ s).symm (C₁ (R (-(k : ZMod n)) v) s)) ((I₂ s).symm (C₂ v s)) := by
  have ht := hSame.eq_of_nhds
  have hb : Q₁ t∈actualPhysicalBranchDomain x d S.completion n (Q₂ u₂) := by rw [ht]; exact h₂
  obtain ⟨k,hk,H⟩ := actualFrame_overlap_signedLabel x d S hS hAb hPositive anchor D20
    (Q₁ u₁) (Q₂ u₂) (Q₁ t) h₁ hb
  refine ⟨k,hk,?_⟩
  filter_upwards [(actualNativeEndPoint_continuousAt x d S p₁ g₁ o₁ e₁ t hg) H,hSame] with s hs hq
  intro v
  simp only [actualLocalCanonicalNativeColumn, actualNativeFrameParameter, LinearIsometryEquiv.symm_apply_apply]
  change HEq (actualCanonicalPhysicalFrame x d S hS hAb anchor (actualBranchSheet x d S (Q₂ u₂) (Q₂ s)) _)
      (actualCanonicalPhysicalFrame x d S hS hAb anchor (actualBranchSheet x d S (Q₁ u₁) (Q₁ s)) _) ∧
    HEq (actualCanonicalPhysicalFrame x d S hS hAb anchor (actualBranchSheet x d S (Q₁ u₁) (Q₁ s)) _)
      (actualCanonicalPhysicalFrame x d S hS hAb anchor (actualBranchSheet x d S (Q₂ u₂) (Q₂ s)) _)
  rw [←hq]
  exact ⟨heq_of_eq (hs v).1,heq_of_eq (hs v).2⟩
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25Canonical
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25Canonical.actualDistinctChart_signedColumnReadback
