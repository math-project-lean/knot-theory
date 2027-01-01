import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25SmoothCommonBase
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter
open scoped Topology ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25Canonical
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.ContractRevision20261020 NativeEndParameterGeometry PositiveWeightSupply
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.Development ReferenceConnection SingularAnalysis.NormalCone
open GG17 GG20 GG22 GG24 GG01 GG13CoverNative
universe u

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) {n : ℕ}
  (S : ASDSetup.Raw.{u} d.disk n x.omega)
  (p₁ p₂ : Completion.Surface d.disk) (g₁ : P → Model 4)
  (o₁ : ∀ s,g₁ s∈OffAxisSource (G:=S.completion) n (S.atlas.charts p₁).chart)
  (e₁ : ∀ s,(coverPoint n (S.atlas.charts p₁).chart ⟨g₁ s,o₁ s⟩).val ∈ actualEndOpen S.completion true)
local notation "Q" => actualNativeEndPoint x d S p₁ g₁ o₁ e₁
set_option quotPrecheck false
local notation "C" => (S.atlas.charts p₂).chart


open KnotHolonomy.FullContracts20261013.ASDNormalConventions GG26CanonicalFibre
variable (hS : S.GeometryConditions) (hAb : AbelianBoundary S)
  (hPositive : PositiveNormalConvention S) (anchor : Circle) (D20 : GG20Data x d S anchor)
local notation "A" => actualLocalCanonicalNativeColumn x d S hS hAb anchor
local notation "I₁" => fun s => (S.atlas.charts p₁).fiberIsometry ⟨g₁ s,o₁ s⟩
local notation "R" => rho S hS hAb anchor
include hPositive D20 in
theorem actualSmoothDistinctChart_signedPhysicalReadback [NeZero n] (t : P)
    (hg : ContDiffAt ℝ ∞ g₁ t)
    (z₂ : Model 4) (ho : z₂∈OffAxisSource (G:=S.completion) n C)
    (hq : uniformizingMap S.completion n C z₂ = (Q t).val.val) :
    ∃ (g₂ : P → Model 4) (o₂ : ∀ s,g₂ s∈OffAxisSource (G:=S.completion) n C)
      (e₂ : ∀ s,(coverPoint n C ⟨g₂ s,o₂ s⟩).val ∈ actualEndOpen S.completion true),
      g₂ t=z₂ ∧ ContDiffAt ℝ ∞ g₂ t ∧ Q =ᶠ[𝓝 t] actualNativeEndPoint x d S p₂ g₂ o₂ e₂ ∧
      (∀ᶠ s in 𝓝 t, ∀ v : V S hS hAb anchor,
        HEq (((S.atlas.charts p₂).fiberIsometry ⟨g₂ s,o₂ s⟩).symm (A p₂ g₂ o₂ e₂ t v s))
          ((I₁ s).symm (A p₁ g₁ o₁ e₁ t v s))) ∧
      ∀ u₁ u₂ : P, t∈actualLocalColumnDomain x d S p₁ g₁ o₁ e₁ u₁ →
        t∈actualLocalColumnDomain x d S p₂ g₂ o₂ e₂ u₂ →
        ∃ k : ℕ, k<n ∧ ∀ᶠ s in 𝓝 t, ∀ v : V S hS hAb anchor,
          HEq (((S.atlas.charts p₂).fiberIsometry ⟨g₂ s,o₂ s⟩).symm
            (A p₂ g₂ o₂ e₂ u₂ (R (k : ZMod n) v) s)) ((I₁ s).symm (A p₁ g₁ o₁ e₁ u₁ v s)) ∧
          HEq ((I₁ s).symm (A p₁ g₁ o₁ e₁ u₁ (R (-(k : ZMod n)) v) s))
            (((S.atlas.charts p₂).fiberIsometry ⟨g₂ s,o₂ s⟩).symm (A p₂ g₂ o₂ e₂ u₂ v s)) := by
  obtain ⟨g₂,o₂,e₂,hz,hgs,H⟩ := exists_smoothActualCommonBase_nativeRepresentative x d S p₁ p₂ g₁ o₁ e₁
    (Nat.pos_of_ne_zero (NeZero.ne n)) t hg z₂ ho hq
  refine ⟨g₂,o₂,e₂,hz,hgs,H,?_,?_⟩
  · let Q₂ := actualNativeEndPoint x d S p₂ g₂ o₂ e₂
    have ht : Q t=Q₂ t := H.eq_of_nhds
    filter_upwards [H] with s hs
    intro v
    simp only [actualLocalCanonicalNativeColumn, actualNativeFrameParameter, LinearIsometryEquiv.symm_apply_apply]
    change HEq (actualCanonicalPhysicalFrame x d S hS hAb anchor (actualBranchSheet x d S (Q₂ t) (Q₂ s)) v)
      (actualCanonicalPhysicalFrame x d S hS hAb anchor (actualBranchSheet x d S (Q t) (Q s)) v)
    change Q s=Q₂ s at hs
    rw [←ht,←hs]
  · intro u₁ u₂ h₁ h₂
    exact actualDistinctChart_signedColumnReadback x d S p₁ p₂ g₁ g₂ o₁ o₂ e₁ e₂ u₁ u₂ t
      hS hAb hPositive anchor D20 h₁ h₂ hg H
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25Canonical
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25Canonical.actualSmoothDistinctChart_signedPhysicalReadback
