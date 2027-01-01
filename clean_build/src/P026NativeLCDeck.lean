import P026NativeLCOperator

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter
open scoped Topology ContDiff BigOperators
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P026LC
universe u
variable {M : Type u} [TopologicalSpace M] (A : NativeAtlasData M)
  (L : NativeAtlasLaws A) (g : NativeMetricData A)

theorem native_deck_fderiv (i : A.Chart) (k : ZMod (A.order i))
    (z : A.Model) (hz : z ∈ A.domain i) :
    fderiv ℝ (A.deck i k) z = (A.deckDerivative i k z).toContinuousLinearMap :=
  ((A.deckDerivative_eq i k z hz).trans (fderivWithin_of_isOpen (A.domain_open i) hz)).symm

include L

/-- Deck naturality is obtained from the already present actual deck arrow,
with equality of the true first and second derivatives on its open domain. -/
theorem nativeLC_deck (i : A.Chart) (k : ZMod (A.order i))
    (z : A.Model) (hz : z ∈ A.domain i) (v w : A.Model) :
    fderiv ℝ (A.deck i k) z (nativeLC A g i z v w) =
      fderiv ℝ (fderiv ℝ (A.deck i k)) z v w +
        nativeLC A g i (A.deck i k z)
          (fderiv ℝ (A.deck i k) z v) (fderiv ℝ (A.deck i k) z w) := by
  have hz' : z ∈ A.arrowDomain (L.deckArrow i k) := by
    simpa only [L.deckArrow_domain] using hz
  have h := nativeLC_change A g (L.deckArrow i k) z hz' v w
  have heq : A.arrow (L.deckArrow i k) =ᶠ[𝓝 z] A.deck i k := by
    filter_upwards [(A.domain_open i).mem_nhds hz] with y hy
    exact L.deckArrow_apply i k y hy
  have hd : fderiv ℝ (A.arrow (L.deckArrow i k)) z = fderiv ℝ (A.deck i k) z := heq.fderiv_eq
  have hdeq : fderiv ℝ (A.arrow (L.deckArrow i k)) =ᶠ[𝓝 z] fderiv ℝ (A.deck i k) := heq.fderiv
  have hdd : fderiv ℝ (fderiv ℝ (A.arrow (L.deckArrow i k))) z =
      fderiv ℝ (fderiv ℝ (A.deck i k)) z := hdeq.fderiv_eq
  simpa only [L.deckArrow_source,L.deckArrow_target,hd,hdd,heq.self_of_nhds] using h

#print axioms nativeLC_deck
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P026LC
end
