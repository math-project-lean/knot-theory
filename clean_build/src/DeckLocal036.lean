import DeckTrace036

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option quotPrecheck false
set_option maxHeartbeats 1740000
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
open Set
open Filter
open Topology
open MeasureTheory
open scoped ContDiff BigOperators
namespace Knot036.Chart
open Gaussian

open scoped Matrix Kronecker
open KnotHolonomy.ContractRevision20261117.SourceForward0306


variable {W : Set Plane} {T : Plane → Plane} {δ : TangentMat} {C : FibreConn}
  {H : ZeroMatrix}

theorem linear_read_deriv (hu : IsOpen W) (hd : EqOn T δ W) :
    EqOn (fderiv ℝ T) (fun _ => δ) W := by
  intro x hx
  have h : T =ᶠ[𝓝 x] ⇑δ := (hu.eventually_mem hx).mono fun _ hz => hd hz
  exact h.fderiv_eq.trans δ.hasFDerivAt.fderiv

theorem linear_read_second (hu : IsOpen W) (hd : EqOn T δ W) :
    EqOn (fderiv ℝ (fderiv ℝ T)) (fun _ => 0) W := by
  intro x hx
  have h : fderiv ℝ T =ᶠ[𝓝 x] (fun _ => δ) :=
    (hu.eventually_mem hx).mono fun _ hz => linear_read_deriv hu hd hz
  rw [h.fderiv_eq,fderiv_const_apply]

theorem linear_read_connection (hu : IsOpen W) (hd : EqOn T δ W)
    (Γ : TangentConn)
    (hg : ∀ z ∈ W, ∀ v u, fderiv ℝ T z (Γ z v u) = fderiv ℝ (fderiv ℝ T) z v u +
        Γ (T z) (fderiv ℝ T z v) (fderiv ℝ T z u)) :
    ∀ z ∈ W, ∀ v u, δ (Γ z v u) = Γ (δ z) (δ v) (δ u) := by
  intro z hz v u
  have h := hg z hz v u
  rw [linear_read_second hu hd hz,linear_read_deriv hu hd hz,hd hz] at h
  simpa only [ContinuousLinearMap.zero_apply,zero_add] using! h

theorem linear_read_parallel (hu : IsOpen W) (hd : EqOn T δ W)
    (hp : deckParallel W T C H) : deckParallel W δ C H := by
  intro z hz v
  rw [hp z hz v,hd hz, linear_read_deriv hu hd hz,δ.hasFDerivAt.fderiv]

theorem linear_natural {Z : ZeroMatrix} {a : FirstMatrix} {b : ZeroMatrix}
    (hu : IsOpen W) (hd : EqOn T δ W)
    (hN : ∀ f : Plane → Fibre, ContDiffOn ℝ ∞ f W → ∀ x ∈ W,
      operate a b (fun z => H z (f (T z))) x = Z x (operate a b f (T x))) :
    ∀ f : Plane → Fibre, ContDiffOn ℝ ∞ f W → ∀ x ∈ W,
      operate a b (fun z => H z (f (δ z))) x = Z x (operate a b f (δ x)) := by
  intro f hf x hx
  have h : (fun z => H z (f (T z))) =ᶠ[𝓝 x] (fun z => H z (f (δ z))) :=
    (hu.eventually_mem hx).mono fun z hz => by simp only [hd hz]
  have ht := hN f hf x hx
  unfold operate at ht ⊢
  simp only [h.fderiv_eq,hd hx] at ht
  exact ht

#print axioms linear_read_deriv
#print axioms linear_read_second
#print axioms linear_read_connection
#print axioms linear_read_parallel
#print axioms linear_natural
end Knot036.Chart
end
