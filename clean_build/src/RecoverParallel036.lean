import DeckTrace036

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option quotPrecheck false
set_option maxHeartbeats 1700000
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


theorem recover_parallel (W : Set Plane) (hu : IsOpen W)
    (C : FibreConn) (H : ZeroMatrix) (δ : Plane → Plane)
    (read : (Plane → Fibre) → Plane → Plane → Fibre)
    (hm : MapsTo δ W W) (hh : ContDiffOn ℝ ∞ H W)
    (hr : ∀ z ∈ W, ∀ f : Plane → Fibre, DifferentiableAt ℝ f z → ∀ u : Plane,
      read f z u = fderiv ℝ f z u + C z u (f z))
    (hp : ∀ z ∈ W, ∀ (v : Fibre) (u : Plane),
      read (fun t => H t v) z u = H z (read (fun _ => v) (δ z) (fderiv ℝ δ z u))) :
    deckParallel W δ C H := by
  intro y hy u
  have hH : DifferentiableAt ℝ H y :=
    (hh.contDiffAt (hu.mem_nhds hy)).differentiableAt (by simp)
  apply ContinuousLinearMap.ext
  intro v
  have hf := hH.clm_apply (differentiableAt_const v)
  have hf' : fderiv ℝ (fun t => H t v) y u = fderiv ℝ H y u v := by
    rw [fderiv_clm_apply hH (differentiableAt_const v)]
    simp
  have hx : fderiv ℝ (fun _ : Plane => v) (δ y) (fderiv ℝ δ y u) = 0 := by simp
  have hsum := hp y hy v u
  rw [hr y hy _ hf, hr _ (hm hy) _ (differentiableAt_const _), hf', hx, zero_add] at hsum
  exact eq_sub_of_add_eq hsum

#print axioms recover_parallel
end Knot036.Chart
end
