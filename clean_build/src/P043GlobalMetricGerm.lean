import P043EuclideanMetricPullback


/-! Equal actual local metric germs have the same Levi-Civita coefficient.
This is the identity-map case of the preserved two-slot pullback formula. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
open Set Function Filter
open scoped Topology ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043GlobalMetricGerm
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry P043EuclideanMetricPullback
variable {m : ℕ}
local notation "E" => Model m

theorem coefficient_eq (g h : E→E→L[ℝ]E→L[ℝ]ℝ) (z : E)
    (hg : ContDiffAt ℝ ∞ g z) (hh : ContDiffAt ℝ ∞ h z)
    (hgs : ∀v w,g z v w=g z w v) (hgp : ∀v,v≠0→0<g z v v)
    (hhs : ∀ᶠ y in 𝓝 z,∀v w,h y v w=h y w v)
    (hhp : ∀v,v≠0→0<h z v v) (he : g=ᶠ[𝓝 z]h) :
    coefficient g z=coefficient h z := by
  apply ContinuousLinearMap.ext
  intro v
  apply ContinuousLinearMap.ext
  intro w
  have hpull : ∀ᶠ y in 𝓝 z,∀a b,
      h (id y) (fderiv ℝ (id : E→E) y a) (fderiv ℝ (id : E→E) y b)=g y a b := by
    filter_upwards [he] with y hy
    intro a b
    simpa only [id_eq,fderiv_id,ContinuousLinearMap.id_apply] using
      congrArg (fun t : E→L[ℝ]E→L[ℝ]ℝ=>t a b) hy.symm
  have H := coefficient_pullback g h id z contDiffAt_id hg hh hgs hgp hhs hhp hpull v w
  have hD : fderiv ℝ (id : E→E) = fun _ => ContinuousLinearMap.id ℝ E := by
    funext y
    exact fderiv_id
  have hDD : fderiv ℝ (fderiv ℝ (id : E→E)) z = 0 := by
    rw [hD]
    exact fderiv_const_apply _
  simpa only [id_eq,hDD,fderiv_id,ContinuousLinearMap.id_apply,
    zero_apply,zero_add] using H

#print axioms coefficient_eq
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043GlobalMetricGerm
