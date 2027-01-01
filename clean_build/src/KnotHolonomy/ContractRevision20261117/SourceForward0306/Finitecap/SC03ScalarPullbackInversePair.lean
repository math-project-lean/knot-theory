import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC03ActualSmoothScalarPullback
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Manifold Topology
open scoped ContDiff Manifold Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC03
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceActualCapInteriorModel
open KnotHolonomy.ContractRevision20261114 SourceCapInteriorPositiveDeckHomeomorphism074 ActualCapInteriorProductForms075
open ActualCapComplexLinearDifferential030
open SC02

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
local notation "M" => ActualCapInterior x d n hn
local notation "Forms" => capComplexSmoothSubmodule x d n hn
local notation "I4" => 𝓘(ℝ,E4)
local notation "PB" => nativeScalarPullback x d n hn

theorem nativeScalarPullback_inverse_pair (f : M ≃ₜ M)
    (hf : letI := capInteriorEuclideanChartedSpace x d n hn; ContMDiff I4 I4 ∞ f)
    (hi : letI := capInteriorEuclideanChartedSpace x d n hn; ContMDiff I4 I4 ∞ f.symm)
    (k : ℕ) (a : Forms k) :
    PB f hf k (PB f.symm hi k a) = a := by
  letI := capInteriorEuclideanChartedSpace x d n hn
  letI := capInteriorEuclideanIsManifold x d n hn
  apply Subtype.ext
  funext p
  ext v
  let F : E4 →L[ℝ] E4 := mfderiv I4 I4 f p
  let G : E4 →L[ℝ] E4 := mfderiv I4 I4 f.symm (f p)
  have he : (⇑f.symm ∘ f) = id := funext f.symm_apply_apply
  have hI : G.comp F = (1 : E4 →L[ℝ] E4) := by
    have h := mfderiv_comp p (hi.contMDiffAt.mdifferentiableAt (by simp) :
      MDifferentiableAt I4 I4 f.symm (f p))
      (hf.contMDiffAt.mdifferentiableAt (by simp) : MDifferentiableAt I4 I4 f p)
    rw [he,mfderiv_id] at h
    exact h.symm
  change (a.val (f.symm (f p)) : E4 [⋀^Fin k]→L[ℝ] ℂ)
    (fun i => (G.comp F) (v i)) = a.val p v
  rw [hI,f.symm_apply_apply]
  rfl

#print axioms nativeScalarPullback_inverse_pair
end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC03
