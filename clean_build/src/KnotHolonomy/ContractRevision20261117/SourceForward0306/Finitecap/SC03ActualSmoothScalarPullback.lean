import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC03NativePullbackCoefficient
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC03RetainedExteriorDerivative
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Manifold Topology Filter
open scoped ContDiff Manifold Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC03
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceActualCapInteriorModel
open KnotHolonomy.ContractRevision20261114 SourceCapInteriorPositiveDeckHomeomorphism074 ActualCapInteriorProductForms075
open ActualCapComplexLinearDifferential030 NormedAlternatingPullbackSmooth075
open SC02

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
local notation "M" => ActualCapInterior x d n hn
local notation "Forms" => capComplexSmoothSubmodule x d n hn
local notation "C" => sc02Chart x d n hn
local notation "I4" => 𝓘(ℝ,E4)
local notation "T" => nativeDeckTransition x d n hn

def nativeScalarPullback (h : M ≃ₜ M)
    (hs : letI := capInteriorEuclideanChartedSpace x d n hn; ContMDiff I4 I4 ∞ h)
    (k : ℕ) (a : Forms k) : Forms k := by
  letI := capInteriorEuclideanChartedSpace x d n hn
  refine ⟨fun r => (a.val (h r)).compContinuousLinearMap (mfderiv I4 I4 h r), ?_⟩
  intro p z hz
  let e := C p
  let q := h (e.symm z)
  let g := C q
  let Ψ := T h p q
  have hq : q ∈ g.source := mem_chart_source E4 q
  have hΨ : z ∈ Ψ.source := by
    rw [nativeDeckTransition_source]
    exact ⟨hz,hq⟩
  have hsub : Ψ.source ⊆ e.target := by
    rw [nativeDeckTransition_source]
    exact inter_subset_left
  have hTs := nativeDeckTransition_contDiffOn x d n hn h p q hs
  have hA := retainedCoordinate_smooth x d n hn k a q
  have hcomp : ContDiffOn ℝ ∞ (fun y => retainedCoordinate x d n hn k a q (Ψ y)) Ψ.source :=
    hA.comp hTs (fun y hy => (Ψ.map_source hy).1)
  have hDt : ContDiffOn ℝ ∞ (fderiv ℝ Ψ) Ψ.source :=
    hTs.fderiv_of_isOpen Ψ.open_source (by simp)
  have hS := alternatingPullback_contDiffOn k
    (fun y => retainedCoordinate x d n hn k a q (Ψ y)) (fderiv ℝ Ψ) Ψ.source hcomp hDt
  apply (hS.contDiffAt (Ψ.open_source.mem_nhds hΨ)).contDiffWithinAt.congr_of_eventuallyEq
  · filter_upwards [mem_nhdsWithin_of_mem_nhds (Ψ.open_source.mem_nhds hΨ)] with y hy
    have hy' : y ∈ e.target ∧ h (e.symm y) ∈ g.source :=
      by rw [nativeDeckTransition_source] at hy; exact hy
    have H : g.symm (Ψ y) = h (e.symm y) := g.left_inv hy'.2
    have hJ := nativeDeckTransition_tangent x d n hn h p q y hs hy
    ext v
    change (a.val (h (e.symm y)) : E4 [⋀^Fin k]→L[ℝ] ℂ)
        (fun i => ((mfderiv I4 I4 h (e.symm y) : E4 →L[ℝ] E4).comp (mfderiv I4 I4 e.symm y)) (v i)) =
       (a.val (g.symm (Ψ y)) : E4 [⋀^Fin k]→L[ℝ] ℂ)
        (fun i => ((mfderiv I4 I4 g.symm (Ψ y) : E4 →L[ℝ] E4).comp (fderiv ℝ Ψ y)) (v i))
    rw [hJ,H]
    rfl
  · have H : g.symm (Ψ z) = h (e.symm z) := g.left_inv hq
    have hJ := nativeDeckTransition_tangent x d n hn h p q z hs hΨ
    ext v
    change (a.val (h (e.symm z)) : E4 [⋀^Fin k]→L[ℝ] ℂ)
        (fun i => ((mfderiv I4 I4 h (e.symm z) : E4 →L[ℝ] E4).comp (mfderiv I4 I4 e.symm z)) (v i)) =
       (a.val (g.symm (Ψ z)) : E4 [⋀^Fin k]→L[ℝ] ℂ)
        (fun i => ((mfderiv I4 I4 g.symm (Ψ z) : E4 →L[ℝ] E4).comp (fderiv ℝ Ψ z)) (v i))
    rw [hJ,H]
    rfl

theorem nativeScalarPullback_apply (h : M ≃ₜ M)
    (hs : letI := capInteriorEuclideanChartedSpace x d n hn; ContMDiff I4 I4 ∞ h)
    (k : ℕ) (a : Forms k) (r : M) :
    letI := capInteriorEuclideanChartedSpace x d n hn
    (nativeScalarPullback x d n hn h hs k a).val r =
      (a.val (h r)).compContinuousLinearMap (mfderiv I4 I4 h r) := rfl

theorem nativeScalarPullback_support (h : M ≃ₜ M)
    (hs : letI := capInteriorEuclideanChartedSpace x d n hn; ContMDiff I4 I4 ∞ h)
    (k : ℕ) (a : Forms k) :
    retainedSupport x d n hn k (nativeScalarPullback x d n hn h hs k a) ⊆
      h ⁻¹' retainedSupport x d n hn k a := by
  apply closure_minimal _ ((retainedSupport_isClosed x d n hn k a).preimage h.continuous)
  intro p hp
  apply subset_closure
  intro hz
  apply hp
  rw [nativeScalarPullback_apply, hz]
  rfl

#print axioms nativeScalarPullback_apply
#print axioms nativeScalarPullback_support
end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC03
