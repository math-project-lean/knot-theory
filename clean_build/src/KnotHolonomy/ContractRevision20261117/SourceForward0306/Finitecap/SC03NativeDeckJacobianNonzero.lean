import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC03ActualDeckTransitionCharts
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
open SC02

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
local notation "M" => ActualCapInterior x d n hn
local notation "I4" => 𝓘(ℝ,E4)
local notation "σ" => capInteriorPositiveDeckHomeomorph x d n hn
local notation "T" => nativeDeckTransition x d n hn

theorem nativeDeckTransition_symm_smooth (f : M ≃ₜ M) (p q : M)
    (hf : letI := capInteriorEuclideanChartedSpace x d n hn; ContMDiff I4 I4 ∞ f.symm) :
    ContDiffOn ℝ ∞ (T f p q).symm (T f p q).target := by
  have hSub : (T f p q).target ⊆ (T f.symm q p).source := by
    intro z hz
    have hz' := (T f p q).map_target hz
    rw [nativeDeckTransition_source] at hz' ⊢
    have hq : z ∈ (sc02Chart x d n hn q).target := hz.1
    refine ⟨hq,?_⟩
    exact hz.2.2
  exact ((nativeDeckTransition_contDiffOn x d n hn f.symm q p hf).mono hSub).congr (fun _ _ => rfl)

theorem nativeDeckTransition_det_ne_zero (f : M ≃ₜ M) (p q : M)
    (hf : letI := capInteriorEuclideanChartedSpace x d n hn; ContMDiff I4 I4 ∞ f)
    (hi : letI := capInteriorEuclideanChartedSpace x d n hn; ContMDiff I4 I4 ∞ f.symm)
    (z : E4) (hz : z ∈ (T f p q).source) :
    (fderiv ℝ (T f p q) z).det ≠ 0 := by
  let A := T f p q
  let P := fderiv ℝ A z
  let Q := fderiv ℝ A.symm (A z)
  have hp : HasFDerivAt A P z :=
    (((nativeDeckTransition_contDiffOn x d n hn f p q hf).contDiffAt
      (A.open_source.mem_nhds hz)).differentiableAt (by simp)).hasFDerivAt
  have hq : HasFDerivAt A.symm Q (A z) :=
    (((nativeDeckTransition_symm_smooth x d n hn f p q hi).contDiffAt
      (A.open_target.mem_nhds (A.map_source hz))).differentiableAt (by simp)).hasFDerivAt
  have he : (⇑A.symm ∘ A) =ᶠ[𝓝 z] id := by
    filter_upwards [A.open_source.mem_nhds hz] with y hy
    exact A.left_inv hy
  have hI : Q.comp P = (1 : E4 →L[ℝ] E4) := by
    rw [←(hq.comp z hp).fderiv,he.fderiv_eq,fderiv_id]
    rfl
  intro hP
  change P.det = 0 at hP
  have h := congrArg (fun L : E4 →L[ℝ] E4 => L.det) hI
  change LinearMap.det (Q.toLinearMap.comp P.toLinearMap) =
    LinearMap.det (LinearMap.id : E4 →ₗ[ℝ] E4) at h
  change LinearMap.det P.toLinearMap = 0 at hP
  rw [LinearMap.det_comp,hP,mul_zero] at h
  change 0 = LinearMap.det (LinearMap.id : E4 →ₗ[ℝ] E4) at h
  rw [LinearMap.det_id] at h
  exact zero_ne_one h

theorem actualDeckTransition_det_ne_zero (p q : M) (z : E4)
    (hz : z ∈ (T σ p q).source) :
    (fderiv ℝ (T σ p q) z).det ≠ 0 :=
  nativeDeckTransition_det_ne_zero x d n hn σ p q
    (retainedPositiveDeck_smooth x d n hn) (retainedPositiveDeck_inverse_smooth x d n hn) z hz

#print axioms actualDeckTransition_det_ne_zero
end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC03
