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
open KnotHolonomy.ContractRevision20261114
open ActualCapInteriorProductForms075 ActualCapComplexLinearDifferential030
open SC02

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
local notation "M" => ActualCapInterior x d n hn
local notation "Forms" => capComplexSmoothSubmodule x d n hn
local notation "C" => sc02Chart x d n hn
local notation "I4" => 𝓘(ℝ,E4)

theorem retainedForm_eq_of_center_coordinates (k : ℕ) (a b : Forms k)
    (h : ∀ p : M, retainedCoordinate x d n hn k a p (C p p) =
        retainedCoordinate x d n hn k b p (C p p)) : a = b := by
  letI := capInteriorEuclideanChartedSpace x d n hn
  letI := capInteriorEuclideanIsManifold x d n hn
  apply Subtype.ext
  funext p
  let e := C p
  let z := e p
  have he : p ∈ e.source := mem_chart_source E4 p
  have hz : z ∈ e.target := e.map_source he
  have hEp : e.symm z = p := e.left_inv he
  have hE : MDifferentiableAt I4 I4 e p := ((contMDiffOn_chart (I := I4) (n := ∞) (x := p)).contMDiffAt (e.open_source.mem_nhds he)).mdifferentiableAt (by simp)
  have hE' : MDifferentiableAt I4 I4 e.symm z := ((contMDiffOn_chart_symm (I := I4) (n := ∞) (x := p)).contMDiffAt (e.open_target.mem_nhds hz)).mdifferentiableAt (by simp)
  have hev : (⇑e.symm ∘ e) =ᶠ[𝓝 p] id := by
    filter_upwards [e.open_source.mem_nhds he] with q hq
    exact e.left_inv hq
  let F : E4 →L[ℝ] E4 := mfderiv I4 I4 e p
  let G : E4 →L[ℝ] E4 := mfderiv I4 I4 e.symm z
  have hGF : G.comp F = (1 : E4 →L[ℝ] E4) := by
    have H : (mfderiv I4 I4 (⇑e.symm ∘ e) p : E4 →L[ℝ] E4) = mfderiv I4 I4 id p := hev.mfderiv_eq
    rw [mfderiv_comp p hE' hE,mfderiv_id] at H
    exact H
  have H := h p
  ext v
  have E := congrArg (fun A : E4 [⋀^Fin k]→L[ℝ] ℂ => A (F ∘ v)) H
  change (a.val (e.symm z) : E4 [⋀^Fin k]→L[ℝ] ℂ) (fun i => (G.comp F) (v i)) =
    (b.val (e.symm z) : E4 [⋀^Fin k]→L[ℝ] ℂ) (fun i => (G.comp F) (v i)) at E
  rw [hGF,hEp] at E
  exact E

#print axioms retainedForm_eq_of_center_coordinates
end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC03
