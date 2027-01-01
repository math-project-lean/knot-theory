import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC03ActualDeckTransitionCharts
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC02
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Manifold Topology Filter
open scoped ContDiff Manifold Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC03
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceActualCapInteriorModel
open KnotHolonomy.ContractRevision20261114 ActualCapInteriorProductForms075
open SC02

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
local notation "M" => ActualCapInterior x d n hn
local notation "C" => sc02Chart x d n hn
local notation "I4" => 𝓘(ℝ,E4)
local notation "T" => nativeDeckTransition x d n hn

theorem nativeDeckTransition_tangent (f : M ≃ₜ M) (p q : M) (z : E4)
    (hf : letI := capInteriorEuclideanChartedSpace x d n hn; ContMDiff I4 I4 ∞ f)
    (hz : z ∈ (T f p q).source) :
    letI := capInteriorEuclideanChartedSpace x d n hn
    (mfderiv I4 I4 f ((C p).symm z) : E4 →L[ℝ] E4).comp
      (mfderiv I4 I4 (C p).symm z) =
      (mfderiv I4 I4 (C q).symm (T f p q z) : E4 →L[ℝ] E4).comp
        (fderiv ℝ (T f p q) z) := by
  letI := capInteriorEuclideanChartedSpace x d n hn
  letI := capInteriorEuclideanIsManifold x d n hn
  let e := C p
  let g := C q
  let Ψ := T f p q
  have hz' : z ∈ e.target ∧ f (e.symm z) ∈ g.source := by
    rw [nativeDeckTransition_source] at hz
    exact hz
  have H (y : E4) (hy : y ∈ Ψ.source) : g.symm (Ψ y) = f (e.symm y) := by
    have hy' : y ∈ e.target ∧ f (e.symm y) ∈ g.source := by
      rw [nativeDeckTransition_source] at hy
      exact hy
    exact g.left_inv hy'.2
  have heq : (⇑g.symm ∘ Ψ) =ᶠ[𝓝 z] (⇑f ∘ e.symm) := by
    filter_upwards [Ψ.open_source.mem_nhds hz] with y hy
    exact H y hy
  have hdT : MDifferentiableAt I4 I4 Ψ z :=
    ((nativeDeckTransition_contDiffOn x d n hn f p q hf).contDiffAt
      (Ψ.open_source.mem_nhds hz)).contMDiffAt.mdifferentiableAt (by simp)
  have hdF : MDifferentiableAt I4 I4 f (e.symm z) := hf.contMDiffAt.mdifferentiableAt (by simp)
  have hdE : MDifferentiableAt I4 I4 e.symm z := ((contMDiffOn_chart_symm (I := I4) (n := ∞) (x := p)).contMDiffAt
    (e.open_target.mem_nhds hz'.1)).mdifferentiableAt (by simp)
  have hdG : MDifferentiableAt I4 I4 g.symm (Ψ z) := ((contMDiffOn_chart_symm (I := I4) (n := ∞) (x := q)).contMDiffAt
    (g.open_target.mem_nhds (g.map_source hz'.2))).mdifferentiableAt (by simp)
  have he : (mfderiv I4 I4 (⇑g.symm ∘ Ψ) z : E4 →L[ℝ] E4) =
      mfderiv I4 I4 (⇑f ∘ e.symm) z := heq.mfderiv_eq
  rw [mfderiv_comp z hdG hdT,mfderiv_comp z hdF hdE,mfderiv_eq_fderiv] at he
  exact he.symm

theorem nativeTopCoefficient_pullback (f : M ≃ₜ M) (p q : M) (z : E4)
    (a b : ActualNativeTopForm x d n hn)
    (hf : letI := capInteriorEuclideanChartedSpace x d n hn; ContMDiff I4 I4 ∞ f)
    (hab : letI := capInteriorEuclideanChartedSpace x d n hn; ∀ r,
      b.val r = (a.val (f r)).compContinuousLinearMap (mfderiv I4 I4 f r))
    (hz : z ∈ (T f p q).source) :
    originalTopCoefficient x d n hn b p z =
      (fderiv ℝ (T f p q) z).det • originalTopCoefficient x d n hn a q (T f p q z) := by
  letI := capInteriorEuclideanChartedSpace x d n hn
  let e := C p
  let g := C q
  let Ψ := T f p q
  have hz' : z ∈ e.target ∧ f (e.symm z) ∈ g.source := by
    rw [nativeDeckTransition_source] at hz
    exact hz
  have hEq : g.symm (Ψ z) = f (e.symm z) := g.left_inv hz'.2
  let v := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
  let A : E4 [⋀^Fin 4]→L[ℝ] ℂ := originalComplexCoordinateTopForm x d n hn a q (Ψ z)
  let L : E4 →L[ℝ] E4 := mfderiv I4 I4 e.symm z
  let J : E4 →L[ℝ] E4 := mfderiv I4 I4 f (e.symm z)
  let N : E4 →L[ℝ] E4 := mfderiv I4 I4 g.symm (Ψ z)
  let D : E4 →L[ℝ] E4 := fderiv ℝ Ψ z
  have hJD : J.comp L = N.comp D := nativeDeckTransition_tangent x d n hn f p q z hf hz
  have hB : A (D ∘ v) = D.det • A v :=
    IF02.arbitrary_complex_top_form_derivative 4 v A.toAlternatingMap D.toLinearMap
  change (b.val (e.symm z) : E4 [⋀^Fin 4]→L[ℝ] ℂ) (fun i => L (v i)) = D.det • A v
  rw [hab]
  change (a.val (f (e.symm z)) : E4 [⋀^Fin 4]→L[ℝ] ℂ) (fun i => (J.comp L) (v i)) = D.det • A v
  rw [hJD,←hEq]
  exact hB

#print axioms nativeDeckTransition_tangent
#print axioms nativeTopCoefficient_pullback
end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC03
