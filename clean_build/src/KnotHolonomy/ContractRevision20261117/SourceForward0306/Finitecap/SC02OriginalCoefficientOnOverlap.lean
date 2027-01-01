import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC02ActualDegreeFourCoefficient
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Manifold Topology Filter
open scoped ContDiff Manifold Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC02
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceActualCapInteriorModel
open KnotHolonomy.ContractRevision20261114 ActualCapInteriorProductForms075

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
local notation "M" => ActualCapInterior x d n hn
local notation "I4" => 𝓘(ℝ,E4)

theorem originalInterior_overlap_contMDiff (p q : M) :
    letI := capInteriorEuclideanChartedSpace x d n hn
    let T := (chartAt E4 p).symm.trans (chartAt E4 q)
    ContMDiffOn I4 I4 ∞ T T.source := by
  letI := capInteriorEuclideanChartedSpace x d n hn
  letI := capInteriorEuclideanIsManifold x d n hn
  let e := chartAt E4 p
  let f := chartAt E4 q
  let T := e.symm.trans f
  have ht : T.source = e.target ∩ e.symm ⁻¹' f.source := rfl
  change ContMDiffOn I4 I4 ∞ T T.source
  rw [ht]
  exact (contMDiffOn_chart (x := q)).comp
    ((contMDiffOn_chart_symm (x := p)).mono inter_subset_left) inter_subset_right

theorem originalInterior_overlap_coefficient
    (a : ActualNativeTopForm x d n hn) (p q : M) (z : E4) :
    letI := capInteriorEuclideanChartedSpace x d n hn
    let T := (chartAt E4 p).symm.trans (chartAt E4 q)
    z ∈ T.source →
      originalTopCoefficient x d n hn a p z =
      (fderiv ℝ T z).det • originalTopCoefficient x d n hn a q (T z) := by
  letI := capInteriorEuclideanChartedSpace x d n hn
  letI := capInteriorEuclideanIsManifold x d n hn
  let e := chartAt E4 p
  let f := chartAt E4 q
  let T := e.symm.trans f
  change z ∈ T.source → _
  intro hz
  have hEqOn (y : E4) (hy : y ∈ T.source) : f.symm (T y) = e.symm y := f.left_inv hy.2
  have heq : (⇑f.symm ∘ T) =ᶠ[𝓝 z] ⇑e.symm := by
    filter_upwards [T.open_source.mem_nhds hz] with y hy
    exact hEqOn y hy
  have ht := (originalInterior_overlap_contMDiff x d n hn p q).contMDiffAt (T.open_source.mem_nhds hz)
  have hF := (contMDiffOn_chart_symm (I := I4) (n := ∞) (x := q)).contMDiffAt (f.open_target.mem_nhds (f.map_source hz.2))
  let L : E4 →L[ℝ] E4 := mfderiv I4 I4 e.symm z
  let N : E4 →L[ℝ] E4 := mfderiv I4 I4 f.symm (T z)
  let D : E4 →L[ℝ] E4 := fderiv ℝ T z
  have hLD : L = N.comp D := by
    have H : (mfderiv I4 I4 (⇑f.symm ∘ T) z : E4 →L[ℝ] E4) = L := heq.mfderiv_eq
    rw [mfderiv_comp z (hF.mdifferentiableAt (by simp)) (ht.mdifferentiableAt (by simp))] at H
    have hD : (mfderiv I4 I4 T z : E4 →L[ℝ] E4) = D := mfderiv_eq_fderiv
    change N.comp (mfderiv I4 I4 T z) = L at H
    rw [hD] at H
    exact H.symm
  let b := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
  let B : E4 [⋀^Fin 4]→L[ℝ] ℂ := originalComplexCoordinateTopForm x d n hn a q (T z)
  have hB : B (D ∘ b) = D.det • B b :=
    IF02.arbitrary_complex_top_form_derivative 4 b B.toAlternatingMap D.toLinearMap
  have ha : (a.val (e.symm z) : E4 [⋀^Fin 4]→L[ℝ] ℂ) = a.val (f.symm (T z)) := by
    rw [hEqOn z hz]
  change (a.val (e.symm z) : E4 [⋀^Fin 4]→L[ℝ] ℂ) (fun i => L (b i)) =
    D.det • B b
  rw [ha,hLD]
  exact hB

#print axioms originalInterior_overlap_coefficient
end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC02
