import MetricCover036

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096

namespace Knot036.Tail

open Set
open Filter
open Function
open MeasureTheory
open Manifold
open scoped Topology Manifold ContDiff
open Knot036.Chart
open KnotHolonomy.ContractRevision20261117.SourceForward0306

/-- The metric measure on a target chart descends when its tensor is the
pullback of the covering tensors along the reverse coordinate changes. -/
theorem metric_cover_reverse
    {M ι : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
    [ChartedSpace Plane M]
    (C : ι → PartialDiffeomorph 𝓘(ℝ, Plane) 𝓘(ℝ, Plane) M Plane ∞)
    (e : PartialDiffeomorph 𝓘(ℝ, Plane) 𝓘(ℝ, Plane) M Plane ∞)
    (μ : Measure M)
    (g : ι → Plane → Plane →L[ℝ] Plane →L[ℝ] ℝ)
    (h : Plane → Plane →L[ℝ] Plane →L[ℝ] ℝ)
    (hc : ∀ p ∈ e.source, ∃ i, p ∈ (C i).source)
    (hm : ∀ i, Measure.map (C i).symm (metricVolume (g i) (C i).target) =
      μ.restrict (C i).source)
    (he : ∀ i, let a := e.symm.trans (C i)
      ∀ z ∈ a.source, ∀ v w,
        h z v w = g i (a z) (fderiv ℝ a z v) (fderiv ℝ a z w)) :
    Measure.map e.symm (metricVolume h e.target) = μ.restrict e.source := by
  refine metric_cover C e μ g h hc hm ?_
  intro i
  let b := (C i).symm.trans e
  let a := e.symm.trans (C i)
  change ∀ z ∈ b.source, ∀ v w,
    h (b z) (fderiv ℝ b z v) (fderiv ℝ b z w) = g i z v w
  intro z hz v w
  have hbz : b z ∈ a.source := b.toPartialEquiv.map_source hz
  have hleft (y : Plane) (hy : y ∈ b.source) : a (b y) = y :=
    b.toPartialEquiv.left_inv hy
  have hlocal : ((a : Plane → Plane) ∘ (b : Plane → Plane)) =ᶠ[𝓝 z] id := by
    filter_upwards [b.open_source.mem_nhds hz] with y hy
    exact hleft y hy
  have hda : DifferentiableAt ℝ a (b z) :=
    (a.mdifferentiableAt (by simp) hbz).differentiableAt
  have hdb : DifferentiableAt ℝ b z :=
    (b.mdifferentiableAt (by simp) hz).differentiableAt
  have hderiv :
      (fderiv ℝ a (b z)).comp (fderiv ℝ b z) = ContinuousLinearMap.id ℝ Plane := by
    calc
      _ = fderiv ℝ ((a : Plane → Plane) ∘ (b : Plane → Plane)) z :=
        (fderiv_comp z hda hdb).symm
      _ = fderiv ℝ (id : Plane → Plane) z := hlocal.fderiv_eq
      _ = _ := fderiv_id
  have hslot (u : Plane) :
      fderiv ℝ a (b z) (fderiv ℝ b z u) = u :=
    DFunLike.congr_fun hderiv u
  have hpull := he i (b z) hbz (fderiv ℝ b z v) (fderiv ℝ b z w)
  change h (b z) (fderiv ℝ b z v) (fderiv ℝ b z w) =
    g i (a (b z)) (fderiv ℝ a (b z) (fderiv ℝ b z v))
      (fderiv ℝ a (b z) (fderiv ℝ b z w)) at hpull
  rw [hleft z hz, hslot v, hslot w] at hpull
  exact hpull

universe u

/-- A chart related to one raw chart by a fixed linear coordinate change
carries the same metric measure on its source. -/
theorem metric_cover_linear
    {M ι : Type u} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
    [ChartedSpace Plane M]
    (C : ι → PartialDiffeomorph 𝓘(ℝ, Plane) 𝓘(ℝ, Plane) M Plane ∞)
    (e : PartialDiffeomorph 𝓘(ℝ, Plane) 𝓘(ℝ, Plane) M Plane ∞)
    (μ : Measure M)
    (covers : ∀ p, ∃ i, p ∈ (C i).source)
    (g : NativeMetricData (P037NativeAtlas.ofDiffeomorphicCover (m := 4)
      𝓘(ℝ, Plane) C covers))
    (h : Plane → Plane →L[ℝ] Plane →L[ℝ] ℝ)
    (K : Plane →L[ℝ] Plane) (j : ι)
    (hej : ∀ z ∈ e.target, K z ∈ (C j).target ∧ e.symm z = (C j).symm (K z))
    (hm : ∀ i, Measure.map (C i).symm (metricVolume (g.tensor i) (C i).target) =
      μ.restrict (C i).source)
    (hh : ∀ z ∈ e.target, ∀ v w, h z v w = g.tensor j (K z) (K v) (K w)) :
    Measure.map e.symm (metricVolume h e.target) = μ.restrict e.source := by
  refine metric_cover_reverse (fun _ : Unit => C j) e μ (fun _ => g.tensor j) h
    ?_ (fun _ => hm j) ?_
  · intro p hp
    have hpost := hej (e p) (e.toPartialEquiv.map_source hp)
    have hmem : (C j).symm (K (e p)) ∈ (C j).source :=
      (C j).toPartialEquiv.map_target hpost.1
    have hback : e.symm (e p) = p := e.toPartialEquiv.left_inv hp
    rw [← hpost.2, hback] at hmem
    exact ⟨(), hmem⟩
  · intro _
    let a := e.symm.trans (C j)
    change ∀ z ∈ a.source, ∀ v w,
      h z v w = g.tensor j (a z) (fderiv ℝ a z v) (fderiv ℝ a z w)
    have hcoord (z : Plane) (hz : z ∈ e.target) : a z = K z := by
      change C j (e.symm z) = K z
      rw [(hej z hz).2]
      exact (C j).toPartialEquiv.right_inv (hej z hz).1
    intro z hz v w
    have hzt : z ∈ e.target := hz.1
    have hagree : (a : Plane → Plane) =ᶠ[𝓝 z] (K : Plane → Plane) := by
      filter_upwards [e.open_target.mem_nhds hzt] with y hy
      exact hcoord y hy
    have hD : fderiv ℝ a z = K := hagree.fderiv_eq.trans K.fderiv
    rw [hcoord z hzt, hD]
    exact hh z hzt v w

#print axioms metric_cover_reverse
#print axioms metric_cover_linear

end Knot036.Tail
