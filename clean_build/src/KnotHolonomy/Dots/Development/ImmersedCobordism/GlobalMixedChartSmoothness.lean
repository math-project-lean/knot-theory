import KnotHolonomy.Dots.Development.ImmersedCobordism.GlobalMixedChartGeometry

/-! # Proved smoothness of both actual mixed-chart transition directions -/
noncomputable section
open Set Function Filter Manifold Topology
open scoped Topology ContDiff Manifold NNReal
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.SharedGeometry

theorem global_old_to_local_smooth (d : ImmersedDisk K) (a : globalExteriorOpen d)
    (y : ActualDoublePoint d) (x : globalLocalOpen d y) :
    ContMDiffOn (𝓡∂ 4) (𝓡∂ 4) ∞ ((globalExteriorChart d a).symm.trans (globalLocalChart d y x))
      ((globalExteriorChart d a).symm.trans (globalLocalChart d y x)).source := by
  let D := ((globalExteriorChart d a).symm.trans (globalLocalChart d y x)).source
  let b := blowupAttachment (normalizedSiteChart (disjointDoublePointSites d y))
  have h0 : D ⊆ (chartAt (EuclideanHalfSpace 4) a).target := fun _ hu => hu.1
  have h1 : MapsTo (globalOldChartInverseValue d a) D b.target := by
    intro u hu
    obtain ⟨z, hz, he, hi, ht⟩ := global_old_to_local_overlap d a y x u hu
    exact ht
  have h2 : MapsTo (fun u => b.symm (globalOldChartInverseValue d a u)) D
      (chartAt (EuclideanHalfSpace 4) x.val).source := by
    intro u hu
    obtain ⟨z, hz, he, hi, ht⟩ := global_old_to_local_overlap d a y x u hu
    have hi' : b.symm (globalOldChartInverseValue d a u) = z.val := hi
    change b.symm (globalOldChartInverseValue d a u) ∈ (chartAt (EuclideanHalfSpace 4) x.val).source
    rw [hi']
    rw [open_halfspace_chart_source] at hz
    exact hz
  have hf := (contMDiffOn_chart (I := 𝓡∂ 4) (n := ∞) (x := x.val)).comp
    ((normalizedAttachment_inverse_halfspace_smooth (disjointDoublePointSites d y)).comp
      ((globalOldChartInverseValue_smooth d a).mono h0) h1) h2
  apply hf.congr
  intro u hu
  exact global_old_to_local_formula d a y x u hu

theorem global_local_to_old_smooth (d : ImmersedDisk K) (y : ActualDoublePoint d) (x : globalLocalOpen d y)
    (a : globalExteriorOpen d) :
    ContMDiffOn (𝓡∂ 4) (𝓡∂ 4) ∞ ((globalLocalChart d y x).symm.trans (globalExteriorChart d a))
      ((globalLocalChart d y x).symm.trans (globalExteriorChart d a)).source := by
  let D := ((globalLocalChart d y x).symm.trans (globalExteriorChart d a)).source
  have h0 : D ⊆ (chartAt (EuclideanHalfSpace 4) x).target := fun _ hu => hu.1
  have h1 : MapsTo (globalLocalChartShellValue d y x) D (chartAt (EuclideanHalfSpace 4) a.val).source := by
    intro u hu
    obtain ⟨q, hq, he, hs⟩ := global_local_to_old_overlap d y x a u hu
    rw [hs]
    rw [open_halfspace_chart_source] at hq
    exact hq
  have hf := (contMDiffOn_chart (I := 𝓡∂ 4) (n := ∞) (x := a.val)).comp
    ((globalLocalChartShellValue_smooth d y x).mono h0) h1
  apply hf.congr
  intro u hu
  exact global_local_to_old_formula d y x a u hu

end KnotHolonomy.Dots.Development.ImmersedCobordism
