import KnotHolonomy.Dots.Development.ImmersedCobordism.GlobalChartRestrictions

/-! # Exact mixed-chart transition formulas on the actual quotient overlaps -/
noncomputable section
open Set Function Filter Manifold Topology
open scoped Topology ContDiff Manifold NNReal
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.SharedGeometry

/-- The old-to-local overlap really lies in the established attaching target and inverse domain. -/
theorem global_old_to_local_overlap (d : ImmersedDisk K) (a : globalExteriorOpen d)
    (y : ActualDoublePoint d) (x : globalLocalOpen d y) (u : EuclideanHalfSpace 4)
    (hu : u ∈ ((globalExteriorChart d a).symm.trans (globalLocalChart d y x)).source) :
    ∃ z : globalLocalOpen d y,
      z ∈ (chartAt (EuclideanHalfSpace 4) x).source ∧
      globalExteriorInclusion d ((chartAt (EuclideanHalfSpace 4) a).symm u) = globalLocalSiteInclusion d y z ∧
      (blowupAttachment (normalizedSiteChart (disjointDoublePointSites d y))).symm
        (globalOldChartInverseValue d a u) = z.val ∧
      globalOldChartInverseValue d a u ∈ (blowupAttachment (normalizedSiteChart (disjointDoublePointSites d y))).target := by
  obtain ⟨z, hz, he⟩ := hu.2
  have hq : globalOldChartInverseValue d a u = globalLocalMap d ⟨y, z⟩ :=
    (globalExterior_local_eq_iff d ((chartAt (EuclideanHalfSpace 4) a).symm u) ⟨y, z⟩).mp he.symm
  have hs := globalLocal_mem_attachment_source d ((chartAt (EuclideanHalfSpace 4) a).symm u) ⟨y, z⟩ hq
  refine ⟨z, hz, he.symm, ?_, ?_⟩
  · rw [hq]
    exact (blowupAttachment (normalizedSiteChart (disjointDoublePointSites d y))).left_inv hs
  · rw [hq]
    exact (blowupAttachment (normalizedSiteChart (disjointDoublePointSites d y))).map_source hs

theorem global_old_to_local_formula (d : ImmersedDisk K) (a : globalExteriorOpen d)
    (y : ActualDoublePoint d) (x : globalLocalOpen d y) (u : EuclideanHalfSpace 4)
    (hu : u ∈ ((globalExteriorChart d a).symm.trans (globalLocalChart d y x)).source) :
    ((globalExteriorChart d a).symm.trans (globalLocalChart d y x)) u =
      chartAt (EuclideanHalfSpace 4) x.val
        ((blowupAttachment (normalizedSiteChart (disjointDoublePointSites d y))).symm (globalOldChartInverseValue d a u)) := by
  obtain ⟨z, hz, he, hi, ht⟩ := global_old_to_local_overlap d a y x u hu
  change globalLocalChart d y x (globalExteriorInclusion d ((chartAt (EuclideanHalfSpace 4) a).symm u)) = _
  rw [he, globalLocalChart_apply, open_halfspace_chart_apply, hi]

/-- The local-to-old overlap uses the unchanged actual old-shell value. -/
theorem global_local_to_old_overlap (d : ImmersedDisk K) (y : ActualDoublePoint d) (x : globalLocalOpen d y)
    (a : globalExteriorOpen d) (u : EuclideanHalfSpace 4)
    (hu : u ∈ ((globalLocalChart d y x).symm.trans (globalExteriorChart d a)).source) :
    ∃ q : globalExteriorOpen d,
      q ∈ (chartAt (EuclideanHalfSpace 4) a).source ∧
      globalExteriorInclusion d q = globalLocalSiteInclusion d y ((chartAt (EuclideanHalfSpace 4) x).symm u) ∧
      globalLocalChartShellValue d y x u = q.val := by
  obtain ⟨q, hq, he⟩ := hu.2
  refine ⟨q, hq, he, ?_⟩
  apply Subtype.ext
  exact ((globalExterior_local_eq_iff d q ⟨y, (chartAt (EuclideanHalfSpace 4) x).symm u⟩).mp he).symm

theorem global_local_to_old_formula (d : ImmersedDisk K) (y : ActualDoublePoint d) (x : globalLocalOpen d y)
    (a : globalExteriorOpen d) (u : EuclideanHalfSpace 4)
    (hu : u ∈ ((globalLocalChart d y x).symm.trans (globalExteriorChart d a)).source) :
    ((globalLocalChart d y x).symm.trans (globalExteriorChart d a)) u =
      chartAt (EuclideanHalfSpace 4) a.val (globalLocalChartShellValue d y x u) := by
  obtain ⟨q, hq, he, hs⟩ := global_local_to_old_overlap d y x a u hu
  change globalExteriorChart d a (globalLocalSiteInclusion d y ((chartAt (EuclideanHalfSpace 4) x).symm u)) = _
  rw [← he, globalExteriorChart_apply, open_halfspace_chart_apply, hs]

end KnotHolonomy.Dots.Development.ImmersedCobordism
