import SC25SupportChartModelCover

/-! Comparison for the literal local pair consisting of a convex original
chart domain and the complement of a closed coordinate box. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
open Set CategoryTheory
open scoped Simplicial Manifold

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC25
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open SourceCapFilledChartedSpace P013Actual P013Local SC20Actual

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)

theorem local_relative_comparison {X : Type} [TopologicalSpace X]
    (ι : C(X,SC01.Filled x d n)) (E : Set X)
    (habs : QuasiIso (absoluteInclusion x d n hn ι))
    (hboundary : QuasiIso (absoluteInclusion x d n hn (localRestriction x d n ι E))) :
    QuasiIso (relativeInclusion x d n hn E ι) := by
  apply P022Global.relativeComparison_of_absolute_boundary
    ((ordinarySSetPair E).restrictι (localSmooth x d n hn ι))
  · change QuasiIso (SSet.chainComplexMap
      ((localSmooth x d n hn ι).preimage (P009Applications.subsetSingularInclusion E)).ι
      rationalCoeff)
    rw [localSmooth_restriction]
    exact hboundary
  · exact habs

theorem chart_box_relative_comparison (p : SC01.Filled x d n)
    (V : Set E4) (hV : Convex ℝ V) (v : V)
    (htarget : letI := capFilledChartedSpace x d n hn
      V ⊆ (extChartAt (𝓡∂4) p).target) (a b : Fin 4 → ℝ) :
    QuasiIso (relativeInclusion x d n hn (outsideBoxDomain V a b)
      (chartDomainInclusion x d n hn p V htarget)) :=
  local_relative_comparison x d n hn _ _
    (convex_chart_quasiIso x d n hn p V hV v htarget)
    (chart_box_boundary_comparison x d n hn p V hV htarget a b)

end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC25
