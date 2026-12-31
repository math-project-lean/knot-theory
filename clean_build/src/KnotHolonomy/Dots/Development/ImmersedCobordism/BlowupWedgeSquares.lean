import KnotHolonomy.Dots.Development.ImmersedCobordism.RealTwoFormWedge
import KnotHolonomy.Dots.Development.ImmersedCobordism.GlobalCompactFormRegularity
import KnotHolonomy.Dots.Development.ImmersedCobordism.BlowupFourFormIntegral

/-! # Actual local and global wedge squares, with their genuine pullbacks -/
noncomputable section
open Set Function Filter Manifold
open scoped Topology ContDiff Manifold
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.SharedGeometry

abbrev GlobalBlowupFourForm (d : ImmersedDisk K) :=
  ∀ q : GlobalBlowup d, (TangentSpace (𝓡∂ 4) q) [⋀^Fin 4]→L[ℝ] ℝ

def localBlowupCompactSquare (b : ℝ) (x : LocalBlowup) :
    (TangentSpace 𝓘(ℝ, ℂ × ℂ) x) [⋀^Fin 4]→L[ℝ] ℝ :=
  realTwoFormWedge (localBlowupCompactTwoForm b x) (localBlowupCompactTwoForm b x)

def globalSiteCompactSquare (d : ImmersedDisk K) (y : ActualDoublePoint d) (q : GlobalBlowup d) :
    (TangentSpace (𝓡∂ 4) q) [⋀^Fin 4]→L[ℝ] ℝ :=
  realTwoFormWedge (globalSiteCompactTwoForm d y q) (globalSiteCompactTwoForm d y q)

def globalFourFormNativeChart (d : ImmersedDisk K) (α : GlobalBlowupFourForm d)
    (e : OpenPartialHomeomorph (GlobalBlowup d) (ℂ × ℂ)) (v : ℂ × ℂ) : (ℂ × ℂ) [⋀^Fin 4]→L[ℝ] ℝ :=
  (α (e.symm v)).compContinuousLinearMap (globalFormChartTangent d e.symm v)

theorem localBlowupCompactSquare_chart (b : ℝ) (φ : (ℂ × ℂ) → LocalBlowup) (v : ℂ × ℂ) :
    localBlowupFourFormChart (localBlowupCompactSquare b) φ v =
      realTwoFormWedge (localBlowupTwoFormChart (localBlowupCompactTwoForm b) φ v)
        (localBlowupTwoFormChart (localBlowupCompactTwoForm b) φ v) :=
  realTwoFormWedge_comp _ _ _

theorem globalSiteCompactSquare_native_chart (d : ImmersedDisk K) (y : ActualDoublePoint d) (b : Bool)
    (v : ℂ × ℂ) (hv : v ∈ (globalCompactFormNativeChart d y b).target) :
    globalFourFormNativeChart d (globalSiteCompactSquare d y) (globalCompactFormNativeChart d y b) v =
      localBlowupFourFormChart (localBlowupCompactSquare (globalFormCutoffParameter d y)) (compactFormLocalChart b).symm v := by
  unfold globalFourFormNativeChart globalSiteCompactSquare
  rw [realTwoFormWedge_comp, localBlowupCompactSquare_chart]
  change realTwoFormWedge
      (globalTwoFormNativeChart d (globalSiteCompactTwoForm d y) (globalCompactFormNativeChart d y b) v)
      (globalTwoFormNativeChart d (globalSiteCompactTwoForm d y) (globalCompactFormNativeChart d y b) v) = _
  rw [globalSiteCompactTwoForm_native_chart d y b v hv]

theorem globalSiteCompactSquare_zero_neighborhood (d : ImmersedDisk K) (y : ActualDoublePoint d)
    (q : GlobalBlowup d) (hq : q ∉ globalFormSiteRegion d y) :
    ∀ᶠ z in 𝓝 q, globalSiteCompactSquare d y z = 0 := by
  filter_upwards [globalSiteCompactTwoForm_zero_neighborhood d y q hq] with z hz
  rw [globalSiteCompactSquare, hz, realTwoFormWedge_zero_left]

theorem globalSiteCompactSquare_support_subset (d : ImmersedDisk K) (y : ActualDoublePoint d) :
    closure {q : GlobalBlowup d | globalSiteCompactSquare d y q ≠ 0} ⊆ globalFormSiteRegion d y := by
  apply closure_minimal
  · intro q hq
    by_contra hn
    apply hq
    rw [globalSiteCompactSquare, globalSiteCompactTwoForm_outside_region d y q hn, realTwoFormWedge_zero_left]
  · exact (globalFormSiteRegion_isCompact d y).isClosed

theorem globalSiteCompactSquare_compact_support (d : ImmersedDisk K) (y : ActualDoublePoint d) :
    IsCompact (closure {q : GlobalBlowup d | globalSiteCompactSquare d y q ≠ 0}) :=
  (globalFormSiteRegion_isCompact d y).of_isClosed_subset isClosed_closure
    (globalSiteCompactSquare_support_subset d y)

/-- Actual exterior products of forms from distinct original sites vanish pointwise. -/
theorem globalSiteCompactTwoForm_wedge_distinct (d : ImmersedDisk K) (i j : ActualDoublePoint d)
    (hij : i ≠ j) (q : GlobalBlowup d) :
    realTwoFormWedge (globalSiteCompactTwoForm d i q) (globalSiteCompactTwoForm d j q) = 0 := by
  rcases globalSiteCompactTwoForm_pairwise_zero d i j hij q with hi | hj
  · rw [hi, realTwoFormWedge_zero_left]
  · rw [hj, realTwoFormWedge_zero_right]

end KnotHolonomy.Dots.Development.ImmersedCobordism
