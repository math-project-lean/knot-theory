import KnotHolonomy.Dots.Development.ImmersedCobordism.GlobalLineCollarFrame

/-! # Actual complex-linear coordinate laws for the global connection -/
noncomputable section
open Set Function Bundle Manifold
open scoped ContDiff Manifold
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.SharedGeometry
attribute [local instance] Classical.propDecidable

def globalSiteLineCoordinateComplex (d : ImmersedDisk K) (y : ActualDoublePoint d)
    (i : Option Bool) (q : GlobalBlowup d) : GlobalSiteLineFiber d y q →L[ℂ] ℂ :=
  ((globalSiteLineCore d y).coordChange ((globalSiteLineCore d y).indexAt q) i q).comp
    (globalSiteLineRawCoordinate d y q).toContinuousLinearMap

theorem globalSiteLineSectionCoordinate_complex_smul (d : ImmersedDisk K) (y : ActualDoublePoint d)
    (i : Option Bool) (g : GlobalBlowup d → ℂ) (σ : ∀ q : GlobalBlowup d, GlobalSiteLineFiber d y q) :
    globalSiteLineSectionCoordinate d y i (g • σ) = g • globalSiteLineSectionCoordinate d y i σ := by
  funext q
  exact map_smul (globalSiteLineCoordinateComplex d y i q) (g q) (σ q)

theorem globalSiteLineSectionLocalValue_complex_smul (d : ImmersedDisk K) (y : ActualDoublePoint d)
    (g : GlobalBlowup d → ℂ) (σ : ∀ q : GlobalBlowup d, GlobalSiteLineFiber d y q) :
    globalSiteLineSectionLocalValue d y (g • σ) = g • globalSiteLineSectionLocalValue d y σ := by
  funext q
  by_cases hq : q ∈ globalLocalSiteImage d y
  · rw [globalSiteLineSectionLocalValue_at d y _ q hq]
    change (globalSiteLineFiberToLocal d y q hq (g q • σ q)).val =
      g q • globalSiteLineSectionLocalValue d y σ q
    rw [map_smul, globalSiteLineSectionLocalValue_at d y σ q hq]
    rfl
  · simp [globalSiteLineSectionLocalValue, globalSiteLineLocalValue, globalSiteLineSectionTotal, hq]

theorem globalSiteLineFromCoordinateReal_complex_smul (d : ImmersedDisk K) (y : ActualDoublePoint d)
    (i : Option Bool) (q : GlobalBlowup d) (c z : ℂ) :
    globalSiteLineFromCoordinateReal d y i q (c • z) = c • globalSiteLineFromCoordinateReal d y i q z :=
  map_smul ((globalSiteLineTrivialization d y i).symmL ℂ q) c z

theorem globalSiteLineToLocalReal_complex_smul (d : ImmersedDisk K) (y : ActualDoublePoint d)
    (q : GlobalBlowup d) (hq : q ∈ globalLocalSiteImage d y) (c : ℂ) (z : GlobalSiteLineFiber d y q) :
    globalSiteLineToLocalReal d y q hq (c • z) = c • globalSiteLineToLocalReal d y q hq z :=
  map_smul (globalSiteLineFiberToLocal d y q hq) c z

theorem globalSiteLineFromLocalReal_complex_smul (d : ImmersedDisk K) (y : ActualDoublePoint d)
    (q : GlobalBlowup d) (hq : q ∈ globalLocalSiteImage d y) (c : ℂ)
    (z : BlowupLineFiber (globalFormSiteInverse d y q)) :
    globalSiteLineFromLocalReal d y q hq (c • z) = c • globalSiteLineFromLocalReal d y q hq z :=
  map_smul (globalSiteLineFiberToLocal d y q hq).symm c z

end KnotHolonomy.Dots.Development.ImmersedCobordism
