import KnotHolonomy.Dots.Development.ImmersedCobordism.LocalExceptionalDivisorSection
import KnotHolonomy.Dots.Development.ImmersedCobordism.GlobalLineConnectionHermitian

/-! # The concrete global exceptional divisor section -/
noncomputable section
open Set Function Filter Bundle Manifold
open scoped Topology ContDiff Manifold
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.SharedGeometry
attribute [local instance] Classical.propDecidable

def globalExceptionalDivisorSection (d : ImmersedDisk K) (y : ActualDoublePoint d)
    (q : GlobalBlowup d) : GlobalSiteLineFiber d y q :=
  if hq : q ∈ globalLocalSiteImage d y then
    globalSiteLineFromLocalReal d y q hq
      (localExceptionalDivisorSection (globalFormCutoffParameter d y) (globalFormSiteInverse d y q))
  else globalSiteLineExteriorUnit d y q

theorem globalExceptionalDivisorSection_local (d : ImmersedDisk K) (y : ActualDoublePoint d)
    (q : GlobalBlowup d) (hq : q ∈ globalLocalSiteImage d y) :
    globalExceptionalDivisorSection d y q = globalSiteLineFromLocalReal d y q hq
      (localExceptionalDivisorSection (globalFormCutoffParameter d y) (globalFormSiteInverse d y q)) := by
  rw [globalExceptionalDivisorSection, dite_eq_left hq]

theorem globalExceptionalDivisorSection_exterior (d : ImmersedDisk K) (y : ActualDoublePoint d)
    (q : GlobalBlowup d) (he : q ∈ globalSiteLineBaseSet d y none) :
    globalExceptionalDivisorSection d y q = globalSiteLineExteriorUnit d y q := by
  by_cases hq : q ∈ globalLocalSiteImage d y
  · rw [globalExceptionalDivisorSection_local d y q hq,
      localExceptionalDivisorSection_outside _ (globalFormCutoffParameter_pos d y) _
        (globalSiteLineOverlap_large d y q hq he).le]
    have hp := globalSiteLineFromLocalReal_physical_frame d y q hq he 1
    simpa only [one_smul, globalSiteLineExteriorUnit] using hp
  · rw [globalExceptionalDivisorSection, dite_eq_right hq]

theorem globalExceptionalDivisorSection_local_image (d : ImmersedDisk K) (y : ActualDoublePoint d)
    (q : GlobalBlowup d) (hq : q ∈ globalLocalSiteImage d y) :
    globalSiteLineFiberToLocal d y q hq (globalExceptionalDivisorSection d y q) =
      localExceptionalDivisorSection (globalFormCutoffParameter d y) (globalFormSiteInverse d y q) := by
  rw [globalExceptionalDivisorSection_local d y q hq]
  exact (globalSiteLineFiberToLocal d y q hq).apply_symm_apply _

theorem globalSiteLineFromLocalReal_chart_coordinate (d : ImmersedDisk K) (y : ActualDoublePoint d)
    (i : Option Bool) (q : GlobalBlowup d) (hq : q ∈ globalLocalSiteImage d y)
    (hi : q ∈ globalSiteLineBaseSet d y i) (v : BlowupLineFiber (globalFormSiteInverse d y q)) :
    ((globalSiteLineTrivialization d y i) ⟨q,globalSiteLineFromLocalReal d y q hq v⟩).2 =
      physicalHermitian (globalSiteLineFrame d y i q).val v.val :=
  globalSiteLineComparisonInverse_coordinate d y i (⟨⟨q,hq⟩,v⟩ : GlobalSitePulledLocalTotal d y) hi

theorem globalExceptionalDivisorSection_coordinate (d : ImmersedDisk K) (y : ActualDoublePoint d)
    (i : Option Bool) (q : GlobalBlowup d) (hq : q ∈ globalLocalSiteImage d y)
    (hi : q ∈ globalSiteLineBaseSet d y i) :
    globalSiteLineSectionCoordinate d y i (globalExceptionalDivisorSection d y) q =
      physicalHermitian (globalSiteLineFrame d y i q).val
        (localExceptionalDivisorSection (globalFormCutoffParameter d y) (globalFormSiteInverse d y q)).val := by
  change ((globalSiteLineTrivialization d y i) ⟨q,globalExceptionalDivisorSection d y q⟩).2 = _
  rw [globalExceptionalDivisorSection_local d y q hq]
  exact globalSiteLineFromLocalReal_chart_coordinate d y i q hq hi _

end KnotHolonomy.Dots.Development.ImmersedCobordism
