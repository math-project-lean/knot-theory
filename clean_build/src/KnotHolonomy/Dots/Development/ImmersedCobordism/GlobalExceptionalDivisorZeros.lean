import KnotHolonomy.Dots.Development.ImmersedCobordism.GlobalExceptionalDivisorSmoothness

/-! # Exact zero locus on the unchanged global quotient -/
noncomputable section
open Set Function Filter Bundle Manifold
open scoped Topology ContDiff Manifold
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.SharedGeometry

theorem globalExceptionalMap_mem_site (d : ImmersedDisk K) (y : ActualDoublePoint d)
    (s : BlowupSphere) : globalExceptionalMap d y s ∈ globalLocalSiteImage d y :=
  globalLocalSiteInclusion_mem_image d y (globalExceptionalLocal d y s)

theorem globalFormSiteInverse_exceptional (d : ImmersedDisk K) (y : ActualDoublePoint d)
    (s : BlowupSphere) :
    globalFormSiteInverse d y (globalExceptionalMap d y s) = exceptionalPoint s :=
  globalFormSiteInverse_inclusion d y (globalExceptionalLocal d y s)

theorem globalExceptionalDivisorSection_local_zero_iff (d : ImmersedDisk K) (y : ActualDoublePoint d)
    (q : GlobalBlowup d) (hq : q ∈ globalLocalSiteImage d y) :
    globalExceptionalDivisorSection d y q = 0 ↔ localBlowdown (globalFormSiteInverse d y q) = 0 := by
  rw [← localExceptionalDivisorSection_zero_iff (globalFormCutoffParameter d y)
    (globalFormCutoffParameter_pos d y), ← globalExceptionalDivisorSection_local_image d y q hq]
  exact (globalSiteLineFiberToLocal d y q hq).map_eq_zero_iff.symm

theorem globalExceptionalDivisorSection_exterior_ne_zero (d : ImmersedDisk K) (y : ActualDoublePoint d)
    (q : GlobalBlowup d) (he : q ∈ globalSiteLineBaseSet d y none) :
    globalExceptionalDivisorSection d y q ≠ 0 := by
  intro hz
  have hh := globalExceptionalDivisorSection_exterior_hermitian d y q he
  rw [hz] at hh
  simp [globalSiteLineHermitian] at hh

theorem globalExceptionalDivisorSection_zero_iff (d : ImmersedDisk K) (y : ActualDoublePoint d)
    (q : GlobalBlowup d) :
    globalExceptionalDivisorSection d y q = 0 ↔ q ∈ range (globalExceptionalMap d y) := by
  constructor
  · intro hz
    have hq : q ∈ globalLocalSiteImage d y := by
      by_contra hn
      exact globalExceptionalDivisorSection_exterior_ne_zero d y q
        (fun h => hn (globalFormSiteRegion_subset_image d y h)) hz
    have hv := (globalExceptionalDivisorSection_local_zero_iff d y q hq).mp hz
    refine ⟨localBlowupSphere (globalFormSiteInverse d y q), ?_⟩
    have hx : exceptionalPoint (localBlowupSphere (globalFormSiteInverse d y q)) =
        globalFormSiteInverse d y q := by
      apply Subtype.ext
      exact Prod.ext hv.symm rfl
    calc
      globalExceptionalMap d y (localBlowupSphere (globalFormSiteInverse d y q)) =
          globalLocalSiteInclusion d y ⟨globalFormSiteInverse d y q,
            globalFormSiteInverse_mem_local d y q hq⟩ := by
        apply congrArg (globalLocalSiteInclusion d y)
        exact Subtype.ext hx
      _ = q := globalFormSiteInverse_right_inverse d y q hq
  · rintro ⟨s,rfl⟩
    apply (globalExceptionalDivisorSection_local_zero_iff d y _
      (globalExceptionalMap_mem_site d y s)).mpr
    rw [globalFormSiteInverse_exceptional]
    exact localBlowdown_exceptionalPoint s

theorem globalExceptionalDivisorSection_zero_set (d : ImmersedDisk K) (y : ActualDoublePoint d) :
    {q : GlobalBlowup d | globalExceptionalDivisorSection d y q = 0} =
      range (globalExceptionalMap d y) := by
  ext q
  exact globalExceptionalDivisorSection_zero_iff d y q

end KnotHolonomy.Dots.Development.ImmersedCobordism
