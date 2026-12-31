import KnotHolonomy.Dots.Development.ImmersedCobordism.BlowupLineUnitFrames

/-! # The actual three-patch cover for one global site line bundle -/
noncomputable section
open Set Function Bundle Manifold
open scoped ComplexConjugate ContDiff Manifold
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.SharedGeometry
attribute [local instance] Classical.propDecidable

def globalSiteLineBaseSet (d : ImmersedDisk K) (y : ActualDoublePoint d) :
    Option Bool → Set (GlobalBlowup d)
  | none => (globalFormSiteRegion d y)ᶜ
  | some s => (globalCompactFormNativeChart d y s).source

theorem globalSiteLineBaseSet_isOpen (d : ImmersedDisk K) (y : ActualDoublePoint d) (i : Option Bool) :
    IsOpen (globalSiteLineBaseSet d y i) := by
  cases i with
  | none => exact (globalFormSiteRegion_isCompact d y).isClosed.isOpen_compl
  | some s => exact (globalCompactFormNativeChart d y s).open_source

theorem globalSiteLineBaseSet_cover (d : ImmersedDisk K) (y : ActualDoublePoint d) (q : GlobalBlowup d) :
    ∃ i : Option Bool, q ∈ globalSiteLineBaseSet d y i := by
  by_cases hq : q ∈ globalFormSiteRegion d y
  · rcases globalCompactFormNativeCharts_cover_image d y q
      (globalFormSiteRegion_subset_image d y hq) with hn | hs
    · exact ⟨some false, hn⟩
    · exact ⟨some true, hs⟩
  · exact ⟨none, hq⟩

theorem globalSiteLineLocalPoint_chart (d : ImmersedDisk K) (y : ActualDoublePoint d)
    (s : Bool) (q : GlobalBlowup d) (hq : q ∈ globalSiteLineBaseSet d y (some s)) :
    globalFormSiteInverse d y q ∈ (compactFormLocalChart s).source := by
  obtain ⟨x,hx,rfl⟩ := hq
  rw [globalFormSiteInverse_inclusion]
  simpa only [globalCompactFormRestrictedChart, OpenPartialHomeomorph.subtypeRestr_source,
    mem_preimage] using hx

theorem globalSiteLineOverlap_large (d : ImmersedDisk K) (y : ActualDoublePoint d)
    (q : GlobalBlowup d) (hq : q ∈ globalLocalSiteImage d y)
    (he : q ∈ globalSiteLineBaseSet d y none) :
    globalFormCutoffParameter d y < blowupPhysicalRadiusSq (globalFormSiteInverse d y q) := by
  have hlarge := globalFormSiteInverse_large_outside_region d y q hq he
  have hr := (globalFormSupportRadius_properties d y).1
  rw [blowupPhysicalRadiusSq_eq]
  unfold globalFormCutoffParameter
  nlinarith

theorem globalSiteLineOverlap_nonzero (d : ImmersedDisk K) (y : ActualDoublePoint d)
    (q : GlobalBlowup d) (hq : q ∈ globalLocalSiteImage d y)
    (he : q ∈ globalSiteLineBaseSet d y none) :
    localBlowdown (globalFormSiteInverse d y q) ≠ 0 := by
  have hlarge := globalSiteLineOverlap_large d y q hq he
  intro hz
  have hzero : blowupPhysicalRadiusSq (globalFormSiteInverse d y q) = 0 := by
    simp [blowupPhysicalRadiusSq, hz]
  linarith [globalFormCutoffParameter_pos d y]

theorem globalSiteLineOverlap_parallel (d : ImmersedDisk K) (y : ActualDoublePoint d)
    (q : GlobalBlowup d) (hq : q ∈ globalLocalSiteImage d y)
    (he : q ∈ globalSiteLineBaseSet d y none) :
    blowupModifiedLineConnection (globalFormCutoffParameter d y) blowupPhysicalUnitSection
      (globalFormSiteInverse d y q) = 0 :=
  blowupPhysicalUnitSection_parallel_outside _ (globalFormCutoffParameter_pos d y) _
    (globalSiteLineOverlap_large d y q hq he).le

def globalSiteLineFrame (d : ImmersedDisk K) (y : ActualDoublePoint d)
    (i : Option Bool) (q : GlobalBlowup d) : BlowupLineFiber (globalFormSiteInverse d y q) :=
  match i with
  | none => blowupPhysicalUnitSection (globalFormSiteInverse d y q)
  | some s => blowupLocalUnitSection s (globalFormSiteInverse d y q)

theorem globalSiteLineFrame_unit (d : ImmersedDisk K) (y : ActualDoublePoint d)
    (i : Option Bool) (q : GlobalBlowup d) (hq : q ∈ globalLocalSiteImage d y)
    (hi : q ∈ globalSiteLineBaseSet d y i) :
    physicalHermitian (globalSiteLineFrame d y i q).val (globalSiteLineFrame d y i q).val = 1 := by
  cases i with
  | none => exact blowupPhysicalUnitSection_unit _ (globalSiteLineOverlap_nonzero d y q hq hi)
  | some s => exact blowupLocalUnitSection_unit s _ (globalSiteLineLocalPoint_chart d y s q hi)

theorem globalSiteLineFrame_value_smoothAt (d : ImmersedDisk K) (y : ActualDoublePoint d)
    (i : Option Bool) (q : GlobalBlowup d) (hq : q ∈ globalLocalSiteImage d y)
    (hi : q ∈ globalSiteLineBaseSet d y i) :
    ContMDiffAt (𝓡∂ 4) 𝓘(ℝ, ℂ × ℂ) ∞ (fun z => (globalSiteLineFrame d y i z).val) q := by
  cases i with
  | none =>
    exact (blowupPhysicalUnitSection_value_smoothAt _ (globalSiteLineOverlap_nonzero d y q hq hi)).comp q
      (globalFormSiteInverse_smoothAt d y q hq)
  | some s =>
    exact (blowupLocalUnitSection_value_smoothAt s _ (globalSiteLineLocalPoint_chart d y s q hi)).comp q
      (globalFormSiteInverse_smoothAt d y q hq)

end KnotHolonomy.Dots.Development.ImmersedCobordism
