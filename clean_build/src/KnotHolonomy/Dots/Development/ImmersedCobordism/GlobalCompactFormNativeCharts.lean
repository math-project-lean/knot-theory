import KnotHolonomy.Dots.Development.ImmersedCobordism.GlobalFormModelDiffeomorphism
import KnotHolonomy.Dots.Development.ImmersedCobordism.GlobalCompactFormPullbacks

/-! # Actual native complex charts on the global local-site images

These partial homeomorphisms use the existing open embedding and old local
charts. Both smooth directions refer to the unchanged global half-space model.
-/
noncomputable section
open Set Function Filter Manifold
open scoped Topology ContDiff Manifold
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.SharedGeometry


def compactFormLocalChart (b : Bool) : OpenPartialHomeomorph LocalBlowup (ℂ × ℂ) :=
  if b then southBlowupChart else northBlowupChart

theorem compactFormLocalChart_mem_atlas (b : Bool) :
    compactFormLocalChart b ∈ atlas (ℂ × ℂ) LocalBlowup := by
  change compactFormLocalChart b ∈ ({northBlowupChart,southBlowupChart} : Set _)
  cases b <;> simp [compactFormLocalChart]

def globalCompactFormRestrictedChart (d : ImmersedDisk K) (y : ActualDoublePoint d) (b : Bool) :
    OpenPartialHomeomorph (globalLocalOpen d y) (ℂ × ℂ) :=
  (compactFormLocalChart b).subtypeRestr ⟨globalExceptionalLocal d y (northSphere 0)⟩

theorem globalCompactFormRestrictedChart_mem_maximalAtlas (d : ImmersedDisk K) (y : ActualDoublePoint d) (b : Bool) :
    globalCompactFormRestrictedChart d y b ∈ IsManifold.maximalAtlas 𝓘(ℝ, ℂ × ℂ) ∞ (globalLocalOpen d y) :=
  StructureGroupoid.subtypeRestr_mem_maximalAtlas (compactFormLocalChart_mem_atlas b) _

def globalCompactFormNativeChart (d : ImmersedDisk K) (y : ActualDoublePoint d) (b : Bool) :
    OpenPartialHomeomorph (GlobalBlowup d) (ℂ × ℂ) :=
  (globalCompactFormRestrictedChart d y b).lift_openEmbedding (globalLocalSiteInclusion_isOpenEmbedding d y)

theorem globalCompactFormNativeChart_apply (d : ImmersedDisk K) (y : ActualDoublePoint d) (b : Bool)
    (x : globalLocalOpen d y) :
    globalCompactFormNativeChart d y b (globalLocalSiteInclusion d y x) = compactFormLocalChart b x.val :=
  OpenPartialHomeomorph.lift_openEmbedding_apply _ _

theorem globalCompactFormNativeChart_inverse (d : ImmersedDisk K) (y : ActualDoublePoint d) (b : Bool)
    (v : ℂ × ℂ) :
    (globalCompactFormNativeChart d y b).symm v =
      globalLocalSiteInclusion d y ((globalCompactFormRestrictedChart d y b).symm v) := rfl

theorem globalCompactFormNativeChart_source_subset (d : ImmersedDisk K) (y : ActualDoublePoint d) (b : Bool) :
    (globalCompactFormNativeChart d y b).source ⊆ globalLocalSiteImage d y := by
  rintro q ⟨x,hx,rfl⟩
  exact globalLocalSiteInclusion_mem_image d y x

theorem globalCompactFormNativeChart_inverse_smooth (d : ImmersedDisk K) (y : ActualDoublePoint d) (b : Bool) :
    ContMDiffOn 𝓘(ℝ, ℂ × ℂ) (𝓡∂ 4) ∞ (globalCompactFormNativeChart d y b).symm
      (globalCompactFormNativeChart d y b).target :=
  (globalLocalSiteInclusion_complex_smooth d y).comp_contMDiffOn
    (contMDiffOn_symm_of_mem_maximalAtlas (globalCompactFormRestrictedChart_mem_maximalAtlas d y b))

theorem globalCompactFormNativeChart_inverse_coordinates (d : ImmersedDisk K) (y : ActualDoublePoint d) (b : Bool)
    (v : ℂ × ℂ) (hv : v ∈ (globalCompactFormNativeChart d y b).target) :
    globalFormSiteInverse d y ((globalCompactFormNativeChart d y b).symm v) = (compactFormLocalChart b).symm v := by
  rw [globalCompactFormNativeChart_inverse, globalFormSiteInverse_inclusion]
  exact OpenPartialHomeomorph.subtypeRestr_symm_apply _ _ hv

theorem globalCompactFormNativeChart_smooth (d : ImmersedDisk K) (y : ActualDoublePoint d) (b : Bool) :
    ContMDiffOn (𝓡∂ 4) 𝓘(ℝ, ℂ × ℂ) ∞ (globalCompactFormNativeChart d y b)
      (globalCompactFormNativeChart d y b).source := by
  intro q hq
  obtain ⟨x,hx,rfl⟩ := hq
  have hloc : x.val ∈ (compactFormLocalChart b).source := by
    simpa only [globalCompactFormRestrictedChart, OpenPartialHomeomorph.subtypeRestr_source, mem_preimage] using hx
  have hemax := IsManifold.subset_maximalAtlas (I := 𝓘(ℝ, ℂ × ℂ)) (n := ∞) (compactFormLocalChart_mem_atlas b)
  have hc := (contMDiffOn_of_mem_maximalAtlas hemax).contMDiffAt
    ((compactFormLocalChart b).open_source.mem_nhds hloc)
  have hi := globalFormSiteInverse_smoothAt d y _ (globalLocalSiteInclusion_mem_image d y x)
  rw [← globalFormSiteInverse_inclusion d y x] at hc
  apply ((hc.comp _ hi).congr_of_eventuallyEq ?_).contMDiffWithinAt
  filter_upwards [(globalCompactFormNativeChart d y b).open_source.mem_nhds ⟨x,hx,rfl⟩] with q hq
  obtain ⟨z,hz,rfl⟩ := hq
  simp only [globalCompactFormNativeChart_apply, Function.comp_apply, globalFormSiteInverse_inclusion]

theorem globalCompactFormNativeCharts_cover_image (d : ImmersedDisk K) (y : ActualDoublePoint d)
    (q : GlobalBlowup d) (hq : q ∈ globalLocalSiteImage d y) :
    q ∈ (globalCompactFormNativeChart d y false).source ∨ q ∈ (globalCompactFormNativeChart d y true).source := by
  obtain ⟨x,rfl⟩ := hq
  rcases localBlowupCharts_cover x.val with hn | hs
  · refine Or.inl ⟨x,?_,rfl⟩
    simpa [globalCompactFormRestrictedChart, compactFormLocalChart] using hn
  · refine Or.inr ⟨x,?_,rfl⟩
    simpa [globalCompactFormRestrictedChart, compactFormLocalChart] using hs

end KnotHolonomy.Dots.Development.ImmersedCobordism
