import KnotHolonomy.Dots.Development.ImmersedCobordism.GlobalFormSupportGeometry

/-! # Actual sitewise compact two-forms on the unchanged global blow-up

The local inverse is the already proved actual open-image inverse. The global
covectors are zero off that image; their true support lies strictly inside it.
-/
noncomputable section
open Set Function Filter Manifold
open scoped Topology ContDiff Manifold
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.SharedGeometry
attribute [local instance] Classical.propDecidable

abbrev GlobalBlowupTwoForm (d : ImmersedDisk K) :=
  ∀ q : GlobalBlowup d, (TangentSpace (𝓡∂ 4) q) [⋀^Fin 2]→L[ℝ] ℝ

def globalSiteCompactTwoForm (d : ImmersedDisk K) (y : ActualDoublePoint d) (q : GlobalBlowup d) :
    (TangentSpace (𝓡∂ 4) q) [⋀^Fin 2]→L[ℝ] ℝ :=
  if q ∈ globalLocalSiteImage d y then
    (localBlowupCompactTwoForm (globalFormCutoffParameter d y) (globalFormSiteInverse d y q)).compContinuousLinearMap
      (mfderiv (𝓡∂ 4) 𝓘(ℝ, ℂ × ℂ) (globalFormSiteInverse d y) q)
  else 0

theorem globalSiteCompactTwoForm_on_image (d : ImmersedDisk K) (y : ActualDoublePoint d)
    (q : GlobalBlowup d) (hq : q ∈ globalLocalSiteImage d y) :
    globalSiteCompactTwoForm d y q =
      (localBlowupCompactTwoForm (globalFormCutoffParameter d y) (globalFormSiteInverse d y q)).compContinuousLinearMap
        (mfderiv (𝓡∂ 4) 𝓘(ℝ, ℂ × ℂ) (globalFormSiteInverse d y) q) := by
  simp only [globalSiteCompactTwoForm, hq, ite_true]

theorem globalSiteCompactTwoForm_off_image (d : ImmersedDisk K) (y : ActualDoublePoint d)
    (q : GlobalBlowup d) (hq : q ∉ globalLocalSiteImage d y) : globalSiteCompactTwoForm d y q = 0 := by
  simp only [globalSiteCompactTwoForm, hq, ite_false]

theorem globalFormSiteInverse_large_outside_region (d : ImmersedDisk K) (y : ActualDoublePoint d)
    (q : GlobalBlowup d) (hq : q ∈ globalLocalSiteImage d y) (hn : q ∉ globalFormSiteRegion d y) :
    globalFormSupportRadius d y < ‖realBlowdown (globalFormSiteInverse d y q)‖ := by
  apply lt_of_not_ge
  intro hsmall
  let x : localBlowupClosedBall (globalFormSupportRadius d y) :=
    ⟨globalFormSiteInverse d y q, by
      simpa only [localBlowupClosedBall, mem_preimage, Metric.mem_closedBall, dist_zero_right] using hsmall⟩
  apply hn
  refine ⟨x, ?_⟩
  have he : globalFormCompactLocalPoint d y x =
      (⟨globalFormSiteInverse d y q, globalFormSiteInverse_mem_local d y q hq⟩ : globalLocalOpen d y) :=
    Subtype.ext rfl
  rw [globalFormCompactLocalInclusion, he]
  exact globalFormSiteInverse_right_inverse d y q hq

theorem globalSiteCompactTwoForm_outside_region (d : ImmersedDisk K) (y : ActualDoublePoint d)
    (q : GlobalBlowup d) (hn : q ∉ globalFormSiteRegion d y) : globalSiteCompactTwoForm d y q = 0 := by
  by_cases hq : q ∈ globalLocalSiteImage d y
  · rw [globalSiteCompactTwoForm_on_image d y q hq]
    have hlarge := globalFormSiteInverse_large_outside_region d y q hq hn
    have hr := (globalFormSupportRadius_properties d y).1
    have hsq : globalFormCutoffParameter d y < blowupPhysicalRadiusSq (globalFormSiteInverse d y q) := by
      rw [blowupPhysicalRadiusSq_eq]
      unfold globalFormCutoffParameter
      nlinarith
    rw [localBlowupCompactTwoForm_outside _ (globalFormCutoffParameter_pos d y) _ hsq]
    apply ContinuousAlternatingMap.ext
    intro v
    rfl
  · exact globalSiteCompactTwoForm_off_image d y q hq

theorem globalSiteCompactTwoForm_support_subset (d : ImmersedDisk K) (y : ActualDoublePoint d) :
    closure {q : GlobalBlowup d | globalSiteCompactTwoForm d y q ≠ 0} ⊆ globalFormSiteRegion d y := by
  apply closure_minimal
  · intro q hq
    by_contra hn
    exact hq (globalSiteCompactTwoForm_outside_region d y q hn)
  · exact (globalFormSiteRegion_isCompact d y).isClosed

theorem globalSiteCompactTwoForm_compact_support (d : ImmersedDisk K) (y : ActualDoublePoint d) :
    IsCompact (closure {q : GlobalBlowup d | globalSiteCompactTwoForm d y q ≠ 0}) :=
  (globalFormSiteRegion_isCompact d y).of_isClosed_subset isClosed_closure
    (globalSiteCompactTwoForm_support_subset d y)

/-- There is an actual zero neighborhood at every point outside the support-containing region. -/
theorem globalSiteCompactTwoForm_zero_neighborhood (d : ImmersedDisk K) (y : ActualDoublePoint d)
    (q : GlobalBlowup d) (hn : q ∉ globalFormSiteRegion d y) :
    ∀ᶠ z in 𝓝 q, globalSiteCompactTwoForm d y z = 0 := by
  filter_upwards [(globalFormSiteRegion_isCompact d y).isClosed.isOpen_compl.mem_nhds hn] with z hz
  exact globalSiteCompactTwoForm_outside_region d y z hz

theorem globalSiteCompactTwoForm_exterior_zero (d : ImmersedDisk K) (y : ActualDoublePoint d)
    (q : globalExteriorOpen d) : globalSiteCompactTwoForm d y (globalExteriorInclusion d q) = 0 := by
  apply globalSiteCompactTwoForm_outside_region
  intro h
  exact Set.disjoint_left.mp (globalFormSiteRegion_disjoint_exterior d y) h ⟨q,rfl⟩

theorem globalSiteCompactTwoForm_other_site_zero (d : ImmersedDisk K) (i j : ActualDoublePoint d)
    (hij : i ≠ j) (x : globalLocalOpen d j) :
    globalSiteCompactTwoForm d i (globalLocalSiteInclusion d j x) = 0 := by
  apply globalSiteCompactTwoForm_off_image
  intro hi
  exact Set.disjoint_left.mp (globalLocalSiteImages_disjoint d i j hij) hi
    (globalLocalSiteInclusion_mem_image d j x)

end KnotHolonomy.Dots.Development.ImmersedCobordism
