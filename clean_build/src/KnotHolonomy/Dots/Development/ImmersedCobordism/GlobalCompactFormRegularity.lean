import KnotHolonomy.Dots.Development.ImmersedCobordism.GlobalCompactFormNativeCharts

/-! # Actual smooth closed chart pullbacks of the global site forms

The two native charts cover the actual local image and have both smooth
directions for the unchanged global model. Elsewhere the form is locally zero.
-/
noncomputable section
open Set Function Filter Manifold
open scoped Topology ContDiff Manifold
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.SharedGeometry

def globalFormChartTangent (d : ImmersedDisk K) (φ : (ℂ × ℂ) → GlobalBlowup d) (v : ℂ × ℂ) :
    (ℂ × ℂ) →L[ℝ] TangentSpace (𝓡∂ 4) (φ v) :=
  (mfderiv 𝓘(ℝ, ℂ × ℂ) (𝓡∂ 4) φ v).comp
    (NormedSpace.fromTangentSpace (𝕜 := ℝ) v).symm.toContinuousLinearMap

def globalTwoFormNativeChart (d : ImmersedDisk K) (α : GlobalBlowupTwoForm d)
    (e : OpenPartialHomeomorph (GlobalBlowup d) (ℂ × ℂ)) (v : ℂ × ℂ) : (ℂ × ℂ) [⋀^Fin 2]→L[ℝ] ℝ :=
  (α (e.symm v)).compContinuousLinearMap (globalFormChartTangent d e.symm v)

theorem globalSiteCompactTwoForm_native_chart (d : ImmersedDisk K) (y : ActualDoublePoint d) (b : Bool)
    (v : ℂ × ℂ) (hv : v ∈ (globalCompactFormNativeChart d y b).target) :
    globalTwoFormNativeChart d (globalSiteCompactTwoForm d y) (globalCompactFormNativeChart d y b) v =
      localBlowupTwoFormChart (localBlowupCompactTwoForm (globalFormCutoffParameter d y)) (compactFormLocalChart b).symm v := by
  have hmem := globalCompactFormNativeChart_source_subset d y b
    ((globalCompactFormNativeChart d y b).map_target hv)
  have hφ := ((globalCompactFormNativeChart_inverse_smooth d y b).contMDiffAt
    ((globalCompactFormNativeChart d y b).open_target.mem_nhds hv)).mdifferentiableAt (by simp)
  have hi := (globalFormSiteInverse_smoothAt d y _ hmem).mdifferentiableAt (by simp)
  have he : globalFormSiteInverse d y ∘ (globalCompactFormNativeChart d y b).symm =ᶠ[𝓝 v]
      (compactFormLocalChart b).symm := by
    filter_upwards [(globalCompactFormNativeChart d y b).open_target.mem_nhds hv] with w hw
    exact globalCompactFormNativeChart_inverse_coordinates d y b w hw
  have hc := mfderiv_comp v hi hφ
  rw [he.mfderiv_eq] at hc
  apply ContinuousAlternatingMap.ext
  intro t
  rw [globalTwoFormNativeChart, globalSiteCompactTwoForm_on_image d y _ hmem]
  simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply]
  have hx := globalCompactFormNativeChart_inverse_coordinates d y b v hv
  rw [hx]
  change localBlowupCompactTwoForm (globalFormCutoffParameter d y) ((compactFormLocalChart b).symm v)
    (fun i => (mfderiv (𝓡∂ 4) 𝓘(ℝ, ℂ × ℂ) (globalFormSiteInverse d y) ((globalCompactFormNativeChart d y b).symm v))
      ((mfderiv 𝓘(ℝ, ℂ × ℂ) (𝓡∂ 4) (globalCompactFormNativeChart d y b).symm v)
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) v).symm (t i)))) =
    localBlowupCompactTwoForm (globalFormCutoffParameter d y) ((compactFormLocalChart b).symm v)
      (fun i => (mfderiv 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) (compactFormLocalChart b).symm v)
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) v).symm (t i)))
  congr 1
  funext i
  exact (congrArg (fun L => L ((NormedSpace.fromTangentSpace (𝕜 := ℝ) v).symm (t i))) hc).symm

theorem globalSiteCompactTwoForm_native_smooth (d : ImmersedDisk K) (y : ActualDoublePoint d) (b : Bool) :
    ContDiffOn ℝ ∞ (globalTwoFormNativeChart d (globalSiteCompactTwoForm d y) (globalCompactFormNativeChart d y b))
      (globalCompactFormNativeChart d y b).target := by
  have hs : ContDiff ℝ ∞
      (localBlowupTwoFormChart (localBlowupCompactTwoForm (globalFormCutoffParameter d y)) (compactFormLocalChart b).symm) := by
    cases b
    · exact localBlowupCompactTwoForm_north_smooth _ (globalFormCutoffParameter_pos d y)
    · exact localBlowupCompactTwoForm_south_smooth _ (globalFormCutoffParameter_pos d y)
  apply hs.contDiffOn.congr
  intro v hv
  exact globalSiteCompactTwoForm_native_chart d y b v hv

theorem globalSiteCompactTwoForm_native_closed (d : ImmersedDisk K) (y : ActualDoublePoint d) (b : Bool)
    (v : ℂ × ℂ) (hv : v ∈ (globalCompactFormNativeChart d y b).target) :
    extDeriv (globalTwoFormNativeChart d (globalSiteCompactTwoForm d y) (globalCompactFormNativeChart d y b)) v = 0 := by
  have he : globalTwoFormNativeChart d (globalSiteCompactTwoForm d y) (globalCompactFormNativeChart d y b) =ᶠ[𝓝 v]
      localBlowupTwoFormChart (localBlowupCompactTwoForm (globalFormCutoffParameter d y)) (compactFormLocalChart b).symm := by
    filter_upwards [(globalCompactFormNativeChart d y b).open_target.mem_nhds hv] with w hw
    exact globalSiteCompactTwoForm_native_chart d y b w hw
  rw [he.extDeriv_eq]
  cases b
  · exact localBlowupCompactTwoForm_north_closed _ (globalFormCutoffParameter_pos d y) v
  · exact localBlowupCompactTwoForm_south_closed _ (globalFormCutoffParameter_pos d y) v

/-- Every actual global point has either a zero neighborhood or one of the
proved genuine native charts with smooth, closed actual form coefficients. -/
theorem globalSiteCompactTwoForm_regular_cover (d : ImmersedDisk K) (y : ActualDoublePoint d) (q : GlobalBlowup d) :
    (∀ᶠ z in 𝓝 q, globalSiteCompactTwoForm d y z = 0) ∨
      ∃ b : Bool, q ∈ (globalCompactFormNativeChart d y b).source ∧
        ContMDiffOn (𝓡∂ 4) 𝓘(ℝ, ℂ × ℂ) ∞ (globalCompactFormNativeChart d y b)
          (globalCompactFormNativeChart d y b).source ∧
        ContMDiffOn 𝓘(ℝ, ℂ × ℂ) (𝓡∂ 4) ∞ (globalCompactFormNativeChart d y b).symm
          (globalCompactFormNativeChart d y b).target ∧
        ContDiffOn ℝ ∞ (globalTwoFormNativeChart d (globalSiteCompactTwoForm d y) (globalCompactFormNativeChart d y b))
          (globalCompactFormNativeChart d y b).target ∧
        ∀ v ∈ (globalCompactFormNativeChart d y b).target,
          extDeriv (globalTwoFormNativeChart d (globalSiteCompactTwoForm d y) (globalCompactFormNativeChart d y b)) v = 0 := by
  classical
  by_cases hq : q ∈ globalLocalSiteImage d y
  · right
    rcases globalCompactFormNativeCharts_cover_image d y q hq with hn | hs
    · exact ⟨false,hn,globalCompactFormNativeChart_smooth d y false,
        globalCompactFormNativeChart_inverse_smooth d y false,globalSiteCompactTwoForm_native_smooth d y false,
        globalSiteCompactTwoForm_native_closed d y false⟩
    · exact ⟨true,hs,globalCompactFormNativeChart_smooth d y true,
        globalCompactFormNativeChart_inverse_smooth d y true,globalSiteCompactTwoForm_native_smooth d y true,
        globalSiteCompactTwoForm_native_closed d y true⟩
  · left
    exact globalSiteCompactTwoForm_zero_neighborhood d y q (fun h => hq (globalFormSiteRegion_subset_image d y h))

end KnotHolonomy.Dots.Development.ImmersedCobordism
