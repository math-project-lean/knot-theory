import KnotHolonomy.Dots.Development.ImmersedCobordism.GlobalSiteLineConnection

/-! # The genuine physical parallel frame on the actual global overlap -/
noncomputable section
open Set Function Filter Bundle Manifold
open scoped Topology ContDiff Manifold
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.SharedGeometry

def globalSitePhysicalUnitValue (d : ImmersedDisk K) (y : ActualDoublePoint d) : GlobalBlowup d → ℂ × ℂ :=
  blowupLineSectionValue blowupPhysicalUnitSection ∘ globalFormSiteInverse d y

theorem globalSitePhysicalUnitValue_smoothAt (d : ImmersedDisk K) (y : ActualDoublePoint d)
    (q : GlobalBlowup d) (hq : q ∈ globalLocalSiteImage d y) (he : q ∈ globalSiteLineBaseSet d y none) :
    ContMDiffAt (𝓡∂ 4) 𝓘(ℝ, ℂ × ℂ) ∞ (globalSitePhysicalUnitValue d y) q :=
  (blowupPhysicalUnitSection_value_smoothAt _ (globalSiteLineOverlap_nonzero d y q hq he)).comp q
    (globalFormSiteInverse_smoothAt d y q hq)

theorem globalSitePhysicalUnitValue_projected_parallel (d : ImmersedDisk K) (y : ActualDoublePoint d)
    (q : GlobalBlowup d) (hq : q ∈ globalLocalSiteImage d y) (he : q ∈ globalSiteLineBaseSet d y none)
    (v : TangentSpace (𝓡∂ 4) q) :
    ((blowupLineProjectionToFiber (globalFormSiteInverse d y q)).restrictScalars ℝ)
      (mvfderiv (𝓡∂ 4) (globalSitePhysicalUnitValue d y) q v) =
        globalSiteLineLocalCorrection d y q v •
          (Complex.I • blowupPhysicalUnitSection (globalFormSiteInverse d y q)) := by
  have hunit := (blowupPhysicalUnitSection_value_smoothAt _
    (globalSiteLineOverlap_nonzero d y q hq he)).mdifferentiableAt (by simp)
  have hinv := (globalFormSiteInverse_smoothAt d y q hq).mdifferentiableAt (by simp)
  have hc := mvfderiv_comp q hunit hinv
  change mvfderiv (𝓡∂ 4) (globalSitePhysicalUnitValue d y) q = _ at hc
  rw [hc]
  have hz := congrArg (fun L => L (mfderiv (𝓡∂ 4) 𝓘(ℝ, ℂ × ℂ) (globalFormSiteInverse d y) q v))
    (globalSiteLineOverlap_parallel d y q hq he)
  change ((blowupLineProjectionToFiber (globalFormSiteInverse d y q)).restrictScalars ℝ)
      (mvfderiv 𝓘(ℝ, ℂ × ℂ) (blowupLineSectionValue blowupPhysicalUnitSection)
        (globalFormSiteInverse d y q) (mfderiv (𝓡∂ 4) 𝓘(ℝ, ℂ × ℂ) (globalFormSiteInverse d y) q v)) -
    globalSiteLineLocalCorrection d y q v •
      (Complex.I • blowupPhysicalUnitSection (globalFormSiteInverse d y q)) = 0 at hz
  exact sub_eq_zero.mp hz

theorem globalSiteLineSectionLocalValue_overlap_eventually (d : ImmersedDisk K) (y : ActualDoublePoint d)
    (σ : ∀ q : GlobalBlowup d, GlobalSiteLineFiber d y q) (q : GlobalBlowup d)
    (hq : q ∈ globalLocalSiteImage d y) (he : q ∈ globalSiteLineBaseSet d y none) :
    globalSiteLineSectionLocalValue d y σ =ᶠ[𝓝 q]
      (globalSiteLineSectionCoordinate d y none σ) • globalSitePhysicalUnitValue d y := by
  filter_upwards [(globalLocalSiteImage d y).isOpen.mem_nhds hq,
    (globalSiteLineBaseSet_isOpen d y none).mem_nhds he] with z hz hz0
  exact globalSiteLineLocalValue_chart d y none (globalSiteLineSectionTotal d y σ z) hz hz0

end KnotHolonomy.Dots.Development.ImmersedCobordism
