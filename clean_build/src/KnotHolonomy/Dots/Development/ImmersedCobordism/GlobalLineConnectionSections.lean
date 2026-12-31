import KnotHolonomy.Dots.Development.ImmersedCobordism.GlobalSiteLineComparisonDiffeomorph
import KnotHolonomy.Dots.Development.ImmersedCobordism.LineConnectionDifferentiation

/-! # Actual global line sections and their genuine local and exterior coordinates -/
noncomputable section
open Set Function Bundle Manifold
open scoped ContDiff Manifold
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.SharedGeometry
attribute [local instance] Classical.propDecidable

instance globalSiteLineFiberScalarTower (d : ImmersedDisk K) (y : ActualDoublePoint d)
    (q : GlobalBlowup d) : IsScalarTower ℝ ℂ (GlobalSiteLineFiber d y q) :=
  inferInstanceAs (IsScalarTower ℝ ℂ ℂ)

instance globalSiteLineFiberScalarComm (d : ImmersedDisk K) (y : ActualDoublePoint d)
    (q : GlobalBlowup d) : SMulCommClass ℝ ℂ (GlobalSiteLineFiber d y q) :=
  inferInstanceAs (SMulCommClass ℝ ℂ ℂ)

def globalSiteLineSectionTotal (d : ImmersedDisk K) (y : ActualDoublePoint d)
    (σ : ∀ q : GlobalBlowup d, GlobalSiteLineFiber d y q) (q : GlobalBlowup d) : GlobalSiteLineTotal d y :=
  ⟨q,σ q⟩

def globalSiteLineSectionLocalValue (d : ImmersedDisk K) (y : ActualDoublePoint d)
    (σ : ∀ q : GlobalBlowup d, GlobalSiteLineFiber d y q) : GlobalBlowup d → ℂ × ℂ :=
  globalSiteLineLocalValue d y ∘ globalSiteLineSectionTotal d y σ

def globalSiteLineSectionCoordinate (d : ImmersedDisk K) (y : ActualDoublePoint d) (i : Option Bool)
    (σ : ∀ q : GlobalBlowup d, GlobalSiteLineFiber d y q) (q : GlobalBlowup d) : ℂ :=
  ((globalSiteLineTrivialization d y i) (globalSiteLineSectionTotal d y σ q)).2

theorem globalSiteLineSectionLocalValue_at (d : ImmersedDisk K) (y : ActualDoublePoint d)
    (σ : ∀ q : GlobalBlowup d, GlobalSiteLineFiber d y q) (q : GlobalBlowup d)
    (hq : q ∈ globalLocalSiteImage d y) :
    globalSiteLineSectionLocalValue d y σ q = (globalSiteLineFiberToLocal d y q hq (σ q)).val := by
  unfold globalSiteLineSectionLocalValue globalSiteLineLocalValue globalSiteLineSectionTotal
  dsimp only [Function.comp_apply]
  rw [dite_eq_left hq]

theorem globalSiteLineSectionLocalValue_mdifferentiableAt (d : ImmersedDisk K) (y : ActualDoublePoint d)
    (σ : ∀ q : GlobalBlowup d, GlobalSiteLineFiber d y q) (q : GlobalBlowup d)
    (hq : q ∈ globalLocalSiteImage d y)
    (hσ : MDifferentiableAt (𝓡∂ 4) ((𝓡∂ 4).prod 𝓘(ℝ, ℂ)) (globalSiteLineSectionTotal d y σ) q) :
    MDifferentiableAt (𝓡∂ 4) 𝓘(ℝ, ℂ × ℂ) (globalSiteLineSectionLocalValue d y σ) q :=
  ((globalSiteLineLocalValue_smoothAt d y _ hq).mdifferentiableAt (by simp)).comp q hσ

theorem globalSiteLineSectionCoordinate_mdifferentiableAt (d : ImmersedDisk K) (y : ActualDoublePoint d)
    (i : Option Bool) (σ : ∀ q : GlobalBlowup d, GlobalSiteLineFiber d y q) (q : GlobalBlowup d)
    (hq : q ∈ globalSiteLineBaseSet d y i)
    (hσ : MDifferentiableAt (𝓡∂ 4) ((𝓡∂ 4).prod 𝓘(ℝ, ℂ)) (globalSiteLineSectionTotal d y σ) q) :
    MDifferentiableAt (𝓡∂ 4) 𝓘(ℝ, ℂ) (globalSiteLineSectionCoordinate d y i σ) q := by
  have ht := ((globalSiteLineTrivialization d y i).contMDiffOn (IB := 𝓡∂ 4) (n := ∞)).contMDiffAt
    ((globalSiteLineTrivialization d y i).open_source.mem_nhds
      (show globalSiteLineSectionTotal d y σ q ∈ (globalSiteLineTrivialization d y i).source from hq))
  exact (ht.snd.mdifferentiableAt (by simp)).comp q hσ

theorem globalSiteLineSectionLocalValue_add (d : ImmersedDisk K) (y : ActualDoublePoint d)
    (σ τ : ∀ q : GlobalBlowup d, GlobalSiteLineFiber d y q) :
    globalSiteLineSectionLocalValue d y (σ + τ) =
      globalSiteLineSectionLocalValue d y σ + globalSiteLineSectionLocalValue d y τ := by
  funext q
  change globalSiteLineSectionLocalValue d y (σ + τ) q =
    globalSiteLineSectionLocalValue d y σ q + globalSiteLineSectionLocalValue d y τ q
  by_cases hq : q ∈ globalLocalSiteImage d y
  · rw [globalSiteLineSectionLocalValue_at d y _ q hq,
      globalSiteLineSectionLocalValue_at d y σ q hq, globalSiteLineSectionLocalValue_at d y τ q hq]
    change (globalSiteLineFiberToLocal d y q hq (σ q + τ q)).val = _
    rw [map_add]
    rfl
  · simp [globalSiteLineSectionLocalValue, globalSiteLineLocalValue, globalSiteLineSectionTotal, hq]

theorem globalSiteLineSectionLocalValue_real_smul (d : ImmersedDisk K) (y : ActualDoublePoint d)
    (g : GlobalBlowup d → ℝ) (σ : ∀ q : GlobalBlowup d, GlobalSiteLineFiber d y q) :
    globalSiteLineSectionLocalValue d y (g • σ) = g • globalSiteLineSectionLocalValue d y σ := by
  funext q
  by_cases hq : q ∈ globalLocalSiteImage d y
  · rw [globalSiteLineSectionLocalValue_at d y _ q hq,
      show (g • globalSiteLineSectionLocalValue d y σ) q = g q • globalSiteLineSectionLocalValue d y σ q from rfl,
      globalSiteLineSectionLocalValue_at d y σ q hq]
    have hm := map_smul ((globalSiteLineFiberToLocal d y q hq).toContinuousLinearMap.restrictScalars ℝ)
      (g q) (σ q)
    exact congrArg Subtype.val hm
  · simp [globalSiteLineSectionLocalValue, globalSiteLineLocalValue, globalSiteLineSectionTotal, hq]

end KnotHolonomy.Dots.Development.ImmersedCobordism
