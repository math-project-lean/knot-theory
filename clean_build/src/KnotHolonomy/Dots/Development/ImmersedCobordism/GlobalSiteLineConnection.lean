import KnotHolonomy.Dots.Development.ImmersedCobordism.GlobalLineLocalDerivative
import KnotHolonomy.Dots.Development.ImmersedCobordism.GlobalLineExteriorDerivative

/-! # The actual global covariant derivative on the constructed site line

This file proves the genuine section differentiability laws. Overlap
compatibility, smoothness and curvature transport are separate obligations.
-/
noncomputable section
open Set Function Bundle Manifold
open scoped ContDiff Manifold
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.SharedGeometry
attribute [local instance] Classical.propDecidable

def globalSiteLineDerivative (d : ImmersedDisk K) (y : ActualDoublePoint d)
    (σ : ∀ q : GlobalBlowup d, GlobalSiteLineFiber d y q) (q : GlobalBlowup d) :
    TangentSpace (𝓡∂ 4) q →L[ℝ] GlobalSiteLineFiber d y q :=
  if hq : q ∈ globalLocalSiteImage d y then globalSiteLineLocalDerivative d y σ q hq
    else globalSiteLineExteriorDerivative d y σ q

theorem globalSiteLineDerivative_local (d : ImmersedDisk K) (y : ActualDoublePoint d)
    (σ : ∀ q : GlobalBlowup d, GlobalSiteLineFiber d y q) (q : GlobalBlowup d)
    (hq : q ∈ globalLocalSiteImage d y) :
    globalSiteLineDerivative d y σ q = globalSiteLineLocalDerivative d y σ q hq := by
  rw [globalSiteLineDerivative, dite_eq_left hq]

theorem globalSiteLineDerivative_off_local (d : ImmersedDisk K) (y : ActualDoublePoint d)
    (σ : ∀ q : GlobalBlowup d, GlobalSiteLineFiber d y q) (q : GlobalBlowup d)
    (hq : q ∉ globalLocalSiteImage d y) :
    globalSiteLineDerivative d y σ q = globalSiteLineExteriorDerivative d y σ q := by
  rw [globalSiteLineDerivative, dite_eq_right hq]

theorem globalSiteLineDerivative_add (d : ImmersedDisk K) (y : ActualDoublePoint d)
    (σ τ : ∀ q : GlobalBlowup d, GlobalSiteLineFiber d y q) (q : GlobalBlowup d)
    (hσ : MDifferentiableAt (𝓡∂ 4) ((𝓡∂ 4).prod 𝓘(ℝ, ℂ)) (globalSiteLineSectionTotal d y σ) q)
    (hτ : MDifferentiableAt (𝓡∂ 4) ((𝓡∂ 4).prod 𝓘(ℝ, ℂ)) (globalSiteLineSectionTotal d y τ) q) :
    globalSiteLineDerivative d y (σ + τ) q = globalSiteLineDerivative d y σ q + globalSiteLineDerivative d y τ q := by
  by_cases hq : q ∈ globalLocalSiteImage d y
  · rw [globalSiteLineDerivative_local d y _ q hq, globalSiteLineDerivative_local d y σ q hq,
      globalSiteLineDerivative_local d y τ q hq]
    exact globalSiteLineLocalDerivative_add d y σ τ q hq
      (globalSiteLineSectionLocalValue_mdifferentiableAt d y σ q hq hσ)
      (globalSiteLineSectionLocalValue_mdifferentiableAt d y τ q hq hτ)
  · have he : q ∈ globalSiteLineBaseSet d y none := fun h => hq (globalFormSiteRegion_subset_image d y h)
    rw [globalSiteLineDerivative_off_local d y _ q hq, globalSiteLineDerivative_off_local d y σ q hq,
      globalSiteLineDerivative_off_local d y τ q hq]
    exact globalSiteLineExteriorDerivative_add d y σ τ q
      (globalSiteLineSectionCoordinate_mdifferentiableAt d y none σ q he hσ)
      (globalSiteLineSectionCoordinate_mdifferentiableAt d y none τ q he hτ)

theorem globalSiteLineDerivative_leibniz (d : ImmersedDisk K) (y : ActualDoublePoint d)
    (g : GlobalBlowup d → ℝ) (σ : ∀ q : GlobalBlowup d, GlobalSiteLineFiber d y q) (q : GlobalBlowup d)
    (hσ : MDifferentiableAt (𝓡∂ 4) ((𝓡∂ 4).prod 𝓘(ℝ, ℂ)) (globalSiteLineSectionTotal d y σ) q)
    (hg : MDifferentiableAt (𝓡∂ 4) 𝓘(ℝ, ℝ) g q) :
    globalSiteLineDerivative d y (g • σ) q =
      g q • globalSiteLineDerivative d y σ q + (mvfderiv (𝓡∂ 4) g q).smulRight (σ q) := by
  by_cases hq : q ∈ globalLocalSiteImage d y
  · rw [globalSiteLineDerivative_local d y _ q hq, globalSiteLineDerivative_local d y σ q hq]
    exact globalSiteLineLocalDerivative_leibniz d y g σ q hq
      (globalSiteLineSectionLocalValue_mdifferentiableAt d y σ q hq hσ) hg
  · have he : q ∈ globalSiteLineBaseSet d y none := fun h => hq (globalFormSiteRegion_subset_image d y h)
    rw [globalSiteLineDerivative_off_local d y _ q hq, globalSiteLineDerivative_off_local d y σ q hq]
    exact globalSiteLineExteriorDerivative_leibniz d y g σ q he
      (globalSiteLineSectionCoordinate_mdifferentiableAt d y none σ q he hσ) hg

def globalSiteLineConnection (d : ImmersedDisk K) (y : ActualDoublePoint d) :
    CovariantDerivative (𝓡∂ 4) ℂ (GlobalSiteLineFiber d y) where
  toFun := globalSiteLineDerivative d y
  isCovariantDerivativeOnUniv :=
    { add := fun {σ τ q} hσ hτ _ => globalSiteLineDerivative_add d y σ τ q hσ hτ
      leibniz := fun {σ g q} hσ hg _ => globalSiteLineDerivative_leibniz d y g σ q hσ hg }

end KnotHolonomy.Dots.Development.ImmersedCobordism
