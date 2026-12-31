import KnotHolonomy.Dots.Development.ImmersedCobordism.GlobalLineLocalHermitian

/-! # Genuine Hermitian compatibility of the actual global covariant derivative -/
noncomputable section
open Set Function Filter Bundle Manifold
open scoped Topology ComplexConjugate ContDiff Manifold
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.SharedGeometry

theorem globalSiteLineExteriorDerivative_hermitian (d : ImmersedDisk K) (y : ActualDoublePoint d)
    (σ τ : ∀ q : GlobalBlowup d, GlobalSiteLineFiber d y q) (q : GlobalBlowup d)
    (he : q ∈ globalSiteLineBaseSet d y none)
    (hσ : MDifferentiableAt (𝓡∂ 4) 𝓘(ℝ, ℂ) (globalSiteLineSectionCoordinate d y none σ) q)
    (hτ : MDifferentiableAt (𝓡∂ 4) 𝓘(ℝ, ℂ) (globalSiteLineSectionCoordinate d y none τ) q)
    (v : TangentSpace (𝓡∂ 4) q) :
    mvfderiv (𝓡∂ 4) (fun z => globalSiteLineHermitian d y z (σ z) (τ z)) q v =
      globalSiteLineHermitian d y q (globalSiteLineExteriorDerivative d y σ q v) (τ q) +
        globalSiteLineHermitian d y q (σ q) (globalSiteLineExteriorDerivative d y τ q v) := by
  rw [lineConnection_mvfderiv_congr _ _ q (globalSiteLineHermitian_exterior_eventually d y σ τ q he)]
  have hd := lineConnection_mvfderiv_bilinear scalarHermitianBilinear
    (globalSiteLineSectionCoordinate d y none σ) (globalSiteLineSectionCoordinate d y none τ) q hσ hτ v
  change mvfderiv (𝓡∂ 4) (fun z => star (globalSiteLineSectionCoordinate d y none σ z) *
      globalSiteLineSectionCoordinate d y none τ z) q v =
    star (globalSiteLineSectionCoordinate d y none σ q) *
      mvfderiv (𝓡∂ 4) (globalSiteLineSectionCoordinate d y none τ) q v +
    star (mvfderiv (𝓡∂ 4) (globalSiteLineSectionCoordinate d y none σ) q v) *
      globalSiteLineSectionCoordinate d y none τ q at hd
  rw [globalSiteLineHermitian_coordinate d y none q he,
    globalSiteLineHermitian_coordinate d y none q he,
    globalSiteLineExteriorDerivative_coordinate d y σ q he v,
    globalSiteLineExteriorDerivative_coordinate d y τ q he v]
  exact hd.trans (add_comm _ _)

theorem globalSiteLineConnection_hermitian (d : ImmersedDisk K) (y : ActualDoublePoint d)
    (σ τ : ∀ q : GlobalBlowup d, GlobalSiteLineFiber d y q) (q : GlobalBlowup d)
    (hσ : MDifferentiableAt (𝓡∂ 4) ((𝓡∂ 4).prod 𝓘(ℝ, ℂ)) (globalSiteLineSectionTotal d y σ) q)
    (hτ : MDifferentiableAt (𝓡∂ 4) ((𝓡∂ 4).prod 𝓘(ℝ, ℂ)) (globalSiteLineSectionTotal d y τ) q)
    (v : TangentSpace (𝓡∂ 4) q) :
    mvfderiv (𝓡∂ 4) (fun z => globalSiteLineHermitian d y z (σ z) (τ z)) q v =
      globalSiteLineHermitian d y q (globalSiteLineConnection d y σ q v) (τ q) +
        globalSiteLineHermitian d y q (σ q) (globalSiteLineConnection d y τ q v) := by
  by_cases hq : q ∈ globalLocalSiteImage d y
  · rw [globalSiteLineConnection_on_local d y σ q hq, globalSiteLineConnection_on_local d y τ q hq]
    exact globalSiteLineLocalDerivative_hermitian d y σ τ q hq
      (globalSiteLineSectionLocalValue_mdifferentiableAt d y σ q hq hσ)
      (globalSiteLineSectionLocalValue_mdifferentiableAt d y τ q hq hτ) v
  · have he : q ∈ globalSiteLineBaseSet d y none := fun h => hq (globalFormSiteRegion_subset_image d y h)
    change _ = globalSiteLineHermitian d y q (globalSiteLineDerivative d y σ q v) (τ q) +
      globalSiteLineHermitian d y q (σ q) (globalSiteLineDerivative d y τ q v)
    rw [globalSiteLineDerivative_off_local d y σ q hq, globalSiteLineDerivative_off_local d y τ q hq]
    exact globalSiteLineExteriorDerivative_hermitian d y σ τ q he
      (globalSiteLineSectionCoordinate_mdifferentiableAt d y none σ q he hσ)
      (globalSiteLineSectionCoordinate_mdifferentiableAt d y none τ q he hτ) v

end KnotHolonomy.Dots.Development.ImmersedCobordism
