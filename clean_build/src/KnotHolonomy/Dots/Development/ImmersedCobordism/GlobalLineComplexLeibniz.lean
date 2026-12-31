import KnotHolonomy.Dots.Development.ImmersedCobordism.GlobalLineComplexCoordinates

/-! # Genuine complex Leibniz rule for the actual global covariant derivative -/
noncomputable section
open Set Function Bundle Manifold
open scoped ContDiff Manifold
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.SharedGeometry

theorem globalSiteLineLocalDerivative_complex_leibniz (d : ImmersedDisk K) (y : ActualDoublePoint d)
    (g : GlobalBlowup d → ℂ) (σ : ∀ q : GlobalBlowup d, GlobalSiteLineFiber d y q)
    (q : GlobalBlowup d) (hq : q ∈ globalLocalSiteImage d y)
    (hσ : MDifferentiableAt (𝓡∂ 4) 𝓘(ℝ, ℂ × ℂ) (globalSiteLineSectionLocalValue d y σ) q)
    (hg : MDifferentiableAt (𝓡∂ 4) 𝓘(ℝ, ℂ) g q) (v : TangentSpace (𝓡∂ 4) q) :
    globalSiteLineLocalDerivative d y (g • σ) q hq v =
      g q • globalSiteLineLocalDerivative d y σ q hq v +
        (mvfderiv (𝓡∂ 4) g q v) • σ q := by
  have hd := lineConnection_mvfderiv_bilinear (ContinuousLinearMap.lsmul ℝ ℂ)
    g (globalSiteLineSectionLocalValue d y σ) q hg hσ v
  change mvfderiv (𝓡∂ 4) (g • globalSiteLineSectionLocalValue d y σ) q v = _ at hd
  rw [globalSiteLineLocalDerivative_apply, globalSiteLineSectionLocalValue_complex_smul, hd]
  change globalSiteLineFromLocalReal d y q hq
    (blowupLineProjectionToFiber (globalFormSiteInverse d y q)
      (g q • mvfderiv (𝓡∂ 4) (globalSiteLineSectionLocalValue d y σ) q v +
        (mvfderiv (𝓡∂ 4) g q v) • globalSiteLineSectionLocalValue d y σ q) -
      globalSiteLineLocalCorrection d y q v • (Complex.I • globalSiteLineToLocalReal d y q hq (g q • σ q))) = _
  rw [map_add, map_smul, map_smul, globalSiteLineToLocalReal_complex_smul]
  have hp : blowupLineProjectionToFiber (globalFormSiteInverse d y q)
      (globalSiteLineSectionLocalValue d y σ q) = globalSiteLineToLocalReal d y q hq (σ q) :=
    globalSiteLineLocalProjection_fixed d y σ q hq
  rw [hp, smul_comm Complex.I (g q), smul_comm (globalSiteLineLocalCorrection d y q v) (g q),
    map_sub, map_add, globalSiteLineFromLocalReal_complex_smul, globalSiteLineFromLocalReal_complex_smul,
    globalSiteLineFromLocalReal_complex_smul]
  have hinv : globalSiteLineFromLocalReal d y q hq (globalSiteLineToLocalReal d y q hq (σ q)) = σ q :=
    (globalSiteLineFiberToLocal d y q hq).symm_apply_apply (σ q)
  rw [hinv, globalSiteLineLocalDerivative_apply, map_sub, smul_sub]
  change g q • globalSiteLineFromLocalReal d y q hq
      (blowupLineProjectionToFiber (globalFormSiteInverse d y q)
        (mvfderiv (𝓡∂ 4) (globalSiteLineSectionLocalValue d y σ) q v)) +
    (mvfderiv (𝓡∂ 4) g q v) • σ q -
    g q • globalSiteLineFromLocalReal d y q hq
      (globalSiteLineLocalCorrection d y q v • (Complex.I • globalSiteLineToLocalReal d y q hq (σ q))) =
    g q • globalSiteLineFromLocalReal d y q hq
      (blowupLineProjectionToFiber (globalFormSiteInverse d y q)
        (mvfderiv (𝓡∂ 4) (globalSiteLineSectionLocalValue d y σ) q v)) -
    g q • globalSiteLineFromLocalReal d y q hq
      (globalSiteLineLocalCorrection d y q v • (Complex.I • globalSiteLineToLocalReal d y q hq (σ q))) +
    (mvfderiv (𝓡∂ 4) g q v) • σ q
  abel

theorem globalSiteLineExteriorDerivative_complex_leibniz (d : ImmersedDisk K) (y : ActualDoublePoint d)
    (g : GlobalBlowup d → ℂ) (σ : ∀ q : GlobalBlowup d, GlobalSiteLineFiber d y q)
    (q : GlobalBlowup d) (he : q ∈ globalSiteLineBaseSet d y none)
    (hσ : MDifferentiableAt (𝓡∂ 4) 𝓘(ℝ, ℂ) (globalSiteLineSectionCoordinate d y none σ) q)
    (hg : MDifferentiableAt (𝓡∂ 4) 𝓘(ℝ, ℂ) g q) (v : TangentSpace (𝓡∂ 4) q) :
    globalSiteLineExteriorDerivative d y (g • σ) q v =
      g q • globalSiteLineExteriorDerivative d y σ q v + (mvfderiv (𝓡∂ 4) g q v) • σ q := by
  have hd := lineConnection_mvfderiv_bilinear (ContinuousLinearMap.lsmul ℝ ℂ)
    g (globalSiteLineSectionCoordinate d y none σ) q hg hσ v
  change mvfderiv (𝓡∂ 4) (g • globalSiteLineSectionCoordinate d y none σ) q v = _ at hd
  simp only [ContinuousLinearMap.lsmul_apply] at hd
  unfold globalSiteLineExteriorDerivative
  rw [globalSiteLineSectionCoordinate_complex_smul]
  change globalSiteLineFromCoordinateReal d y none q
    (mvfderiv (𝓡∂ 4) (g • globalSiteLineSectionCoordinate d y none σ) q v) = _
  rw [hd, map_add, globalSiteLineFromCoordinateReal_complex_smul, globalSiteLineFromCoordinateReal_complex_smul]
  have hi : globalSiteLineFromCoordinateReal d y none q (globalSiteLineSectionCoordinate d y none σ q) = σ q :=
    globalSiteLineCoordinateReal_inverse d y none q he (σ q)
  rw [hi]
  rfl

theorem globalSiteLineConnection_complex_leibniz (d : ImmersedDisk K) (y : ActualDoublePoint d)
    (g : GlobalBlowup d → ℂ) (σ : ∀ q : GlobalBlowup d, GlobalSiteLineFiber d y q) (q : GlobalBlowup d)
    (hσ : MDifferentiableAt (𝓡∂ 4) ((𝓡∂ 4).prod 𝓘(ℝ, ℂ)) (globalSiteLineSectionTotal d y σ) q)
    (hg : MDifferentiableAt (𝓡∂ 4) 𝓘(ℝ, ℂ) g q) (v : TangentSpace (𝓡∂ 4) q) :
    globalSiteLineConnection d y (g • σ) q v =
      g q • globalSiteLineConnection d y σ q v + (mvfderiv (𝓡∂ 4) g q v) • σ q := by
  by_cases hq : q ∈ globalLocalSiteImage d y
  · rw [globalSiteLineConnection_on_local d y _ q hq, globalSiteLineConnection_on_local d y σ q hq]
    exact globalSiteLineLocalDerivative_complex_leibniz d y g σ q hq
      (globalSiteLineSectionLocalValue_mdifferentiableAt d y σ q hq hσ) hg v
  · have he : q ∈ globalSiteLineBaseSet d y none := fun h => hq (globalFormSiteRegion_subset_image d y h)
    change globalSiteLineDerivative d y (g • σ) q v = g q • globalSiteLineDerivative d y σ q v + _
    rw [globalSiteLineDerivative_off_local d y _ q hq, globalSiteLineDerivative_off_local d y σ q hq]
    exact globalSiteLineExteriorDerivative_complex_leibniz d y g σ q he
      (globalSiteLineSectionCoordinate_mdifferentiableAt d y none σ q he hσ) hg v

end KnotHolonomy.Dots.Development.ImmersedCobordism
