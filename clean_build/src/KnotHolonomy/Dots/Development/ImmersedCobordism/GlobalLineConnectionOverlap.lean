import KnotHolonomy.Dots.Development.ImmersedCobordism.GlobalLineOverlapCoordinates

/-! # Literal agreement of the actual local and exterior covariant derivatives -/
noncomputable section
open Set Function Bundle Manifold
open scoped ContDiff Manifold
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.SharedGeometry

theorem globalSiteLineLocalDerivative_eq_exterior (d : ImmersedDisk K) (y : ActualDoublePoint d)
    (σ : ∀ q : GlobalBlowup d, GlobalSiteLineFiber d y q) (q : GlobalBlowup d)
    (hq : q ∈ globalLocalSiteImage d y) (he : q ∈ globalSiteLineBaseSet d y none)
    (hσ : MDifferentiableAt (𝓡∂ 4) ((𝓡∂ 4).prod 𝓘(ℝ, ℂ)) (globalSiteLineSectionTotal d y σ) q) :
    globalSiteLineLocalDerivative d y σ q hq = globalSiteLineExteriorDerivative d y σ q := by
  ext v
  rw [globalSiteLineLocalDerivative_apply,
    globalSiteLineLocalValue_overlap_derivative d y σ q hq he hσ v,
    globalSiteLineToLocalReal_overlap d y σ q hq he]
  change globalSiteLineFromLocalReal d y q hq
    (blowupLineProjectionToFiber (globalFormSiteInverse d y q)
      (globalSiteLineSectionCoordinate d y none σ q •
        mvfderiv (𝓡∂ 4) (globalSitePhysicalUnitValue d y) q v +
      (mvfderiv (𝓡∂ 4) (globalSiteLineSectionCoordinate d y none σ) q v) •
        globalSitePhysicalUnitValue d y q) -
      globalSiteLineLocalCorrection d y q v • (Complex.I •
        (globalSiteLineSectionCoordinate d y none σ q • blowupPhysicalUnitSection (globalFormSiteInverse d y q)))) = _
  rw [map_add, map_smul, map_smul]
  have hfix : blowupLineProjectionToFiber (globalFormSiteInverse d y q) (globalSitePhysicalUnitValue d y q) =
      blowupPhysicalUnitSection (globalFormSiteInverse d y q) :=
    tautologicalProjectionToFiber_fixed (localBlowupSphere (globalFormSiteInverse d y q)) _
  have hparallel : blowupLineProjectionToFiber (globalFormSiteInverse d y q)
      (mvfderiv (𝓡∂ 4) (globalSitePhysicalUnitValue d y) q v) =
        globalSiteLineLocalCorrection d y q v • (Complex.I • blowupPhysicalUnitSection (globalFormSiteInverse d y q)) :=
    globalSitePhysicalUnitValue_projected_parallel d y q hq he v
  rw [hfix, hparallel]
  have halg : globalSiteLineSectionCoordinate d y none σ q •
        (globalSiteLineLocalCorrection d y q v • (Complex.I • blowupPhysicalUnitSection (globalFormSiteInverse d y q))) +
      (mvfderiv (𝓡∂ 4) (globalSiteLineSectionCoordinate d y none σ) q v) • blowupPhysicalUnitSection (globalFormSiteInverse d y q) -
      globalSiteLineLocalCorrection d y q v • (Complex.I •
        (globalSiteLineSectionCoordinate d y none σ q • blowupPhysicalUnitSection (globalFormSiteInverse d y q))) =
      (mvfderiv (𝓡∂ 4) (globalSiteLineSectionCoordinate d y none σ) q v) • blowupPhysicalUnitSection (globalFormSiteInverse d y q) := by
    rw [smul_comm (globalSiteLineSectionCoordinate d y none σ q) (globalSiteLineLocalCorrection d y q v),
      smul_comm (globalSiteLineSectionCoordinate d y none σ q) Complex.I]
    abel
  rw [halg, globalSiteLineFromLocalReal_physical_frame d y q hq he]
  rfl

theorem globalSiteLineConnection_on_exterior (d : ImmersedDisk K) (y : ActualDoublePoint d)
    (σ : ∀ q : GlobalBlowup d, GlobalSiteLineFiber d y q) (q : GlobalBlowup d)
    (he : q ∈ globalSiteLineBaseSet d y none)
    (hσ : MDifferentiableAt (𝓡∂ 4) ((𝓡∂ 4).prod 𝓘(ℝ, ℂ)) (globalSiteLineSectionTotal d y σ) q) :
    globalSiteLineConnection d y σ q = globalSiteLineExteriorDerivative d y σ q := by
  by_cases hq : q ∈ globalLocalSiteImage d y
  · change globalSiteLineDerivative d y σ q = _
    rw [globalSiteLineDerivative_local d y σ q hq]
    exact globalSiteLineLocalDerivative_eq_exterior d y σ q hq he hσ
  · exact globalSiteLineDerivative_off_local d y σ q hq

theorem globalSiteLineConnection_on_local (d : ImmersedDisk K) (y : ActualDoublePoint d)
    (σ : ∀ q : GlobalBlowup d, GlobalSiteLineFiber d y q) (q : GlobalBlowup d)
    (hq : q ∈ globalLocalSiteImage d y) :
    globalSiteLineConnection d y σ q = globalSiteLineLocalDerivative d y σ q hq :=
  globalSiteLineDerivative_local d y σ q hq

end KnotHolonomy.Dots.Development.ImmersedCobordism
