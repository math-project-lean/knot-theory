import KnotHolonomy.Dots.Development.ImmersedCobordism.GlobalLineConnectionSections

/-! # The genuine exterior trivial derivative on global-line sections -/
noncomputable section
open Set Function Bundle Manifold
open scoped ContDiff Manifold
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.SharedGeometry

def globalSiteLineCoordinateReal (d : ImmersedDisk K) (y : ActualDoublePoint d)
    (i : Option Bool) (q : GlobalBlowup d) : GlobalSiteLineFiber d y q →L[ℝ] ℂ :=
  (((globalSiteLineCore d y).coordChange ((globalSiteLineCore d y).indexAt q) i q).restrictScalars ℝ).comp
    ((globalSiteLineRawCoordinate d y q).toContinuousLinearMap.restrictScalars ℝ)

theorem globalSiteLineCoordinateReal_section (d : ImmersedDisk K) (y : ActualDoublePoint d)
    (i : Option Bool) (σ : ∀ q : GlobalBlowup d, GlobalSiteLineFiber d y q) (q : GlobalBlowup d) :
    globalSiteLineSectionCoordinate d y i σ q = globalSiteLineCoordinateReal d y i q (σ q) := rfl

def globalSiteLineFromCoordinateReal (d : ImmersedDisk K) (y : ActualDoublePoint d)
    (i : Option Bool) (q : GlobalBlowup d) : ℂ →L[ℝ] GlobalSiteLineFiber d y q :=
  ((globalSiteLineTrivialization d y i).symmL ℂ q).restrictScalars ℝ

theorem globalSiteLineCoordinateReal_inverse (d : ImmersedDisk K) (y : ActualDoublePoint d)
    (i : Option Bool) (q : GlobalBlowup d) (hq : q ∈ globalSiteLineBaseSet d y i)
    (v : GlobalSiteLineFiber d y q) :
    globalSiteLineFromCoordinateReal d y i q (globalSiteLineCoordinateReal d y i q v) = v := by
  change (globalSiteLineTrivialization d y i).symmL ℂ q
    ((globalSiteLineTrivialization d y i) ⟨q,v⟩).2 = v
  rw [Bundle.Trivialization.symmL_apply _ hq]
  exact (globalSiteLineTrivialization d y i).symm_apply_apply_mk hq v

theorem globalSiteLineSectionCoordinate_add (d : ImmersedDisk K) (y : ActualDoublePoint d)
    (i : Option Bool) (σ τ : ∀ q : GlobalBlowup d, GlobalSiteLineFiber d y q) :
    globalSiteLineSectionCoordinate d y i (σ + τ) =
      globalSiteLineSectionCoordinate d y i σ + globalSiteLineSectionCoordinate d y i τ := by
  funext q
  exact map_add (globalSiteLineCoordinateReal d y i q) (σ q) (τ q)

theorem globalSiteLineSectionCoordinate_real_smul (d : ImmersedDisk K) (y : ActualDoublePoint d)
    (i : Option Bool) (g : GlobalBlowup d → ℝ) (σ : ∀ q : GlobalBlowup d, GlobalSiteLineFiber d y q) :
    globalSiteLineSectionCoordinate d y i (g • σ) = g • globalSiteLineSectionCoordinate d y i σ := by
  funext q
  exact map_smul (globalSiteLineCoordinateReal d y i q) (g q) (σ q)

def globalSiteLineExteriorDerivative (d : ImmersedDisk K) (y : ActualDoublePoint d)
    (σ : ∀ q : GlobalBlowup d, GlobalSiteLineFiber d y q) (q : GlobalBlowup d) :
    TangentSpace (𝓡∂ 4) q →L[ℝ] GlobalSiteLineFiber d y q :=
  (globalSiteLineFromCoordinateReal d y none q).comp
    (mvfderiv (𝓡∂ 4) (globalSiteLineSectionCoordinate d y none σ) q)

theorem globalSiteLineExteriorDerivative_add (d : ImmersedDisk K) (y : ActualDoublePoint d)
    (σ τ : ∀ q : GlobalBlowup d, GlobalSiteLineFiber d y q) (q : GlobalBlowup d)
    (hσ : MDifferentiableAt (𝓡∂ 4) 𝓘(ℝ, ℂ) (globalSiteLineSectionCoordinate d y none σ) q)
    (hτ : MDifferentiableAt (𝓡∂ 4) 𝓘(ℝ, ℂ) (globalSiteLineSectionCoordinate d y none τ) q) :
    globalSiteLineExteriorDerivative d y (σ + τ) q =
      globalSiteLineExteriorDerivative d y σ q + globalSiteLineExteriorDerivative d y τ q := by
  unfold globalSiteLineExteriorDerivative
  rw [globalSiteLineSectionCoordinate_add, mvfderiv_add hσ hτ]
  ext v
  exact map_add (globalSiteLineFromCoordinateReal d y none q) _ _

theorem globalSiteLineExteriorDerivative_leibniz (d : ImmersedDisk K) (y : ActualDoublePoint d)
    (g : GlobalBlowup d → ℝ) (σ : ∀ q : GlobalBlowup d, GlobalSiteLineFiber d y q)
    (q : GlobalBlowup d) (hq : q ∈ globalSiteLineBaseSet d y none)
    (hσ : MDifferentiableAt (𝓡∂ 4) 𝓘(ℝ, ℂ) (globalSiteLineSectionCoordinate d y none σ) q)
    (hg : MDifferentiableAt (𝓡∂ 4) 𝓘(ℝ, ℝ) g q) :
    globalSiteLineExteriorDerivative d y (g • σ) q =
      g q • globalSiteLineExteriorDerivative d y σ q + (mvfderiv (𝓡∂ 4) g q).smulRight (σ q) := by
  unfold globalSiteLineExteriorDerivative
  rw [globalSiteLineSectionCoordinate_real_smul, mvfderiv_smul hg hσ]
  ext v
  change globalSiteLineFromCoordinateReal d y none q
    (g q • mvfderiv (𝓡∂ 4) (globalSiteLineSectionCoordinate d y none σ) q v +
      (mvfderiv (𝓡∂ 4) g q v) • globalSiteLineCoordinateReal d y none q (σ q)) = _
  rw [map_add, map_smul, map_smul, globalSiteLineCoordinateReal_inverse d y none q hq]
  rfl

end KnotHolonomy.Dots.Development.ImmersedCobordism
