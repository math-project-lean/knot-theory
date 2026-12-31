import KnotHolonomy.Dots.Development.ImmersedCobordism.GlobalLineConnectionSections

/-! # The actual local covariant derivative on global-line sections -/
noncomputable section
open Set Function Bundle Manifold
open scoped ContDiff Manifold
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.SharedGeometry

def globalSiteLineToLocalReal (d : ImmersedDisk K) (y : ActualDoublePoint d)
    (q : GlobalBlowup d) (hq : q ∈ globalLocalSiteImage d y) :
    GlobalSiteLineFiber d y q →L[ℝ] BlowupLineFiber (globalFormSiteInverse d y q) :=
  (globalSiteLineFiberToLocal d y q hq).toContinuousLinearMap.restrictScalars ℝ

def globalSiteLineFromLocalReal (d : ImmersedDisk K) (y : ActualDoublePoint d)
    (q : GlobalBlowup d) (hq : q ∈ globalLocalSiteImage d y) :
    BlowupLineFiber (globalFormSiteInverse d y q) →L[ℝ] GlobalSiteLineFiber d y q :=
  (globalSiteLineFiberToLocal d y q hq).symm.toContinuousLinearMap.restrictScalars ℝ

def globalSiteLineLocalCorrection (d : ImmersedDisk K) (y : ActualDoublePoint d) (q : GlobalBlowup d) :
    TangentSpace (𝓡∂ 4) q →L[ℝ] ℝ :=
  (blowupLineCorrection (globalFormCutoffParameter d y) (globalFormSiteInverse d y q)).comp
    (mfderiv (𝓡∂ 4) 𝓘(ℝ, ℂ × ℂ) (globalFormSiteInverse d y) q)

def globalSiteLineLocalDerivative (d : ImmersedDisk K) (y : ActualDoublePoint d)
    (σ : ∀ q : GlobalBlowup d, GlobalSiteLineFiber d y q)
    (q : GlobalBlowup d) (hq : q ∈ globalLocalSiteImage d y) :
    TangentSpace (𝓡∂ 4) q →L[ℝ] GlobalSiteLineFiber d y q :=
  (globalSiteLineFromLocalReal d y q hq).comp
    (((blowupLineProjectionToFiber (globalFormSiteInverse d y q)).restrictScalars ℝ).comp
      (mvfderiv (𝓡∂ 4) (globalSiteLineSectionLocalValue d y σ) q) -
        (globalSiteLineLocalCorrection d y q).smulRight
          (Complex.I • globalSiteLineToLocalReal d y q hq (σ q)))

theorem globalSiteLineLocalDerivative_apply (d : ImmersedDisk K) (y : ActualDoublePoint d)
    (σ : ∀ q : GlobalBlowup d, GlobalSiteLineFiber d y q)
    (q : GlobalBlowup d) (hq : q ∈ globalLocalSiteImage d y) (v : TangentSpace (𝓡∂ 4) q) :
    globalSiteLineLocalDerivative d y σ q hq v =
      globalSiteLineFromLocalReal d y q hq
        (((blowupLineProjectionToFiber (globalFormSiteInverse d y q)).restrictScalars ℝ)
          (mvfderiv (𝓡∂ 4) (globalSiteLineSectionLocalValue d y σ) q v) -
        (globalSiteLineLocalCorrection d y q v) • (Complex.I • globalSiteLineToLocalReal d y q hq (σ q))) := rfl

theorem globalSiteLineLocalProjection_fixed (d : ImmersedDisk K) (y : ActualDoublePoint d)
    (σ : ∀ q : GlobalBlowup d, GlobalSiteLineFiber d y q)
    (q : GlobalBlowup d) (hq : q ∈ globalLocalSiteImage d y) :
    ((blowupLineProjectionToFiber (globalFormSiteInverse d y q)).restrictScalars ℝ)
      (globalSiteLineSectionLocalValue d y σ q) = globalSiteLineToLocalReal d y q hq (σ q) := by
  rw [globalSiteLineSectionLocalValue_at d y σ q hq]
  exact tautologicalProjectionToFiber_fixed (localBlowupSphere (globalFormSiteInverse d y q)) _

theorem globalSiteLineLocalDerivative_add (d : ImmersedDisk K) (y : ActualDoublePoint d)
    (σ τ : ∀ q : GlobalBlowup d, GlobalSiteLineFiber d y q)
    (q : GlobalBlowup d) (hq : q ∈ globalLocalSiteImage d y)
    (hσ : MDifferentiableAt (𝓡∂ 4) 𝓘(ℝ, ℂ × ℂ) (globalSiteLineSectionLocalValue d y σ) q)
    (hτ : MDifferentiableAt (𝓡∂ 4) 𝓘(ℝ, ℂ × ℂ) (globalSiteLineSectionLocalValue d y τ) q) :
    globalSiteLineLocalDerivative d y (σ + τ) q hq =
      globalSiteLineLocalDerivative d y σ q hq + globalSiteLineLocalDerivative d y τ q hq := by
  ext v
  simp only [globalSiteLineLocalDerivative_apply, globalSiteLineSectionLocalValue_add,
    mvfderiv_add hσ hτ, add_apply, Pi.add_apply, map_add, smul_add, map_sub]
  abel

theorem globalSiteLineLocalDerivative_leibniz (d : ImmersedDisk K) (y : ActualDoublePoint d)
    (g : GlobalBlowup d → ℝ) (σ : ∀ q : GlobalBlowup d, GlobalSiteLineFiber d y q)
    (q : GlobalBlowup d) (hq : q ∈ globalLocalSiteImage d y)
    (hσ : MDifferentiableAt (𝓡∂ 4) 𝓘(ℝ, ℂ × ℂ) (globalSiteLineSectionLocalValue d y σ) q)
    (hg : MDifferentiableAt (𝓡∂ 4) 𝓘(ℝ, ℝ) g q) :
    globalSiteLineLocalDerivative d y (g • σ) q hq =
      g q • globalSiteLineLocalDerivative d y σ q hq + (mvfderiv (𝓡∂ 4) g q).smulRight (σ q) := by
  ext v
  simp only [globalSiteLineLocalDerivative_apply, globalSiteLineSectionLocalValue_real_smul,
    mvfderiv_smul hg hσ, add_apply, smul_apply, ContinuousLinearMap.smulRight_apply]
  change globalSiteLineFromLocalReal d y q hq
      (((blowupLineProjectionToFiber (globalFormSiteInverse d y q)).restrictScalars ℝ)
        (g q • mvfderiv (𝓡∂ 4) (globalSiteLineSectionLocalValue d y σ) q v +
          (mvfderiv (𝓡∂ 4) g q v) • globalSiteLineSectionLocalValue d y σ q) -
        (globalSiteLineLocalCorrection d y q v) • (Complex.I • globalSiteLineToLocalReal d y q hq (g q • σ q))) = _
  rw [map_add, map_smul, map_smul, globalSiteLineLocalProjection_fixed d y σ q hq, map_smul,
    smul_comm Complex.I (g q), smul_comm (globalSiteLineLocalCorrection d y q v) (g q)]
  rw [map_sub, map_add, map_smul, map_smul, map_smul]
  have hinv : globalSiteLineFromLocalReal d y q hq (globalSiteLineToLocalReal d y q hq (σ q)) = σ q :=
    (globalSiteLineFiberToLocal d y q hq).symm_apply_apply (σ q)
  rw [hinv]
  rw [map_sub, smul_sub]
  abel

end KnotHolonomy.Dots.Development.ImmersedCobordism
