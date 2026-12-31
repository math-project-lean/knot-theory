import KnotHolonomy.Dots.Development.ImmersedCobordism.GlobalLineComplexLeibniz

/-! # Genuine metric coordinates and derivative images of the global connection -/
noncomputable section
open Set Function Filter Bundle Manifold
open scoped Topology ComplexConjugate ContDiff Manifold
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.SharedGeometry

def scalarHermitianBilinear : ℂ →L[ℝ] ℂ →L[ℝ] ℂ :=
  (ContinuousLinearMap.mul ℝ ℂ).comp Complex.conjCLE.toContinuousLinearMap

theorem scalarHermitianBilinear_apply (z w : ℂ) : scalarHermitianBilinear z w = star z * w := rfl

theorem globalSiteLineHermitian_coordinate (d : ImmersedDisk K) (y : ActualDoublePoint d)
    (i : Option Bool) (q : GlobalBlowup d) (hi : q ∈ globalSiteLineBaseSet d y i)
    (v w : GlobalSiteLineFiber d y q) :
    globalSiteLineHermitian d y q v w =
      star (globalSiteLineCoordinateReal d y i q v) * globalSiteLineCoordinateReal d y i q w :=
  (globalSiteLineTrivialization_hermitian d y i q hi v w).symm

theorem globalSiteLineHermitian_local_eventually (d : ImmersedDisk K) (y : ActualDoublePoint d)
    (σ τ : ∀ q : GlobalBlowup d, GlobalSiteLineFiber d y q) (q : GlobalBlowup d)
    (hq : q ∈ globalLocalSiteImage d y) :
    (fun z => globalSiteLineHermitian d y z (σ z) (τ z)) =ᶠ[𝓝 q]
      (fun z => physicalHermitian (globalSiteLineSectionLocalValue d y σ z) (globalSiteLineSectionLocalValue d y τ z)) := by
  filter_upwards [(globalLocalSiteImage d y).isOpen.mem_nhds hq] with z hz
  rw [globalSiteLineSectionLocalValue_at d y σ z hz, globalSiteLineSectionLocalValue_at d y τ z hz]
  exact (globalSiteLineFiberToLocal_hermitian d y z hz (σ z) (τ z)).symm

theorem globalSiteLineHermitian_exterior_eventually (d : ImmersedDisk K) (y : ActualDoublePoint d)
    (σ τ : ∀ q : GlobalBlowup d, GlobalSiteLineFiber d y q) (q : GlobalBlowup d)
    (he : q ∈ globalSiteLineBaseSet d y none) :
    (fun z => globalSiteLineHermitian d y z (σ z) (τ z)) =ᶠ[𝓝 q]
      (fun z => star (globalSiteLineSectionCoordinate d y none σ z) * globalSiteLineSectionCoordinate d y none τ z) := by
  filter_upwards [(globalSiteLineBaseSet_isOpen d y none).mem_nhds he] with z hz
  exact globalSiteLineHermitian_coordinate d y none z hz (σ z) (τ z)

theorem globalSiteLineLocalDerivative_image (d : ImmersedDisk K) (y : ActualDoublePoint d)
    (σ : ∀ q : GlobalBlowup d, GlobalSiteLineFiber d y q)
    (q : GlobalBlowup d) (hq : q ∈ globalLocalSiteImage d y) (v : TangentSpace (𝓡∂ 4) q) :
    globalSiteLineFiberToLocal d y q hq (globalSiteLineLocalDerivative d y σ q hq v) =
      blowupLineProjectionToFiber (globalFormSiteInverse d y q)
        (mvfderiv (𝓡∂ 4) (globalSiteLineSectionLocalValue d y σ) q v) -
      globalSiteLineLocalCorrection d y q v • (Complex.I • globalSiteLineFiberToLocal d y q hq (σ q)) := by
  change globalSiteLineFiberToLocal d y q hq ((globalSiteLineFiberToLocal d y q hq).symm _) = _
  rw [ContinuousLinearEquiv.apply_symm_apply]
  rfl

theorem globalSiteLineExteriorDerivative_coordinate (d : ImmersedDisk K) (y : ActualDoublePoint d)
    (σ : ∀ q : GlobalBlowup d, GlobalSiteLineFiber d y q) (q : GlobalBlowup d)
    (he : q ∈ globalSiteLineBaseSet d y none) (v : TangentSpace (𝓡∂ 4) q) :
    globalSiteLineCoordinateReal d y none q (globalSiteLineExteriorDerivative d y σ q v) =
      mvfderiv (𝓡∂ 4) (globalSiteLineSectionCoordinate d y none σ) q v :=
  globalSiteLineFromCoordinateReal_right_inverse d y none q he _

end KnotHolonomy.Dots.Development.ImmersedCobordism
