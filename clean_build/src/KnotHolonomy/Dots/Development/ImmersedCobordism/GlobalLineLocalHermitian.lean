import KnotHolonomy.Dots.Development.ImmersedCobordism.GlobalLineMetricCoordinates

/-! # Physical Hermitian compatibility of the actual transported local operator -/
noncomputable section
open Set Function Filter Bundle Manifold
open scoped Topology ComplexConjugate ContDiff Manifold
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.SharedGeometry

theorem globalSiteLineLocalDerivative_hermitian (d : ImmersedDisk K) (y : ActualDoublePoint d)
    (σ τ : ∀ q : GlobalBlowup d, GlobalSiteLineFiber d y q) (q : GlobalBlowup d)
    (hq : q ∈ globalLocalSiteImage d y)
    (hσ : MDifferentiableAt (𝓡∂ 4) 𝓘(ℝ, ℂ × ℂ) (globalSiteLineSectionLocalValue d y σ) q)
    (hτ : MDifferentiableAt (𝓡∂ 4) 𝓘(ℝ, ℂ × ℂ) (globalSiteLineSectionLocalValue d y τ) q)
    (v : TangentSpace (𝓡∂ 4) q) :
    mvfderiv (𝓡∂ 4) (fun z => globalSiteLineHermitian d y z (σ z) (τ z)) q v =
      globalSiteLineHermitian d y q (globalSiteLineLocalDerivative d y σ q hq v) (τ q) +
        globalSiteLineHermitian d y q (σ q) (globalSiteLineLocalDerivative d y τ q hq v) := by
  rw [lineConnection_mvfderiv_congr _ _ q (globalSiteLineHermitian_local_eventually d y σ τ q hq)]
  have hd := lineConnection_mvfderiv_bilinear physicalHermitianBilinear
    (globalSiteLineSectionLocalValue d y σ) (globalSiteLineSectionLocalValue d y τ) q hσ hτ v
  change mvfderiv (𝓡∂ 4) (fun z => physicalHermitian (globalSiteLineSectionLocalValue d y σ z)
      (globalSiteLineSectionLocalValue d y τ z)) q v =
    physicalHermitian (globalSiteLineSectionLocalValue d y σ q)
      (mvfderiv (𝓡∂ 4) (globalSiteLineSectionLocalValue d y τ) q v) +
    physicalHermitian (mvfderiv (𝓡∂ 4) (globalSiteLineSectionLocalValue d y σ) q v)
      (globalSiteLineSectionLocalValue d y τ q) at hd
  rw [← globalSiteLineFiberToLocal_hermitian d y q hq (globalSiteLineLocalDerivative d y σ q hq v) (τ q),
    ← globalSiteLineFiberToLocal_hermitian d y q hq (σ q) (globalSiteLineLocalDerivative d y τ q hq v),
    globalSiteLineLocalDerivative_image, globalSiteLineLocalDerivative_image]
  change mvfderiv (𝓡∂ 4) (fun z => physicalHermitian (globalSiteLineSectionLocalValue d y σ z)
      (globalSiteLineSectionLocalValue d y τ z)) q v =
    physicalHermitian
      (tautologicalProjection (localBlowupSphere (globalFormSiteInverse d y q))
        (mvfderiv (𝓡∂ 4) (globalSiteLineSectionLocalValue d y σ) q v) -
        globalSiteLineLocalCorrection d y q v • (Complex.I • (globalSiteLineFiberToLocal d y q hq (σ q)).val))
      (globalSiteLineFiberToLocal d y q hq (τ q)).val +
    physicalHermitian (globalSiteLineFiberToLocal d y q hq (σ q)).val
      (tautologicalProjection (localBlowupSphere (globalFormSiteInverse d y q))
        (mvfderiv (𝓡∂ 4) (globalSiteLineSectionLocalValue d y τ) q v) -
        globalSiteLineLocalCorrection d y q v • (Complex.I • (globalSiteLineFiberToLocal d y q hq (τ q)).val))
  rw [physicalHermitian_sub_left, physicalHermitian_sub_right,
    tautologicalProjection_pair_with_fiber (localBlowupSphere (globalFormSiteInverse d y q))
      (globalSiteLineFiberToLocal d y q hq (σ q))]
  rw [← tautologicalProjection_selfadjoint,
    (tautologicalProjection_fixed_iff (localBlowupSphere (globalFormSiteInverse d y q))
      (globalSiteLineFiberToLocal d y q hq (τ q)).val).mpr
        (globalSiteLineFiberToLocal d y q hq (τ q)).property]
  rw [globalSiteLineSectionLocalValue_at d y σ q hq, globalSiteLineSectionLocalValue_at d y τ q hq] at hd
  have hz := physicalHermitian_imaginary_cancel (globalSiteLineLocalCorrection d y q v)
    (globalSiteLineFiberToLocal d y q hq (σ q)).val (globalSiteLineFiberToLocal d y q hq (τ q)).val
  linear_combination hd + hz

end KnotHolonomy.Dots.Development.ImmersedCobordism
