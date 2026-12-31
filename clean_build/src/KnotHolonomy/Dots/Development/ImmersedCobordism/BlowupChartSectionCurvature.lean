import KnotHolonomy.Dots.Development.ImmersedCobordism.BlowupChartConnectionCommutator

/-! # Curvature commutators on every actual smooth section in both covering charts -/
noncomputable section
open Set Function Bundle Manifold
open scoped ComplexConjugate ContDiff Manifold
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.Dots.Development.ImmersedCobordism

def blowupNorthSectionCoordinate (σ : ∀ v : ℂ × ℂ, BlowupLineFiber (northBlowupFrom v))
    (v : ℂ × ℂ) : ℂ := physicalHermitian (blowupNorthChartUnitSection v).val (σ v).val

def blowupSouthSectionCoordinate (σ : ∀ v : ℂ × ℂ, BlowupLineFiber (southBlowupFrom v))
    (v : ℂ × ℂ) : ℂ := physicalHermitian (blowupSouthChartUnitSection v).val (σ v).val

theorem blowupNorthSectionCoordinate_smooth
    (σ : ∀ v : ℂ × ℂ, BlowupLineFiber (northBlowupFrom v))
    (hσ : ContDiff ℝ ∞ (fun v => (σ v).val)) : ContDiff ℝ ∞ (blowupNorthSectionCoordinate σ) :=
  (physicalHermitianBilinear.contDiff.comp
    (tautologicalNorthUnitValue_smooth.comp contDiff_fst)).clm_apply hσ

theorem blowupSouthSectionCoordinate_smooth
    (σ : ∀ v : ℂ × ℂ, BlowupLineFiber (southBlowupFrom v))
    (hσ : ContDiff ℝ ∞ (fun v => (σ v).val)) : ContDiff ℝ ∞ (blowupSouthSectionCoordinate σ) :=
  (physicalHermitianBilinear.contDiff.comp
    (tautologicalSouthUnitValue_smooth.comp contDiff_fst)).clm_apply hσ

theorem blowupNorthSectionCoordinate_reconstruct
    (σ : ∀ v : ℂ × ℂ, BlowupLineFiber (northBlowupFrom v)) :
    blowupNorthSectionCoordinate σ • blowupNorthChartUnitSection = σ := by
  funext v
  exact tautological_unit_reconstruct (localBlowupSphere (northBlowupFrom v))
    (blowupNorthChartUnitSection v) (blowupNorthChartUnitSection_unit v) (σ v)

theorem blowupSouthSectionCoordinate_reconstruct
    (σ : ∀ v : ℂ × ℂ, BlowupLineFiber (southBlowupFrom v)) :
    blowupSouthSectionCoordinate σ • blowupSouthChartUnitSection = σ := by
  funext v
  exact tautological_unit_reconstruct (localBlowupSphere (southBlowupFrom v))
    (blowupSouthChartUnitSection v) (blowupSouthChartUnitSection_unit v) (σ v)

theorem blowupNorthChartLineCommutator_section (b : ℝ) (hb : 0 < b)
    (σ : ∀ v : ℂ × ℂ, BlowupLineFiber (northBlowupFrom v))
    (hσ : ContDiff ℝ ∞ (fun v => (σ v).val)) (v h k : ℂ × ℂ) :
    blowupChartLineCommutator b northBlowupFrom σ h k v =
      (-Complex.I * (2 * Real.pi *
        localBlowupTwoFormChart (localBlowupCompactTwoForm b) northBlowupFrom v ![h,k] : ℝ)) • σ v := by
  have hr := blowupNorthSectionCoordinate_reconstruct σ
  have hc := blowupNorthChartLineCommutator b hb (blowupNorthSectionCoordinate σ)
    (blowupNorthSectionCoordinate_smooth σ hσ) v h k
  rw [hr] at hc
  exact hc.trans (congrArg (fun w : BlowupLineFiber (northBlowupFrom v) =>
    (-Complex.I * (2 * Real.pi * localBlowupTwoFormChart (localBlowupCompactTwoForm b)
      northBlowupFrom v ![h,k] : ℝ)) • w) (congrFun hr v))

theorem blowupSouthChartLineCommutator_section (b : ℝ) (hb : 0 < b)
    (σ : ∀ v : ℂ × ℂ, BlowupLineFiber (southBlowupFrom v))
    (hσ : ContDiff ℝ ∞ (fun v => (σ v).val)) (v h k : ℂ × ℂ) :
    blowupChartLineCommutator b southBlowupFrom σ h k v =
      (-Complex.I * (2 * Real.pi *
        localBlowupTwoFormChart (localBlowupCompactTwoForm b) southBlowupFrom v ![h,k] : ℝ)) • σ v := by
  have hr := blowupSouthSectionCoordinate_reconstruct σ
  have hc := blowupSouthChartLineCommutator b hb (blowupSouthSectionCoordinate σ)
    (blowupSouthSectionCoordinate_smooth σ hσ) v h k
  rw [hr] at hc
  exact hc.trans (congrArg (fun w : BlowupLineFiber (southBlowupFrom v) =>
    (-Complex.I * (2 * Real.pi * localBlowupTwoFormChart (localBlowupCompactTwoForm b)
      southBlowupFrom v ![h,k] : ℝ)) • w) (congrFun hr v))

end KnotHolonomy.Dots.Development.ImmersedCobordism
