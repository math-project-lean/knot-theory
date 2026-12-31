import KnotHolonomy.Dots.Development.ImmersedCobordism.TautologicalUnitCoordinate

/-! # The actual physical unit section away from the exceptional sphere -/
noncomputable section
open Set Function Filter Topology Bundle Manifold
open scoped Topology ComplexConjugate ContDiff Manifold
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.Dots.Development.ImmersedCobordism

def blowupTautologicalVector (x : LocalBlowup) : BlowupLineFiber x :=
  ⟨localBlowdown x, (mem_tautologicalFiber_iff (localBlowupSphere x) _).mpr x.property⟩

def blowupPhysicalUnitScale (x : LocalBlowup) : ℝ :=
  (Real.sqrt (blowupPhysicalRadiusSq x))⁻¹

def blowupPhysicalUnitSection (x : LocalBlowup) : BlowupLineFiber x :=
  blowupPhysicalUnitScale x • blowupTautologicalVector x

theorem blowupPhysicalRadiusSq_pos (x : LocalBlowup) (hx : localBlowdown x ≠ 0) :
    0 < blowupPhysicalRadiusSq x := by
  have h0 := Complex.normSq_nonneg (localBlowdown x).1
  have h1 := Complex.normSq_nonneg (localBlowdown x).2
  have hn : blowupPhysicalRadiusSq x ≠ 0 := by
    intro h
    apply hx
    have hh : Complex.normSq (localBlowdown x).1 + Complex.normSq (localBlowdown x).2 = 0 := h
    exact Prod.ext (Complex.normSq_eq_zero.mp (by linarith))
      (Complex.normSq_eq_zero.mp (by linarith))
  exact lt_of_le_of_ne (add_nonneg h0 h1) (Ne.symm hn)

theorem blowupPhysicalUnitScale_sq (x : LocalBlowup) (hx : localBlowdown x ≠ 0) :
    blowupPhysicalUnitScale x ^ 2 * blowupPhysicalRadiusSq x = 1 := by
  unfold blowupPhysicalUnitScale
  rw [inv_pow, Real.sq_sqrt (blowupPhysicalRadiusSq_pos x hx).le]
  exact inv_mul_cancel₀ (blowupPhysicalRadiusSq_pos x hx).ne'

theorem blowupPhysicalUnitSection_unit (x : LocalBlowup) (hx : localBlowdown x ≠ 0) :
    physicalHermitian (blowupPhysicalUnitSection x).val (blowupPhysicalUnitSection x).val = 1 := by
  rw [physicalHermitian_self]
  change ((‖complexFour (blowupPhysicalUnitScale x • localBlowdown x)‖ ^ 2 : ℝ) : ℂ) = 1
  rw [map_smul, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  change ((blowupPhysicalUnitScale x ^ 2 * ‖realBlowdown x‖ ^ 2 : ℝ) : ℂ) = 1
  rw [← blowupPhysicalRadiusSq_eq, blowupPhysicalUnitScale_sq x hx, Complex.ofReal_one]

theorem blowupPhysicalUnitScale_smoothAt (x : LocalBlowup) (hx : localBlowdown x ≠ 0) :
    ContMDiffAt 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℝ) ∞ blowupPhysicalUnitScale x := by
  have hp := blowupPhysicalRadiusSq_pos x hx
  have hc : ContDiffAt ℝ ∞ (fun t : ℝ => (Real.sqrt t)⁻¹) (blowupPhysicalRadiusSq x) :=
    (Real.contDiffAt_sqrt hp.ne').inv (Real.sqrt_pos.mpr hp).ne'
  exact hc.contMDiffAt.comp x (blowupPhysicalRadiusSq_smooth x)

theorem blowupPhysicalUnitSection_value_smoothAt (x : LocalBlowup) (hx : localBlowdown x ≠ 0) :
    ContMDiffAt 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) ∞
      (blowupLineSectionValue blowupPhysicalUnitSection) x :=
  (blowupPhysicalUnitScale_smoothAt x hx).smul (localBlowdown_smooth x)

theorem blowupLineSectionTotal_smoothAt_of_value
    (σ : ∀ x : LocalBlowup, BlowupLineFiber x) (x : LocalBlowup)
    (hσ : ContMDiffAt 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) ∞ (blowupLineSectionValue σ) x) :
    ContMDiffAt 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℂ × ℂ).prod 𝓘(ℝ, ℂ)) ∞
      (blowupLineSectionTotal σ) x := by
  rcases localBlowupCharts_cover x with hn | hs
  · apply ((blowupLineTrivialization false).contMDiffAt_iff
      (show blowupLineSectionTotal σ x ∈ (blowupLineTrivialization false).source from hn)).mpr
    refine ⟨contMDiffAt_id, ?_⟩
    exact (ContinuousLinearMap.fst ℝ ℂ ℂ).contDiff.contMDiff.contMDiffAt.comp x hσ
  · apply ((blowupLineTrivialization true).contMDiffAt_iff
      (show blowupLineSectionTotal σ x ∈ (blowupLineTrivialization true).source from hs)).mpr
    refine ⟨contMDiffAt_id, ?_⟩
    exact (ContinuousLinearMap.snd ℝ ℂ ℂ).contDiff.contMDiff.contMDiffAt.comp x hσ

theorem blowupPhysicalUnitSection_smoothAt (x : LocalBlowup) (hx : localBlowdown x ≠ 0) :
    ContMDiffAt 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℂ × ℂ).prod 𝓘(ℝ, ℂ)) ∞
      (blowupLineSectionTotal blowupPhysicalUnitSection) x :=
  blowupLineSectionTotal_smoothAt_of_value _ x (blowupPhysicalUnitSection_value_smoothAt x hx)

end KnotHolonomy.Dots.Development.ImmersedCobordism
