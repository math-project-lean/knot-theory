import KnotHolonomy.Dots.Development.ImmersedCobordism.ExceptionalDivisorScale

/-! # The actual local exceptional divisor section -/
noncomputable section
open Set Function Filter Bundle Manifold
open scoped Topology ContDiff Manifold
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.Dots.Development.ImmersedCobordism

def localExceptionalDivisorSection (b : ℝ) (x : LocalBlowup) : BlowupLineFiber x :=
  exceptionalDivisorScale b (blowupPhysicalRadiusSq x) • blowupTautologicalVector x

theorem localExceptionalDivisorSection_value (b : ℝ) (x : LocalBlowup) :
    (localExceptionalDivisorSection b x).val =
      exceptionalDivisorScale b (blowupPhysicalRadiusSq x) • localBlowdown x := rfl

theorem exceptionalDivisorScale_physical_pos (b : ℝ) (hb : 0 < b) (x : LocalBlowup) :
    0 < exceptionalDivisorScale b (blowupPhysicalRadiusSq x) := by
  apply exceptionalDivisorScale_pos b _ hb
  rw [blowupPhysicalRadiusSq_eq]
  exact sq_nonneg _

theorem localExceptionalDivisorSection_value_smooth (b : ℝ) (hb : 0 < b) :
    ContMDiff 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) ∞ (blowupLineSectionValue (localExceptionalDivisorSection b)) :=
  ((exceptionalDivisorScale_smooth b hb).contMDiff.comp blowupPhysicalRadiusSq_smooth).smul localBlowdown_smooth

theorem localExceptionalDivisorSection_smooth (b : ℝ) (hb : 0 < b) :
    ContMDiff 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℂ × ℂ).prod 𝓘(ℝ, ℂ)) ∞
      (blowupLineSectionTotal (localExceptionalDivisorSection b)) :=
  fun x => blowupLineSectionTotal_smoothAt_of_value _ x (localExceptionalDivisorSection_value_smooth b hb x)

theorem localExceptionalDivisorSection_near_zero (b : ℝ) (hb : 0 < b) (x : LocalBlowup)
    (hx : blowupPhysicalRadiusSq x ≤ b / 2) :
    localExceptionalDivisorSection b x = blowupTautologicalVector x := by
  unfold localExceptionalDivisorSection
  rw [exceptionalDivisorScale_near_zero b _ hb hx, one_smul]

theorem localExceptionalDivisorSection_outside (b : ℝ) (hb : 0 < b) (x : LocalBlowup)
    (hx : b ≤ blowupPhysicalRadiusSq x) :
    localExceptionalDivisorSection b x = blowupPhysicalUnitSection x := by
  unfold localExceptionalDivisorSection
  rw [exceptionalDivisorScale_outside b _ hb hx]
  rfl

theorem localExceptionalDivisorSection_zero_iff (b : ℝ) (hb : 0 < b) (x : LocalBlowup) :
    localExceptionalDivisorSection b x = 0 ↔ localBlowdown x = 0 := by
  constructor
  · intro hx
    have hv := congrArg Subtype.val hx
    change exceptionalDivisorScale b (blowupPhysicalRadiusSq x) • localBlowdown x = 0 at hv
    exact (smul_eq_zero.mp hv).resolve_left (exceptionalDivisorScale_physical_pos b hb x).ne'
  · intro hx
    apply Subtype.ext
    change exceptionalDivisorScale b (blowupPhysicalRadiusSq x) • localBlowdown x = 0
    rw [hx, smul_zero]

theorem localExceptionalDivisorSection_exceptional (b : ℝ) (hb : 0 < b) (s : BlowupSphere) :
    localExceptionalDivisorSection b (exceptionalPoint s) = 0 :=
  (localExceptionalDivisorSection_zero_iff b hb _).mpr (localBlowdown_exceptionalPoint s)

theorem localExceptionalDivisorSection_zero_set (b : ℝ) (hb : 0 < b) :
    {x : LocalBlowup | localExceptionalDivisorSection b x = 0} = exceptionalFiber := by
  ext x
  exact localExceptionalDivisorSection_zero_iff b hb x

end KnotHolonomy.Dots.Development.ImmersedCobordism
