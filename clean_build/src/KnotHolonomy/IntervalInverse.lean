import Mathlib.Order.Hom.Set
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.MonotoneContinuity
import Mathlib.Topology.Order.ProjIcc

/-!
# Continuous inverses on the unit interval

A continuous strictly increasing real function on `[0, 1]` has an inverse on its
image interval. We extend this inverse to all real inputs by first projecting
onto the image interval; the resulting extension remains continuous and takes
all its values in `[0, 1]`.
-/

namespace KnotHolonomy

open Set

variable (f : ℝ → ℝ)
  (hc : ContinuousOn f (Icc 0 1)) (hm : StrictMonoOn f (Icc 0 1))

/-- A continuous strictly increasing function identifies the unit interval with
its endpoint image interval. -/
noncomputable def unitIntervalOrderIso :
    Icc (0 : ℝ) 1 ≃o Icc (f 0) (f 1) :=
  (StrictMonoOn.orderIso f _ hm).trans
    (Set.orderIsoOfEq _ _
      (ContinuousOn.image_Icc_of_monotoneOn zero_le_one hc hm.monotoneOn))

@[simp]
theorem unitIntervalOrderIso_apply (x : Icc (0 : ℝ) 1) :
    (unitIntervalOrderIso f hc hm x : ℝ) = f x := rfl

/-- The image endpoints are strictly ordered. -/
theorem unitInterval_endpoints_lt (hm : StrictMonoOn f (Icc 0 1)) : f 0 < f 1 :=
  hm (by simp) (by simp) zero_lt_one

/-- The interval inverse, extended constantly beyond the image endpoints. -/
noncomputable def unitIntervalInverse (y : ℝ) : ℝ :=
  (unitIntervalOrderIso f hc hm).symm
    (projIcc (f 0) (f 1) (unitInterval_endpoints_lt f hm).le y)

/-- Every value of the extended inverse belongs to the unit interval. -/
theorem unitIntervalInverse_mem (y : ℝ) :
    unitIntervalInverse f hc hm y ∈ Icc (0 : ℝ) 1 :=
  ((unitIntervalOrderIso f hc hm).symm
    (projIcc (f 0) (f 1) (unitInterval_endpoints_lt f hm).le y)).property

/-- Projection at the endpoints gives a globally continuous extension. -/
theorem continuous_unitIntervalInverse :
    Continuous (unitIntervalInverse f hc hm) :=
  continuous_subtype_val.comp
    ((unitIntervalOrderIso f hc hm).symm.continuous.comp continuous_projIcc)

/-- In particular, the inverse is continuous on the image interval. -/
theorem continuousOn_unitIntervalInverse :
    ContinuousOn (unitIntervalInverse f hc hm) (Icc (f 0) (f 1)) :=
  (continuous_unitIntervalInverse f hc hm).continuousOn

/-- The defining right inverse identity on the image interval. -/
theorem apply_unitIntervalInverse {y : ℝ} (hy : y ∈ Icc (f 0) (f 1)) :
    f (unitIntervalInverse f hc hm y) = y := by
  calc
    f (unitIntervalInverse f hc hm y) =
        (projIcc (f 0) (f 1) (unitInterval_endpoints_lt f hm).le y : ℝ) :=
      congrArg Subtype.val ((unitIntervalOrderIso f hc hm).apply_symm_apply _)
    _ = y := by rw [projIcc_of_mem _ hy]

/-- The defining left inverse identity on the original interval. -/
theorem unitIntervalInverse_apply {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    unitIntervalInverse f hc hm (f x) = x := by
  apply hm.injOn (unitIntervalInverse_mem f hc hm (f x)) hx
  exact apply_unitIntervalInverse f hc hm
    ⟨hm.monotoneOn (by simp) hx hx.1, hm.monotoneOn hx (by simp) hx.2⟩

@[simp]
theorem unitIntervalInverse_left : unitIntervalInverse f hc hm (f 0) = 0 :=
  unitIntervalInverse_apply f hc hm (by simp)

@[simp]
theorem unitIntervalInverse_right : unitIntervalInverse f hc hm (f 1) = 1 :=
  unitIntervalInverse_apply f hc hm (by simp)

/-- Image values strictly above the left endpoint have positive inverse. -/
theorem unitIntervalInverse_pos {y : ℝ} (hy0 : f 0 < y) (hy1 : y ≤ f 1) :
    0 < unitIntervalInverse f hc hm y := by
  by_contra h
  have hg0 : unitIntervalInverse f hc hm y = 0 :=
    le_antisymm (not_lt.mp h) (unitIntervalInverse_mem f hc hm y).1
  have he := apply_unitIntervalInverse f hc hm ⟨hy0.le, hy1⟩
  rw [hg0] at he
  exact (ne_of_lt hy0) he

/-- A bundled existential form for constructions needing a continuous interval
inverse with a fixed zero endpoint and positive interior values. -/
theorem exists_continuous_unitInterval_inverse
    (hc : ContinuousOn f (Icc 0 1)) (hm : StrictMonoOn f (Icc 0 1)) :
    ∃ g : ℝ → ℝ, Continuous g ∧
      (∀ y, g y ∈ Icc (0 : ℝ) 1) ∧
      (∀ y ∈ Icc (f 0) (f 1), f (g y) = y) ∧
      g (f 0) = 0 ∧
      (∀ y, f 0 < y → y ≤ f 1 → 0 < g y) := by
  exact ⟨unitIntervalInverse f hc hm, continuous_unitIntervalInverse f hc hm,
    unitIntervalInverse_mem f hc hm, fun _ hy => apply_unitIntervalInverse f hc hm hy,
    unitIntervalInverse_left f hc hm, fun _ hy0 hy1 => unitIntervalInverse_pos f hc hm hy0 hy1⟩

end KnotHolonomy

