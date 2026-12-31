import KnotHolonomy.Dots.Development.ImmersedCobordism.TautologicalSmoothBundle

/-! # Actual complex-linear Hermitian projection onto each tautological fiber -/
noncomputable section
open Set Function
open scoped ComplexConjugate
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.Dots.Development.ImmersedCobordism

def tautologicalProjection (s : BlowupSphere) : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ) :=
  ((((1 + (blowupHeight s : ℂ)) / 2) • ContinuousLinearMap.fst ℂ ℂ ℂ) +
    ((star (blowupComplex s) / 2) • ContinuousLinearMap.snd ℂ ℂ ℂ)).prod
  (((blowupComplex s / 2) • ContinuousLinearMap.fst ℂ ℂ ℂ) +
    (((1 - (blowupHeight s : ℂ)) / 2) • ContinuousLinearMap.snd ℂ ℂ ℂ))

theorem tautologicalProjection_formula (s : BlowupSphere) (z : ℂ × ℂ) :
    tautologicalProjection s z =
      (((1 + (blowupHeight s : ℂ)) / 2) * z.1 + (star (blowupComplex s) / 2) * z.2,
        (blowupComplex s / 2) * z.1 + ((1 - (blowupHeight s : ℂ)) / 2) * z.2) := rfl

theorem tautologicalProjection_matrix (s : BlowupSphere) (z : ℂ × ℂ) :
    ![(tautologicalProjection s z).1, (tautologicalProjection s z).2] =
      (blowupProjector s).mulVec ![z.1, z.2] := by
  ext i
  fin_cases i <;> simp [tautologicalProjection_formula, Matrix.mulVec, dotProduct, Fin.sum_univ_two, blowupProjector]

theorem tautologicalProjection_idempotent (s : BlowupSphere) (z : ℂ × ℂ) :
    tautologicalProjection s (tautologicalProjection s z) = tautologicalProjection s z := by
  have hv : ![(tautologicalProjection s (tautologicalProjection s z)).1,
      (tautologicalProjection s (tautologicalProjection s z)).2] =
      ![(tautologicalProjection s z).1, (tautologicalProjection s z).2] := by
    rw [tautologicalProjection_matrix, tautologicalProjection_matrix, Matrix.mulVec_mulVec,
      blowupProjector_idempotent]
  exact Prod.ext (congrFun hv 0) (congrFun hv 1)

theorem tautologicalProjection_fixed_iff (s : BlowupSphere) (z : ℂ × ℂ) :
    tautologicalProjection s z = z ↔ z ∈ tautologicalFiber s := by
  rw [mem_tautologicalFiber_iff]
  change tautologicalProjection s z = z ↔ (blowupProjector s).mulVec ![z.1, z.2] = ![z.1, z.2]
  rw [← tautologicalProjection_matrix]
  constructor
  · intro h; rw [h]
  · intro h; exact Prod.ext (congrFun h 0) (congrFun h 1)

def tautologicalProjectionToFiber (s : BlowupSphere) : (ℂ × ℂ) →L[ℂ] tautologicalFiber s :=
  (tautologicalProjection s).codRestrict (tautologicalFiber s)
    (fun z => (tautologicalProjection_fixed_iff s _).mp (tautologicalProjection_idempotent s z))

@[simp] theorem tautologicalProjectionToFiber_value (s : BlowupSphere) (z : ℂ × ℂ) :
    (tautologicalProjectionToFiber s z).val = tautologicalProjection s z := rfl

@[simp] theorem tautologicalProjectionToFiber_fixed (s : BlowupSphere) (z : tautologicalFiber s) :
    tautologicalProjectionToFiber s z.val = z :=
  Subtype.ext ((tautologicalProjection_fixed_iff s z.val).mpr z.property)

theorem tautologicalProjection_selfadjoint (s : BlowupSphere) (v w : ℂ × ℂ) :
    physicalHermitian v (tautologicalProjection s w) = physicalHermitian (tautologicalProjection s v) w := by
  have ht : star (blowupHeight s : ℂ) = (blowupHeight s : ℂ) := Complex.conj_ofReal _
  simp only [tautologicalProjection_formula, physicalHermitian, star_add, star_sub, star_mul,
    star_div₀, star_one, star_ofNat, star_star, ht]
  ring

theorem tautologicalProjection_pair_with_fiber (s : BlowupSphere) (v : tautologicalFiber s) (w : ℂ × ℂ) :
    physicalHermitian v.val (tautologicalProjection s w) = physicalHermitian v.val w := by
  rw [tautologicalProjection_selfadjoint, (tautologicalProjection_fixed_iff s v.val).mpr v.property]

end KnotHolonomy.Dots.Development.ImmersedCobordism
