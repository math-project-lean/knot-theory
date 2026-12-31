import KnotHolonomy.Dots.Development.ImmersedCobordism.BlowupModifiedLineHermitian

/-! # Actual physical unit-frame coordinates on the tautological fibers -/
noncomputable section
open Set Function Bundle Manifold
open scoped ComplexConjugate ContDiff Manifold
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.Dots.Development.ImmersedCobordism

def physicalHermitianFunctional (v : ℂ × ℂ) : (ℂ × ℂ) →L[ℂ] ℂ :=
  star v.1 • ContinuousLinearMap.fst ℂ ℂ ℂ +
    star v.2 • ContinuousLinearMap.snd ℂ ℂ ℂ

theorem physicalHermitianFunctional_apply (v w : ℂ × ℂ) :
    physicalHermitianFunctional v w = physicalHermitian v w := rfl

theorem tautological_unit_ne_zero (s : BlowupSphere) (e : tautologicalFiber s)
    (he : physicalHermitian e.val e.val = 1) : e ≠ 0 := by
  intro hz
  rw [hz] at he
  norm_num [physicalHermitian] at he

theorem tautological_unit_reconstruct (s : BlowupSphere) (e : tautologicalFiber s)
    (he : physicalHermitian e.val e.val = 1) (w : tautologicalFiber s) :
    physicalHermitian e.val w.val • e = w := by
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' e (tautological_unit_ne_zero s e he)).mp
    (tautologicalFiber_finrank s) w
  rw [← hc]
  change physicalHermitian e.val (c • e.val) • e = c • e
  rw [physicalHermitian_smul_right, he, mul_one]

def tautologicalUnitCoordinate (s : BlowupSphere) (e : tautologicalFiber s)
    (he : physicalHermitian e.val e.val = 1) : tautologicalFiber s ≃L[ℂ] ℂ :=
  ({ toFun := fun w => physicalHermitian e.val w.val
     invFun := fun c => c • e
     left_inv := fun w => tautological_unit_reconstruct s e he w
     right_inv := fun c => by
       change physicalHermitian e.val (c • e.val) = c
       rw [physicalHermitian_smul_right, he, mul_one]
     map_add' := fun v w => map_add (physicalHermitianFunctional e.val) v.val w.val
     map_smul' := fun c w => by
       change physicalHermitian e.val (c • w.val) = c * physicalHermitian e.val w.val
       exact physicalHermitian_smul_right c e.val w.val } : tautologicalFiber s ≃ₗ[ℂ] ℂ).toContinuousLinearEquiv

theorem tautologicalProjection_unit_formula (s : BlowupSphere) (e : tautologicalFiber s)
    (he : physicalHermitian e.val e.val = 1) (w : ℂ × ℂ) :
    tautologicalProjection s w = physicalHermitian e.val w • e.val := by
  have h := congrArg Subtype.val (tautological_unit_reconstruct s e he
    (tautologicalProjectionToFiber s w))
  change physicalHermitian e.val (tautologicalProjection s w) • e.val = tautologicalProjection s w at h
  rw [tautologicalProjection_pair_with_fiber] at h
  exact h.symm

end KnotHolonomy.Dots.Development.ImmersedCobordism
