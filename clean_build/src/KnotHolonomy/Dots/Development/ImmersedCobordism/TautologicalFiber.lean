import KnotHolonomy.Dots.Development.ImmersedCobordism.BlowupExceptionalSphere

/-! # Actual complex tautological fibers of the fixed Hermitian projector model

The kernel equations are exactly the unchanged local blow-up predicate. All
linear identifications below use the actual inherited normed submodule.
-/
noncomputable section
open Set Function
open scoped ComplexConjugate
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.Dots.Development.ImmersedCobordism

def fixedVectorEquation (s : BlowupSphere) : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ) :=
  (((1 - (blowupHeight s : ℂ)) • ContinuousLinearMap.fst ℂ ℂ ℂ) -
    (star (blowupComplex s) • ContinuousLinearMap.snd ℂ ℂ ℂ)).prod
  (((1 + (blowupHeight s : ℂ)) • ContinuousLinearMap.snd ℂ ℂ ℂ) -
    (blowupComplex s • ContinuousLinearMap.fst ℂ ℂ ℂ))

def tautologicalFiber (s : BlowupSphere) : Submodule ℂ (ℂ × ℂ) :=
  LinearMap.ker (fixedVectorEquation s).toLinearMap

theorem mem_tautologicalFiber_iff (s : BlowupSphere) (z : ℂ × ℂ) :
    z ∈ tautologicalFiber s ↔ (z, s) ∈ localBlowupSet := by
  rw [localBlowup_mem_iff]
  change (((1 - (blowupHeight s : ℂ)) * z.1 - star (blowupComplex s) * z.2,
    (1 + (blowupHeight s : ℂ)) * z.2 - blowupComplex s * z.1) = (0, 0)) ↔ _
  rw [Prod.mk.injEq, sub_eq_zero, sub_eq_zero]

def tautologicalPoint (s : BlowupSphere) (z : tautologicalFiber s) : LocalBlowup :=
  ⟨(z.val, s), (mem_tautologicalFiber_iff s z.val).mp z.property⟩

theorem tautological_north_graph (s : BlowupSphere) (hn : blowupHeight s ≠ -1) (u : ℂ) :
    (u, u * northSlope s) ∈ tautologicalFiber s := by
  apply (mem_tautologicalFiber_iff s _).mpr
  have h := northGraph_mem (northSlope s) u
  rwa [northSphere_northSlope s hn] at h

theorem tautological_south_graph (s : BlowupSphere) (hs : blowupHeight s ≠ 1) (w : ℂ) :
    (southSlope s * w, w) ∈ tautologicalFiber s := by
  apply (mem_tautologicalFiber_iff s _).mpr
  have h := southGraph_mem (southSlope s) w
  rwa [southSphere_southSlope s hs] at h

theorem tautological_north_value (s : BlowupSphere) (hn : blowupHeight s ≠ -1)
    (z : tautologicalFiber s) : (z.val.1, z.val.1 * northSlope s) = z.val := by
  exact congrArg localBlowdown (northBlowupFrom_to (tautologicalPoint s z) hn)

theorem tautological_south_value (s : BlowupSphere) (hs : blowupHeight s ≠ 1)
    (z : tautologicalFiber s) : (southSlope s * z.val.2, z.val.2) = z.val := by
  exact congrArg localBlowdown (southBlowupFrom_to (tautologicalPoint s z) hs)

def tautologicalNorthCoordinate (s : BlowupSphere) (hn : blowupHeight s ≠ -1) :
    tautologicalFiber s ≃L[ℂ] ℂ :=
  ({ toFun := fun z => z.val.1
     invFun := fun u => ⟨(u, u * northSlope s), tautological_north_graph s hn u⟩
     left_inv := fun z => Subtype.ext (tautological_north_value s hn z)
     right_inv := fun _ => rfl
     map_add' := fun _ _ => rfl
     map_smul' := fun _ _ => rfl } : tautologicalFiber s ≃ₗ[ℂ] ℂ).toContinuousLinearEquiv

def tautologicalSouthCoordinate (s : BlowupSphere) (hs : blowupHeight s ≠ 1) :
    tautologicalFiber s ≃L[ℂ] ℂ :=
  ({ toFun := fun z => z.val.2
     invFun := fun w => ⟨(southSlope s * w, w), tautological_south_graph s hs w⟩
     left_inv := fun z => Subtype.ext (tautological_south_value s hs z)
     right_inv := fun _ => rfl
     map_add' := fun _ _ => rfl
     map_smul' := fun _ _ => rfl } : tautologicalFiber s ≃ₗ[ℂ] ℂ).toContinuousLinearEquiv

theorem tautologicalFiber_finrank (s : BlowupSphere) : Module.finrank ℂ (tautologicalFiber s) = 1 := by
  by_cases hn : blowupHeight s ≠ -1
  · exact (tautologicalNorthCoordinate s hn).toLinearEquiv.finrank_eq.trans (Module.finrank_self ℂ)
  · have hs : blowupHeight s ≠ 1 := by rw [not_not.mp hn]; norm_num
    exact (tautologicalSouthCoordinate s hs).toLinearEquiv.finrank_eq.trans (Module.finrank_self ℂ)

/-- Actual fiber coordinate direction: w = lambda * u. -/
theorem tautological_coordinate_north_to_south (s : BlowupSphere)
    (hn : blowupHeight s ≠ -1) (hs : blowupHeight s ≠ 1) (u : ℂ) :
    tautologicalSouthCoordinate s hs ((tautologicalNorthCoordinate s hn).symm u) = northSlope s * u := by
  change u * northSlope s = northSlope s * u
  exact mul_comm _ _

theorem tautological_coordinate_south_to_north (s : BlowupSphere)
    (hn : blowupHeight s ≠ -1) (hs : blowupHeight s ≠ 1) (w : ℂ) :
    tautologicalNorthCoordinate s hn ((tautologicalSouthCoordinate s hs).symm w) = southSlope s * w := rfl

end KnotHolonomy.Dots.Development.ImmersedCobordism
