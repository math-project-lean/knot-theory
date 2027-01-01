import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG26PhysicalGenerator
import Mathlib.Data.ZMod.Basic
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG26
open KnotHolonomy.FullContracts20261013 ASDSectors ASDAdjoint
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
universe u
variable {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
  (E : FramedSU2Bundle.{u} d G) {nu : ℕ} {omega : ℝ} (C : OrbifoldChart E nu omega)



theorem originalFiniteIsometry_nat_pow (m : ℕ) :
    originalFiniteIsometry E C (m : ZMod nu) = (originalFiniteIsometry E C 1)^m := by
  induction m with
  | zero =>
    rw [Nat.cast_zero,pow_zero,originalFiniteIsometry_zero]
    rfl
  | succ m ih =>
    have h := congrArg Additive.toMul (map_add (originalCyclicAction E C) (m : ZMod nu) 1)
    change originalFiniteIsometry E C ((m : ZMod nu)+1) =
      originalFiniteIsometry E C (m : ZMod nu) * originalFiniteIsometry E C 1 at h
    simpa only [Nat.cast_add,Nat.cast_one,pow_succ,ih] using h

theorem originalFiniteIsometry_generator_pow_order :
    (originalFiniteIsometry E C 1)^nu = 1 := by
  rw [←originalFiniteIsometry_nat_pow,ZMod.natCast_self,originalFiniteIsometry_zero]
  rfl

theorem originalFiniteIsometry_inverse_generator_pow_order :
    ((originalFiniteIsometry E C 1).symm)^nu = 1 := by
  change ((originalFiniteIsometry E C 1)⁻¹)^nu = 1
  rw [inv_pow,originalFiniteIsometry_generator_pow_order,inv_one]

end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG26
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG26.originalFiniteIsometry_nat_pow
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG26.originalFiniteIsometry_generator_pow_order
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG26.originalFiniteIsometry_inverse_generator_pow_order
