import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG26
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


theorem originalFiniteIsometry_intCast (k : ℤ) :
    originalFiniteIsometry E C (k : ZMod nu) = C.isotropy k := by
  exact congrArg Additive.toMul (ZMod.lift_coe nu
    ⟨originalIntegerAction E C, originalIntegerAction_order E C⟩ k)

theorem originalFiniteIsometry_generator : originalFiniteIsometry E C 1 = C.isotropy 1 := by
  simpa using originalFiniteIsometry_intCast E C (1 : ℤ)

theorem originalFiniteIsometry_full_order (a : AdjointModel) :
    originalFiniteIsometry E C (nu : ZMod nu) a = a := by
  simp only [ZMod.natCast_self,originalFiniteIsometry_zero]
  rfl

theorem originalFiniteIsometry_metric (k : ZMod nu) (a b : AdjointModel) :
    inner ℝ (originalFiniteIsometry E C k a) (originalFiniteIsometry E C k b) = inner ℝ a b :=
  (originalFiniteIsometry E C k).inner_map_map a b

theorem originalFiniteIsometry_inverse (k : ZMod nu) (a : AdjointModel) :
    originalFiniteIsometry E C (-k) (originalFiniteIsometry E C k a) = a := by
  rw [←originalFiniteIsometry_add,neg_add_cancel,originalFiniteIsometry_zero]
  rfl

end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG26
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG26.originalFiniteIsometry_intCast
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG26.originalFiniteIsometry_full_order
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG26.originalFiniteIsometry_metric
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG26.originalFiniteIsometry_inverse
