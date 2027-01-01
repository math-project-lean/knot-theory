import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG17ConsumerGG21Order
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

/-- The original integer isotropy, bundled without replacing its action. -/
def originalIntegerAction : ℤ →+ Additive (AdjointModel ≃ₗᵢ[ℝ] AdjointModel) where
  toFun k := Additive.ofMul (C.isotropy k)
  map_zero' := by
    change C.isotropy 0 = LinearIsometryEquiv.refl ℝ AdjointModel
    exact C.isotropy_zero
  map_add' k l := by
    change C.isotropy (k+l) = C.isotropy k * C.isotropy l
    apply LinearIsometryEquiv.ext
    intro a
    exact C.isotropy_add k l a

theorem originalIntegerAction_order : originalIntegerAction E C (nu : ℤ) = 0 := by
  change C.isotropy (nu : ℤ) = LinearIsometryEquiv.refl ℝ AdjointModel
  apply LinearIsometryEquiv.ext
  intro a
  exact C.isotropy_order a

/-- Finite descent of the SAME original action. The eventual chosen physical
initial-fibre conjugation and full boundary matching are separate GG25 inputs. -/
def originalCyclicAction : ZMod nu →+ Additive (AdjointModel ≃ₗᵢ[ℝ] AdjointModel) :=
  ZMod.lift nu ⟨originalIntegerAction E C, originalIntegerAction_order E C⟩

def originalFiniteIsometry (k : ZMod nu) : AdjointModel ≃ₗᵢ[ℝ] AdjointModel :=
  Additive.toMul (originalCyclicAction E C k)

theorem originalFiniteIsometry_zero :
    originalFiniteIsometry E C 0 = LinearIsometryEquiv.refl ℝ AdjointModel := by
  exact congrArg Additive.toMul (map_zero (originalCyclicAction E C))

theorem originalFiniteIsometry_add (k l : ZMod nu) (a : AdjointModel) :
    originalFiniteIsometry E C (k+l) a =
      originalFiniteIsometry E C k (originalFiniteIsometry E C l a) := by
  have h := congrArg Additive.toMul (map_add (originalCyclicAction E C) k l)
  exact congrArg (fun F : AdjointModel ≃ₗᵢ[ℝ] AdjointModel => F a) h

end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG26
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG26.originalIntegerAction_order
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG26.originalFiniteIsometry_zero
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG26.originalFiniteIsometry_add
