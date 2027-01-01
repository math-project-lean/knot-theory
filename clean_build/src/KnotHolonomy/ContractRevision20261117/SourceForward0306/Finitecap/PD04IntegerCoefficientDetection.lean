import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.DG01IntegralRationalPairNaturality
noncomputable section
set_option autoImplicit false
open Set Function CategoryTheory CategoryTheory.Limits DifferentialGeometry.Topology
open KnotHolonomy.FullContracts20261013.ExceptionalPairing
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD04
open GC01 DG01 DG01.RationalCap
variable {X : Type} [TopologicalSpace X]
theorem integer_coefficient_injective (k : ℕ) : Injective (fromIntegerBasis (X:=X) k) := by
  intro a b eq
  let B := integralSingularChainBasis k X
  apply B.repr.injective
  ext σ
  let φ : Chain k X →+ ULift.{0} ℚ :=
    { toFun := fun v => ULift.up ((B.repr v σ : ℤ) : ℚ)
      map_zero' := ULift.ext (by simp)
      map_add' := fun x y => ULift.ext (by simp) }
  have e := congrArg (rationalCochainOnIntegral k φ).hom eq
  rw [rationalCochainOnIntegral_readback,rationalCochainOnIntegral_readback] at e
  have ee := congrArg ULift.down e
  change ((B.repr a σ : ℤ) : ℚ) = ((B.repr b σ : ℤ) : ℚ) at ee
  exact_mod_cast ee
#print axioms integer_coefficient_injective
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD04
