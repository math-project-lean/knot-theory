import PD011011OriginalV2
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory CategoryTheory.Limits DifferentialGeometry.Topology
open KnotHolonomy.FullContracts20261013.ExceptionalPairing
open KnotHolonomy.Geometry.SurfaceHomology
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109.SourceEndpointContracts
open KnotHolonomy.ContractRevision20261110.SourceOriginalRationalAWCap001
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306
open DG01 DG01.RationalCap SC20Actual
/-- C0306-269: literal rational simplex coproduct cap and original coefficient readback. -/
structure PD01Data (D : SC20Data) where
 cap : ∀ (Y : TopCat.{0}) (p q : ℕ), ((awQChains Y).X p ⟶ coeff) →
   ((awQChains Y).X (p+q) ⟶ (awQChains Y).X q)
 coproduct : ∀ Y p q A, cap Y p q A = Sigma.desc (fun s : simplex Y (p+q) =>
   (TopCat.toSSet.obj Y).ιChainComplex (awFaces Y p q s).1 ≫ A ≫
   (TopCat.toSSet.obj Y).ιChainComplex (awFaces Y p q s).2)
 generator : ∀ Y p q A (s : simplex Y (p+q)),
   (TopCat.toSSet.obj Y).ιChainComplex s ≫ cap Y p q A =
   (TopCat.toSSet.obj Y).ιChainComplex (awFaces Y p q s).1 ≫ A ≫
   (TopCat.toSSet.obj Y).ιChainComplex (awFaces Y p q s).2
 retained : ∀ (X : Type) [TopologicalSpace X] (φ : Chain 2 X →+ ULift.{0} ℚ) (c : Chain 4 X),
   (cap (TopCat.of X) 2 2 (rationalCochainOnIntegral 2 φ)).hom (originalQChain 4 c) =
   ((integralSingularChainBasis 4 X).constr ℕ (fun σ =>
    (φ (integralSimplexChain 2 (faceTwoOfFour false σ))).down •
      originalQChain 2 (integralSimplexChain 2 (faceTwoOfFour true σ)))) c
 unique : ∀ Y p q A (F : (awQChains Y).X (p+q) ⟶ (awQChains Y).X q),
   (∀ s : simplex Y (p+q), (TopCat.toSSet.obj Y).ιChainComplex s ≫ F =
    (TopCat.toSSet.obj Y).ιChainComplex (awFaces Y p q s).1 ≫ A ≫
    (TopCat.toSSet.obj Y).ιChainComplex (awFaces Y p q s).2) → F = cap Y p q A
 coefficient : ∀ (X : Type) [TopologicalSpace X] (k : ℕ) (φ : Chain k X →+ ULift.{0} ℚ) (c : Chain k X),
   (rationalCochainOnIntegral k φ).hom (originalQChain k c) = φ c
 source_coefficient : ∀ (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n) (k : ℕ),
   ((D.carrier x d n hn).coefficientDegree k).hom.toAddMonoidHom = fromIntegerBasis (X:=Filled x d n) k

namespace PD01Data
def ofActual (D : SC20Data) : PD01Data D where
 cap := rationalAWChains
 coproduct := by intros; rfl
 generator := rationalAWChains_onSimplex
 retained := fun _ _ => PD01Reentry1011.original_rational_cap
 unique := PD01Reentry1011.cap_unique
 coefficient := fun _ _ => PD01Reentry1011.coefficient_readback
 source_coefficient := fun x d n hn k =>
   (D.originalCoefficient x d n hn k).symm.trans (PD01Reentry1011.original_coefficient k)

def actual : PD01Data SC20.actual := ofActual SC20.actual

theorem cap_eq (D : SC20Data) (P : PD01Data D) (Y : TopCat.{0}) (p q : ℕ)
 (A : (awQChains Y).X p ⟶ coeff) : P.cap Y p q A = rationalAWChains Y p q A :=
 PD01Reentry1011.cap_unique Y p q A _ (P.generator Y p q A)
end PD01Data
#print axioms PD01Data.actual
end KnotHolonomy.ContractRevision20261117.SourceForward0306
