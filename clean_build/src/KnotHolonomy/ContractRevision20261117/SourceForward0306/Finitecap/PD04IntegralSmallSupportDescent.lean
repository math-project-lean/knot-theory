import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD05ActualRelativeSubdivision
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD04GenuinePlaneIntegralCocycle
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set CategoryTheory CategoryTheory.Limits TopCat TauCeti DifferentialGeometry.Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD04
open PD05
abbrev CZ := integralSingularCoefficients.{0}
abbrev ZF := (SSet.chainComplexFunctor (ModuleCat.{0} ℤ)).obj CZ
abbrev pairSESZ (P : SSetPair.{0}) := ShortComplex.mk (ZF.map P.hom) (P.chainComplexπ CZ) (P.cokernelCoforkChainComplex CZ).condition
theorem pairSESZ_exact (P : SSetPair.{0}) : (pairSESZ P).ShortExact :=
  P.shortExact_chainComplexShortComplex CZ
def pairMorphismZ {P T : SSetPair.{0}} (h : P ⟶ T) : pairSESZ P ⟶ pairSESZ T :=
  ShortComplex.homMk (ZF.map h.left) (ZF.map h.right) (SSetPair.chainComplexMap h CZ)
    (by rw [←Functor.map_comp,←Functor.map_comp];exact congrArg ZF.map h.w)
    (SSetPair.chainComplexπ_naturality CZ h)
variable {X : Type} [TopologicalSpace X]
def mixedSupportIsoZ (K L : Set X) (hK : IsClosed K) (hL : IsClosed L) (k : ℕ) :
    ((smallIntersectionPair K L).chainComplex CZ).homology k ≅ ((fullIntersectionPair K L).chainComplex CZ).homology k := by
  let m := smallToFullIntersection K L
  have left : QuasiIso (ZF.map m.left) := by
    constructor; intro n
    apply (quasiIsoAt_iff_isIso_homologyMap _ n).mpr
    change IsIso (HomologicalComplex.homologyMap (SSet.chainComplexMap (smallUnionDenominator K L).ι CZ) n)
    rw [←smallSingularHomologyIso_hom CZ _ (denominatorOpenFamily_isOpen K L hK hL) (denominatorOpenFamily_cover K L) n]
    infer_instance
  have right : QuasiIso (ZF.map m.right) := by change QuasiIso (ZF.map (𝟙 _));rw [ZF.map_id];infer_instance
  letI : QuasiIso (SSetPair.chainComplexMap m CZ) := HomologicalComplex.HomologySequence.quasiIso_τ₃ (pairMorphismZ m) (pairSESZ_exact _) (pairSESZ_exact _) left right
  exact asIso (HomologicalComplex.homologyMap (SSetPair.chainComplexMap m CZ) k)
theorem mixedSupportIsoZ_hom (K L : Set X) (hK : IsClosed K) (hL : IsClosed L) (k : ℕ) :
    (mixedSupportIsoZ K L hK hL k).hom = HomologicalComplex.homologyMap (SSetPair.chainComplexMap (smallToFullIntersection K L) CZ) k := rfl
#print axioms mixedSupportIsoZ
#print axioms mixedSupportIsoZ_hom
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD04
