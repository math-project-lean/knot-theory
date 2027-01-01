import P032TE06IntegerClass
import P032TE06RelativeClass

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory DifferentialGeometry.Topology

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.TE06
open DG01 DG01.RationalCap TE03.PureAW
open KnotHolonomy.Topology.SingularLoopClass
open KnotHolonomy.FullContracts20261013.ExceptionalPairing

/-- Literal integral-relative cycles are transported by the fixed coefficient
map, rather than by a choice of a scalar coordinate on homology. -/
theorem originalRationalizedRelativeClass (X : TopCat.{0}) (x : X) (r : ℕ)
    (z : ((integralRelativeChains (puncture X x)).sc (r+1)).g.hom.ker)
    (a : (chainComplexQ X).X (r+1))
    (ha : originalPunctureRelativeCycle X x r a)
    (hchain : (rationalizeRelative (puncture X x)).f (r+1) z.val =
      (qSubsetπ (puncture X x)).f (r+1) a) :
    HomologicalComplex.homologyMap (originalPuncturePairComparison X x).hom (r+1)
      ((integerToRationalRelativeH (puncture X x) (r+1)).hom
        (moduleHomologyClass _ z)) = originalPunctureClass X x r a ha := by
  let C := (qSubsetPair (puncture X x)).chainComplex coeff
  let f := rationalizeRelative (puncture X x)
  let e := originalPuncturePairComparison X x
  let W := C.sc (r+1)
  let Z := (integralRelativeChains (puncture X x)).sc (r+1)
  let φ := (HomologicalComplex.shortComplexFunctor (ModuleCat ℤ)
    (ComplexShape.down ℕ) (r+1)).map f
  let b := moduleCycleMap φ z
  let c : W.g.hom.ker := ⟨b.val, b.property⟩
  have hforget : (integerToRationalRelativeH (puncture X x) (r+1)).hom
      (moduleHomologyClass Z z) = moduleHomologyClass W c := by
    change (W.mapHomologyIso asIntegerModule).hom
      (ShortComplex.homologyMap φ (moduleHomologyClass Z z)) = _
    rw [moduleHomologyClass_map]
    exact originalIntegerForget_class W c b rfl
  rw [hforget]
  let t := originalPunctureClosedChain X x r a ha
  have hv : (e.hom.f (r+1)) c.val = t.val := by
    change (e.hom.f (r+1)) ((f.f (r+1)) z.val) =
      (originalPunctureProjection X x).f (r+1) a
    rw [hchain]
    exact ConcreteCategory.congr_hom
      (congrArg (fun g => g.f (r+1))
        (originalPuncturePairComparison_projection X x)) a
  exact (P032CycleAlgebra.closedClass_map W
    ((HomologicalComplex.shortComplexFunctor (ModuleCat ℚ)
      (ComplexShape.down ℕ) (r+1)).map e.hom) c t hv.symm).symm

#print axioms originalRationalizedRelativeClass
end KnotHolonomy.ContractRevision20261117.SourceForward0306.TE06
