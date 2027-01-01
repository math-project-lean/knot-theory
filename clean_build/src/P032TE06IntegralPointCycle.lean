import P032TE06CoefficientReadback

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

theorem originalIntegerPointChain_readback (X : TopCat.{0}) (x : X) (r : ℕ)
    (z : ((integralRelativeChains (puncture X x)).sc (r+1)).g.hom.ker)
    (c : Chain (r+1) X)
    (hz : z.val = (integralRelativeChainSequence (puncture X x)).g.f (r+1) c) :
    ∃ ha : originalPunctureRelativeCycle X x r (fromIntegerBasis (r+1) c),
      HomologicalComplex.homologyMap (originalPuncturePairComparison X x).hom (r+1)
        ((integerToRationalRelativeH (puncture X x) (r+1)).hom
          (moduleHomologyClass _ z)) =
      originalPunctureClass X x r (fromIntegerBasis (r+1) c) ha := by
  let a := fromIntegerBasis (r+1) c
  let C := (qSubsetPair (puncture X x)).chainComplex coeff
  let Q := originalPunctureRelative X x
  let f := rationalizeRelative (puncture X x)
  let e := originalPuncturePairComparison X x
  have hchain : f.f (r+1) z.val = (qSubsetπ (puncture X x)).f (r+1) a := by
    rw [hz]
    have h := ConcreteCategory.congr_hom
      (congrArg (fun g => g.f (r+1)) (rationalizeRelative_proj (puncture X x))) c
    exact h
  let φ := (HomologicalComplex.shortComplexFunctor (ModuleCat ℤ)
    (ComplexShape.down ℕ) (r+1)).map f
  let b := moduleCycleMap φ z
  let bQ : (C.sc (r+1)).g.hom.ker := ⟨b.val,b.property⟩
  let v := moduleCycleMap ((HomologicalComplex.shortComplexFunctor (ModuleCat ℚ)
    (ComplexShape.down ℕ) (r+1)).map e.hom) bQ
  have hv : v.val = (originalPunctureProjection X x).f (r+1) a := by
    change e.hom.f (r+1) (f.f (r+1) z.val) = _
    rw [hchain]
    exact ConcreteCategory.congr_hom
      (congrArg (fun g => g.f (r+1))
        (originalPuncturePairComparison_projection X x)) a
  have hvzero : Q.d (r+1) r v.val = 0 := by
    let zz := (Q.sc (r+1)).moduleCatCyclesIso.inv v
    have hk := ConcreteCategory.congr_hom (Q.iCycles_d (r+1) r) zz
    have he : Q.iCycles (r+1) zz = v.val :=
      ConcreteCategory.congr_hom (Q.sc (r+1)).moduleCatCyclesIso_inv_iCycles v
    change Q.d (r+1) r (Q.iCycles (r+1) zz) = 0 at hk
    rw [he] at hk
    exact hk
  have ha : originalPunctureRelativeCycle X x r a := by
    apply (originalPunctureRelativeCycle_iff X x r a).mpr
    rw [← hv]
    exact hvzero
  exact ⟨ha, originalRationalizedRelativeClass X x r z a ha hchain⟩

#print axioms originalIntegerPointChain_readback
end KnotHolonomy.ContractRevision20261117.SourceForward0306.TE06
