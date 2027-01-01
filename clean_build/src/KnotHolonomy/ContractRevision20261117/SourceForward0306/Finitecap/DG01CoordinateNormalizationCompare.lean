import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.DG01ChartLocalOrientationIso
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory Set
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.DG01
open GC01 RationalCap
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier SourceActualCapInteriorModel
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)

/-- Test a candidate absolute four-class against *any* actual pointwise chart
normalization, and equivalently test its excised relative class in the original cap.
The two coordinate classes are related by the actual double interior chart, not
anonymous isomorphic local groups. -/
theorem excised_coordinate_value_iff (p : CapFilledCarrier x d n) (hp : p ∉ actualBoundary x d n hn)
    (Z : (awQChains (doubleTop x d n hn)).homology 4)
    (a : (TopPair.singularHomologyFunctor coeff 4).obj (nativeLocalPointPair x d n hn p hp)) :
    (TopPair.singularHomologyMap (capLocalize x d n hn p hp) coeff 4).hom ((exciseH4 x d n hn).hom Z) =
        (TopPair.singularHomologyMap (coordCapLocalMap x d n hn p hp) coeff 4).hom a ↔
    (TopPair.singularHomologyMap (doubleLocalize x d n hn p hp) coeff 4).hom
        ((HomologicalComplex.homologyMap (forgetChain (actualDoublePair x d n hn)) 4).hom Z) =
        (TopPair.singularHomologyMap (coordDoubleLocalMap x d n hn p hp) coeff 4).hom a := by
  let L := originalPointIso x d n hn p hp 4
  let c := (TopPair.singularHomologyMap (coordCapLocalMap x d n hn p hp) coeff 4).hom a
  let b := (TopPair.singularHomologyMap (doubleLocalize x d n hn p hp) coeff 4).hom
    ((HomologicalComplex.homologyMap (forgetChain (actualDoublePair x d n hn)) 4).hom Z)
  rw [excised_four_class_local_value]
  rw [←local_coordinate_class_match x d n hn p hp 4 a]
  change L.inv.hom b = c ↔ b = L.hom.hom c
  constructor
  · intro h
    exact (ConcreteCategory.congr_hom L.inv_hom_id b).symm.trans (congrArg L.hom.hom h)
  · intro h
    exact (congrArg L.inv.hom h).trans (ConcreteCategory.congr_hom L.hom_inv_id c)

#print axioms excised_coordinate_value_iff
end KnotHolonomy.ContractRevision20261117.SourceForward0306.DG01
