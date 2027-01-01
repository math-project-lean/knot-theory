import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD06CT08DisjointOpenIntegralCycleSplit
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD06CT08ActualAbsoluteRationalKernel
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
open Set Function CategoryTheory DifferentialGeometry.Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD06
open KnotHolonomy.FullContracts20261013.ExceptionalPairing
open DG01 DG01.RationalCap

private def ct08LiteralOneCycle {X : Type} [TopologicalSpace X]
    (z : Chain 1 X) (c : (integralSingularChains X).d 1 0 z = 0) :
    LinearMap.ker ((integralSingularChains X).sc 1).g.hom :=
  ⟨z,by
    change (integralSingularChains X).d 1 ((ComplexShape.down ℕ).next 1) z = 0
    rw [ChainComplex.next_nat_succ 0]
    exact c⟩

private theorem ct08_intH1_disjoint_sum (X : Type) [TopologicalSpace X]
    (A B : Set X) (ao : IsOpen A) (bo : IsOpen B) (sep : Disjoint A B) (cov : A ∪ B = univ)
    (z : (integralSingularChains X).homology 1) :
    ∃ a : (integralSingularChains A).homology 1, ∃ b : (integralSingularChains B).homology 1,
      (HomologicalComplex.homologyMap (integralSingularChainMap (singularSubspaceInclusion A)) 1).hom a +
      (HomologicalComplex.homologyMap (integralSingularChainMap (singularSubspaceInclusion B)) 1).hom b = z := by
  let C := integralSingularChains X
  let S := C.sc 1
  let m := integralSingularChainMap (singularSubspaceInclusion A)
  let n := integralSingularChainMap (singularSubspaceInclusion B)
  let HA := (HomologicalComplex.shortComplexFunctor (ModuleCat ℤ) (ComplexShape.down ℕ) 1).map m
  let HB := (HomologicalComplex.shortComplexFunctor (ModuleCat ℤ) (ComplexShape.down ℕ) 1).map n
  obtain ⟨z₀,hz₀⟩ := moduleHomologyClass_surjective S z
  have dz₀ : C.d 1 0 z₀.val = 0 := by
    have h : C.d 1 ((ComplexShape.down ℕ).next 1) z₀.val = 0 := z₀.property
    rw [ChainComplex.next_nat_succ 0] at h
    exact h
  obtain ⟨a,b,da,db,e⟩ := ct08_integral_cycle_split_disjoint_cover A B ao bo sep cov z₀.val dz₀
  let a₀ := ct08LiteralOneCycle a da
  let b₀ := ct08LiteralOneCycle b db
  refine ⟨moduleHomologyClass ((integralSingularChains A).sc 1) a₀,
    moduleHomologyClass ((integralSingularChains B).sc 1) b₀,?_⟩
  have ea := moduleHomologyClass_map HA a₀
  have eb := moduleHomologyClass_map HB b₀
  change (HomologicalComplex.homologyMap m 1).hom (moduleHomologyClass _ a₀) =
    moduleHomologyClass S (moduleCycleMap HA a₀) at ea
  change (HomologicalComplex.homologyMap n 1).hom (moduleHomologyClass _ b₀) =
    moduleHomologyClass S (moduleCycleMap HB b₀) at eb
  rw [ea,eb]
  change (moduleHomologyClass S) (moduleCycleMap HA a₀) +
    (moduleHomologyClass S) (moduleCycleMap HB b₀) = (z : S.homology)
  have eq : moduleCycleMap HA a₀ + moduleCycleMap HB b₀ = z₀ := Subtype.ext e
  exact (map_add (moduleHomologyClass S) _ _).symm.trans
    ((congrArg (moduleHomologyClass S) eq).trans hz₀)

abbrev ct08ActualAbsH1Q (X : Type) [TopologicalSpace X] : ModuleCat ℚ :=
  (awQChains (TopCat.of X)).homology 1

def ct08ActualQH1Map {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X,Y)) :
    ct08ActualAbsH1Q X ⟶ ct08ActualAbsH1Q Y :=
  HomologicalComplex.homologyMap (qPush (TopCat.ofHom f)) 1

/-- Genuine rational H1 classes split on the ORIGINAL disjoint open
cover by clearing denominators, splitting literal actual integral cycles,
and returning through the same verified natural coefficient map. -/
theorem ct08_two_disjoint_open_H1_sum_via_integral
    (X : Type) [TopologicalSpace X]
    (A B : Set X) (ao : IsOpen A) (bo : IsOpen B) (sep : Disjoint A B) (cov : A ∪ B = univ)
    (w : ct08ActualAbsH1Q X) :
    ∃ a : ct08ActualAbsH1Q A, ∃ b : ct08ActualAbsH1Q B,
      w = (ct08ActualQH1Map (singularSubspaceInclusion A)).hom a +
        (ct08ActualQH1Map (singularSubspaceInclusion B)).hom b := by
  obtain ⟨m,hm,z,eq⟩ := ct08_actual_absolute_coefficient_clears (X:=X) 1 w
  obtain ⟨a,b,e⟩ := ct08_intH1_disjoint_sum X A B ao bo sep cov z
  let J := ct08ActualAbsoluteZQ (X:=X) 1
  let α : ct08ActualAbsH1Q A := (ct08ActualAbsoluteZQ (X:=↥A) 1).hom a
  let β : ct08ActualAbsH1Q B := (ct08ActualAbsoluteZQ (X:=↥B) 1).hom b
  let l := ct08ActualQH1Map (singularSubspaceInclusion A)
  let r := ct08ActualQH1Map (singularSubspaceInclusion B)
  have ea := ConcreteCategory.congr_hom (ct08_actual_absolute_ZQ_natural (singularSubspaceInclusion A) 1) a
  have eb := ConcreteCategory.congr_hom (ct08_actual_absolute_ZQ_natural (singularSubspaceInclusion B) 1) b
  change J.hom ((HomologicalComplex.homologyMap (integralSingularChainMap (singularSubspaceInclusion A)) 1).hom a) = l.hom α at ea
  change J.hom ((HomologicalComplex.homologyMap (integralSingularChainMap (singularSubspaceInclusion B)) 1).hom b) = r.hom β at eb
  have es := congrArg J.hom e
  rw [map_add,ea,eb] at es
  change m • w = J.hom z at eq
  have et : m • w = l.hom α + r.hom β := eq.trans es.symm
  let q : ℚ := (m:ℚ)⁻¹
  have inv : q * (m:ℚ) = 1 := inv_mul_cancel₀ (by exact_mod_cast (Nat.ne_of_gt hm))
  refine ⟨q • α,q • β,?_⟩
  change w = l.hom (q • α) + r.hom (q • β)
  rw [map_smul,map_smul,←smul_add,←et,←Nat.cast_smul_eq_nsmul ℚ,smul_smul,inv,one_smul]

#print axioms ct08_two_disjoint_open_H1_sum_via_integral
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD06
