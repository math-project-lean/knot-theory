import KnotHolonomy.ContractRevision20261109.SourceRelativeBoundaryNaturality
import KnotHolonomy.ContractRevision20261109.SourceRationalMayerVietorisCycle

/-! A literal rational four-chain whose boundary lies in the actual subspace
defines a relative class. The actual pair connecting map is evaluated on
that chain, with its sign retained. No relative generator is an input. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory Limits AlgebraicTopology
universe u
namespace KnotHolonomy.ContractRevision20261109.SourceRationalRelativeFour001
open KnotHolonomy.Geometry.SurfaceHomology KnotHolonomy.Topology.SingularLoopClass

abbrev pairSubspaceChainMap (P : TopPair.{u}) :
    chainComplexQ P.snd ⟶ chainComplexQ P.fst :=
  SSet.chainComplexMap (TopCat.toSSet.map P.map) rationalCoefficient

variable (P : TopPair.{u})
variable (a : rationalCoefficient.{u} ⟶ (chainComplexQ P.fst).X 4)
variable (c : rationalCoefficient.{u} ⟶ (chainComplexQ P.snd).cycles 3)
variable (ha : a ≫ (chainComplexQ P.fst).d 4 3 =
  c ≫ (chainComplexQ P.snd).iCycles 3 ≫ (pairSubspaceChainMap P).f 3)

include c ha in
theorem relativeFour_projected_closed :
    (a ≫ (P.singularChainComplexπ rationalCoefficient).f 4) ≫
      (P.singularChainComplex rationalCoefficient).d 4 3 = 0 := by
  rw [Category.assoc,(P.singularChainComplexπ rationalCoefficient).comm 4 3,
    ←Category.assoc]
  change (a ≫ (chainComplexQ P.fst).d 4 3) ≫
    (P.singularChainComplexπ rationalCoefficient).f 3 = 0
  rw [ha]
  have hz : (pairSubspaceChainMap P).f 3 ≫
      (P.singularChainComplexπ rationalCoefficient).f 3 = 0 := by
    rw [←HomologicalComplex.comp_f]
    change (SSet.chainComplexMap (TopCat.toSSet.map P.map) rationalCoefficient ≫
      P.singularChainComplexπ rationalCoefficient).f 3 = 0
    rw [TopPair.chainComplexMap_comp_singularChainComplexπ]
    rfl
  simp only [Category.assoc,hz,comp_zero]

def relativeFourCycle : rationalCoefficient.{u} ⟶
    (P.singularChainComplex rationalCoefficient).cycles 4 :=
  (P.singularChainComplex rationalCoefficient).liftCycles
    (a ≫ (P.singularChainComplexπ rationalCoefficient).f 4) 3 (by simp)
    (relativeFour_projected_closed P a c ha)

theorem relativeFourCycle_iCycles :
    relativeFourCycle P a c ha ≫
      (P.singularChainComplex rationalCoefficient).iCycles 4 =
        a ≫ (P.singularChainComplexπ rationalCoefficient).f 4 :=
  HomologicalComplex.liftCycles_i _ _ _ _ _

def relativeFourClass : rationalCoefficient.{u} ⟶ P.singularHomology rationalCoefficient 4 :=
  relativeFourCycle P a c ha ≫ (P.singularChainComplex rationalCoefficient).homologyπ 4

theorem relativeFourClass_boundary :
    relativeFourClass P a c ha ≫ P.singularHomologyδ rationalCoefficient 4 3 rfl =
      c ≫ (chainComplexQ P.snd).homologyπ 3 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  exact (P.shortExact_singularChainComplexShortComplex rationalCoefficient).moduleCat_δ_homologyπ
    4 3 rfl ((relativeFourCycle P a c ha).hom z) (a.hom z)
    ((congrArg (fun f => f.hom z) (relativeFourCycle_iCycles P a c ha)).symm)
    (c.hom z) ((congrArg (fun f => f.hom z) ha).symm)

#print axioms relativeFourClass_boundary
end KnotHolonomy.ContractRevision20261109.SourceRationalRelativeFour001
