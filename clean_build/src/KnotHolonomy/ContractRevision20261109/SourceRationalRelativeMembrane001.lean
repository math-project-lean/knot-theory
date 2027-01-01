import KnotHolonomy.ContractRevision20261109.SourceRelativeBoundaryNaturality
import KnotHolonomy.ContractRevision20261109.SourceRationalMayerVietorisCycle

/-! A literal rational two-chain whose boundary lies in the actual subspace
defines a relative class. The actual pair connecting map is evaluated on
that chain, with its sign retained. No relative generator is an input. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory Limits AlgebraicTopology
universe u
namespace KnotHolonomy.ContractRevision20261109.SourceRationalRelativeMembrane001
open KnotHolonomy.Geometry.SurfaceHomology KnotHolonomy.Topology.SingularLoopClass

abbrev pairSubspaceChainMap (P : TopPair.{u}) :
    chainComplexQ P.snd ⟶ chainComplexQ P.fst :=
  SSet.chainComplexMap (TopCat.toSSet.map P.map) rationalCoefficient

variable (P : TopPair.{u})
variable (a : rationalCoefficient.{u} ⟶ (chainComplexQ P.fst).X 2)
variable (c : rationalCoefficient.{u} ⟶ (chainComplexQ P.snd).cycles 1)
variable (ha : a ≫ (chainComplexQ P.fst).d 2 1 =
  c ≫ (chainComplexQ P.snd).iCycles 1 ≫ (pairSubspaceChainMap P).f 1)

include c ha in
theorem relativeMembrane_projected_closed :
    (a ≫ (P.singularChainComplexπ rationalCoefficient).f 2) ≫
      (P.singularChainComplex rationalCoefficient).d 2 1 = 0 := by
  rw [Category.assoc,(P.singularChainComplexπ rationalCoefficient).comm 2 1,
    ←Category.assoc]
  change (a ≫ (chainComplexQ P.fst).d 2 1) ≫
    (P.singularChainComplexπ rationalCoefficient).f 1 = 0
  rw [ha]
  have hz : (pairSubspaceChainMap P).f 1 ≫
      (P.singularChainComplexπ rationalCoefficient).f 1 = 0 := by
    rw [←HomologicalComplex.comp_f]
    change (SSet.chainComplexMap (TopCat.toSSet.map P.map) rationalCoefficient ≫
      P.singularChainComplexπ rationalCoefficient).f 1 = 0
    rw [TopPair.chainComplexMap_comp_singularChainComplexπ]
    rfl
  simp only [Category.assoc,hz,comp_zero]

def relativeMembraneCycle : rationalCoefficient.{u} ⟶
    (P.singularChainComplex rationalCoefficient).cycles 2 :=
  (P.singularChainComplex rationalCoefficient).liftCycles
    (a ≫ (P.singularChainComplexπ rationalCoefficient).f 2) 1 (by simp)
    (relativeMembrane_projected_closed P a c ha)

theorem relativeMembraneCycle_iCycles :
    relativeMembraneCycle P a c ha ≫
      (P.singularChainComplex rationalCoefficient).iCycles 2 =
        a ≫ (P.singularChainComplexπ rationalCoefficient).f 2 :=
  HomologicalComplex.liftCycles_i _ _ _ _ _

def relativeMembraneClass : rationalCoefficient.{u} ⟶ P.singularHomology rationalCoefficient 2 :=
  relativeMembraneCycle P a c ha ≫ (P.singularChainComplex rationalCoefficient).homologyπ 2

theorem relativeMembraneClass_boundary :
    relativeMembraneClass P a c ha ≫ P.singularHomologyδ rationalCoefficient 2 1 rfl =
      c ≫ (chainComplexQ P.snd).homologyπ 1 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  exact (P.shortExact_singularChainComplexShortComplex rationalCoefficient).moduleCat_δ_homologyπ
    2 1 rfl ((relativeMembraneCycle P a c ha).hom z) (a.hom z)
    ((congrArg (fun f => f.hom z) (relativeMembraneCycle_iCycles P a c ha)).symm)
    (c.hom z) ((congrArg (fun f => f.hom z) ha).symm)

#print axioms relativeMembraneClass_boundary
end KnotHolonomy.ContractRevision20261109.SourceRationalRelativeMembrane001
