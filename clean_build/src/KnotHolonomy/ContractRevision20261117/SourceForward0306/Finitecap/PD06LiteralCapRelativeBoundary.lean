import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC20LiteralCapPairs
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory Limits AlgebraicTopology
universe u
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD06
open KnotHolonomy.Geometry.SurfaceHomology KnotHolonomy.Topology.SingularLoopClass

open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
abbrev pairSubspaceChainMap (P : TopPair.{u}) : chainComplexQ P.snd ⟶ chainComplexQ P.fst :=
  SSet.chainComplexMap (TopCat.toSSet.map P.map) rationalCoefficient
variable (P : TopPair.{0})
variable (a : rationalCoefficient.{0} ⟶ (chainComplexQ (P).fst).X 4)
variable (c : rationalCoefficient.{0} ⟶ (chainComplexQ (P).snd).cycles 3)
variable (ha : a ≫ (chainComplexQ (P).fst).d 4 3 =
  c ≫ (chainComplexQ (P).snd).iCycles 3 ≫ (pairSubspaceChainMap P).f 3)

include c ha in
theorem capRelative_projected_closed :
    (a ≫ ((P).singularChainComplexπ rationalCoefficient).f 4) ≫
      ((P).singularChainComplex rationalCoefficient).d 4 3 = 0 := by
  rw [Category.assoc,((P).singularChainComplexπ rationalCoefficient).comm 4 3,
    ←Category.assoc]
  change (a ≫ (chainComplexQ (P).fst).d 4 3) ≫
    ((P).singularChainComplexπ rationalCoefficient).f 3 = 0
  rw [ha]
  have hz : (pairSubspaceChainMap P).f 3 ≫
      ((P).singularChainComplexπ rationalCoefficient).f 3 = 0 := by
    rw [←HomologicalComplex.comp_f]
    change (SSet.chainComplexMap (TopCat.toSSet.map (P).map) rationalCoefficient ≫
      (P).singularChainComplexπ rationalCoefficient).f 3 = 0
    rw [TopPair.chainComplexMap_comp_singularChainComplexπ]
    rfl
  simp only [Category.assoc,hz,comp_zero]

def capRelativeCycle : rationalCoefficient.{0} ⟶
    ((P).singularChainComplex rationalCoefficient).cycles 4 :=
  ((P).singularChainComplex rationalCoefficient).liftCycles
    (a ≫ ((P).singularChainComplexπ rationalCoefficient).f 4) 3 (by simp)
    (capRelative_projected_closed P a c ha)

theorem capRelativeCycle_iCycles :
    capRelativeCycle P a c ha ≫
      ((P).singularChainComplex rationalCoefficient).iCycles 4 =
        a ≫ ((P).singularChainComplexπ rationalCoefficient).f 4 :=
  HomologicalComplex.liftCycles_i _ _ _ _ _

def capRelativeClass : rationalCoefficient.{0} ⟶ (P).singularHomology rationalCoefficient 4 :=
  capRelativeCycle P a c ha ≫ ((P).singularChainComplex rationalCoefficient).homologyπ 4

theorem capRelativeClass_boundary :
    capRelativeClass P a c ha ≫ (P).singularHomologyδ rationalCoefficient 4 3 rfl =
      c ≫ (chainComplexQ (P).snd).homologyπ 3 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  exact ((P).shortExact_singularChainComplexShortComplex rationalCoefficient).moduleCat_δ_homologyπ
    4 3 rfl ((capRelativeCycle P a c ha).hom z) (a.hom z)
    ((congrArg (fun f => f.hom z) (capRelativeCycle_iCycles P a c ha)).symm)
    (c.hom z) ((congrArg (fun f => f.hom z) ha).symm)

/-- Direct specialization at the original filled intrinsic boundary pair, retaining the literal boundary sign. -/
def originalCap_signedBoundary (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n) :=
  @capRelativeClass_boundary (SC20Actual.filledBoundaryPair x d n hn)
#print axioms originalCap_signedBoundary
#print axioms capRelativeClass_boundary
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD06
