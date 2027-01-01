import SC25ThreeSuspension

/-! Canonical comparison of the two original cokernel presentations of
integral relative chains. Both maps retain the same absolute projection. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
open Set CategoryTheory CategoryTheory.Limits DifferentialGeometry.Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC25
variable {X : Type} [TopologicalSpace X] (A : Set X)

abbrev integralTopPair := TopPair.ofSubset (X:=TopCat.of X) A

def integralPairTo : integralRelativeChains A ⟶
    (integralTopPair A).singularChainComplex integralSingularCoefficients :=
  cokernel.desc (integralSingularChainMap (singularSubspaceInclusion A))
    ((integralTopPair A).singularChainComplexπ integralSingularCoefficients)
    ((TopPair.toSSetPair.obj (integralTopPair A)).chainComplex_condition integralSingularCoefficients)

theorem integralPairTo_π : (integralRelativeChainSequence A).g ≫ integralPairTo A =
    (integralTopPair A).singularChainComplexπ integralSingularCoefficients :=
  cokernel.π_desc _ _ _

def integralPairFromData :
    { f : (integralTopPair A).singularChainComplex integralSingularCoefficients ⟶
        integralRelativeChains A //
      (integralTopPair A).singularChainComplexπ integralSingularCoefficients ≫ f =
        (integralRelativeChainSequence A).g } :=
  CokernelCofork.IsColimit.desc'
    ((TopPair.toSSetPair.obj (integralTopPair A)).isColimitCokernelCoforkChainComplex
      integralSingularCoefficients)
    (integralRelativeChainSequence A).g (integralRelativeChainSequence A).zero

def integralPairFrom := (integralPairFromData A).val

theorem integralPairFrom_π :
    (integralTopPair A).singularChainComplexπ integralSingularCoefficients ≫ integralPairFrom A =
      (integralRelativeChainSequence A).g := (integralPairFromData A).property

def integralPairIso : integralRelativeChains A ≅
    (integralTopPair A).singularChainComplex integralSingularCoefficients where
  hom := integralPairTo A
  inv := integralPairFrom A
  hom_inv_id := by
    letI : Epi (integralRelativeChainSequence A).g := by
      change Epi (cokernel.π (integralSingularChainMap (singularSubspaceInclusion A)))
      infer_instance
    apply (cancel_epi (integralRelativeChainSequence A).g).mp
    rw [← Category.assoc,integralPairTo_π,integralPairFrom_π]
    exact (Category.comp_id _).symm
  inv_hom_id := by
    apply (cancel_epi ((integralTopPair A).singularChainComplexπ integralSingularCoefficients)).mp
    rw [← Category.assoc,integralPairFrom_π,integralPairTo_π,Category.comp_id]

theorem integralPairIso_hom_π (k : ℕ) :
    (integralRelativeChainSequence A).g.f k ≫ (integralPairIso A).hom.f k =
      ((integralTopPair A).singularChainComplexπ integralSingularCoefficients).f k :=
  congrArg (fun f => f.f k) (integralPairTo_π A)

theorem integralPairIso_inv_π (k : ℕ) :
    ((integralTopPair A).singularChainComplexπ integralSingularCoefficients).f k ≫
      (integralPairIso A).inv.f k = (integralRelativeChainSequence A).g.f k :=
  congrArg (fun f => f.f k) (integralPairFrom_π A)

end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC25
