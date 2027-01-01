import KnotHolonomy.Topology.SingularLoopClass
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD09NormalizedTopCapClass
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory CategoryTheory.Limits AlgebraicTopology
open scoped Simplicial
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD09
open DG01 DG01.RationalCap
def constantEnd (X : TopCat.{0}) (p : X) : X ⟶ X := TopCat.ofHom (ContinuousMap.const X p)
def pointSimplex (X : TopCat.{0}) (p : X) : simplex X 0 := KnotHolonomy.Topology.SingularLoopClass.constantSimplex 0 p
def includePoint (X : TopCat.{0}) (p : X) : coeff ⟶ (awQChains X).X 0 :=
  (TopCat.toSSet.obj X).ιChainComplex (pointSimplex X p)
theorem constantOnZero (X : TopCat.{0}) (p : X) :
    (qPush (constantEnd X p)).f 0 = pointCount X ≫ includePoint X p := by
  apply (TopCat.toSSet.obj X).chainComplex_hom_ext
  intro s
  rw [qPush_generator,←Category.assoc,pointCount_simplex,Category.id_comp]
  rfl
theorem constant_homology_readback (X : TopCat.{0}) (p : X) (z : (awQChains X).X 0) :
    (HomologicalComplex.homologyMap (qPush (constantEnd X p)) 0).hom (pointH0Class X z) =
      pointH0Class X ((includePoint X p).hom ((pointCount X).hom z)) := by
  have h := HomologicalComplex.homologyMap_homologyπ_moduleCatCyclesMk
    (qPush (constantEnd X p)) z ((ComplexShape.down ℕ).next 0) rfl (degreeZeroCycle X z _)
  change _ = pointH0Class X (((qPush (constantEnd X p)).f 0).hom z) at h
  rw [constantOnZero] at h
  exact h
/-- An exhibited actual contraction identifies any original 0-chain class with
its count times the specified literal point simplex. No H0 dimension or cap
sign hypothesis is used. -/
theorem contracted_actual_point (X : TopCat.{0}) (p : X)
    (H : TopCat.Homotopy (constantEnd X p) (𝟙 X)) (z : (awQChains X).X 0) :
    pointH0Class X z = pointH0Class X ((includePoint X p).hom ((pointCount X).hom z)) := by
  let F := (singularChainComplexFunctor (ModuleCat ℚ)).obj coeff ⋙ HomologicalComplex.homologyFunctor _ _ 0
  have e : F.map (constantEnd X p) = F.map (𝟙 X) :=
    H.congr_homologyMap_singularChainComplexFunctor coeff 0
  rw [F.map_id] at e
  have h := constant_homology_readback X p z
  change (F.map (constantEnd X p)).hom (pointH0Class X z) = _ at h
  rw [e] at h
  exact h
#print axioms constant_homology_readback
#print axioms contracted_actual_point
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD09
