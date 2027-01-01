import P040NE02ActualGraphClasses
import P040DG11RelativeProductClass
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 300000
set_option maxRecDepth 6000
open Set CategoryTheory DifferentialGeometry.Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P040CT08
open DG01 DG01.RationalCap

/-- The retained CT01 presentation of scalar restriction uses explicit
identity comparison isomorphisms. Removing those identities gives the
same canonical homology comparison used by the fixed DG01 input. -/
theorem native_homology_comparison (Q : ChainComplex (ModuleCat.{0} ℚ) ℕ) (k : ℕ) :
    ((CT01LiteralIntegralRationalAbsolute.asIntegerHomologyNat k).app Q).hom =
      ((asIntegerHomologyNat k).app Q).hom := by
  simp [CT01LiteralIntegralRationalAbsolute.asIntegerHomologyNat,asIntegerHomologyNat,
    Functor.mapHomologicalComplexCompHomologyFunctorIso,HomologicalComplex.homologyFunctorIso]
  change (𝟙 (((Q.sc k).map asIntegerModule).homology)) ≫
    ((Q.sc k).mapHomologyIso asIntegerModule).hom ≫
    asIntegerModule.map (𝟙 (Q.sc k).homology) = ((Q.sc k).mapHomologyIso asIntegerModule).hom
  rw [Category.id_comp]
  exact (congrArg (fun f => ((Q.sc k).mapHomologyIso asIntegerModule).hom ≫ f)
    (asIntegerModule.map_id (Q.sc k).homology)).trans (Category.comp_id _)

theorem native_relative_coefficient {Y : Type} [TopologicalSpace Y] (A : Set Y) (k : ℕ) :
    CT01LiteralIntegralRationalAbsolute.integerToRationalRelativeH A k =
      integerToRationalRelativeH A k := by
  change HomologicalComplex.homologyMap (rationalizeRelative A) k ≫
    ((CT01LiteralIntegralRationalAbsolute.asIntegerHomologyNat k).app
      ((qSubsetPair A).chainComplex coeff)).hom = _
  rw [native_homology_comparison]
  rfl

#print axioms native_homology_comparison
#print axioms native_relative_coefficient
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P040CT08
