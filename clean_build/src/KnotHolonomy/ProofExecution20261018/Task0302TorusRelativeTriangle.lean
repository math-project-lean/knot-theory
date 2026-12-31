import KnotHolonomy.ProofExecution20261018.Task0302TorusTranslation
import DifferentialGeometry.External.CanonicalTopology.Topology.Homology.ChainsIn
import DifferentialGeometry.External.CanonicalTopology.Topology.Homology.ChainCokernelElements

/-!
The original B-minus-A torus chain in the actual pair
(Torus, {torusSamplePoint}ᶜ). Triangle A factors through the actual complement;
the original three faces of B do so as well. The remaining B class is only the
class of that actual relative cycle. No nonzero, generator, local sign, degree,
Gauss integer, or complete task output is asserted.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicTopology
open scoped Simplicial

namespace KnotHolonomy.ProofExecution20261018.Task0302.TorusRelativeTriangle

open KnotHolonomy.Topology.SingularLoopClass
open KnotHolonomy.Handoff20261011
open IntegralSingularLoopClass IntegralTorusGaussCycle
open TargetLinkingGaussMap (Torus)
open DifferentialGeometry.Topology
open TorusTranslation

private abbrev sampleComplement : Set Torus := {torusSamplePoint}ᶜ
private abbrev relativeTorus := integralRelativeChains sampleComplement
private abbrev projectToRelative : integralSingularChains Torus ⟶ relativeTorus :=
  (integralRelativeChainSequence sampleComplement).g

/-- This is an actual lift of each carried simplex, not a vanishing hypothesis. -/
private theorem simplexProjection_eq_zero (n : ℕ) (σ : integralSingularSimplex n Torus)
    (hσ : Set.range (integralSingularSimplexEquiv n Torus σ) ⊆ sampleComplement) :
    (singularSet Torus).ιChainComplex σ ≫ projectToRelative.f n = 0 := by
  let σA := integralSingularSimplexRestriction n sampleComplement σ hσ
  have hfac :
      (singularSet sampleComplement).ιChainComplex σA ≫
          (integralSingularChainMap (singularSubspaceInclusion sampleComplement)).f n =
        (singularSet Torus).ιChainComplex σ := by
    calc
      _ = (singularSet Torus).ιChainComplex
          (integralSingularSimplexMap n (singularSubspaceInclusion sampleComplement) σA) := by
        exact SSet.ι_chainComplexMap_f
          (TopCat.toSSet.obj (TopCat.of sampleComplement))
          (TopCat.toSSet.obj (TopCat.of Torus))
          (TopCat.toSSet.map (TopCat.ofHom (singularSubspaceInclusion sampleComplement)))
          integralSingularCoefficients σA
      _ = _ := congrArg
        (fun τ : integralSingularSimplex n Torus =>
          (singularSet Torus).ιChainComplex (R := integralSingularCoefficients) τ)
        (integralSingularSimplexRestriction_inclusion n sampleComplement σ hσ)
  have hzero :
      (integralSingularChainMap (singularSubspaceInclusion sampleComplement)).f n ≫
          projectToRelative.f n = 0 := by
    change (integralSingularChainMap (singularSubspaceInclusion sampleComplement)).f n ≫
      (cokernel.π (integralSingularChainMap
        (singularSubspaceInclusion sampleComplement))).f n = 0
    simpa only [HomologicalComplex.comp_f, HomologicalComplex.zero_f] using
      congrArg
        (fun k : integralSingularChains sampleComplement ⟶ relativeTorus => k.f n)
        (cokernel.condition
          (integralSingularChainMap (singularSubspaceInclusion sampleComplement)))
  rw [← hfac, Category.assoc, hzero, comp_zero]

private theorem triangleA_range_in_complement :
    Set.range (integralSingularSimplexEquiv 2 Torus torusSimplexA) ⊆ sampleComplement := by
  have heq : integralSingularSimplexEquiv 2 Torus torusSimplexA =
      torusSquare.comp triangleSquareA := by
    simp only [torusSimplexA, integralSingularSimplexEquiv, singularSimplex,
      Equiv.apply_symm_apply]
  rw [heq]
  rintro _ ⟨p, rfl⟩
  change (torusSquare.comp triangleSquareA) p ≠ torusSamplePoint
  intro hp
  exact torusSamplePoint_not_mem_triangleA_range ⟨p, hp⟩

private theorem triangleB_face_range_in_complement (i : Fin 3) :
    Set.range (integralSingularSimplexEquiv 1 Torus
      ((singularSet Torus).δ i torusSimplexB)) ⊆ sampleComplement := by
  have heq : integralSingularSimplexEquiv 1 Torus
      ((singularSet Torus).δ i torusSimplexB) =
        (torusSquare.comp triangleSquareB).comp (faceMap i) := by
    rw [torusSimplexB, singularSimplex_face]
    simp only [integralSingularSimplexEquiv, singularSimplex, Equiv.apply_symm_apply]
  rw [heq]
  rintro _ ⟨p, rfl⟩
  change ((torusSquare.comp triangleSquareB).comp (faceMap i)) p ≠ torusSamplePoint
  intro hp
  exact torusSamplePoint_not_mem_triangleB_face_range i ⟨p, hp⟩

private theorem triangleAProjectionMap_eq_zero :
    (singularSet Torus).ιChainComplex torusSimplexA ≫ projectToRelative.f 2 = 0 :=
  simplexProjection_eq_zero 2 torusSimplexA triangleA_range_in_complement

private theorem triangleBFaceProjectionMap_eq_zero (i : Fin 3) :
    (singularSet Torus).ιChainComplex ((singularSet Torus).δ i torusSimplexB) ≫
        projectToRelative.f 1 = 0 :=
  simplexProjection_eq_zero 1 _ (triangleB_face_range_in_complement i)

private theorem originalChainProjectionMap_eq_triangleB :
    torus2ChainZ ≫ projectToRelative.f 2 =
      (singularSet Torus).ιChainComplex torusSimplexB ≫ projectToRelative.f 2 := by
  rw [torus2ChainZ, Preadditive.sub_comp, triangleAProjectionMap_eq_zero, sub_zero]

private theorem triangleBProjectionMap_boundary :
    ((singularSet Torus).ιChainComplex torusSimplexB ≫ projectToRelative.f 2) ≫
        relativeTorus.d 2 1 = 0 := by
  erw [Category.assoc, HomologicalComplex.Hom.comm, ← Category.assoc,
    SSet.ιChainComplex_d]
  simp only [Preadditive.sum_comp, Preadditive.zsmul_comp,
    triangleBFaceProjectionMap_eq_zero, smul_zero, Finset.sum_const_zero]

/-- The original coefficient-one A simplex vanishes in the actual relative cokernel. -/
theorem torusSimplexA_relativeProjection_eq_zero :
    ((integralRelativeChainSequence ({torusSamplePoint}ᶜ : Set Torus)).g.f 2)
      (integralSimplexChain 2 torusSimplexA) = 0 := by
  exact congrArg
    (fun f : integerCoefficient.{0} ⟶ relativeTorus.X 2 => f.hom (ULift.up (1 : ℤ)))
    triangleAProjectionMap_eq_zero

/-- Project the literal B-minus-A chain at the same original coefficient ULift(1). -/
theorem torus2ChainZ_relativeProjection_eq_triangleB :
    ((integralRelativeChainSequence ({torusSamplePoint}ᶜ : Set Torus)).g.f 2)
        (torus2ChainZ.hom (ULift.up (1 : ℤ))) =
      ((integralRelativeChainSequence ({torusSamplePoint}ᶜ : Set Torus)).g.f 2)
        (integralSimplexChain 2 torusSimplexB) := by
  exact congrArg
    (fun f : integerCoefficient.{0} ⟶ relativeTorus.X 2 => f.hom (ULift.up (1 : ℤ)))
    originalChainProjectionMap_eq_triangleB

/-- The actual coefficient-one B projection is a relative two-cycle. -/
theorem torusSimplexB_relativeProjection_isCycle :
    (integralRelativeChains ({torusSamplePoint}ᶜ : Set Torus)).d 2 1
      (((integralRelativeChainSequence ({torusSamplePoint}ᶜ : Set Torus)).g.f 2)
        (integralSimplexChain 2 torusSimplexB)) = 0 := by
  exact congrArg
    (fun f : integerCoefficient.{0} ⟶ relativeTorus.X 1 => f.hom (ULift.up (1 : ℤ)))
    triangleBProjectionMap_boundary

/-- The kernel lift of that single original B simplex, with the actual relative boundary. -/
def triangleBRelativeCycle : integerCoefficient.{0} ⟶
    (integralRelativeChains ({torusSamplePoint}ᶜ : Set Torus)).cycles 2 :=
  relativeTorus.liftCycles
    ((singularSet Torus).ιChainComplex torusSimplexB ≫ projectToRelative.f 2)
    1 (by simp) triangleBProjectionMap_boundary

/-- Only the actual relative class of B; no generator or nonvanishing claim is included. -/
def triangleBRelativeClass :
    integralRelativeHomology 2 ({torusSamplePoint}ᶜ : Set Torus) :=
  (triangleBRelativeCycle ≫ relativeTorus.homologyπ 2).hom (ULift.up (1 : ℤ))

/-- The original absolute torus class has exactly this actual B relative image. -/
theorem torus2ClassZ_absoluteToRelative_eq_triangleBRelativeClass :
    integralAbsoluteToRelative 2 ({torusSamplePoint}ᶜ : Set Torus) torus2ClassZ =
      triangleBRelativeClass := by
  have hcycle :
      torus2CycleZ ≫ HomologicalComplex.cyclesMap projectToRelative 2 =
        triangleBRelativeCycle := by
    apply (cancel_mono (relativeTorus.iCycles 2)).1
    calc
      (torus2CycleZ ≫ HomologicalComplex.cyclesMap projectToRelative 2) ≫
          relativeTorus.iCycles 2 = torus2ChainZ ≫ projectToRelative.f 2 := by
        erw [Category.assoc, HomologicalComplex.cyclesMap_i,
          ← Category.assoc, torus2CycleZ_iCycles]
      _ = (singularSet Torus).ιChainComplex torusSimplexB ≫ projectToRelative.f 2 :=
        originalChainProjectionMap_eq_triangleB
      _ = triangleBRelativeCycle ≫ relativeTorus.iCycles 2 := by
        simp only [triangleBRelativeCycle, HomologicalComplex.liftCycles_i]
  have hclass : torus2ClassMapZ ≫ HomologicalComplex.homologyMap projectToRelative 2 =
      triangleBRelativeCycle ≫ relativeTorus.homologyπ 2 := by
    change (torus2CycleZ ≫ (chainComplexZ Torus).homologyπ 2) ≫
      HomologicalComplex.homologyMap projectToRelative 2 = _
    rw [Category.assoc, HomologicalComplex.homologyπ_naturality,
      ← Category.assoc, hcycle]
  change (torus2ClassMapZ ≫ HomologicalComplex.homologyMap projectToRelative 2).hom
      (ULift.up (1 : ℤ)) =
    (triangleBRelativeCycle ≫ relativeTorus.homologyπ 2).hom (ULift.up (1 : ℤ))
  exact congrArg
    (fun f : integerCoefficient.{0} ⟶ relativeTorus.homology 2 =>
      f.hom (ULift.up (1 : ℤ))) hclass

set_option pp.universes true
set_option pp.proofs true

#check torusSimplexA_relativeProjection_eq_zero
#check torus2ChainZ_relativeProjection_eq_triangleB
#check torusSimplexB_relativeProjection_isCycle
#check triangleBRelativeCycle
#check triangleBRelativeClass
#check torus2ClassZ_absoluteToRelative_eq_triangleBRelativeClass
#print axioms torusSimplexA_relativeProjection_eq_zero
#print axioms torus2ChainZ_relativeProjection_eq_triangleB
#print axioms torusSimplexB_relativeProjection_isCycle
#print axioms triangleBRelativeCycle
#print axioms triangleBRelativeClass
#print axioms torus2ClassZ_absoluteToRelative_eq_triangleBRelativeClass

#print simplexProjection_eq_zero
#print torus2ClassZ_absoluteToRelative_eq_triangleBRelativeClass

end KnotHolonomy.ProofExecution20261018.Task0302.TorusRelativeTriangle
