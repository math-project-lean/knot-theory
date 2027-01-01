import P040MP07ActualGeometry
import P040MP07SphereChain
import P040ClosedDoubleDuality

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 300000
open Set Function CategoryTheory
open scoped TensorProduct
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P040MP07
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109
open SourceEndpointContracts SourceCapBranchedCarrier SourceActualCapInteriorModel
open DG08 DG08.NativeCut CurrentSphereGeometry GC01 DG01 DG01.RationalCap P040DG11
open KnotHolonomy.Topology.SingularLoopNaturality

theorem rationalChainPush_comp {X Y Z : TopCat.{0}} (f : X ⟶ Y) (g : Y ⟶ Z) :
    qPush (f ≫ g) = qPush f ≫ qPush g := by
  let F := (SSet.chainComplexFunctor (ModuleCat ℚ)).obj coeff
  change F.map (TopCat.toSSet.map (f ≫ g)) = F.map (TopCat.toSSet.map f) ≫ F.map (TopCat.toSSet.map g)
  rw [Functor.map_comp,Functor.map_comp]

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)

def filledSphereMap (f : C(Sphere2,ActualCapInterior x d n hn)) : C(Sphere2,capTop x d n) :=
  ⟨fun z => (f z).val,continuous_subtype_val.comp f.continuous⟩

/-- The unchanged original sphere class is first pushed into the same
filled cap over Q. This is the class whose actual PD11 preimage is used. -/
def actualRationalMembrane (f : C(Sphere2,ActualCapInterior x d n hn)) :
    (awQChains (capTop x d n)).homology 2 :=
  (HomologicalComplex.homologyMap (qPush (TopCat.ofHom (filledSphereMap x d n hn f))) 2).hom
    currentPositiveSphereGenerator

theorem actualRationalMembrane_readback (f : C(Sphere2,ActualCapInterior x d n hn)) :
    actualRationalMembrane x d n hn f =
      (HomologicalComplex.homologyMap (chainMap (forgetActualInterior x d n hn)) 2).hom
        ((HomologicalComplex.homologyMap (chainMap f) 2).hom currentPositiveSphereGenerator) := by
  have hm : TopCat.ofHom (filledSphereMap x d n hn f) =
      TopCat.ofHom f ≫ TopCat.ofHom (forgetActualInterior x d n hn) := rfl
  unfold actualRationalMembrane
  rw [hm,rationalChainPush_comp,HomologicalComplex.homologyMap_comp]
  rfl

theorem firstCopySphereMap_class (f : C(Sphere2,ActualCapInterior x d n hn)) :
    (HomologicalComplex.homologyMap (qPush (TopCat.ofHom (firstCopySphereMap x d n hn f))) 2).hom
      currentPositiveSphereGenerator =
      (HomologicalComplex.homologyMap (firstCopyChain x d n hn) 2).hom
        (actualRationalMembrane x d n hn f) := by
  have hm : TopCat.ofHom (firstCopySphereMap x d n hn f) =
      TopCat.ofHom (filledSphereMap x d n hn f) ≫ firstCopyTop x d n hn := rfl
  rw [hm,rationalChainPush_comp,HomologicalComplex.homologyMap_comp]
  rfl

/-- The retained actual sphere homotopy preserves the rational membrane
before coefficient extension, so the original left E class is unchanged. -/
theorem actualRationalMembrane_homotopy
    (f g : C(Sphere2,ActualCapInterior x d n hn)) (Q : f.Homotopy g) :
    actualRationalMembrane x d n hn f = actualRationalMembrane x d n hn g := by
  rw [actualRationalMembrane_readback,actualRationalMembrane_readback]
  apply congrArg (HomologicalComplex.homologyMap (chainMap (forgetActualInterior x d n hn)) 2).hom
  exact ConcreteCategory.congr_hom (DG08.CurrentSphereInterpolation.sphereMembraneClass_eq_of_homotopy Q)
    (ULift.up (1:ℚ))

/-- The original named complex membrane is the literal coefficient
extension of this same rational membrane; no distinct homology class is identified. -/
theorem actualRationalMembrane_coefficient (p : ℕ)
    (f : C(Sphere2,ActualCapInterior x d (p+1) (Nat.zero_lt_succ p))) :
    (SC20Actual.filledH2CoefficientExtension x d (p+1)).hom
      ((1:ℂ) ⊗ₜ[ℚ] actualRationalMembrane x d (p+1) (Nat.zero_lt_succ p) f) =
      DG08961.smoothPhysicalClass x d p f := by
  rw [actualRationalMembrane_readback]
  rfl

theorem actualRationalMembrane_pairing
    (f g : C(Sphere2,ActualCapInterior x d n hn)) :
    DG07.originalIntersectionPairing x d n hn
      ((HomologicalComplex.homologyMap (qPush (TopCat.ofHom (firstCopySphereMap x d n hn f))) 2).hom
        currentPositiveSphereGenerator)
      ((HomologicalComplex.homologyMap (qPush (TopCat.ofHom (firstCopySphereMap x d n hn g))) 2).hom
        currentPositiveSphereGenerator) =
    (PD12.originalPhysicalCupPairing x d n hn
      ((PD11.originalPhysicalDuality x d n hn).symm (actualRationalMembrane x d n hn f))
      ((PD11.originalPhysicalDuality x d n hn).symm (actualRationalMembrane x d n hn g)) : ℂ) := by
  rw [firstCopySphereMap_class,firstCopySphereMap_class]
  exact P040DG07.originalIntersectionPairing_physical x d n hn _ _

#print axioms actualRationalMembrane_coefficient
#print axioms actualRationalMembrane_homotopy
#print axioms actualRationalMembrane_pairing
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P040MP07
