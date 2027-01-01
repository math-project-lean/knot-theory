import KnotHolonomy.ContractRevision20261109.SourceActualCapSphereClass001
import TauCeti.AlgebraicTopology.Sphere.Puncture

/-!
The actual standard two-sphere, punctured at any actual point, is
contractible. Consequently restriction from its absolute H2 to the local
relative H2 is an isomorphism. This reduces the qualification of the
EXISTING north-minus-south membrane cycle to one local calculation.
No local generator, orientation or degree calculation is assumed complete.
The actual cap map and the original membrane class are unchanged.
-/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open CategoryTheory Limits AlgebraicTopology
namespace KnotHolonomy.ContractRevision20261109.SourceSphereLocalRestriction001
open KnotHolonomy.Geometry.SurfaceHomology
open KnotHolonomy.Topology.SingularLoopClass
open KnotHolonomy.Topology.SingularLoopNaturality
open SourceSphereMembraneCycle001 SourceActualCapSphereClass001

abbrev spherePuncturedPair (p : TauCeti.Sphere2) : TopPair.{0} :=
  TopPair.ofSubset (X := TopCat.of TauCeti.Sphere2) ({p}ᶜ : Set TauCeti.Sphere2)

theorem spherePuncturedPair_contractible (p : TauCeti.Sphere2) :
    ContractibleSpace (spherePuncturedPair p).snd :=
  TauCeti.contractibleSpace_sphere_compl_singleton p

def sphereLocalRestriction (p : TauCeti.Sphere2) :
    (chainComplexQ TauCeti.Sphere2).homology 2 ⟶
      (spherePuncturedPair p).singularHomology rationalCoefficient 2 :=
  (spherePuncturedPair p).singularHomologyπ rationalCoefficient 2

theorem sphereLocalRestriction_isIso (p : TauCeti.Sphere2) :
    IsIso (sphereLocalRestriction p) := by
  letI : ContractibleSpace (spherePuncturedPair p).snd :=
    spherePuncturedPair_contractible p
  exact TopPair.isIso_singularHomologyπ_of_contractibleSpace
    (spherePuncturedPair p) rationalCoefficient 1

def sphereLocalRestrictionIso (p : TauCeti.Sphere2) :
    (chainComplexQ TauCeti.Sphere2).homology 2 ≅
      (spherePuncturedPair p).singularHomology rationalCoefficient 2 :=
  @asIso _ _ _ _ (sphereLocalRestriction p) (sphereLocalRestriction_isIso p)

theorem sphereClass_eq_iff_local (p : TauCeti.Sphere2) {A : ModuleCat ℚ}
    (c d : A ⟶ (chainComplexQ TauCeti.Sphere2).homology 2) :
    c=d ↔ c ≫ sphereLocalRestriction p=d ≫ sphereLocalRestriction p := by
  letI := sphereLocalRestriction_isIso p
  exact (cancel_mono (sphereLocalRestriction p)).symm

def sphereMembraneLocalClass (p : TauCeti.Sphere2) :
    rationalCoefficient ⟶ (spherePuncturedPair p).singularHomology rationalCoefficient 2 :=
  sphereMembraneClass ≫ sphereLocalRestriction p

theorem sphereMembraneClass_local_characterization (p : TauCeti.Sphere2)
    (c : rationalCoefficient ⟶ (chainComplexQ TauCeti.Sphere2).homology 2) :
    c=sphereMembraneClass ↔ c ≫ sphereLocalRestriction p=sphereMembraneLocalClass p :=
  sphereClass_eq_iff_local p c sphereMembraneClass

#print axioms spherePuncturedPair_contractible
#print axioms sphereLocalRestriction_isIso
#print axioms sphereClass_eq_iff_local
end KnotHolonomy.ContractRevision20261109.SourceSphereLocalRestriction001
