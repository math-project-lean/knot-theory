import KnotHolonomy.ContractRevision20261109.SourceSphereMembraneBoundary001
import KnotHolonomy.ContractRevision20261109.SourceSphereEquatorGeometry001
import KnotHolonomy.ContractRevision20261109.SourcePositiveCircleRationalClass001

/-! The EXISTING north-minus-south sphere membrane is an actual rational
H2 generator: its actual MV boundary is the positive equator, the actual
equatorial inclusion is a homotopy equivalence, and the positive circle
loop is the original rational H1 generator. Hence its actual restriction
at EVERY sphere point generates local H2 as well. No generator, unknown
degree or local pairing value is added as an input assumption. The
comparison with an independently oriented local chart/Thom class remains
a separate orientation comparison, not inferred from IsIso alone. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory
namespace KnotHolonomy.ContractRevision20261109.SourceSphereMembraneGenerator001
open KnotHolonomy.Geometry.SurfaceHomology KnotHolonomy.Topology.SingularLoopClass
open KnotHolonomy.Topology.SingularLoopNaturality KnotHolonomy.Topology.CircleFundamentalGroup
open SourceLoopCircle001 SourceSphereMembraneCycle001 SourceSphereLocalRestriction001
open SourceSphereHemisphereCover001 SourceSphereEquatorGeometry001
open SourceSphereMembraneBoundary001 SourcePositiveCircleRationalClass001

theorem equatorCircleInclusion_positive_param (t:unitInterval) :
    equatorCircleInclusion (positiveCircleParam t)=sphereEquatorOpenLoop t := by
  have ht:Real.pi*(northHalfTime 1:ℝ)=Real.pi/2 := by dsimp [northHalfTime];ring
  apply Subtype.ext
  apply Subtype.ext
  ext i
  fin_cases i
  · change 0=Real.cos (Real.pi*(northHalfTime 1:ℝ))
    rw [ht,Real.cos_pi_div_two]
  · change (positiveCircleParam t:ℂ).re=
      Real.sin (Real.pi*(northHalfTime 1:ℝ))*(positiveCircleParam t:ℂ).re
    rw [ht,Real.sin_pi_div_two,one_mul]
  · change (positiveCircleParam t:ℂ).im=
      Real.sin (Real.pi*(northHalfTime 1:ℝ))*(positiveCircleParam t:ℂ).im
    rw [ht,Real.sin_pi_div_two,one_mul]

theorem equatorCircleInclusion_one : equatorCircleInclusion 1=sphereEquatorOpenBase := by
  rw [←positiveCircleParam_zero,equatorCircleInclusion_positive_param,sphereEquatorOpenLoop.source]

theorem positiveCircle_equator_path :
    (positiveLoop.map equatorCircleInclusion.continuous).cast
      equatorCircleInclusion_one.symm equatorCircleInclusion_one.symm=sphereEquatorOpenLoop := by
  apply Path.ext
  funext t
  exact equatorCircleInclusion_positive_param t

theorem loopClassMap_cast_endpoint {X:Type*} [TopologicalSpace X] {a b:X}
    (gamma:Path a a) (h:a=b) :
    loopClassMap (gamma.cast h.symm h.symm)=loopClassMap gamma := by
  subst b
  rfl

theorem positiveCircle_equator_class :
    loopClassMap positiveLoop ≫ H1Functor.map (TopCat.ofHom equatorCircleInclusion)=
      loopClassMap sphereEquatorOpenLoop := by
  rw [loopClassMap_map,←loopClassMap_cast_endpoint _ equatorCircleInclusion_one,
    positiveCircle_equator_path]

def actualEquatorH1Iso : H1Object Circle ≅ H1Object sphereEquatorOpen :=
  (homotopyEquivH1Iso actualEquatorCircleHomotopyEquiv).symm

theorem actualEquatorH1Iso_hom :
    actualEquatorH1Iso.hom=H1Functor.map (TopCat.ofHom equatorCircleInclusion) := rfl

theorem actualEquatorLoopClass_isIso : IsIso (loopClassMap sphereEquatorOpenLoop) := by
  letI:=positiveCircleLoopClass_isIso
  rw [←positiveCircle_equator_class,←actualEquatorH1Iso_hom]
  infer_instance

theorem sphereMembraneClass_isIso : IsIso sphereMembraneClass := by
  letI:=actualEquatorLoopClass_isIso
  rw [sphereMembraneClass_from_actual_equator]
  infer_instance

def literalSphereMembraneIso : rationalCoefficient ≅ (chainComplexQ TauCeti.Sphere2).homology 2 :=
  @asIso _ _ _ _ sphereMembraneClass sphereMembraneClass_isIso

theorem sphereMembraneLocalClass_isIso (p:TauCeti.Sphere2) : IsIso (sphereMembraneLocalClass p) := by
  letI:=sphereMembraneClass_isIso
  letI:=sphereLocalRestriction_isIso p
  change IsIso (sphereMembraneClass ≫ sphereLocalRestriction p)
  infer_instance

def literalSphereMembraneLocalIso (p:TauCeti.Sphere2) :
    rationalCoefficient ≅ (spherePuncturedPair p).singularHomology rationalCoefficient 2 :=
  @asIso _ _ _ _ (sphereMembraneLocalClass p) (sphereMembraneLocalClass_isIso p)

#print axioms positiveCircle_equator_class
#print axioms sphereMembraneClass_isIso
#print axioms sphereMembraneLocalClass_isIso
end KnotHolonomy.ContractRevision20261109.SourceSphereMembraneGenerator001
