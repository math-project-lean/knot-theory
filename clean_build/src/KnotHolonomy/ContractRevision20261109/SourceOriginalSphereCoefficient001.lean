import KnotHolonomy.ContractRevision20261109.SourceOriginalSphereBoundary001

/-! The original e2-pole integral generator maps to the actual positive
rational sphere membrane. The equality is detected by the SAME original
cover boundary and actual positive complex-circle loop; no orientation,
generator comparison, or coefficient-surjectivity premise is supplied. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory Set
namespace KnotHolonomy.ContractRevision20261109.SourceOriginalSphereCoefficient001
open DifferentialGeometry.Topology
open KnotHolonomy.Geometry.SurfaceHomology KnotHolonomy.Topology.SingularLoopClass
open KnotHolonomy.Topology.CircleFundamentalGroup
open KnotHolonomy.Handoff20261011.IntegralSingularLoopClass
open KnotHolonomy.Handoff20261011.IntegralHurewiczSphereEquator
open SourceIntegerRationalChain001 SourceIntegerRationalHomology001
open SourceOriginalRelativeRational001 SourceOriginalRationalCover001
open SourceSphereCyclicPair001 SourceOriginalEquatorRetraction001
open SourceSphereMembraneCycle001 SourceOriginalSphereBoundary001

local instance : ContractibleSpace originalNorthComplement := spherePuncture_contractible standardNorthPoleZ
local instance : ContractibleSpace originalSouthComplement := spherePuncture_contractible (-standardNorthPoleZ)

theorem originalGeneratorZ_positive_boundary :
    integralSingularHomologyMap 1 originalEquatorRetraction
      ((originalCoverBoundaryZ originalNorthComplement originalSouthComplement
        isOpen_compl_singleton isOpen_compl_singleton
        (spherePunctures_cover standardNorthPoleZ)).hom sphere2EquatorGeneratorZ)=
      loopClassZ positiveLoop := by
  rw [originalCoverBoundaryZ_apply]
  change integralSingularHomologyMap 1
    (northEquatorCircleHomeomorphZ.symm.toHomotopyEquiv.toFun.comp
      (spherePoleIntersectionHomotopyEquiv standardNorthPoleZ).toFun) _=_
  rw [integralSingularHomologyMap_comp]
  exact sphere2EquatorGeneratorZ_boundary

theorem originalGeneratorQ_positive_boundary :
    originalSphereCircleBoundaryQIso.hom
      (integerRationalHomologyMap (singularSet TauCeti.Sphere2) 2 sphere2EquatorGeneratorZ)=
      loopClass positiveLoop := by
  let z:=(originalCoverBoundaryZ originalNorthComplement originalSouthComplement
    isOpen_compl_singleton isOpen_compl_singleton (spherePunctures_cover standardNorthPoleZ)).hom
      sphere2EquatorGeneratorZ
  have hc : integerRationalHomologyMap (singularSet originalPoleIntersection) 1 z=
      originalSphereCoverBoundaryQIso.hom
        (integerRationalHomologyMap (singularSet TauCeti.Sphere2) 2 sphere2EquatorGeneratorZ) :=
    congrArg (fun f:integralSingularHomology 2 TauCeti.Sphere2 ⟶
      rationalRestriction.obj (H1Object originalPoleIntersection)=>f sphere2EquatorGeneratorZ)
      (originalRationalCoverBoundary originalNorthComplement originalSouthComplement
        isOpen_compl_singleton isOpen_compl_singleton (spherePunctures_cover standardNorthPoleZ))
  have hn : integerRationalHomologyMap (singularSet Circle) 1
      (integralSingularHomologyMap 1 originalEquatorRetraction z)=
      originalEquatorH1Iso.hom (integerRationalHomologyMap (singularSet originalPoleIntersection) 1 z) :=
    congrArg (fun f:integralSingularHomology 1 originalPoleIntersection ⟶
      rationalRestriction.obj (H1Object Circle)=>f z)
      (integerRationalHomologyMap_naturality
        (TopCat.toSSet.map (TopCat.ofHom originalEquatorRetraction)) 1)
  change originalEquatorH1Iso.hom
    (originalSphereCoverBoundaryQIso.hom
      (integerRationalHomologyMap (singularSet TauCeti.Sphere2) 2 sphere2EquatorGeneratorZ))=_
  rw [←hc,←hn]
  change integerRationalHomologyMap (singularSet Circle) 1
    (integralSingularHomologyMap 1 originalEquatorRetraction
      ((originalCoverBoundaryZ originalNorthComplement originalSouthComplement
        isOpen_compl_singleton isOpen_compl_singleton
        (spherePunctures_cover standardNorthPoleZ)).hom sphere2EquatorGeneratorZ))=_
  rw [originalGeneratorZ_positive_boundary,integerRationalHomologyMap_loop_one]

theorem originalGenerator_coefficient_sphereMembrane :
    integerRationalHomologyMap (singularSet TauCeti.Sphere2) 2 sphere2EquatorGeneratorZ=
      sphereMembraneClass (ULift.up (1:ℚ)) := by
  apply originalSphereCircleBoundaryQIso.toLinearEquiv.injective
  change originalSphereCircleBoundaryQIso.hom
    (integerRationalHomologyMap (singularSet TauCeti.Sphere2) 2 sphere2EquatorGeneratorZ)=
      originalSphereCircleBoundaryQIso.hom (sphereMembraneClass (ULift.up (1:ℚ)))
  rw [originalGeneratorQ_positive_boundary]
  exact (congrArg (fun f:rationalCoefficient ⟶ H1Object Circle=>f (ULift.up (1:ℚ)))
    sphereMembrane_original_positive_boundary).symm

#print axioms originalGenerator_coefficient_sphereMembrane
end KnotHolonomy.ContractRevision20261109.SourceOriginalSphereCoefficient001
