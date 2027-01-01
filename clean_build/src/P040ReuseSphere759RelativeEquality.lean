import P040ReuseSphere759MembraneBoundary
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 100000
open CategoryTheory
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Sphere759
open DifferentialGeometry.Topology
open KnotHolonomy.Handoff20261011.IntegralHurewiczSphereEquator
open KnotHolonomy.Geometry.SurfaceHomology KnotHolonomy.Topology.SingularLoopClass
open KnotHolonomy.ContractRevision20261109.SourceContractiblePairBoundary
open Sphere754 Relative740

def originalRetractionIso : H1Object actualNorthPair.snd ≅ H1Object Circle :=
  homotopyEquivH1Iso ((spherePoleIntersectionHomotopyEquiv standardNorthPoleZ).trans
    northEquatorCircleHomeomorphZ.symm.toHomotopyEquiv)

theorem originalRetractionIso_hom : originalRetractionIso.hom =
    H1Functor.map (TopCat.ofHom originalEquatorRetraction) := rfl

def actualBoundaryRetractionIso : actualNorthPair.singularHomology rationalCoefficient 2 ≅ H1Object Circle := by
  letI : ContractibleSpace actualNorthPair.fst := spherePuncture_contractible (-standardNorthPoleZ)
  letI : IsIso (actualNorthPair.singularHomologyδ rationalCoefficient 2 1 rfl) :=
    boundaryTwo_isIso actualNorthPair rationalCoefficient
  exact asIso (actualNorthPair.singularHomologyδ rationalCoefficient 2 1 rfl) ≪≫ originalRetractionIso

/-- Genuine original boundary+retraction iso injectivity identifies the
native-excised original coefficient class with the LITERAL rotated membrane. -/
theorem originalNorthGeneratorQ_eq_literal :
    originalNorthGeneratorQ = actualNorthRelativeClass (ULift.up (1:ℚ)) := by
  apply actualBoundaryRetractionIso.toLinearEquiv.injective
  change H1Functor.map (TopCat.ofHom originalEquatorRetraction)
    (actualNorthPair.singularHomologyδ rationalCoefficient 2 1 rfl originalNorthGeneratorQ) =
      H1Functor.map (TopCat.ofHom originalEquatorRetraction)
    (actualNorthPair.singularHomologyδ rationalCoefficient 2 1 rfl (actualNorthRelativeClass (ULift.up (1:ℚ))))
  exact originalNorthGeneratorQ_positive_boundary.trans actualNorthMembrane_original_positive.symm
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Sphere759
