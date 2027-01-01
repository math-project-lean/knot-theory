import P040ReuseSphere754CanonicalLocal
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 100000
open CategoryTheory
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Sphere754
open DifferentialGeometry.Topology
open KnotHolonomy.Handoff20261011.IntegralSingularLoopClass
open KnotHolonomy.Handoff20261011.IntegralHurewiczSphereEquator
open KnotHolonomy.Handoff20261011.TargetLinkingGaussMap
local instance : ContractibleSpace ({standardNorthPoleZ}ᶜ : Set Sphere2) :=
  spherePuncture_contractible standardNorthPoleZ
/-- The ORIGINAL absolute integral generator, under the ORIGINAL native
absolute-to-local iso, reads back to the ORIGINAL TopPair local projection. -/
theorem originalEquatorGenerator_native_local :
    (nativePairHomologyIso ({standardNorthPoleZ}ᶜ : Set Sphere2) 2).hom
      ((integralAbsoluteToRelativeIsoOfContractible 0 ({standardNorthPoleZ}ᶜ : Set Sphere2)).hom
        sphere2EquatorGeneratorZ) =
      (originalPair ({standardNorthPoleZ}ᶜ : Set Sphere2)).singularHomologyπ integerCoefficient 2
        sphere2EquatorGeneratorZ :=
  congrArg (fun f => f sphere2EquatorGeneratorZ)
    (nativeAbsolute_local ({standardNorthPoleZ}ᶜ : Set Sphere2) 2)
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Sphere754
