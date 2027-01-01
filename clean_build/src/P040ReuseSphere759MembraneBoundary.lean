import P040ReuseSphere759Retraction
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 100000
open CategoryTheory
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Sphere759
open KnotHolonomy.ContractRevision20261109.SourceLoopCircle001
open KnotHolonomy.Geometry.SurfaceHomology KnotHolonomy.Topology.SingularLoopClass
open KnotHolonomy.Topology.SingularLoopNaturality KnotHolonomy.Topology.CircleFundamentalGroup
open Sphere754 Relative740 Equator736

theorem originalRetraction_actualLoop (t : unitInterval) :
    originalEquatorRetraction (actualRelativeLoop t) = positiveLoop t := by
  exact originalRetraction_equator (actualRelativeLoop t) (positiveCircleParam t)
    (rotated_membrane_equator t)

theorem originalRetraction_actualBase : originalEquatorRetraction actualRelativeBase = 1 := by
  have h := originalRetraction_actualLoop 0
  simpa only [Path.source] using h

theorem originalRetraction_actualPath :
    ((actualRelativeLoop.map originalEquatorRetraction.continuous).cast
      originalRetraction_actualBase.symm originalRetraction_actualBase.symm) = positiveLoop := by
  apply Path.ext
  funext t
  exact originalRetraction_actualLoop t

theorem loopClassMap_endpoint_cast {X : Type} [TopologicalSpace X] {a b : X}
    (γ : Path a a) (h : a=b) : loopClassMap (γ.cast h.symm h.symm)=loopClassMap γ := by
  subst b
  rfl

theorem actualRelativeLoop_retraction_class :
    loopClassMap actualRelativeLoop ≫ H1Functor.map (TopCat.ofHom originalEquatorRetraction) =
      loopClassMap positiveLoop := by
  rw [loopClassMap_map,←loopClassMap_endpoint_cast _ originalRetraction_actualBase,
    originalRetraction_actualPath]

/-- The LITERAL rotated historical north membrane and the native-derived
absolute generator now have the SAME original retraction's positive boundary. -/
theorem actualNorthMembrane_original_positive :
    H1Functor.map (TopCat.ofHom originalEquatorRetraction)
      (actualNorthPair.singularHomologyδ rationalCoefficient 2 1 rfl
        (actualNorthRelativeClass (ULift.up (1:ℚ)))) = loopClass positiveLoop := by
  have h := congrArg (fun f => f (ULift.up (1:ℚ)))
    (congrArg (fun f => f ≫ H1Functor.map (TopCat.ofHom originalEquatorRetraction))
      actualNorthRelativeClass_boundary)
  have q := congrArg (fun f => f (ULift.up (1:ℚ))) actualRelativeLoop_retraction_class
  exact h.trans q
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Sphere759
