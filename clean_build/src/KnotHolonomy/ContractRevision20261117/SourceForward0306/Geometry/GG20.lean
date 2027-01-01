import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG19ConsumerGG20
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG20
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG18
open KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG19
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Family KnotBoundaryTorus
open KnotHolonomy.Handoff20261011.IntegralHurewiczCircle
open DifferentialGeometry.Topology

def torusFst : C(TorusSource,Circle) := ⟨Prod.fst,continuous_fst⟩
def torusSnd : C(TorusSource,Circle) := ⟨Prod.snd,continuous_snd⟩

def longitudeIntegerCoordinate (anchor : Circle) : H1 TorusSource →ₗ[ℤ] ℤ :=
  circleH1CoordinatesZ.toLinearMap.comp
    ((actualHomologyHomeomorph 1 (circleAnchorShift anchor)).symm.toLinearMap.comp
      (integralSingularHomologyMap 1 torusFst))

def meridianIntegerCoordinate : H1 TorusSource →ₗ[ℤ] ℤ :=
  circleH1CoordinatesZ.toLinearMap.comp (integralSingularHomologyMap 1 torusSnd)

theorem original_positive_meridian_coordinate (anchor : Circle) :
    meridianIntegerCoordinate (actualPositiveMeridianTorusClass anchor)=1 := by
  have he : torusSnd.comp (meridianCircle anchor) = ContinuousMap.id Circle := by
    apply ContinuousMap.ext
    intro z
    rfl
  have h := congrArg (integralSingularHomologyMap 1) he
  rw [integralSingularHomologyMap_comp,integralSingularHomologyMap_id] at h
  have hv := congrArg (fun L => L positiveCircleClass) h
  change integralSingularHomologyMap 1 torusSnd
    (actualPositiveMeridianTorusClass anchor)=positiveCircleClass at hv
  change circleH1CoordinatesZ (integralSingularHomologyMap 1 torusSnd
    (actualPositiveMeridianTorusClass anchor))=1
  rw [hv]
  exact circleH1CoordinatesZ_positive

theorem actual_tube_coordinate_is_longitude (K : Representative) (anchor : Circle) (D : GG18Data K anchor)
    (x : H1 TorusSource) :
    tubePositiveCoordinates K anchor D (torusTubeMap K x) = longitudeIntegerCoordinate anchor x := by
  have h := actual_torus_tube_H1_map K anchor D
  have hx := congrArg (fun L => L x) h
  change (tubeH1EquivCircle K anchor D)
    (integralSingularHomologyMap 1 (overlapToTube K)
      (integralSingularHomologyMap 1 (torusInOverlap K) x)) =
    integralSingularHomologyMap 1 torusFst x at hx
  unfold torusTubeMap
  rw [integralSingularHomologyMap_comp]
  change circleH1CoordinatesZ ((actualHomologyHomeomorph 1 (circleAnchorShift anchor)).symm
    ((tubeH1EquivCircle K anchor D)
      (integralSingularHomologyMap 1 (overlapToTube K)
        (integralSingularHomologyMap 1 (torusInOverlap K) x)))) = _
  rw [hx]
  rfl

end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG20
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG20.original_positive_meridian_coordinate
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG20.actual_tube_coordinate_is_longitude
