import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG19HomologyHomeomorph
import KnotHolonomy.Handoff20261011.IntegralHurewiczCircle
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG19
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG18
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Family KnotBoundaryTorus
open KnotHolonomy.Handoff20261011 IntegralSingularLoopClass IntegralHurewiczCircle
open KnotHolonomy.Topology.CircleFundamentalGroup
open DifferentialGeometry.Topology

def circleAnchorShift (anchor : Circle) : Circle ≃ₜ Circle where
  toFun z := anchor*z
  invFun z := anchor⁻¹*z
  left_inv z := by simp
  right_inv z := by simp
  continuous_toFun := continuous_const.mul continuous_id
  continuous_invFun := continuous_const.mul continuous_id

def positiveCircleClass : H1 Circle := loopClassZ positiveLoop

def meridianCircle (anchor : Circle) : C(Circle,TorusSource) :=
  ⟨fun z => (anchor,z),continuous_const.prodMk continuous_id⟩
def longitudeCircle (anchor : Circle) : C(Circle,TorusSource) :=
  ⟨fun z => (anchor*z,1),(continuous_const.mul continuous_id).prodMk continuous_const⟩
def meridianCircleInOverlap (K : Representative) (anchor : Circle) : C(Circle,Overlap K) :=
  (torusInOverlap K).comp (meridianCircle anchor)
def longitudeCircleInOverlap (K : Representative) (anchor : Circle) : C(Circle,Overlap K) :=
  (torusInOverlap K).comp (longitudeCircle anchor)

def actualMeridianClass (K : Representative) (anchor : Circle) : H1 (Overlap K) :=
  integralSingularHomologyMap 1 (meridianCircleInOverlap K anchor) positiveCircleClass
def actualLongitudeClass (K : Representative) (anchor : Circle) : H1 (Overlap K) :=
  integralSingularHomologyMap 1 (longitudeCircleInOverlap K anchor) positiveCircleClass

theorem actualMeridianClass_loop (K : Representative) (anchor : Circle) :
    actualMeridianClass K anchor = loopClassZ (positiveMeridianInOverlap K anchor) := by
  have h := loopClassZ_map (meridianCircleInOverlap K anchor) positiveLoop
  exact h

theorem actualLongitudeClass_loop (K : Representative) (anchor : Circle) :
    actualLongitudeClass K anchor = loopClassZ (framedLongitudeInOverlap K anchor) := by
  have h := loopClassZ_map (longitudeCircleInOverlap K anchor) positiveLoop
  exact h

def tubePositiveCoordinates (K : Representative) (anchor : Circle) (D : GG18Data K anchor) :
    H1 (TubeOpen K) ≃ₗ[ℤ] ℤ :=
  (tubeH1EquivCircle K anchor D).trans
    ((actualHomologyHomeomorph 1 (circleAnchorShift anchor)).symm.trans circleH1CoordinatesZ)

theorem longitude_projection_map (K : Representative) (anchor : Circle) :
    (tubeProjection K).comp ((overlapToTube K).comp (longitudeCircleInOverlap K anchor)) =
      (⟨circleAnchorShift anchor,(circleAnchorShift anchor).continuous⟩ : C(Circle,Circle)) := by
  apply ContinuousMap.ext
  intro z
  exact tubeProjection_overlapTorus K (anchor*z,1)

theorem meridian_projection_map (K : Representative) (anchor : Circle) :
    (tubeProjection K).comp ((overlapToTube K).comp (meridianCircleInOverlap K anchor)) =
      ContinuousMap.const Circle anchor := by
  apply ContinuousMap.ext
  intro z
  exact tubeProjection_overlapTorus K (anchor,z)

theorem actual_tube_longitude_positive (K : Representative) (anchor : Circle) (D : GG18Data K anchor) :
    tubePositiveCoordinates K anchor D
      (integralSingularHomologyMap 1 (overlapToTube K) (actualLongitudeClass K anchor)) = 1 := by
  have he := congrArg (integralSingularHomologyMap 1) (longitude_projection_map K anchor)
  simp only [integralSingularHomologyMap_comp] at he
  have hx := congrArg (fun L => L positiveCircleClass) he
  change (tubeH1EquivCircle K anchor D)
      (integralSingularHomologyMap 1 (overlapToTube K) (actualLongitudeClass K anchor)) =
      (actualHomologyHomeomorph 1 (circleAnchorShift anchor)) positiveCircleClass at hx
  change circleH1CoordinatesZ ((actualHomologyHomeomorph 1 (circleAnchorShift anchor)).symm
    ((tubeH1EquivCircle K anchor D)
      (integralSingularHomologyMap 1 (overlapToTube K) (actualLongitudeClass K anchor)))) = 1
  rw [hx,LinearEquiv.symm_apply_apply]
  exact circleH1CoordinatesZ_positive

theorem actual_tube_meridian_zero (K : Representative) (anchor : Circle) (D : GG18Data K anchor) :
    integralSingularHomologyMap 1 (overlapToTube K) (actualMeridianClass K anchor) = 0 := by
  apply (tubeH1EquivCircle K anchor D).injective
  rw [map_zero]
  have he := congrArg (integralSingularHomologyMap 1) (meridian_projection_map K anchor)
  simp only [integralSingularHomologyMap_comp] at he
  have hx := congrArg (fun L => L positiveCircleClass) he
  change (tubeH1EquivCircle K anchor D)
      (integralSingularHomologyMap 1 (overlapToTube K) (actualMeridianClass K anchor)) =
      integralSingularHomologyMap 1 (ContinuousMap.const Circle anchor) positiveCircleClass at hx
  rw [hx]
  have hl := loopClassZ_map (ContinuousMap.const Circle anchor) positiveLoop
  have hc : loopClassZ (positiveLoop.map (ContinuousMap.const Circle anchor).continuous) = 0 := by
    change loopClassZ (Path.refl anchor) = 0
    exact loopClassZ_refl anchor
  exact hl.trans hc


end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG19
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG19.actualMeridianClass_loop
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG19.actualLongitudeClass_loop
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG19.actual_tube_longitude_positive
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG19.actual_tube_meridian_zero
