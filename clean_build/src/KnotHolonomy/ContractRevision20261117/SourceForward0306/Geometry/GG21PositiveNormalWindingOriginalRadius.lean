import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG20CapMeridianHomology
noncomputable section
open Set
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21PositiveNormalWinding
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open Geometry.GG18 Geometry.GG19 Geometry.GG20
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Family KnotTubularNeighborhood KnotTubeMap KnotBoundaryTorus
open DifferentialGeometry.Topology

def originalRadiusCoordinates (K : Representative) (anchor : Circle) (r : ℝ)
    (hr : 0<r) (hrK : r<tubeRadius K) : C(Circle,↑(puncturedDomain K)) where
  toFun z := ⟨(anchor,r • circleCoordinates z),by
    exact ⟨by simpa [norm_smul,Real.norm_eq_abs,abs_of_pos hr,circleCoordinates_norm]
      using hrK,positive_circle_vector_ne_zero r hr z⟩⟩
  continuous_toFun := (continuous_const.prodMk
    (circleCoordinates_contMDiff.continuous.const_smul r)).subtype_mk _

def originalRadiusOverlap (K : Representative) (anchor : Circle) (r : ℝ)
    (hr : 0<r) (hrK : r<tubeRadius K) : C(Circle,Overlap K) :=
  (⟨(overlapHomeomorph K).symm,(overlapHomeomorph K).symm.continuous⟩ : C(↑(puncturedDomain K),Overlap K)).comp (originalRadiusCoordinates K anchor r hr hrK)

def originalRadiusMeridian (K : Representative) (anchor : Circle) (r : ℝ)
    (hr : 0<r) (hrK : r<tubeRadius K) : C(Circle,ExteriorOpen K) :=
  (overlapToExterior K).comp (originalRadiusOverlap K anchor r hr hrK)

theorem originalRadiusMeridian_readback (K : Representative) (anchor : Circle) (r : ℝ)
    (hr : 0<r) (hrK : r<tubeRadius K) (z : Circle) :
    (originalRadiusMeridian K anchor r hr hrK z).val=
      tubeMap K (anchor,r • circleCoordinates z) := by
  change ((tubeHomeomorph K) _).val=_
  rw [tubeHomeomorph_apply]
  rfl

theorem originalRadiusOverlap_coordinates (K : Representative) (anchor : Circle) (r : ℝ)
    (hr : 0<r) (hrK : r<tubeRadius K) (z : Circle) :
    overlapCoordinates K (originalRadiusOverlap K anchor r hr hrK z)=
      (anchor,r • circleCoordinates z) := by
  have h := congrArg Subtype.val ((overlapHomeomorph K).apply_symm_apply
    (originalRadiusCoordinates K anchor r hr hrK z))
  exact h

theorem originalRadiusOverlap_projection (K : Representative) (anchor : Circle) (r : ℝ)
    (hr : 0<r) (hrK : r<tubeRadius K) :
    (overlapProjection K).comp (originalRadiusOverlap K anchor r hr hrK)=meridianCircle anchor := by
  apply ContinuousMap.ext
  intro z
  apply Prod.ext
  · change (overlapCoordinates K (originalRadiusOverlap K anchor r hr hrK z)).1=anchor
    rw [originalRadiusOverlap_coordinates]
  · change normalDirection (overlapCoordinates K (originalRadiusOverlap K anchor r hr hrK z)).2
      (overlapCoordinates_nonzero K (originalRadiusOverlap K anchor r hr hrK z))=z
    simp only [originalRadiusOverlap_coordinates]
    exact normalDirection_positive_circle r hr z

/-- Reuses the qualified SAME-tube radial contraction to its actual canonical
radius tubeRadius/2. Positivity/open-radius bounds were produced by GG18. -/
def originalRadiusRadialHomotopy (K : Representative) (anchor : Circle) (r : ℝ)
    (hr : 0<r) (hrK : r<tubeRadius K) :
    (originalRadiusOverlap K anchor r hr hrK).Homotopy
      ((torusInOverlap K).comp (meridianCircle anchor)) := by
  have h := (GG18Data.ofKnot K anchor).overlap_homotopy.compContinuousMap
    (originalRadiusOverlap K anchor r hr hrK)
  have he : ((torusInOverlap K).comp (overlapProjection K)).comp
      (originalRadiusOverlap K anchor r hr hrK)=
      (torusInOverlap K).comp (meridianCircle anchor) := by
    rw [ContinuousMap.comp_assoc,originalRadiusOverlap_projection]
  rw [he] at h
  exact h

theorem originalRadiusMeridian_homology_positive (K : Representative) (anchor : Circle) (r : ℝ)
    (hr : 0<r) (hrK : r<tubeRadius K) :
    integralSingularHomologyMap 1 (originalRadiusMeridian K anchor r hr hrK) positiveCircleClass=
      originalExteriorPositiveMeridianClass K anchor := by
  have h := actual_overlap_exterior_normalize K anchor (GG18Data.ofKnot K anchor)
    (integralSingularHomologyMap 1 (originalRadiusOverlap K anchor r hr hrK) positiveCircleClass)
  have hp := congrArg (fun L => L positiveCircleClass)
    (integralSingularHomologyMap_comp 1 (originalRadiusOverlap K anchor r hr hrK) (overlapProjection K))
  rw [originalRadiusOverlap_projection] at hp
  unfold originalRadiusMeridian
  rw [integralSingularHomologyMap_comp]
  exact h.trans (congrArg (torusExteriorMap K) hp.symm)
#print axioms originalRadiusMeridian_readback
#print axioms originalRadiusRadialHomotopy
#print axioms originalRadiusMeridian_homology_positive
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21PositiveNormalWinding
