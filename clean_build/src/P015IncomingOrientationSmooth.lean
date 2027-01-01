import P015IncomingBoundaryOrientation

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
open Set Function Filter Topology Manifold Metric
open scoped Topology Manifold ContDiff

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG41

open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SphereIntegration (sphereAmbientTangent)
open GG41Original GG41Product GG41IncomingMeasure

local instance : Fact (Module.finrank ℝ E4 = 3+1) := ⟨by simp [E4]⟩

def incomingFixedAmbientParameter (i : IncomingChartIndex) (u : BoundaryCoord) : E4 :=
  ((incomingFixedBoundaryChart i).symm u).val

theorem incomingFixedAmbientParameter_smoothAt (i : IncomingChartIndex) (u : BoundaryCoord)
    (hu : u ∈ (incomingFixedBoundaryChart i).target) :
    ContDiffAt ℝ ∞ (incomingFixedAmbientParameter i) u := by
  have he : ContMDiff (𝓡 3) (𝓡 4) ∞ (fun y : UnitS3 => y.val) := contMDiff_coe_sphere
  exact (he.contMDiffAt.comp u (incomingFixedBoundaryChart_inverse_smoothAt i u hu)).contDiffAt

theorem incomingFixedAmbientParameter_derivative (i : IncomingChartIndex) (u v : BoundaryCoord)
    (hu : u ∈ (incomingFixedBoundaryChart i).target) :
    fderiv ℝ (incomingFixedAmbientParameter i) u v =
      sphereAmbientTangent ((incomingFixedBoundaryChart i).symm u)
        (incomingFixedBoundaryTangent i u v) := by
  have he : ContMDiff (𝓡 3) (𝓡 4) ∞ (fun y : UnitS3 => y.val) := contMDiff_coe_sphere
  have hc := mfderiv_comp_apply u (he.contMDiffAt.mdifferentiableAt (by simp))
    ((incomingFixedBoundaryChart_inverse_smoothAt i u hu).mdifferentiableAt (by simp)) v
  change mfderiv (modelWithCornersSelf ℝ BoundaryCoord) (𝓡 4)
      (incomingFixedAmbientParameter i) u v =
    sphereAmbientTangent ((incomingFixedBoundaryChart i).symm u)
      (incomingFixedBoundaryTangent i u v) at hc
  rw [mfderiv_eq_fderiv] at hc
  exact hc

theorem incomingFixedOrientationCoefficient_ambient (i : IncomingChartIndex) (u : BoundaryCoord)
    (hu : u ∈ (incomingFixedBoundaryChart i).target) :
    incomingFixedOrientationCoefficient i u =
      physicalFourVolume (Fin.cons (incomingFixedAmbientParameter i u)
        (fun j => fderiv ℝ (incomingFixedAmbientParameter i) u ((Pi.basisFun ℝ (Fin 3)) j))) := by
  rw [incomingFixedOrientationCoefficient_eq,incomingBoundaryOrientation_apply]
  congr 1
  funext k
  refine Fin.cases rfl (fun j => ?_) k
  exact (incomingFixedAmbientParameter_derivative i u _ hu).symm

/-- The actual coordinate coefficient is smooth and nowhere zero on every fixed native chart. -/
theorem incomingFixedOrientationCoefficient_smoothAt (i : IncomingChartIndex) (u : BoundaryCoord)
    (hu : u ∈ (incomingFixedBoundaryChart i).target) :
    ContDiffAt ℝ ∞ (incomingFixedOrientationCoefficient i) u := by
  have hf := incomingFixedAmbientParameter_smoothAt i u hu
  have hd := hf.fderiv_right (m := ∞) (by simp)
  have hframe : ContDiffAt ℝ ∞ (fun w => (Fin.cons (incomingFixedAmbientParameter i w)
      (fun j => fderiv ℝ (incomingFixedAmbientParameter i) w ((Pi.basisFun ℝ (Fin 3)) j)) :
        Fin 4 → E4)) u := by
    apply contDiffAt_pi.mpr
    intro k
    refine Fin.cases hf (fun j => ?_) k
    exact hd.clm_apply contDiffAt_const
  have hvolume := physicalFourVolume.toContinuousMultilinearMap.contDiff.contDiffAt.comp u hframe
  apply hvolume.congr_of_eventuallyEq
  filter_upwards [(incomingFixedBoundaryChart i).open_target.mem_nhds hu] with w hw
  exact incomingFixedOrientationCoefficient_ambient i w hw

/-- Calibration is locally constant because the exact smooth coefficient never vanishes. -/
theorem incomingFixedOrientationSign_locally_constant (i : IncomingChartIndex) (u : BoundaryCoord)
    (hu : u ∈ (incomingFixedBoundaryChart i).target) :
    ∀ᶠ w in 𝓝 u, incomingFixedOrientationSign i w = incomingFixedOrientationSign i u := by
  have hc := (incomingFixedOrientationCoefficient_smoothAt i u hu).continuousAt
  have hn := incomingFixedOrientationCoefficient_ne_zero i u hu
  by_cases hp : 0 < incomingFixedOrientationCoefficient i u
  · have he : ∀ᶠ w in 𝓝 u, 0 < incomingFixedOrientationCoefficient i w :=
      hc.preimage_mem_nhds (isOpen_Ioi.mem_nhds hp)
    filter_upwards [he] with w hw
    simp only [incomingFixedOrientationSign,if_pos hw,if_pos hp]
  · have hm : incomingFixedOrientationCoefficient i u < 0 := lt_of_le_of_ne (le_of_not_gt hp) hn
    have he : ∀ᶠ w in 𝓝 u, incomingFixedOrientationCoefficient i w < 0 :=
      hc.preimage_mem_nhds (isOpen_Iio.mem_nhds hm)
    filter_upwards [he] with w hw
    simp only [incomingFixedOrientationSign,if_neg (not_lt_of_gt hw),if_neg hp]

#print axioms incomingFixedOrientationCoefficient_smoothAt
#print axioms incomingFixedOrientationSign_locally_constant

end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG41
