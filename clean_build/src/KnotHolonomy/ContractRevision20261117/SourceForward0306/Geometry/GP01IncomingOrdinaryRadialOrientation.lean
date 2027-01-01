import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GP01ActualIncomingRadialSmooth
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21EndNormalPositive
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Manifold
open scoped ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GP01
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.FullContracts20261013 Completion
open KnotHolonomy.ContractRevision20261110.SourceActualIncomingUnknotCollar001
open KnotHolonomy.ContractRevision20261029.ActualNegativeCollarDerivative
open KnotHolonomy.ContractRevision20261029.ActualCollarFrameVolume
open KnotHolonomy.ContractRevision20261110.SourceOriginalAxisAmbientOrientation
local notation "V4" => KnotHolonomy.Dots.SharedGeometry.E4
local instance : Fact (Module.finrank ℝ V4 = 3+1) := ⟨by simp [KnotHolonomy.Dots.SharedGeometry.E4]⟩

/-- The physical radial incoming cap map itself, including plane-divisor
points: for the original time-first parameter frame, its signed radial
factor is negative. This is not yet ambient-side orientation equality. -/
theorem actualIncomingOrdinary_radial_frame_negative (b : ℝ) (hb : 0 < b)
    (p : UnitS3 × incomingTimeOpen b) (v : Fin 3 → EuclideanSpace ℝ (Fin 3))
    (hv : 0 < physicalFourVolume (Fin.cons (p.1 : V4) (fun i => sphereAmbientTangent p.1 (v i)))) :
    physicalFourVolume (fun i => mvfderiv ambientEndModel
      (fun z : UnitS3 × incomingTimeOpen b => (incomingCollarHomeomorph b hb z).val)
      p (originalSphereTimeFrame v i)) < 0 := by
  let a : ℝ := -(2*b)⁻¹
  let r : ℝ := 1 + a*p.2.val
  have hclock (t : ℝ) : 1 + a*t = 1 - t/(2*b) := by
    dsimp [a]
    rw [div_eq_mul_inv]
    ring
  have hmap : (fun z : UnitS3 × incomingTimeOpen b => (incomingCollarHomeomorph b hb z).val) =
      actualSphereTimeRadial (incomingTimeOpen b) 1 a := by
    funext z
    rw [incomingCollarHomeomorph_value]
    change (1 - z.2.val/(2*b)) • (z.1 : V4) = (1+a*z.2.val) • (z.1 : V4)
    rw [hclock]
  have hframe : (fun i => mvfderiv ambientEndModel
      (actualSphereTimeRadial (incomingTimeOpen b) 1 a) p (originalSphereTimeFrame v i)) =
      Fin.cons (a • (p.1 : V4)) (fun i => r • sphereAmbientTangent p.1 (v i)) := by
    funext i
    rw [actualSphereTimeRadial_mvfderiv]
    refine Fin.cases ?_ (fun j => ?_) i <;> simp [originalSphereTimeFrame,r]
  have ha : a < 0 := neg_neg_of_pos (inv_pos.mpr (mul_pos (by norm_num) hb))
  have hr : 0 < r := by
    change 0 < 1+a*p.2.val
    rw [hclock]
    exact lt_trans (by norm_num) (incomingRadiusClock b hb p.2).property.1
  rw [hmap,hframe,physicalFourVolume_radial_spatial_smul]
  exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos ha (pow_pos hr 3)) hv

#print axioms actualIncomingOrdinary_radial_frame_negative
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GP01
