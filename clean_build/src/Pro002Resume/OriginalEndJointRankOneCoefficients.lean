import Pro002Resume.OriginalEndJointNativeDirections
import Pro002Resume.OriginalSmoothRankOneNativeHom
import Pro002Resume.OriginalEndColorSmoothRead
import Mathlib.Analysis.Calculus.ContDiff.WithLp

noncomputable section
open Set Function Bundle Manifold Filter MeasureTheory
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development
open KnotHolonomy.Dots.Development.SingularAnalysis
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open Pro002Resume.OriginalEndSmoothMap Pro002Resume.OriginalEndJointNativeDirections
open Pro002Resume.OriginalSmoothRankOneNativeHom Pro002Resume.OriginalEndColorSmoothRead
open scoped Topology Manifold ContDiff Matrix
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

namespace Pro002Resume.OriginalEndJointRankOneCoefficients

variable {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}

/-- The actual four end coefficients, jointly on boundary and positive time:
the original temporal evaluation and the three original smooth cone-frame
evaluations, read in the original end color. No endpoint equivalence is chosen. -/
def actualEndRankOneCoefficients (E : ASDSectors.FramedSU2Bundle disk G)
    (side : Bool) (nu : ℝ) (z₀ : Circle) (T : ASDAdjoint.CovariantTensor E 1)
    (p : KnotHolonomy.Family.KnotComplement.Complement
      (ASDGeometry.endKnot (K := K) side) × ↥Completion.PositiveTime) : SU2OneForm.RealForm :=
  WithLp.toLp 2 (fun i : Fin 4 =>
    AdjointModelIdentification.modelIdentification.val
      (originalActualAdjointEndCoefficient E side (actualEndMap G side p)
        (T (actualEndMap G side p) (fun _ =>
          ASDGeometry.endVector G side (p.1.val,p.2)
            (actual_boundary_cylinder_is_off_surface G side p)
            (actualBoundaryCylinderDirection side nu z₀ p i)))))

theorem actualEndRankOneCoefficients_apply (E : ASDSectors.FramedSU2Bundle disk G)
    (side : Bool) (nu : ℝ) (z₀ : Circle) (T : ASDAdjoint.CovariantTensor E 1)
    (p : KnotHolonomy.Family.KnotComplement.Complement
      (ASDGeometry.endKnot (K := K) side) × ↥Completion.PositiveTime) (i : Fin 4) :
    actualEndRankOneCoefficients E side nu z₀ T p i =
      AdjointModelIdentification.modelIdentification.val
        (originalActualAdjointEndCoefficient E side (actualEndMap G side p)
          (T (actualEndMap G side p) (fun _ =>
            ASDGeometry.endVector G side (p.1.val,p.2)
              (actual_boundary_cylinder_is_off_surface G side p)
              (actualBoundaryCylinderDirection side nu z₀ p i)))) := rfl

theorem actualEndRankOneCoefficients_literal (E : ASDSectors.FramedSU2Bundle disk G)
    (side : Bool) (nu : ℝ) (z₀ : Circle) (T : ASDAdjoint.CovariantTensor E 1)
    (p : KnotHolonomy.Family.KnotComplement.Complement
      (ASDGeometry.endKnot (K := K) side) × ↥Completion.PositiveTime) :
    let color := fun w : Model 3 × ℝ =>
      AdjointModelIdentification.modelIdentification.val
        (originalActualAdjointEndCoefficient E side (actualEndMap G side p)
          (T (actualEndMap G side p) (fun _ => ASDGeometry.endVector G side (p.1.val,p.2)
            (actual_boundary_cylinder_is_off_surface G side p) w)))
    let frame := SphereIntegration.patchedConeFrame (ASDGeometry.endKnot (K := K) side)
      nu z₀ p.1
    actualEndRankOneCoefficients E side nu z₀ T p =
      !₂[color (0,1),color (frame 0,0),color (frame 1,0),color (frame 2,0)] := by
  intro color frame
  ext i
  fin_cases i <;> rfl

/-- All four actual rank-one colors are jointly smooth. The only frame
regularity used is the existing original patched-cone frame theorem. -/
theorem original_rank_one_end_coefficients_are_jointly_smooth
    (E : ASDSectors.FramedSU2Bundle disk G) (J : ASDAdjoint.Geometry E)
    (side : Bool) {nu : ℝ} (hnu : nu ≠ 0) (z₀ : Circle) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    ∀ (T : ASDAdjoint.CovariantTensor E 1),
      CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T →
      ContMDiff Completion.ambientEndModel 𝓘(ℝ,SU2OneForm.RealForm) ∞
        (actualEndRankOneCoefficients E side nu z₀ T) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  intro T hT
  have hi (i : Fin 4) : ContMDiff Completion.ambientEndModel 𝓘(ℝ,SU2HilbertTrace.HilbertSU2) ∞
      (fun p => actualEndRankOneCoefficients E side nu z₀ T p i) := by
    have hnative := original_smooth_rank_one_evaluated_on_a_smooth_tangent_along_map
      ASDAdjoint.AdjointModel Completion.ambientEndModel T hT (actualEndMap G side)
      (actualEndMap_smooth G side)
      (fun p => ASDGeometry.endVector G side (p.1.val,p.2)
        (actual_boundary_cylinder_is_off_surface G side p)
        (actualBoundaryCylinderDirection side nu z₀ p i))
      (actual_end_directions_are_jointly_native_smooth G side hnu z₀ i)
    exact original_end_color_of_native_smooth_map Completion.ambientEndModel E J side
      (actualEndMap G side) _ hnative (actualEndMap_lies_in_original_end_framing E side)
  have hvec : ContMDiff Completion.ambientEndModel 𝓘(ℝ,Fin 4 → SU2HilbertTrace.HilbertSU2) ∞
      (fun p i => actualEndRankOneCoefficients E side nu z₀ T p i) :=
    contMDiff_pi_space.mpr hi
  have hto : ContDiff ℝ ∞ (@WithLp.toLp 2 (Fin 4 → SU2HilbertTrace.HilbertSU2)) :=
    PiLp.contDiff_toLp
  exact hto.contMDiff.comp hvec

/-- The same literal joint coefficient has its original Borel measurability,
derived from native smoothness rather than supplied as a frame hypothesis. -/
theorem original_rank_one_end_coefficients_are_jointly_measurable
    (E : ASDSectors.FramedSU2Bundle disk G) (J : ASDAdjoint.Geometry E)
    (side : Bool) {nu : ℝ} (hnu : nu ≠ 0) (z₀ : Circle) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    ∀ (T : ASDAdjoint.CovariantTensor E 1),
      CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T →
      Measurable (actualEndRankOneCoefficients E side nu z₀ T) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  intro T hT
  exact (original_rank_one_end_coefficients_are_jointly_smooth E J side hnu z₀ T hT).continuous.measurable

/-- The actual coefficients on the original far-end time interval `(1,∞)`
are obtained by the literal time inclusion and remain jointly measurable. -/
theorem original_far_end_rank_one_coefficients_are_jointly_measurable
    (E : ASDSectors.FramedSU2Bundle disk G) (J : ASDAdjoint.Geometry E)
    (side : Bool) {nu : ℝ} (hnu : nu ≠ 0) (z₀ : Circle) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    let B := KnotHolonomy.Family.KnotComplement.Complement (ASDGeometry.endKnot (K := K) side)
    let Time := ↥(Set.Ioi (1 : ℝ))
    ∀ (T : ASDAdjoint.CovariantTensor E 1),
      CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T →
      Measurable (fun p : B × Time => actualEndRankOneCoefficients E side nu z₀ T
        (p.1,⟨p.2.val,lt_trans (show (0 : ℝ) < 1 by norm_num) p.2.property⟩)) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  intro B Time T hT
  have hc : Continuous (fun p : B × Time =>
      (p.1,(⟨p.2.val,lt_trans (show (0 : ℝ) < 1 by norm_num) p.2.property⟩ :
        ↥Completion.PositiveTime))) :=
    continuous_fst.prodMk ((continuous_subtype_val.comp continuous_snd).subtype_mk _)
  exact (original_rank_one_end_coefficients_are_jointly_measurable E J side hnu z₀ T hT).comp
    hc.measurable

end Pro002Resume.OriginalEndJointRankOneCoefficients
