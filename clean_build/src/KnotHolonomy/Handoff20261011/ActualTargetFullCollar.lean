import KnotHolonomy.Handoff20261011.ActualTargetFullConnection
import KnotHolonomy.Handoff20261011.BirthNormalizedJointRegularity

/-!
# The actual relative collar gauge on the entire target interval

The longitude angle is produced by the actual Circle covering on the full
convex interval. The original native connection starts at the one retained
P.toBaseline form. No local restriction is substituted for the terminal
target interval, and no longitudinal covector is discarded.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000
open scoped Manifold ContDiff Matrix Matrix.Norms.Elementwise
open Set Topology Manifold Bundle
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Family.KnotTubeMap
open KnotHolonomy.Dots.Development.ManifoldConnections
open KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.Dots.Development.FlatCorrespondence
open KnotHolonomy.Dots.Development.ReferenceConnection
open KnotHolonomy.Dots.Development.SingularAnalysis.CompatibleCover

namespace KnotHolonomy.Handoff20261011.ActualTargetBirthInputs
open TargetConvention

theorem targetFullPhase_contMDiff (m : ℕ) (hm : 2 ≤ m) :
    ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞
      (fun t : fullBirthParameterOpen m hm => birthPhaseAngle m t.val) := by
  intro t
  apply (contMDiffAt_subtype_iff (U := fullBirthParameterOpen m hm)
    (f := birthPhaseAngle m)).mpr
  exact (((fullBirthParameter_generatorData_contDiffOn m hm).fst t.val t.property).contDiffAt
    ((fullBirthParameterOpen m hm).isOpen.mem_nhds t.property)).contMDiffAt

/-- The whole native collar gauge, identity at birth, is produced from the
actual peripheral phases. The exact full baseline-relative equation is kept. -/
theorem exists_targetFull_relativeCollarGauge (m : ℕ) (hm : 2 ≤ m) :
    ∃ α : fullBirthParameterOpen m hm → ℝ,
    ∃ g : collarSourceOpen (innerRadius (targetRepresentative m)) × fullBirthParameterOpen m hm → SU2,
      ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ α ∧
      (∀ t, Circle.exp (α t) = targetFullLongitudePhase m hm t) ∧
      ContMDiff (sourceModel.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, Matrix2) ∞ (fun z => (g z : Matrix2)) ∧
      (∀ x, g (x, ⟨0, zero_mem_fullBirthParameterOpen m hm⟩) = 1) ∧
      ∀ (t : fullBirthParameterOpen m hm)
        (x : collarSourceOpen (innerRadius (targetRepresentative m))) (v : TangentSpace sourceModel x),
        manifoldGaugeTransform sourceModel
          (manifoldPullback sourceModel (𝓡 3) (targetFullOriginalForm m hm t)
            (collarTubeMap (targetRepresentative m))) (fun y => g (y, t)) x v =
          manifoldPullback sourceModel (𝓡 3) (targetBaseline m hm).form
            (collarTubeMap (targetRepresentative m)) x v -
          collarPhaseDifferenceCovector (innerRadius (targetRepresentative m))
            (⟨0, zero_mem_fullBirthParameterOpen m hm⟩ : fullBirthParameterOpen m hm)
            (fun t : fullBirthParameterOpen m hm => birthPhaseAngle m t.val) α t x v • H := by
  let K := targetRepresentative m
  let b := targetBasepoint m
  let p := targetReferencePaths m
  let D := targetBaseline m hm
  let S := fullBirthParameterOpen m hm
  have hS : Convex ℝ (S : Set ℝ) := convex_Ioo _ _
  have h0 : (0 : ℝ) ∈ S := zero_mem_fullBirthParameterOpen m hm
  let t0 : S := ⟨0, h0⟩
  let ρ := targetFullRepresentation m hm
  let θ : S → ℝ := fun t => birthPhaseAngle m t.val
  let η := p (collarComplementCover K 0)
  have hhol0 : complementFlatHolonomy K D.form D.mem_su2 D.smooth D.flat b = ρ t0 :=
    baseline_fullRepresentation_holonomy_initial K b m hm (targetPresentation m hm) D
  obtain ⟨α, hα, hα0, hαproj⟩ := exists_targetFullLongitude_smooth_lift m hm
  have hθv : ∀ t : S, ρ t
      (basedRadialMeridian K b (collarBaseRadius K) (collarBaseRadius_pos K)
        (collarBaseRadius_lt_tube K) 1 (η.cast rfl (collarRadialBase_eq K))) =
        Family.SU2Characters.meridian (θ t) :=
    targetFullRepresentation_basedRadialMeridian m hm
  have hαv : ∀ t : S, ρ t
      (radialPeripheralHom K b (collarBaseRadius K) (collarBaseRadius_pos K)
        (collarBaseRadius_lt_tube K) (η.cast rfl (collarRadialBase_eq K)) peripheralLongitudeTorusClass) =
        Family.SU2Characters.meridian (α t) := by
    intro t
    calc
      _ = circleDiagonal (targetFullLongitudePhase m hm t) :=
        (targetFullLongitudePhase_recovers m hm t).symm
      _ = circleDiagonal (Circle.exp (α t)) := congrArg circleDiagonal (hαproj t).symm
      _ = _ := circleDiagonal_exp (α t)
  let g := complementFamilyRelativeCollarGauge K b p S hS h0 ρ
    (targetFullRepresentation_word_contMDiff m hm) D.form D.mem_su2 D.smooth D.flat hhol0
    η (fun t : S => t) t0 θ α
  refine ⟨α, g, hα, hαproj, ?_, ?_, ?_⟩
  · exact complementFamilyRelativeCollarGauge_contMDiff K b p S hS h0 ρ
      (targetFullRepresentation_word_contMDiff m hm) D.form D.mem_su2 D.smooth D.flat hhol0
      η 𝓘(ℝ, ℝ) (fun t : S => t) t0 θ α hθv hαv contMDiff_id
      (targetFullPhase_contMDiff m hm) hα
  · intro x
    exact complementFamilyRelativeCollarGauge_initial K b p S hS h0 ρ
      (targetFullRepresentation_word_contMDiff m hm) D.form D.mem_su2 D.smooth D.flat hhol0
      η (fun t : S => t) t0 θ α x
  · intro t x v
    exact complementFamilyRelativeCollarGauge_transform K b p S hS h0 ρ
      (targetFullRepresentation_word_contMDiff m hm) D.form D.mem_su2 D.smooth D.flat hhol0
      η 𝓘(ℝ, ℝ) (fun t : S => t) t0 rfl θ α hθv hαv contMDiff_id
      (targetFullPhase_contMDiff m hm) hα
      (BirthAbelianBaseline.form_commutes_H K b m hm (targetPresentation m hm) D) t x v

end KnotHolonomy.Handoff20261011.ActualTargetBirthInputs
