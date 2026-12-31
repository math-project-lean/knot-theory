import KnotHolonomy.Handoff20261011.ActualTargetBirthConsumer
import KnotHolonomy.Handoff20261011.BirthTargetRepresentationSmooth
import KnotHolonomy.Handoff20261011.BirthTargetCircleLift

/-!
# The full physical representation and longitude on the literal target

The same target, canonical basepoint, path family, positive presentation and
meridian are retained. The actual group comparison keeps the meridian flip J.
The new representation agrees with the previous actual birth family on their
intersection. A genuine whole-interval smooth longitude angle is produced by
the actual exponential covering. This does not yet construct a whole-interval
native normalized connection on the one P/D baseline or the CS/grade lift.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2000000
open Set Filter Topology
open scoped Manifold ContDiff Matrix Matrix.Norms.Elementwise

namespace KnotHolonomy.Handoff20261011.ActualTargetBirthInputs

open KnotHolonomy.Family
open KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development.FlatCorrespondence
open KnotHolonomy.Dots.Development.ReferenceConnection
open KnotHolonomy.Dots.Development.SingularAnalysis.CompatibleCover
open TargetConvention

/-- The actual target group carries the literal full signed family. -/
def targetFullRepresentation (m : ℕ) (hm : 2 ≤ m) (t : fullBirthParameterOpen m hm) :
    FundamentalGroup (Complement (targetRepresentative m)) (targetBasepoint m) →* SU2 :=
  (fullBirthRepresentation m hm t).comp (targetPresentation m hm).toMonoidHom

theorem targetFullRepresentation_word_contMDiff (m : ℕ) (hm : 2 ≤ m)
    (γ : FundamentalGroup (Complement (targetRepresentative m)) (targetBasepoint m)) :
    ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, Matrix2) ∞
      (fun t : fullBirthParameterOpen m hm => (targetFullRepresentation m hm t γ : Matrix2)) :=
  fullBirthRepresentation_word_contMDiff m hm (targetPresentation m hm γ)

/-- The whole group comparison retains J literally. -/
theorem targetFullRepresentation_comp_actualGroupEquiv (m : ℕ) (hm : 2 ≤ m)
    (t : fullBirthParameterOpen m hm) :
    (targetFullRepresentation m hm t).comp
      (TargetActualMeridian.canonicalActualTargetGroupEquiv m hm).toMonoidHom =
      (fullBirthRepresentation m hm t).comp
        ((presentedMeridianFlip m).toMonoidHom.comp
          (DoubleTwistPresentationComparison.positiveComplementPi1EquivCPresentation m).toMonoidHom) := by
  apply MonoidHom.ext
  intro γ
  change fullBirthRepresentation m hm t
    (targetPresentation m hm (TargetActualMeridian.canonicalActualTargetGroupEquiv m hm γ)) = _
  rw [targetPresentation_actualGroupEquiv_apply]
  rfl

/-- Equality with the previous target family is proved only on the genuine
intersection of the old and new domains. -/
theorem targetFullRepresentation_eq_birth (m : ℕ) (hm : 2 ≤ m) {u : ℝ}
    (hfull : u ∈ fullBirthParameterOpen m hm) (hlocal : u ∈ birthParameterOpen m hm) :
    targetFullRepresentation m hm ⟨u, hfull⟩ = targetBirthRepresentation m hm ⟨u, hlocal⟩ := by
  change (fullBirthRepresentation m hm ⟨u, hfull⟩).comp _ =
    (birthRepresentationCurve m hm u).comp _
  rw [birthRepresentationCurve_of_mem m hm hlocal,
    fullBirthRepresentation_eq_local m hm hfull hlocal]

/-- The original actual positive normal meridian is unchanged. -/
theorem targetFullRepresentation_basedRadialMeridian (m : ℕ) (hm : 2 ≤ m)
    (t : fullBirthParameterOpen m hm) :
    targetFullRepresentation m hm t
      (basedRadialMeridian (targetRepresentative m) (targetBasepoint m)
        (collarBaseRadius (targetRepresentative m))
        (collarBaseRadius_pos (targetRepresentative m))
        (collarBaseRadius_lt_tube (targetRepresentative m)) 1
        (collarRadialWhisker (targetRepresentative m) (targetBasepoint m) (targetReferencePaths m))) =
      SU2Characters.meridian (birthPhaseAngle m t.val) := by
  change fullBirthRepresentation m hm t (targetPresentation m hm _) = _
  rw [targetCollarMeridian m hm]
  simp only [CPresentation.meridian, fullBirthRepresentation_generator, birthGenerators_a]
  rfl

theorem targetFullMeridian_noncentral (m : ℕ) (hm : 2 ≤ m)
    (t : fullBirthParameterOpen m hm) : Real.sin (birthPhaseAngle m t.val) ≠ 0 := by
  have hθ := (fullBirthParameter_bounds m hm t.property).2.2.1
  have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (0 : ℝ) < m := by linarith
  have hrecip : 1 / (m : ℝ) ≤ 1 / 2 := by
    apply (div_le_iff₀ hm0).mpr
    linarith
  exact (SU2Characters.sin_pos hθ.1 (by linarith [hθ.2, Real.one_le_pi_div_two])).ne'

theorem targetFullRepresentation_peripheralMeridian (m : ℕ) (hm : 2 ≤ m)
    (t : fullBirthParameterOpen m hm) :
    targetFullRepresentation m hm t
      (radialPeripheralHom (targetRepresentative m) (targetBasepoint m)
        (collarBaseRadius (targetRepresentative m))
        (collarBaseRadius_pos (targetRepresentative m))
        (collarBaseRadius_lt_tube (targetRepresentative m))
        (collarRadialWhisker (targetRepresentative m) (targetBasepoint m) (targetReferencePaths m))
        peripheralMeridianTorusClass) = SU2Characters.meridian (birthPhaseAngle m t.val) := by
  rw [radialPeripheralHom_meridian]
  exact targetFullRepresentation_basedRadialMeridian m hm t

/-- The actual geometric longitude's native Circle phase on the whole interval. -/
def targetFullLongitudePhase (m : ℕ) (hm : 2 ≤ m) : fullBirthParameterOpen m hm → Circle :=
  radialLongitudePhase (targetRepresentative m) (targetBasepoint m)
    (collarBaseRadius (targetRepresentative m))
    (collarBaseRadius_pos (targetRepresentative m))
    (collarBaseRadius_lt_tube (targetRepresentative m))
    (collarRadialWhisker (targetRepresentative m) (targetBasepoint m) (targetReferencePaths m))
    (targetFullRepresentation m hm) (fun t => birthPhaseAngle m t.val)
    (targetFullMeridian_noncentral m hm) (targetFullRepresentation_peripheralMeridian m hm)

theorem targetFullLongitudePhase_contMDiff (m : ℕ) (hm : 2 ≤ m) :
    ContMDiff 𝓘(ℝ, ℝ) (𝓡 1) ∞ (targetFullLongitudePhase m hm) :=
  radialLongitudePhase_contMDiff (targetRepresentative m) (targetBasepoint m)
    (collarBaseRadius (targetRepresentative m))
    (collarBaseRadius_pos (targetRepresentative m))
    (collarBaseRadius_lt_tube (targetRepresentative m))
    (collarRadialWhisker (targetRepresentative m) (targetBasepoint m) (targetReferencePaths m))
    𝓘(ℝ, ℝ) (targetFullRepresentation m hm) (fun t => birthPhaseAngle m t.val)
    (targetFullMeridian_noncentral m hm) (targetFullRepresentation_peripheralMeridian m hm)
    (targetFullRepresentation_word_contMDiff m hm)

theorem targetFullLongitudePhase_recovers (m : ℕ) (hm : 2 ≤ m)
    (t : fullBirthParameterOpen m hm) :
    circleDiagonal (targetFullLongitudePhase m hm t) =
      targetFullRepresentation m hm t
        (radialPeripheralHom (targetRepresentative m) (targetBasepoint m)
          (collarBaseRadius (targetRepresentative m))
          (collarBaseRadius_pos (targetRepresentative m))
          (collarBaseRadius_lt_tube (targetRepresentative m))
          (collarRadialWhisker (targetRepresentative m) (targetBasepoint m) (targetReferencePaths m))
          peripheralLongitudeTorusClass) :=
  radialLongitudePhase_recovers (targetRepresentative m) (targetBasepoint m)
    (collarBaseRadius (targetRepresentative m))
    (collarBaseRadius_pos (targetRepresentative m))
    (collarBaseRadius_lt_tube (targetRepresentative m))
    (collarRadialWhisker (targetRepresentative m) (targetBasepoint m) (targetReferencePaths m))
    (targetFullRepresentation m hm) (fun t => birthPhaseAngle m t.val)
    (targetFullMeridian_noncentral m hm) (targetFullRepresentation_peripheralMeridian m hm) t

/-- Produce one continuous real lift on the entire original target domain.
The exact initial phase is recorded; no CS or grading identification is made. -/
theorem exists_targetFullLongitude_smooth_lift (m : ℕ) (hm : 2 ≤ m) :
    ∃ α : fullBirthParameterOpen m hm → ℝ,
      ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ α ∧
      α ⟨0, zero_mem_fullBirthParameterOpen m hm⟩ =
        Complex.arg (targetFullLongitudePhase m hm ⟨0, zero_mem_fullBirthParameterOpen m hm⟩ : ℂ) ∧
      ∀ t, Circle.exp (α t) = targetFullLongitudePhase m hm t :=
  exists_fullBirthParameter_smoothCircleLift m hm (targetFullLongitudePhase m hm)
    (targetFullLongitudePhase_contMDiff m hm) _ (Circle.exp_arg _)

end KnotHolonomy.Handoff20261011.ActualTargetBirthInputs
