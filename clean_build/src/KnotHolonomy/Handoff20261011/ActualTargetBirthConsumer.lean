import KnotHolonomy.Handoff20261011.ActualTargetBirthInputs
import KnotHolonomy.Handoff20261011.BirthAbelianHolonomy

/-!
# One actual target baseline with its native periods and complete longitude form

Only `m` and `2 ≤ m` are inputs.  The integer-period realization is chosen once
on the literal target complement with the canonical path family.  Its
`toBaseline` is used for both the real-residue abelian reference and the signed
birth family.  Full reference holonomy is derived from the retained additive
periods and based normalization gauge.  No period from a second chosen
baseline is substituted, and no equality with the old source baseline is
asserted.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open scoped Manifold ContDiff Matrix Matrix.Norms.Elementwise
open Set Topology Manifold Bundle

namespace KnotHolonomy.Handoff20261011.ActualTargetBirthInputs

open KnotHolonomy.Family
open KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Family.KnotExteriorPeripheralLoops
open KnotHolonomy.Family.KnotTubeMap
open KnotHolonomy.Analysis.SU2AngularConnection
open KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development.ManifoldConnections
open KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.Dots.Development.RepresentationDeformation
open KnotHolonomy.Dots.Development.SingularAnalysis
open KnotHolonomy.Dots.Development.ReferenceConnection
open KnotHolonomy.Dots.Development.FlatCorrespondence
open TargetConvention
attribute [local instance] LieRing.ofAssociativeRing nativeSU2Module

/-- The native additive-period construction has no remaining geometric input
for the literal target, after the proved canonical collar meridian. -/
theorem targetPeriodBaseline_nonempty (m : ℕ) (hm : 2 ≤ m) :
    Nonempty (BirthAbelianPeriodBaseline (targetRepresentative m) (targetBasepoint m)
      (targetReferencePaths m) m hm (targetPresentation m hm)) :=
  exists_birthAbelianPeriodBaseline (targetRepresentative m) (targetBasepoint m)
    (targetReferencePaths m) m hm (targetPresentation m hm) (targetCollarMeridian m hm)

/-- Choose this richer actual period baseline once.  All subsequent definitions
in this module consume this same choice. -/
def targetPeriodBaseline (m : ℕ) (hm : 2 ≤ m) :
    BirthAbelianPeriodBaseline (targetRepresentative m) (targetBasepoint m)
      (targetReferencePaths m) m hm (targetPresentation m hm) :=
  Classical.choice (targetPeriodBaseline_nonempty m hm)

/-- The permanent baseline is the normalization of the one retained native
closed form; it is not a second existential choice. -/
def targetBaseline (m : ℕ) (hm : 2 ≤ m) :
    BirthAbelianBaseline (targetRepresentative m) (targetBasepoint m)
      m hm (targetPresentation m hm) :=
  (targetPeriodBaseline m hm).toBaseline

/-- The actual normalized physical matrix form is the one constructed from P. -/
theorem targetBaseline_form (m : ℕ) (hm : 2 ≤ m) :
    (targetBaseline m hm).form =
      globalCollarConnection (targetRepresentative m) (targetBasepoint m)
        (targetPeriodBaseline m hm).closedForm (birthReferenceFrequency m) := rfl

/-- The entire longitude covector remains the actual one belonging to P. -/
theorem targetBaseline_beta (m : ℕ) (hm : 2 ≤ m) :
    (targetBaseline m hm).beta =
      collarLongitudinalForm (targetRepresentative m) (targetPeriodBaseline m hm).closedForm.val := rfl

/-- The exact native integer periods are outputs of the actual construction. -/
theorem targetPeriodBaseline_periods (m : ℕ) (hm : 2 ≤ m) :
    zeroOriginalClosedFormCocycle (targetRepresentative m) (targetBasepoint m)
      (targetReferencePaths m) (targetPeriodBaseline m hm).closedForm =
      integerDiagonalPeriodCocycle
        (birthAbelianIntegerCharacter (targetRepresentative m) (targetBasepoint m)
          m (targetPresentation m hm))
        (-(birthReferenceFrequency m * (2 * Real.pi))) :=
  (targetPeriodBaseline m hm).periods

/-- The real-residue reference in the unchanged physical matrix-form carrier. -/
def targetReferenceForm (m : ℕ) (hm : 2 ≤ m) (omega : ℝ) :
    TangentMatrixForm (𝓡 3) (M := Complement (targetRepresentative m)) :=
  flatAbelianReference (targetRepresentative m) (targetBaseline m hm).form
    (birthReferenceFrequency m) omega

/-- Scale the complete longitude form belonging to the same retained baseline. -/
def targetReferenceBeta (m : ℕ) (hm : 2 ≤ m) (omega : ℝ) :
    (s : Circle) → TangentSpace (𝓡 1) s →L[ℝ] ℝ :=
  flatAbelianReferenceBeta (targetBaseline m hm).beta (birthReferenceFrequency m) omega

theorem targetReferenceForm_mem_su2 (m : ℕ) (hm : 2 ≤ m) (omega : ℝ)
    (x : Complement (targetRepresentative m)) (v : TangentSpace (𝓡 3) x) :
    targetReferenceForm m hm omega x v ∈ su2 :=
  flatAbelianReference_mem_su2 (targetRepresentative m) (targetBaseline m hm).form
    (targetBaseline m hm).mem_su2 _ _ x v

theorem targetReferenceForm_contMDiff (m : ℕ) (hm : 2 ≤ m) (omega : ℝ) :
    ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
      (fun z : TangentBundle (𝓡 3) (Complement (targetRepresentative m)) =>
        targetReferenceForm m hm omega z.proj z.2) :=
  flatAbelianReference_contMDiff (targetRepresentative m) (targetBaseline m hm).form
    (targetBaseline m hm).smooth _ _

theorem targetReferenceForm_flat (m : ℕ) (hm : 2 ≤ m) (omega : ℝ)
    (x : Complement (targetRepresentative m)) :
    complementCurvature (targetRepresentative m) (targetReferenceForm m hm omega) x = 0 :=
  (targetBaseline m hm).reference_flat omega x

/-- Joint regularity uses the real residue itself, with no phase continuation. -/
theorem targetReferenceForm_joint_contMDiff (m : ℕ) (hm : 2 ≤ m) :
    ContMDiff ((𝓡 3).tangent.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, Matrix2) ∞
      (fun z : TangentBundle (𝓡 3) (Complement (targetRepresentative m)) × ℝ =>
        targetReferenceForm m hm z.2 z.1.proj z.1.2) :=
  flatAbelianReference_joint_contMDiff (targetRepresentative m) (targetBaseline m hm).form
    (targetBaseline m hm).smooth (birthReferenceFrequency m)

theorem targetReferenceBeta_joint_contMDiff (m : ℕ) (hm : 2 ≤ m) :
    ContMDiff ((𝓡 1).tangent.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞
      (fun z : TangentBundle (𝓡 1) Circle × ℝ =>
        targetReferenceBeta m hm z.2 z.1.proj z.1.2) :=
  flatAbelianReferenceBeta_joint_contMDiff (targetBaseline m hm).beta
    (targetBaseline m hm).beta_smooth (birthReferenceFrequency m)

/-- Literal form identity at the positive anchor. -/
theorem targetReferenceForm_birth (m : ℕ) (hm : 2 ≤ m) :
    targetReferenceForm m hm (birthReferenceFrequency m) = (targetBaseline m hm).form :=
  (targetBaseline m hm).reference_birth

/-- Literal identity of the complete beta at the same anchor. -/
theorem targetReferenceBeta_birth (m : ℕ) (hm : 2 ≤ m) :
    targetReferenceBeta m hm (birthReferenceFrequency m) = (targetBaseline m hm).beta :=
  flatAbelianReferenceBeta_birth (targetBaseline m hm).beta _
    (birthReferenceFrequency_pos m hm).ne'

/-- Full holonomy at every real residue follows from the actual retained
integer cocycle and its actual based normalization gauge. -/
theorem targetReferenceForm_holonomy (m : ℕ) (hm : 2 ≤ m) (omega : ℝ) :
    complementFlatHolonomy (targetRepresentative m) (targetReferenceForm m hm omega)
      (targetReferenceForm_mem_su2 m hm omega)
      (targetReferenceForm_contMDiff m hm omega)
      (targetReferenceForm_flat m hm omega) (targetBasepoint m) =
      (birthAbelianRepresentation m (omega * (2 * Real.pi))).comp
        (targetPresentation m hm).toMonoidHom :=
  (targetPeriodBaseline m hm).reference_holonomy omega

/-- The source collar equality retains the full beta and the original angular sign. -/
theorem targetReferenceForm_smaller_collar (m : ℕ) (hm : 2 ≤ m) (omega : ℝ)
    (x : collarSourceOpen (innerRadius (targetRepresentative m)))
    (hx : ‖x.val.2‖ < collarExtensionInnerRadius (targetRepresentative m))
    (v : TangentSpace sourceModel x) :
    manifoldPullback sourceModel (𝓡 3) (targetReferenceForm m hm omega)
      (collarTubeMap (targetRepresentative m)) x v =
      manifoldPullback sourceModel sourceModel (sourceReferenceForm (targetRepresentative m) omega)
        (fun y : collarSourceOpen (innerRadius (targetRepresentative m)) => y.val) x v +
      targetReferenceBeta m hm omega (collarClock (innerRadius (targetRepresentative m)) x)
        (mfderiv sourceModel (𝓡 1) (collarClock (innerRadius (targetRepresentative m))) x v) • H :=
  (targetBaseline m hm).reference_smaller_collar omega x hx v

/-- The actual full signed representation on the literal target group. -/
def targetBirthRepresentation (m : ℕ) (hm : 2 ≤ m) (t : birthParameterOpen m hm) :
    FundamentalGroup (Complement (targetRepresentative m)) (targetBasepoint m) →* SU2 :=
  birthComplementRepresentation (targetRepresentative m) (targetBasepoint m)
    m hm (targetPresentation m hm) t

/-- The source comparison is R_T composed with F equals rho_birth composed
with J composed with P_A, including the meridian inversion. -/
theorem targetBirthRepresentation_comp_actualGroupEquiv (m : ℕ) (hm : 2 ≤ m)
    (t : birthParameterOpen m hm) :
    (targetBirthRepresentation m hm t).comp
      (TargetActualMeridian.canonicalActualTargetGroupEquiv m hm).toMonoidHom =
      (birthIntervalRepresentation m hm t).comp
        ((presentedMeridianFlip m).toMonoidHom.comp
          (DoubleTwistPresentationComparison.positiveComplementPi1EquivCPresentation m).toMonoidHom) := by
  change ((birthIntervalRepresentation m hm t).comp
    (targetPresentation m hm).toMonoidHom).comp
      (TargetActualMeridian.canonicalActualTargetGroupEquiv m hm).toMonoidHom = _
  rw [MonoidHom.comp_assoc, targetPresentation_comp_actualGroupEquiv]

/-- Positive parameters use the proved physical phase branch; this assertion
is deliberately restricted to t > 0 within the genuine signed interval. -/
theorem targetBirthRepresentation_eq_positiveCanonical (m : ℕ) (hm : 2 ≤ m)
    (t : birthParameterOpen m hm) (ht : 0 < t.val) :
    targetBirthRepresentation m hm t =
      (SU2SmoothCharacterFamily.representation m hm
        ⟨birthPhaseAngle m t.val, birthPositive_chamber m hm t.property ht⟩).comp
        (targetPresentation m hm).toMonoidHom := by
  change (birthRepresentationCurve m hm t.val).comp (targetPresentation m hm).toMonoidHom = _
  rw [birthRepresentationCurve_eq_smoothCanonical m hm t.property ht]

/-- The actual native signed family starts from the permanent D=P.toBaseline. -/
def targetOriginalForm (m : ℕ) (hm : 2 ≤ m) (t : birthParameterOpen m hm) :
    TangentMatrixForm (𝓡 3) (M := Complement (targetRepresentative m)) :=
  birthBasedOriginalForm (targetRepresentative m) (targetBasepoint m)
    (targetReferencePaths m) m hm (targetPresentation m hm) (targetBaseline m hm).form
    (targetBaseline m hm).mem_su2 (targetBaseline m hm).smooth (targetBaseline m hm).flat t

theorem targetOriginalForm_mem_su2 (m : ℕ) (hm : 2 ≤ m) (t : birthParameterOpen m hm)
    (x : Complement (targetRepresentative m)) (v : TangentSpace (𝓡 3) x) :
    targetOriginalForm m hm t x v ∈ su2 :=
  complementBasedFamilyForm_su2 (targetRepresentative m) (targetBasepoint m)
    (targetReferencePaths m) (birthParameterOpen m hm) (convex_Ioo _ _)
    (zero_mem_birthParameterInterval m hm)
    (birthComplementRepresentation (targetRepresentative m) (targetBasepoint m)
      m hm (targetPresentation m hm))
    (birthComplementRepresentation_word_contMDiff (targetRepresentative m) (targetBasepoint m)
      m hm (targetPresentation m hm))
    (targetBaseline m hm).form (targetBaseline m hm).mem_su2
    (targetBaseline m hm).smooth (targetBaseline m hm).flat t x v

theorem targetOriginalForm_joint_contMDiff (m : ℕ) (hm : 2 ≤ m) :
    ContMDiff ((𝓡 3).tangent.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, Matrix2) ∞
      (fun z : TangentBundle (𝓡 3) (Complement (targetRepresentative m)) × birthParameterOpen m hm =>
        targetOriginalForm m hm z.2 z.1.proj z.1.2) :=
  complementBasedFamilyForm_joint_contMDiff (targetRepresentative m) (targetBasepoint m)
    (targetReferencePaths m) (birthParameterOpen m hm) (convex_Ioo _ _)
    (zero_mem_birthParameterInterval m hm)
    (birthComplementRepresentation (targetRepresentative m) (targetBasepoint m)
      m hm (targetPresentation m hm))
    (birthComplementRepresentation_word_contMDiff (targetRepresentative m) (targetBasepoint m)
      m hm (targetPresentation m hm))
    (targetBaseline m hm).form (targetBaseline m hm).mem_su2 (targetBaseline m hm).smooth
    (targetBaseline m hm).flat (targetBaseline m hm).holonomy

theorem targetOriginalForm_contMDiff (m : ℕ) (hm : 2 ≤ m) (t : birthParameterOpen m hm) :
    ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
      (fun z : TangentBundle (𝓡 3) (Complement (targetRepresentative m)) =>
        targetOriginalForm m hm t z.proj z.2) :=
  complementBasedFamilyForm_contMDiff (targetRepresentative m) (targetBasepoint m)
    (targetReferencePaths m) (birthParameterOpen m hm) (convex_Ioo _ _)
    (zero_mem_birthParameterInterval m hm)
    (birthComplementRepresentation (targetRepresentative m) (targetBasepoint m)
      m hm (targetPresentation m hm))
    (birthComplementRepresentation_word_contMDiff (targetRepresentative m) (targetBasepoint m)
      m hm (targetPresentation m hm))
    (targetBaseline m hm).form (targetBaseline m hm).mem_su2 (targetBaseline m hm).smooth
    (targetBaseline m hm).flat (targetBaseline m hm).holonomy t

theorem targetOriginalForm_flat (m : ℕ) (hm : 2 ≤ m) (t : birthParameterOpen m hm)
    (x : Complement (targetRepresentative m)) :
    complementCurvature (targetRepresentative m) (targetOriginalForm m hm t) x = 0 :=
  complementBasedFamilyForm_flat (targetRepresentative m) (targetBasepoint m)
    (targetReferencePaths m) (birthParameterOpen m hm) (convex_Ioo _ _)
    (zero_mem_birthParameterInterval m hm)
    (birthComplementRepresentation (targetRepresentative m) (targetBasepoint m)
      m hm (targetPresentation m hm))
    (birthComplementRepresentation_word_contMDiff (targetRepresentative m) (targetBasepoint m)
      m hm (targetPresentation m hm))
    (targetBaseline m hm).form (targetBaseline m hm).mem_su2 (targetBaseline m hm).smooth
    (targetBaseline m hm).flat (targetBaseline m hm).holonomy t x

/-- Every actual signed member has the full target-group holonomy. -/
theorem targetOriginalForm_holonomy (m : ℕ) (hm : 2 ≤ m) (t : birthParameterOpen m hm) :
    complementFlatHolonomy (targetRepresentative m) (targetOriginalForm m hm t)
      (targetOriginalForm_mem_su2 m hm t) (targetOriginalForm_contMDiff m hm t)
      (targetOriginalForm_flat m hm t) (targetBasepoint m) =
      targetBirthRepresentation m hm t :=
  complementBasedFamilyForm_holonomy (targetRepresentative m) (targetBasepoint m)
    (targetReferencePaths m) (birthParameterOpen m hm) (convex_Ioo _ _)
    (zero_mem_birthParameterInterval m hm)
    (birthComplementRepresentation (targetRepresentative m) (targetBasepoint m)
      m hm (targetPresentation m hm))
    (birthComplementRepresentation_word_contMDiff (targetRepresentative m) (targetBasepoint m)
      m hm (targetPresentation m hm))
    (targetBaseline m hm).form (targetBaseline m hm).mem_su2 (targetBaseline m hm).smooth
    (targetBaseline m hm).flat (targetBaseline m hm).holonomy t

/-- The birth member is the same literal native D.form. -/
theorem targetOriginalForm_birth (m : ℕ) (hm : 2 ≤ m) :
    targetOriginalForm m hm (birthParameterZero m hm) = (targetBaseline m hm).form :=
  (targetPeriodBaseline m hm).basedOriginalForm_initial

/-- The abelian reference and signed actual family share exactly one birth form. -/
theorem targetReferenceOriginal_birth (m : ℕ) (hm : 2 ≤ m) :
    targetReferenceForm m hm (birthReferenceFrequency m) =
      targetOriginalForm m hm (birthParameterZero m hm) :=
  (targetReferenceForm_birth m hm).trans (targetOriginalForm_birth m hm).symm

end KnotHolonomy.Handoff20261011.ActualTargetBirthInputs
