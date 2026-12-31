import KnotHolonomy.Handoff20261011.ActualTargetBirthAbelianChamber
import KnotHolonomy.Handoff20261011.BirthMeridionalDeRham

/-!
# The original smooth native quotient for the one actual target baseline

The period baseline P and D=P.toBaseline are unchanged.  The source of every
comparison below is the literal original closed/exact quotient of D.form or
its actual real-residue reference form.  The two-dimensional birth space and
vanishing on the entire original abelian chamber are outputs of the proved
native comparison and the same positive radial meridian.  This is a smooth
de Rham statement, without a singular L², minimal/maximal domain, or Hessian
kernel identification.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
open scoped Manifold ContDiff Matrix Matrix.Norms.Elementwise
open Set Topology Filter Manifold Bundle

namespace KnotHolonomy.Handoff20261011.ActualTargetBirthInputs

open KnotHolonomy.Family
open KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development.BoundaryTransport
open KnotHolonomy.Dots.Development.ManifoldConnections
open KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.Dots.Development.RepresentationDeformation
open KnotHolonomy.Dots.Development.ReferenceConnection
open KnotHolonomy.Dots.Development.FlatCorrespondence
open BirthMeridionalCohomology BirthMeridionalRestriction BirthMeridionalDeRham
open TargetConvention
attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology
attribute [local instance] LieRing.ofAssociativeRing nativeSU2Module
attribute [local instance] coreFiber_topologicalAddGroup coreFiber_continuousSMul

local instance targetOriginalMeridional_locallyPathConnected (m : ℕ) :
    LocallyPathConnectedSpace (Complement (targetRepresentative m)) :=
  complement_locallyPathConnected (targetRepresentative m)

/-- The actual meridian restriction kernel inside the unchanged original
native smooth closed/exact quotient of the permanent D.form. -/
abbrev targetBaselineNativeMeridionalDeRham (m : ℕ) (hm : 2 ≤ m) :
    Submodule ℝ (ComplementOriginalNativeDeRhamH1 (targetRepresentative m)
      (targetBaseline m hm).form (targetBaseline m hm).mem_su2
      (targetBaseline m hm).smooth) :=
  originalNativeMeridionalDeRham (targetRepresentative m)
    (targetBaseline m hm).form (targetBaseline m hm).mem_su2
    (targetBaseline m hm).smooth (targetBaseline m hm).flat
    (targetBasepoint m) (targetReferencePaths m) (targetBasedMeridian m)

/-- The two real birth directions are represented in this exact original
smooth quotient via its proved native equivalence. -/
def targetBaselineNativeMeridionalDeRhamEquivComplex (m : ℕ) (hm : 2 ≤ m) :
    targetBaselineNativeMeridionalDeRham m hm ≃ₗ[ℝ] ℂ :=
  (originalNativeMeridionalDeRhamEquiv (targetRepresentative m)
    (targetBaseline m hm).form (targetBaseline m hm).mem_su2
    (targetBaseline m hm).smooth (targetBaseline m hm).flat
    (targetBasepoint m) (targetReferencePaths m) (targetBasedMeridian m)).trans
      (targetBaselineMeridionalH1EquivComplex m hm)

theorem target_baseline_nativeMeridionalDeRham_finiteDimensional (m : ℕ) (hm : 2 ≤ m) :
    FiniteDimensional ℝ (targetBaselineNativeMeridionalDeRham m hm) :=
  FiniteDimensional.of_injective
    (targetBaselineNativeMeridionalDeRhamEquivComplex m hm).toLinearMap
    (targetBaselineNativeMeridionalDeRhamEquivComplex m hm).injective

theorem target_baseline_nativeMeridionalDeRham_finrank_two (m : ℕ) (hm : 2 ≤ m) :
    Module.finrank ℝ (targetBaselineNativeMeridionalDeRham m hm) = 2 :=
  (targetBaselineNativeMeridionalDeRhamEquivComplex m hm).finrank_eq.trans
    Complex.finrank_real_complex

/-- For every real residue the source remains the corresponding original
physical form's native quotient, with the same fixed path family and meridian. -/
abbrev targetReferenceNativeMeridionalDeRham (m : ℕ) (hm : 2 ≤ m) (lambda : ℝ) :
    Submodule ℝ (ComplementOriginalNativeDeRhamH1 (targetRepresentative m)
      (targetReferenceForm m hm lambda) (targetReferenceForm_mem_su2 m hm lambda)
      (targetReferenceForm_contMDiff m hm lambda)) :=
  originalNativeMeridionalDeRham (targetRepresentative m)
    (targetReferenceForm m hm lambda) (targetReferenceForm_mem_su2 m hm lambda)
    (targetReferenceForm_contMDiff m hm lambda) (targetReferenceForm_flat m hm lambda)
    (targetBasepoint m) (targetReferencePaths m) (targetBasedMeridian m)

/-- The entire original abelian chamber, including its terminal residue b,
has zero meridian restriction kernel in this native smooth quotient. -/
theorem target_reference_nativeMeridionalDeRham_eq_bot
    (m : ℕ) (hm : 2 ≤ m) (lambda : ℝ)
    (hlo : birthTargetLowerResidue m < lambda) (hhi : lambda ≤ birthTargetUpperResidue m) :
    targetReferenceNativeMeridionalDeRham m hm lambda = ⊥ := by
  let E := originalNativeMeridionalDeRhamEquiv (targetRepresentative m)
    (targetReferenceForm m hm lambda) (targetReferenceForm_mem_su2 m hm lambda)
    (targetReferenceForm_contMDiff m hm lambda) (targetReferenceForm_flat m hm lambda)
    (targetBasepoint m) (targetReferencePaths m) (targetBasedMeridian m)
  apply le_antisymm _ bot_le
  intro x hx
  have hE : (E ⟨x, hx⟩).val = 0 := by
    exact (Submodule.eq_bot_iff _).mp
      (target_reference_chamber_meridionalH1Image_eq_bot m hm lambda hlo hhi)
      _ (E ⟨x, hx⟩).property
  have hE' : E ⟨x, hx⟩ = 0 := Subtype.ext hE
  exact (Submodule.mem_bot ℝ).mpr
    (congrArg Subtype.val (E.map_eq_zero_iff.mp hE'))

theorem target_reference_nativeMeridionalDeRham_finiteDimensional
    (m : ℕ) (hm : 2 ≤ m) (lambda : ℝ)
    (hlo : birthTargetLowerResidue m < lambda) (hhi : lambda ≤ birthTargetUpperResidue m) :
    FiniteDimensional ℝ (targetReferenceNativeMeridionalDeRham m hm lambda) := by
  rw [target_reference_nativeMeridionalDeRham_eq_bot m hm lambda hlo hhi]
  infer_instance

theorem target_reference_nativeMeridionalDeRham_finrank_zero
    (m : ℕ) (hm : 2 ≤ m) (lambda : ℝ)
    (hlo : birthTargetLowerResidue m < lambda) (hhi : lambda ≤ birthTargetUpperResidue m) :
    Module.finrank ℝ (targetReferenceNativeMeridionalDeRham m hm lambda) = 0 := by
  rw [target_reference_nativeMeridionalDeRham_eq_bot m hm lambda hlo hhi]
  exact finrank_bot ℝ _

/-- Genuine covariant exactness on the actual positive meridian circle forces
global exactness in the original native smooth quotient throughout this chamber. -/
theorem target_reference_meridional_exact_is_original_exact
    (m : ℕ) (hm : 2 ≤ m) (lambda : ℝ)
    (hlo : birthTargetLowerResidue m < lambda) (hhi : lambda ≤ birthTargetUpperResidue m)
    (B : complementOriginalClosedOneForms (targetRepresentative m)
      (targetReferenceForm m hm lambda) (targetReferenceForm_mem_su2 m hm lambda))
    (h : OriginalNativeMeridionalExact (targetRepresentative m)
      (targetReferenceForm m hm lambda) (targetReferenceForm_mem_su2 m hm lambda)
      (targetReferenceForm_contMDiff m hm lambda) (targetReferenceForm_flat m hm lambda)
      (targetBasepoint m) (targetReferencePaths m) B
      (collarBaseRadius (targetRepresentative m))
      (collarBaseRadius_pos (targetRepresentative m))
      (collarBaseRadius_lt_tube (targetRepresentative m)) 1) :
    B ∈ complementOriginalExactOneForms (targetRepresentative m)
      (targetReferenceForm m hm lambda) (targetReferenceForm_mem_su2 m hm lambda)
      (targetReferenceForm_contMDiff m hm lambda) := by
  have hx := originalNativeMeridionalExact_class_mem (targetRepresentative m)
    (targetReferenceForm m hm lambda) (targetReferenceForm_mem_su2 m hm lambda)
    (targetReferenceForm_contMDiff m hm lambda) (targetReferenceForm_flat m hm lambda)
    (targetBasepoint m) (targetReferencePaths m) B
    (collarBaseRadius (targetRepresentative m))
    (collarBaseRadius_pos (targetRepresentative m))
    (collarBaseRadius_lt_tube (targetRepresentative m)) 1
    (collarRadialWhisker (targetRepresentative m) (targetBasepoint m) (targetReferencePaths m)) h
  change (complementOriginalExactOneForms (targetRepresentative m)
    (targetReferenceForm m hm lambda) (targetReferenceForm_mem_su2 m hm lambda)
    (targetReferenceForm_contMDiff m hm lambda)).mkQ B ∈
      targetReferenceNativeMeridionalDeRham m hm lambda at hx
  rw [target_reference_nativeMeridionalDeRham_eq_bot m hm lambda hlo hhi] at hx
  exact (Submodule.Quotient.mk_eq_zero (complementOriginalExactOneForms
    (targetRepresentative m) (targetReferenceForm m hm lambda)
    (targetReferenceForm_mem_su2 m hm lambda)
    (targetReferenceForm_contMDiff m hm lambda))).mp ((Submodule.mem_bot ℝ).mp hx)

/-- Literal actual consumer at birth, using the same P.toBaseline and the
native smooth quotient rather than an abstract supplied cohomology space. -/
theorem target_baseline_native_smooth_consumer (m : ℕ) (hm : 2 ≤ m) :
    FiniteDimensional ℝ (targetBaselineNativeMeridionalDeRham m hm) ∧
    Module.finrank ℝ (targetBaselineNativeMeridionalDeRham m hm) = 2 :=
  ⟨target_baseline_nativeMeridionalDeRham_finiteDimensional m hm,
    target_baseline_nativeMeridionalDeRham_finrank_two m hm⟩

/-- Literal all-residue abelian consumer with explicit finiteness. -/
theorem target_reference_full_chamber_native_smooth_consumer
    (m : ℕ) (hm : 2 ≤ m) (lambda : ℝ)
    (hlo : birthTargetLowerResidue m < lambda) (hhi : lambda ≤ birthTargetUpperResidue m) :
    targetReferenceNativeMeridionalDeRham m hm lambda = ⊥ ∧
    FiniteDimensional ℝ (targetReferenceNativeMeridionalDeRham m hm lambda) ∧
    Module.finrank ℝ (targetReferenceNativeMeridionalDeRham m hm lambda) = 0 :=
  ⟨target_reference_nativeMeridionalDeRham_eq_bot m hm lambda hlo hhi,
    target_reference_nativeMeridionalDeRham_finiteDimensional m hm lambda hlo hhi,
    target_reference_nativeMeridionalDeRham_finrank_zero m hm lambda hlo hhi⟩

end KnotHolonomy.Handoff20261011.ActualTargetBirthInputs
