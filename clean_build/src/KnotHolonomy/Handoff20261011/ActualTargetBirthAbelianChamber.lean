import KnotHolonomy.Handoff20261011.ActualTargetBirthRestriction
import KnotHolonomy.Handoff20261011.BirthMeridionalAbelianChamber
import KnotHolonomy.Handoff20261011.BirthTargetParameterInterval

/-!
# Native cohomology of the actual abelian endpoint on the full target interval

The same chosen period baseline P supplies the actual reference form for every
real residue.  This file treats every a < lambda <= b of the original interval,
including b=3/(10*pi*m).  It uses full based holonomy and the same positive
canonical meridian.  No small signed-birth-neighbourhood coverage is substituted
for this interval statement.  The noncommuting endpoint and analytical Hodge
identification remain distinct obligations.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
open scoped Matrix Matrix.Norms.Elementwise Manifold ContDiff

namespace KnotHolonomy.Handoff20261011.ActualTargetBirthInputs

open KnotHolonomy.Family
open KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Analysis.SU2AngularConnection
open KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development.RepresentationDeformation
open KnotHolonomy.Dots.Development.FlatCorrespondence
open BirthAdjointFixedSpace BirthMeridionalCohomology BirthMeridionalRestriction
open BirthMeridionalTransport BirthMeridionalAbelianChamber TargetConvention
attribute [local instance] LieRing.ofAssociativeRing
local instance targetAbelianChamberSU2Module : Module ℝ su2 :=
  (inferInstance : NormedSpace ℝ su2).toModule

/-- The original entire residue chamber maps into the actual proved angle chamber. -/
theorem targetResidue_abelian_chamber_bounds (m : ℕ) (hm : 2 ≤ m) (lambda : ℝ)
    (hlo : birthTargetLowerResidue m < lambda) (hhi : lambda ≤ birthTargetUpperResidue m) :
    birthStarAngle m < lambda * (2 * Real.pi) ∧ lambda * (2 * Real.pi) ≤ 1 / (m : ℝ) := by
  have hfactor : (0 : ℝ) < 2 * Real.pi := by positivity
  have ha : 2 * Real.pi * birthTargetLowerResidue m = birthStarAngle m := by
    rw [birthTargetLowerResidue_eq_phase m hm, birthPhaseAngle_zero m hm]
    unfold birthStarAngle
    field_simp
  have hl := mul_lt_mul_of_pos_left hlo hfactor
  have hh := mul_le_mul_of_nonneg_left hhi hfactor.le
  rw [ha] at hl
  rw [birthTargetUpperResidue_phase m hm] at hh
  have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hub : 3 / (5 * (m : ℝ)) ≤ 1 / (m : ℝ) := by
    apply (div_le_div_iff₀ (by positivity : 0 < 5 * (m : ℝ)) hmpos).mpr
    nlinarith
  exact ⟨by simpa only [mul_comm lambda (2 * Real.pi)] using hl,
    by simpa only [mul_comm lambda (2 * Real.pi)] using hh.trans hub⟩

/-- Actual meridional H1 of the same physical reference form vanishes on all a<lambda<=b. -/
theorem target_reference_chamber_meridionalH1Image_eq_bot (m : ℕ) (hm : 2 ≤ m) (lambda : ℝ)
    (hlo : birthTargetLowerResidue m < lambda) (hhi : lambda ≤ birthTargetUpperResidue m) :
    meridionalH1Image
      (complementFlatHolonomy (targetRepresentative m) (targetReferenceForm m hm lambda)
        (targetReferenceForm_mem_su2 m hm lambda) (targetReferenceForm_contMDiff m hm lambda)
        (targetReferenceForm_flat m hm lambda) (targetBasepoint m)) (targetBasedMeridian m) = ⊥ := by
  rw [targetReferenceForm_holonomy]
  let ρ := birthAbelianRepresentation m (lambda * (2 * Real.pi))
  obtain ⟨hθlo, hθhi⟩ := targetResidue_abelian_chamber_bounds m hm lambda hlo hhi
  have hcp : meridionalH1Image ρ (targetPresentation m hm (targetBasedMeridian m)) = ⊥ := by
    rw [targetBasedMeridian_image]
    exact abelian_chamber_meridionalH1Image_eq_bot m hm _ hθlo hθhi
  apply le_antisymm _ bot_le
  intro x hx
  have hx' := (adjointH1CompEquiv_mem_meridionalImage_iff ρ (targetPresentation m hm)
    (targetBasedMeridian m) x).mpr hx
  have hz : adjointH1CompEquiv ρ (targetPresentation m hm) x = 0 := by
    simpa only [hcp, Submodule.mem_bot] using hx'
  apply (Submodule.mem_bot ℝ).mpr
  apply (adjointH1CompEquiv ρ (targetPresentation m hm)).injective
  simpa only [map_zero] using hz

theorem target_reference_chamber_meridionalH1Image_finiteDimensional
    (m : ℕ) (hm : 2 ≤ m) (lambda : ℝ)
    (hlo : birthTargetLowerResidue m < lambda) (hhi : lambda ≤ birthTargetUpperResidue m) :
    FiniteDimensional ℝ (meridionalH1Image
      (complementFlatHolonomy (targetRepresentative m) (targetReferenceForm m hm lambda)
        (targetReferenceForm_mem_su2 m hm lambda) (targetReferenceForm_contMDiff m hm lambda)
        (targetReferenceForm_flat m hm lambda) (targetBasepoint m)) (targetBasedMeridian m)) := by
  rw [target_reference_chamber_meridionalH1Image_eq_bot m hm lambda hlo hhi]
  infer_instance

theorem target_reference_chamber_nativeRestriction_ker_eq_bot
    (m : ℕ) (hm : 2 ≤ m) (lambda : ℝ)
    (hlo : birthTargetLowerResidue m < lambda) (hhi : lambda ≤ birthTargetUpperResidue m) :
    LinearMap.ker (nativeCyclicRestriction
      (complementFlatHolonomy (targetRepresentative m) (targetReferenceForm m hm lambda)
        (targetReferenceForm_mem_su2 m hm lambda) (targetReferenceForm_contMDiff m hm lambda)
        (targetReferenceForm_flat m hm lambda) (targetBasepoint m)) (targetBasedMeridian m)) = ⊥ := by
  rw [← meridionalH1Image_eq_ker_nativeCyclicRestriction]
  exact target_reference_chamber_meridionalH1Image_eq_bot m hm lambda hlo hhi

/-- The scalar stabilizer is present at every actual abelian endpoint in the full interval. -/
theorem target_reference_chamber_adjoint_H0_finrank_one (m : ℕ) (hm : 2 ≤ m) (lambda : ℝ)
    (hlo : birthTargetLowerResidue m < lambda) (hhi : lambda ≤ birthTargetUpperResidue m) :
    Module.finrank ℝ (groupCohomology.H0 (adjointRep
      (complementFlatHolonomy (targetRepresentative m) (targetReferenceForm m hm lambda)
        (targetReferenceForm_mem_su2 m hm lambda) (targetReferenceForm_contMDiff m hm lambda)
        (targetReferenceForm_flat m hm lambda) (targetBasepoint m)))) = 1 := by
  rw [targetReferenceForm_holonomy]
  rw [(groupCohomology.H0Iso (adjointRep
    ((birthAbelianRepresentation m (lambda * (2 * Real.pi))).comp
      (targetPresentation m hm).toMonoidHom))).toLinearEquiv.finrank_eq]
  rw [adjoint_invariants_comp_equiv]
  obtain ⟨hθlo, hθhi⟩ := targetResidue_abelian_chamber_bounds m hm lambda hlo hhi
  rw [abelian_chamber_adjoint_invariants_eq m hm _ hθlo hθhi, ← birth_adjoint_invariants_eq m hm]
  exact birth_adjoint_invariants_finrank_one m hm

/-- Literal consumer for every abelian endpoint up to the original terminal residue b. -/
theorem target_reference_full_chamber_native_cohomology
    (m : ℕ) (hm : 2 ≤ m) (lambda : ℝ)
    (hlo : birthTargetLowerResidue m < lambda) (hhi : lambda ≤ birthTargetUpperResidue m) :
    Module.finrank ℝ (groupCohomology.H0 (adjointRep
      (complementFlatHolonomy (targetRepresentative m) (targetReferenceForm m hm lambda)
        (targetReferenceForm_mem_su2 m hm lambda) (targetReferenceForm_contMDiff m hm lambda)
        (targetReferenceForm_flat m hm lambda) (targetBasepoint m)))) = 1 ∧
    meridionalH1Image
      (complementFlatHolonomy (targetRepresentative m) (targetReferenceForm m hm lambda)
        (targetReferenceForm_mem_su2 m hm lambda) (targetReferenceForm_contMDiff m hm lambda)
        (targetReferenceForm_flat m hm lambda) (targetBasepoint m)) (targetBasedMeridian m) = ⊥ ∧
    LinearMap.ker (nativeCyclicRestriction
      (complementFlatHolonomy (targetRepresentative m) (targetReferenceForm m hm lambda)
        (targetReferenceForm_mem_su2 m hm lambda) (targetReferenceForm_contMDiff m hm lambda)
        (targetReferenceForm_flat m hm lambda) (targetBasepoint m)) (targetBasedMeridian m)) = ⊥ :=
  ⟨target_reference_chamber_adjoint_H0_finrank_one m hm lambda hlo hhi,
    target_reference_chamber_meridionalH1Image_eq_bot m hm lambda hlo hhi,
    target_reference_chamber_nativeRestriction_ker_eq_bot m hm lambda hlo hhi⟩

end KnotHolonomy.Handoff20261011.ActualTargetBirthInputs
