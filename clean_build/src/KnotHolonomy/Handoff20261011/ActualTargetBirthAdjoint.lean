import KnotHolonomy.Handoff20261011.ActualTargetBirthConsumer
import KnotHolonomy.Handoff20261011.BirthAdjointFixedSpace

/-!
# The actual target birth local system has one real invariant direction

The full target-group representation and the holonomy of the constructed
physical baseline are used literally.  The group equivalence transports the
fixed submodule by surjectivity.  The dimension statement concerns actual H0;
it makes no claim about an analytical Hessian kernel.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open scoped Matrix Matrix.Norms.Elementwise Manifold ContDiff

namespace KnotHolonomy.Handoff20261011.ActualTargetBirthInputs

open KnotHolonomy.Family
open KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Analysis.SU2AngularConnection
open KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development.RepresentationDeformation
open KnotHolonomy.Dots.Development.ReferenceConnection
open KnotHolonomy.Dots.Development.FlatCorrespondence
open BirthAdjointFixedSpace TargetConvention
attribute [local instance] LieRing.ofAssociativeRing
local instance targetBirthFixedSU2Module : Module ℝ su2 :=
  (inferInstance : NormedSpace ℝ su2).toModule

/-- Pullback through an actual group equivalence leaves the literal invariant
submodule unchanged in the same real su2 carrier. -/
theorem adjoint_invariants_comp_equiv {G L : Type} [Group G] [Group L]
    (ρ : L →* SU2) (e : G ≃* L) :
    (adjointRep (ρ.comp e.toMonoidHom)).ρ.invariants = (adjointRep ρ).ρ.invariants := by
  ext Y
  constructor
  · intro hY γ
    obtain ⟨g, rfl⟩ := e.surjective γ
    exact hY g
  · intro hY g
    exact hY (e g)

/-- The literal target endpoint is the actual CP birth representation pulled
back through the fixed positive target presentation. -/
theorem targetBirthRepresentation_zero (m : ℕ) (hm : 2 ≤ m) :
    targetBirthRepresentation m hm (birthParameterZero m hm) =
      (birthAbelianRepresentation m (birthStarAngle m)).comp (targetPresentation m hm).toMonoidHom :=
  birthComplementRepresentation_zero (targetRepresentative m) (targetBasepoint m)
    m hm (targetPresentation m hm)

/-- Exact actual target fixed space, without a replacement local system. -/
theorem target_birth_adjoint_invariants_eq (m : ℕ) (hm : 2 ≤ m) :
    (adjointRep (targetBirthRepresentation m hm (birthParameterZero m hm))).ρ.invariants =
      Submodule.span ℝ {diagonalLie} := by
  rw [targetBirthRepresentation_zero, adjoint_invariants_comp_equiv]
  exact birth_adjoint_invariants_eq m hm

theorem target_birth_adjoint_invariants_finrank_one (m : ℕ) (hm : 2 ≤ m) :
    Module.finrank ℝ
      (adjointRep (targetBirthRepresentation m hm (birthParameterZero m hm))).ρ.invariants = 1 := by
  rw [target_birth_adjoint_invariants_eq, ← birth_adjoint_invariants_eq m hm]
  exact birth_adjoint_invariants_finrank_one m hm

/-- The actual target group's native H0 has real dimension one. -/
theorem target_birth_adjoint_H0_finrank_one (m : ℕ) (hm : 2 ≤ m) :
    Module.finrank ℝ
      (groupCohomology.H0 (adjointRep
        (targetBirthRepresentation m hm (birthParameterZero m hm)))) = 1 := by
  rw [(groupCohomology.H0Iso
    (adjointRep (targetBirthRepresentation m hm (birthParameterZero m hm)))).toLinearEquiv.finrank_eq]
  exact target_birth_adjoint_invariants_finrank_one m hm

theorem target_birth_adjoint_H0_finiteDimensional (m : ℕ) (hm : 2 ≤ m) :
    FiniteDimensional ℝ (groupCohomology.H0 (adjointRep
      (targetBirthRepresentation m hm (birthParameterZero m hm)))) :=
  FiniteDimensional.of_finrank_pos (by rw [target_birth_adjoint_H0_finrank_one m hm]; norm_num)

/-- This is the physical baseline holonomy, with its original native form and
the proofs produced by the same single period realization. -/
theorem target_baseline_adjoint_invariants_eq (m : ℕ) (hm : 2 ≤ m) :
    (adjointRep (complementFlatHolonomy (targetRepresentative m) (targetBaseline m hm).form
      (targetBaseline m hm).mem_su2 (targetBaseline m hm).smooth (targetBaseline m hm).flat
      (targetBasepoint m))).ρ.invariants = Submodule.span ℝ {diagonalLie} := by
  rw [(targetBaseline m hm).holonomy]
  exact target_birth_adjoint_invariants_eq m hm

/-- Actual H0 of the constructed geometric baseline, rather than an abstract
dimension supplied to the analytic receiver. -/
theorem target_baseline_adjoint_H0_finrank_one (m : ℕ) (hm : 2 ≤ m) :
    Module.finrank ℝ (groupCohomology.H0 (adjointRep
      (complementFlatHolonomy (targetRepresentative m) (targetBaseline m hm).form
        (targetBaseline m hm).mem_su2 (targetBaseline m hm).smooth (targetBaseline m hm).flat
        (targetBasepoint m)))) = 1 := by
  rw [(targetBaseline m hm).holonomy]
  exact target_birth_adjoint_H0_finrank_one m hm

theorem target_baseline_adjoint_H0_finiteDimensional (m : ℕ) (hm : 2 ≤ m) :
    FiniteDimensional ℝ (groupCohomology.H0 (adjointRep
      (complementFlatHolonomy (targetRepresentative m) (targetBaseline m hm).form
        (targetBaseline m hm).mem_su2 (targetBaseline m hm).smooth (targetBaseline m hm).flat
        (targetBasepoint m)))) :=
  FiniteDimensional.of_finrank_pos (by rw [target_baseline_adjoint_H0_finrank_one m hm]; norm_num)

/-- The same fact holds for the actual signed family at its literal birth
member, using its actual full based holonomy theorem. -/
theorem target_original_birth_adjoint_H0_finrank_one (m : ℕ) (hm : 2 ≤ m) :
    Module.finrank ℝ (groupCohomology.H0 (adjointRep
      (complementFlatHolonomy (targetRepresentative m)
        (targetOriginalForm m hm (birthParameterZero m hm))
        (targetOriginalForm_mem_su2 m hm (birthParameterZero m hm))
        (targetOriginalForm_contMDiff m hm (birthParameterZero m hm))
        (targetOriginalForm_flat m hm (birthParameterZero m hm))
        (targetBasepoint m)))) = 1 := by
  rw [targetOriginalForm_holonomy]
  exact target_birth_adjoint_H0_finrank_one m hm

theorem target_original_birth_adjoint_H0_finiteDimensional (m : ℕ) (hm : 2 ≤ m) :
    FiniteDimensional ℝ (groupCohomology.H0 (adjointRep
      (complementFlatHolonomy (targetRepresentative m)
        (targetOriginalForm m hm (birthParameterZero m hm))
        (targetOriginalForm_mem_su2 m hm (birthParameterZero m hm))
        (targetOriginalForm_contMDiff m hm (birthParameterZero m hm))
        (targetOriginalForm_flat m hm (birthParameterZero m hm))
        (targetBasepoint m)))) :=
  FiniteDimensional.of_finrank_pos
    (by rw [target_original_birth_adjoint_H0_finrank_one m hm]; norm_num)

end KnotHolonomy.Handoff20261011.ActualTargetBirthInputs
