import KnotHolonomy.Dots.Development.RepresentationDeformation.PresentedCocycles
import KnotHolonomy.Dots.Development.RepresentationDeformation.MeridianConstraint

/-! The semidirect linearized words are actual derivatives of actual SU2 word
evaluation along differentiable generator curves. No integration of arbitrary
relator-compatible assignments to nonlinear representation curves is inferred. -/

noncomputable section
open scoped Matrix Matrix.Norms.Elementwise
open KnotHolonomy.Analysis.SU2AngularConnection
open KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development.BoundaryTransport
open KnotHolonomy.Dots.Development.GaugeGeometry
namespace KnotHolonomy.Dots.Development.RepresentationDeformation
attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology
attribute [local instance] LieRing.ofAssociativeRing

variable {α : Type} {rels : Set (FreeGroup α)}

/-- Each actual free-word matrix evaluation is differentiable if its generator
curves are. The inverse case uses actual SU2 conjugate transpose. -/
theorem freeEvaluation_differentiable (f : ℝ → α → SU2) (t : ℝ)
    (hf : ∀ a, DifferentiableAt ℝ (fun s => (f s a : Matrix2)) t) (w : FreeGroup α) :
    DifferentiableAt ℝ (fun s => (FreeGroup.lift (f s) w : Matrix2)) t := by
  induction w using FreeGroup.induction_on with
  | one => simpa only [map_one, Submonoid.coe_one] using differentiableAt_const (1 : Matrix2)
  | of a => simpa only [FreeGroup.lift_apply_of] using hf a
  | inv_of a ih =>
      convert (matrix_hasDerivAt_conjTranspose ih.hasDerivAt).differentiableAt using 1
      funext s
      rw [map_inv]
      rfl
  | mul w z hw hz =>
      convert (matrix_hasDerivAt_mul hw.hasDerivAt hz.hasDerivAt).differentiableAt using 1
      funext s
      rw [map_mul]
      rfl

/-- The actual generator right-logarithmic velocities in the existing su2. -/
def generatorCurveVelocity (f : ℝ → α → SU2) (t : ℝ)
    (hf : ∀ a, DifferentiableAt ℝ (fun s => (f s a : Matrix2)) t) (a : α) : su2 :=
  ⟨deriv (fun s => (f s a : Matrix2)) t * ((f t a)⁻¹ : SU2),
    su2_curve_logDerivative_mem (fun s => f s a) (hf a).hasDerivAt⟩

theorem freeEvaluation_base (ρ : PresentedGroup rels →* SU2) (f : ℝ → α → SU2) (t : ℝ)
    (hbase : ∀ a, f t a = ρ (PresentedGroup.of a)) (w : FreeGroup α) :
    FreeGroup.lift (f t) w = ρ (PresentedGroup.mk rels w) := by
  have hh : FreeGroup.lift (f t) = ρ.comp (PresentedGroup.mk rels) := by
    apply FreeGroup.ext_hom
    intro a
    simpa only [FreeGroup.lift_apply_of, MonoidHom.comp_apply, PresentedGroup.of] using hbase a
  exact DFunLike.congr_fun hh w

/-- Uniqueness of the actual free-group lift identifies the derivative cocycle
with the semidirect word linearization, without assuming this identity. -/
theorem actualWord_velocity_eq_linearizedWord (ρ : PresentedGroup rels →* SU2)
    (f : ℝ → α → SU2) (t : ℝ)
    (hf : ∀ a, DifferentiableAt ℝ (fun s => (f s a : Matrix2)) t)
    (hbase : ∀ a, f t a = ρ (PresentedGroup.of a)) (w : FreeGroup α) :
    representationVelocity (fun s => FreeGroup.lift (f s)) t
      (freeEvaluation_differentiable f t hf) w =
        linearizedWord ρ (generatorCurveVelocity f t hf) w := by
  have hh : cocycleLift (FreeGroup.lift (f t))
      (representationCocycle (fun s => FreeGroup.lift (f s)) t (freeEvaluation_differentiable f t hf)) =
        freeJet ρ (generatorCurveVelocity f t hf) := by
    apply FreeGroup.ext_hom
    intro a
    rw [freeJet, FreeGroup.lift_apply_of]
    apply SemidirectProduct.ext
    · change representationVelocity (fun s => FreeGroup.lift (f s)) t
          (freeEvaluation_differentiable f t hf) (FreeGroup.of a) = generatorCurveVelocity f t hf a
      apply Subtype.ext
      simp only [representationVelocity_apply, generatorCurveVelocity, FreeGroup.lift_apply_of]
    · change FreeGroup.lift (f t) (FreeGroup.of a) = ρ (PresentedGroup.of a)
      simpa only [FreeGroup.lift_apply_of] using hbase a
  exact congrArg (fun z : AdjointSemidirect => z.left.toAdd) (DFunLike.congr_fun hh w)

/-- Actual derivative of free-word evaluation, with its right trivialization explicit. -/
theorem actualWord_deriv (ρ : PresentedGroup rels →* SU2) (f : ℝ → α → SU2) (t : ℝ)
    (hf : ∀ a, DifferentiableAt ℝ (fun s => (f s a : Matrix2)) t)
    (hbase : ∀ a, f t a = ρ (PresentedGroup.of a)) (w : FreeGroup α) :
    deriv (fun s => (FreeGroup.lift (f s) w : Matrix2)) t =
      (linearizedWord ρ (generatorCurveVelocity f t hf) w : Matrix2) *
        (ρ (PresentedGroup.mk rels w) : Matrix2) := by
  calc
    _ = (representationVelocity (fun s => FreeGroup.lift (f s)) t
        (freeEvaluation_differentiable f t hf) w : Matrix2) * (FreeGroup.lift (f t) w : Matrix2) :=
      (representationVelocity_mul_evaluation (fun s => FreeGroup.lift (f s)) t
        (freeEvaluation_differentiable f t hf) w).symm
    _ = _ := by rw [actualWord_velocity_eq_linearizedWord ρ f t hf hbase, freeEvaluation_base ρ f t hbase]

/-- At an actual imposed relator the base value is identity, so the linearized
relator map is literally the actual matrix derivative of the relator evaluation. -/
theorem actualRelator_deriv (ρ : PresentedGroup rels →* SU2) (f : ℝ → α → SU2) (t : ℝ)
    (hf : ∀ a, DifferentiableAt ℝ (fun s => (f s a : Matrix2)) t)
    (hbase : ∀ a, f t a = ρ (PresentedGroup.of a)) (w : FreeGroup α) (hw : w ∈ rels) :
    deriv (fun s => (FreeGroup.lift (f s) w : Matrix2)) t =
      (relatorLinearMap ρ w (generatorCurveVelocity f t hf) : Matrix2) := by
  simpa only [PresentedGroup.one_of_mem hw, map_one, Submonoid.coe_one, mul_one,
    relatorLinearMap, LinearMap.coe_mk, AddHom.coe_mk] using
    actualWord_deriv ρ f t hf hbase w

/-- For genuine generator curves, the concrete linear relator constraints are
equivalent to vanishing of their actual relator derivatives at the basepoint. -/
theorem generatorCurveVelocity_mem_assignments_iff (ρ : PresentedGroup rels →* SU2)
    (f : ℝ → α → SU2) (t : ℝ)
    (hf : ∀ a, DifferentiableAt ℝ (fun s => (f s a : Matrix2)) t)
    (hbase : ∀ a, f t a = ρ (PresentedGroup.of a)) :
    generatorCurveVelocity f t hf ∈ relatorAssignments ρ ↔
      ∀ w ∈ rels, deriv (fun s => (FreeGroup.lift (f s) w : Matrix2)) t = 0 := by
  constructor
  · intro hv w hw
    rw [actualRelator_deriv ρ f t hf hbase w hw, hv w hw]
    rfl
  · intro hv w hw
    apply Subtype.ext
    change (relatorLinearMap ρ w (generatorCurveVelocity f t hf) : Matrix2) = (0 : Matrix2)
    simpa only [actualRelator_deriv ρ f t hf hbase w hw] using hv w hw

end KnotHolonomy.Dots.Development.RepresentationDeformation
