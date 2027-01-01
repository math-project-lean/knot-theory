import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG13

/-! Same GG13 material unit, incremental component over the unchanged
kernel-qualified actual original reference prefix.  Adopted056: the old
Hilbert root is UPPER, not LOWER.  This exact T(z)=-conj(z) adapter changes
coordinates and the root complex structure together, not the real original
Raw, omega, physical connection, meridian or final SOURCE statement.
Whole GG13 still needs the actual strict-tail native Cartan identity. -/
noncomputable section
set_option autoImplicit false
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG13Physical
open KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG13
open KnotHolonomy.Dots.Development.SingularAnalysis
open SU2HilbertTrace

/-- Upper coefficient z corresponds to the lower coefficient -conj(z). -/
def rootFlip (z : ℂ) : ℂ := -star z

def lowerRoot (z : ℂ) : HilbertSU2 := root (rootFlip z)

theorem rootFlip_involutive (z : ℂ) : rootFlip (rootFlip z) = z := by
  simp [rootFlip]

theorem rootFlip_norm (z : ℂ) : ‖rootFlip z‖ = ‖z‖ := by
  simp [rootFlip]

theorem rootFlip_antilinear (c z : ℂ) : rootFlip (c*z) = star c * rootFlip z := by
  simp [rootFlip]

theorem rootFlip_i (z : ℂ) : rootFlip (Complex.I*z) = -Complex.I*rootFlip z := by
  apply Complex.ext <;> simp [rootFlip, Complex.mul_re, Complex.mul_im]

/-- Literal lower-root commutator has the OPPOSITE complex sign. -/
theorem diagonal_adjoint_lower (t : ℝ) (z : ℂ) :
    adjoint (toActual (SU2HilbertTrace.diagonal t)) (lowerRoot z) =
      lowerRoot ((-2 : ℂ)*Complex.I*(t : ℂ)*z) := by
  rw [lowerRoot, original_diagonal_adjoint_root]
  unfold lowerRoot
  congr 1
  apply Complex.ext <;> simp [rootFlip, Complex.mul_re, Complex.mul_im] <;> ring

/-- The ordered lower basis is (L(1),L(i)); this is not the old upper basis. -/
theorem lower_root_basis_rotation :
    adjoint (toActual (SU2HilbertTrace.diagonal 1)) (lowerRoot 1) =
      (-2 : ℝ) • lowerRoot Complex.I ∧
    adjoint (toActual (SU2HilbertTrace.diagonal 1)) (lowerRoot Complex.I) =
      (2 : ℝ) • lowerRoot 1 := by
  constructor
  all_goals
    rw [diagonal_adjoint_lower]
    apply WithLp.ofLp_injective 2
    apply Prod.ext
    · simp [lowerRoot, root]
    · apply Complex.ext <;> simp [lowerRoot, root, rootFlip, Complex.mul_re, Complex.mul_im]

/-- Real coordinate isometry; no complex scalar structure is imposed on su2. -/
def colourFlip (p : HilbertSU2) : HilbertSU2 := WithLp.toLp 2 (p.fst, rootFlip p.snd)

theorem colourFlip_involutive (p : HilbertSU2) : colourFlip (colourFlip p) = p := by
  apply WithLp.ofLp_injective 2
  apply Prod.ext <;> simp [colourFlip, rootFlip]

theorem colourFlip_norm (p : HilbertSU2) : ‖colourFlip p‖ = ‖p‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  calc
    ‖colourFlip p‖ ^ 2 = ‖p.fst‖ ^ 2 + ‖p.snd‖ ^ 2 := by
      simpa [colourFlip, rootFlip] using WithLp.prod_norm_sq_eq_of_L2 (colourFlip p)
    _ = ‖p‖ ^ 2 := (WithLp.prod_norm_sq_eq_of_L2 p).symm

/-- Reconstruction in lower coordinates, not a change of the physical matrix. -/
def toMatrixLower (p : HilbertSU2) := toMatrix (colourFlip p)

theorem same_physical_matrix_after_coordinate_change (p : HilbertSU2) :
    toMatrixLower (colourFlip p) = toMatrix p := by
  rw [toMatrixLower, colourFlip_involutive]


/-- The adopted lower root is a REAL bounded linear map, not complex-linear. -/
def lowerRootLinear : ℂ →ₗ[ℝ] HilbertSU2 where
  toFun := lowerRoot
  map_add' z w := by
    apply WithLp.ofLp_injective 2
    apply Prod.ext <;> simp [lowerRoot, root, rootFlip] <;> ring
  map_smul' r z := by
    apply WithLp.ofLp_injective 2
    apply Prod.ext <;> simp [lowerRoot, root, rootFlip, Complex.real_smul]

def lowerRootCLM : ℂ →L[ℝ] HilbertSU2 :=
  lowerRootLinear.mkContinuous 1 (fun z => by
    change ‖lowerRoot z‖ ≤ 1*‖z‖
    simp [lowerRoot, rootFlip])

theorem lowerRootCLM_apply (z : ℂ) : lowerRootCLM z = lowerRoot z := rfl

theorem lowerRoot_fderiv {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    (q : P → ℂ) (x : P) (hq : DifferentiableAt ℝ q x) :
    fderiv ℝ (fun y => lowerRoot (q y)) x = lowerRootCLM.comp (fderiv ℝ q x) := by
  exact (lowerRootCLM.hasFDerivAt.comp x hq.hasFDerivAt).fderiv

open KnotHolonomy.FullContracts20261013
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.SharedGeometry
universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega)

/-- Actual original hAb, not a hypothesis selecting an arbitrary root action. -/
theorem original_boundary_lower_action
    (hAb : EndpointIndexContracts.AbelianBoundary S) (side : Bool)
    (p : KnotHolonomy.Family.KnotComplement.Complement (ASDGeometry.endKnot (K := K) side))
    (v : TangentSpace (𝓡 3) p) :
    ∃ t : ℝ, actualBoundaryLieCoefficient S side p v = toActual (SU2HilbertTrace.diagonal t) ∧
      ∀ z : ℂ, adjoint (actualBoundaryLieCoefficient S side p v) (lowerRoot z) =
        lowerRoot ((-2 : ℂ)*Complex.I*(t : ℂ)*z) := by
  obtain ⟨t,ht⟩ := original_boundaryLie_diagonal S hAb side p v
  refine ⟨t,ht,?_⟩
  intro z
  rw [ht, diagonal_adjoint_lower]

/-- A true-base tangent pullback of the original physical boundary coefficient.
This is not identification with the full hS-selected coefficient, which still
needs its native Cartan bridge; no full-axis smooth base map is asserted. -/
def originalPulledBoundaryLie {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    (side : Bool)
    (phi : P → KnotHolonomy.Family.KnotComplement.Complement (ASDGeometry.endKnot (K := K) side))
    (x : P) (v : P) :=
  actualBoundaryLieCoefficient S side (phi x)
    (mfderiv (𝓘(ℝ,P)) (𝓡 3) phi x v)

/-- Every true-base tangent slot has the literal lower connection d-2it.
Only the input scalar section's ordinary differentiability is used. -/
theorem originalPulledBoundary_lower_covariant
    (hAb : EndpointIndexContracts.AbelianBoundary S)
    {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] (side : Bool)
    (phi : P → KnotHolonomy.Family.KnotComplement.Complement (ASDGeometry.endKnot (K := K) side))
    (x v : P) :
    ∃ t : ℝ, ∀ (q : P → ℂ), DifferentiableAt ℝ q x →
      fderiv ℝ (fun y => lowerRoot (q y)) x v +
        adjoint (originalPulledBoundaryLie S side phi x v) (lowerRoot (q x)) =
      lowerRoot (fderiv ℝ q x v + (-2 : ℂ)*Complex.I*(t : ℂ)*q x) := by
  obtain ⟨t,ht,ha⟩ := original_boundary_lower_action S hAb side (phi x)
    (mfderiv (𝓘(ℝ,P)) (𝓡 3) phi x v)
  refine ⟨t,?_⟩
  intro q hq
  rw [lowerRoot_fderiv q x hq]
  change lowerRootCLM (fderiv ℝ q x v) +
    adjoint (actualBoundaryLieCoefficient S side (phi x)
      (mfderiv (𝓘(ℝ,P)) (𝓡 3) phi x v)) (lowerRoot (q x)) = _
  rw [ha]
  exact (lowerRootCLM.map_add _ _).symm

end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG13Physical
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG13Physical.diagonal_adjoint_lower
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG13Physical.lower_root_basis_rotation
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG13Physical.colourFlip_norm
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG13Physical.same_physical_matrix_after_coordinate_change

#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG13Physical.original_boundary_lower_action
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG13Physical.originalPulledBoundary_lower_covariant
