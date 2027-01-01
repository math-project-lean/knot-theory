import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG17
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped Topology ContDiff Matrix BigOperators Matrix.Norms.Elementwise
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG17
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013 ASDSectors ASDAdjoint
open KnotHolonomy.Analysis.SU2AngularConnection
open KnotHolonomy.Family.SU2Characters
open KnotHolonomy.Dots.Development.SingularAnalysis.CompatibleCover
open KnotHolonomy.Dots.Development.RepresentationDeformation
open KnotHolonomy.ContractRevision20261020.NativeAdjointModelIdentification

def scalarRotation (theta : ℝ) : ℂ := Complex.exp ((theta : ℂ)*Complex.I)
theorem scalarRotation_ne_zero (theta : ℝ) : scalarRotation theta≠0 := Complex.exp_ne_zero _
theorem scalarRotation_inv (theta : ℝ) : (scalarRotation theta)⁻¹=scalarRotation (-theta) := by
  simp [scalarRotation,Complex.exp_neg]

def angle (nu : ℕ) (k : ℤ) : ℝ := 2 * Real.pi * (k : ℝ) / (nu : ℝ)
theorem angle_neg (nu : ℕ) (k : ℤ) : angle nu (-k) = -angle nu k := by
  simp [angle]
  ring

def rankTwoGauge (z : ℂ) : Matrix2 := !![z⁻¹,0;0,z]
def rankTwoInverse (z : ℂ) : Matrix2 := !![z,0;0,z⁻¹]

theorem original_deckGauge_angle (nu ell : ℕ) (k : ℤ) :
    deckGauge ell (deckCircle nu k) = meridian (-((ell : ℝ)*angle nu k)) := by
  unfold deckGauge deckCircle
  change circleDiagonal ((Circle.exp (angle nu k)^ell)⁻¹) = _
  rw [← Circle.exp_natCast_mul, ← Circle.exp_neg, circleDiagonal_exp]

theorem original_deckGauge_matrix (nu ell : ℕ) (k : ℤ) :
    (deckGauge ell (deckCircle nu k) : Matrix2) =
      rankTwoGauge (scalarRotation ((ell : ℝ)*angle nu k)) := by
  rw [original_deckGauge_angle, meridian_coe, meridianMatrix_exponential]
  change !![scalarRotation (-((ell : ℝ)*angle nu k)),0;0,scalarRotation (- -((ell : ℝ)*angle nu k))] = _
  rw [neg_neg, ← scalarRotation_inv]
  rfl

theorem originalInverseDeckGauge_matrix (nu ell : ℕ) (k : ℤ) :
    (originalInverseDeckGauge nu ell k : Matrix2) =
      rankTwoInverse (scalarRotation ((ell : ℝ)*angle nu k)) := by
  unfold originalInverseDeckGauge
  rw [← original_deckGauge_neg nu ell k, original_deckGauge_matrix, angle_neg]
  rw [mul_neg, ← scalarRotation_inv]
  simp [rankTwoGauge,rankTwoInverse]

/-- Exact order: diagonal, LOWER-left root, upper-right root. The real
original adjoint fibre is not assigned a complex scalar-space structure. -/
def rootCoordinates (A : Matrix2) : Fin 3 → ℂ := ![A 0 0,A 1 0,A 0 1]
def rootReconstruct (v : Fin 3 → ℂ) : Matrix2 := !![v 0,v 2;v 1,-v 0]
def nativeRootCoordinates (A : AdjointModel) : Fin 3 → ℂ := rootCoordinates (modelMatrix A)

theorem reconstruct_rootCoordinates (A : Matrix2) (hA : Matrix.trace A = 0) :
    rootReconstruct (rootCoordinates A) = A := by
  have h : A 0 0+A 1 1=0 := by simpa [Matrix.trace,Fin.sum_univ_two] using hA
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rootReconstruct,rootCoordinates]
  linear_combination -h

theorem nativeRootCoordinates_injective : Function.Injective nativeRootCoordinates := by
  intro A B h
  apply nativeToActual_injective
  apply Subtype.ext
  change modelMatrix A=modelMatrix B
  rw [← reconstruct_rootCoordinates _ (modelMatrix_mem_su2 A).2,
    ← reconstruct_rootCoordinates _ (modelMatrix_mem_su2 B).2]
  exact congrArg rootReconstruct h

theorem conjugation_root_coordinates (z : ℂ) (hz : z≠0) (A : Matrix2) :
    rootCoordinates (rankTwoGauge z*A*rankTwoInverse z) =
      (Matrix.diagonal ![1,z^2,(z^2)⁻¹]).mulVec (rootCoordinates A) := by
  funext i
  fin_cases i <;>
    simp [rootCoordinates,rankTwoGauge,rankTwoInverse,Matrix.mul_apply,
      Matrix.mulVec,Matrix.vecMul,dotProduct,Matrix.diagonal_apply,Fin.sum_univ_succ,
      mul_assoc,mul_comm,hz,pow_two]

universe u
variable {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
  (E : FramedSU2Bundle.{u} d G) {nu : ℕ} {omega : ℝ} (C : OrbifoldChart E nu omega)

/-- The original isotropy itself, before any parallel-frame or holonomy
statement, acts in these fixed lower/upper coordinates by the literal gauge. -/
theorem actual_isotropy_root_coordinates (k : ℤ) (A : AdjointModel) :
    nativeRootCoordinates (C.isotropy k A) =
      (Matrix.diagonal ![1,scalarRotation ((C.ell : ℝ)*angle nu k)^2,
        (scalarRotation ((C.ell : ℝ)*angle nu k)^2)⁻¹]).mulVec (nativeRootCoordinates A) := by
  have h := original_isotropy_modelMatrix E C k A
  unfold nativeRootCoordinates
  rw [h,original_deckGauge_matrix,originalInverseDeckGauge_matrix,
    conjugation_root_coordinates _ (scalarRotation_ne_zero _)]

/-- Exact original cover relation, including nonprimitive ell. -/
theorem original_generator_angle : (C.ell : ℝ)*angle nu 1=2*Real.pi*omega := by
  have hn : (nu : ℝ)≠0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt C.positive_order)
  unfold angle
  norm_num only [Int.cast_one,mul_one]
  rw [← C.original_cover_integrality]
  field_simp [hn] <;> ring

def lowerGeneratorCharacter (omega : ℝ) : ℂ := scalarRotation (4*Real.pi*omega)

theorem actual_generator_lower_root_character (A : AdjointModel) :
    nativeRootCoordinates (C.isotropy 1 A) =
      (Matrix.diagonal ![1,lowerGeneratorCharacter omega,
        (lowerGeneratorCharacter omega)⁻¹]).mulVec (nativeRootCoordinates A) := by
  rw [actual_isotropy_root_coordinates E C 1 A,original_generator_angle E C]
  have hp : scalarRotation (2*Real.pi*omega)^2=scalarRotation (4*Real.pi*omega) := by
    unfold scalarRotation
    rw [pow_two, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [hp]
  rfl

end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG17
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG17.nativeRootCoordinates_injective
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG17.actual_isotropy_root_coordinates
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG17.actual_generator_lower_root_character
