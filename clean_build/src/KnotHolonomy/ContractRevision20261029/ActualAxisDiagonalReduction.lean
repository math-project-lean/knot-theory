import KnotHolonomy.ContractRevision20261029.ActualContinuousAxisIsotropy

/-!
The literal original inverse-gauge deck character has the expected diagonal
fixed space in the ORIGINAL noncentral range 0 < omega < 1/2. The matrix
identification is proved through the actual rank-two deck action, retaining
its sign and the original nu*omega=ell relation. Applied to an arbitrary
continuous physical cover lift, it proves genuine diagonal tangential axis
values, including the complete original curvature matrix on the surface.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Bundle Manifold
open scoped Topology Manifold ContDiff Bundle Matrix Matrix.Norms.Elementwise
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open Completion ASDSectors ASDGeometry ASDAdjoint
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development.SingularAnalysis.CompatibleCover
open KnotHolonomy.Dots.Development.RepresentationDeformation
open KnotHolonomy.Dots.Development.FlatCorrespondence
open KnotHolonomy.ContractRevision20261020.NativeAdjointModelIdentification
open KnotHolonomy.ContractRevision20261029.ActualContinuousAxisIsotropy

namespace KnotHolonomy.ContractRevision20261029.ActualAxisDiagonalReduction
attribute [local instance] LieRing.ofAssociativeRing
local instance actualAxisSU2Module : Module ℝ su2 :=
  (inferInstance : NormedSpace ℝ su2).toModule
private abbrev e := EuclideanSpace.basisFun (Fin 2) ℂ

/-- Matrix action is read in the exact original standard orthonormal basis. -/
theorem original_deckUnitaryAction_toLin (nu ell : ℕ) (k : ℤ) (v : SU2Model) :
    deckUnitaryAction nu ell k v =
      Matrix.toLin e.toBasis e.toBasis (deckGauge ell (deckCircle nu k) : Matrix2) v := by
  apply e.toBasis.repr.injective
  ext i
  have h := congrFun (Matrix.repr_toLin e.toBasis e.toBasis
    (deckGauge ell (deckCircle nu k) : Matrix2) v) i
  simpa only [e, OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_repr,
    deckUnitaryAction, Matrix.mulVec, dotProduct] using h.symm

theorem original_deckCircle_neg (nu : ℕ) (k : ℤ) :
    deckCircle nu (-k) = (deckCircle nu k)⁻¹ := by
  unfold deckCircle
  rw [← Circle.exp_neg]
  congr 1
  push_cast
  ring

theorem original_deckGauge_neg (nu ell : ℕ) (k : ℤ) :
    deckGauge ell (deckCircle nu (-k)) = (deckGauge ell (deckCircle nu k))⁻¹ := by
  rw [original_deckCircle_neg]
  simp [deckGauge]

universe u
variable {K : Representative} {d : ImmersedDisk K} {G : Geometry d}
    (E : FramedSU2Bundle.{u} d G) {nu : ℕ} {omega : ℝ} (C : OrbifoldChart E nu omega)

/-- Literal native isotropy and the already existing su(2) adjoint action
have exactly the same matrix entries, not merely isomorphic fixed spaces. -/
theorem original_isotropy_nativeToActual (k : ℤ) (T : AdjointModel) :
    nativeToActual (C.isotropy k T) =
      adjointLinear (deckGauge C.ell (deckCircle nu k)) (nativeToActual T) := by
  have hop : AdjointFiber.toEnd SU2Model (C.isotropy k T) =
      (Matrix.toLin e.toBasis e.toBasis (deckGauge C.ell (deckCircle nu k) : Matrix2)).toContinuousLinearMap.comp
        ((AdjointFiber.toEnd SU2Model T).comp
          (Matrix.toLin e.toBasis e.toBasis
            (deckGauge C.ell (deckCircle nu (-k)) : Matrix2)).toContinuousLinearMap) := by
    ext v
    rw [C.isotropy_actual, original_deckUnitaryAction_toLin,
      original_deckUnitaryAction_toLin]
    rfl
  apply Subtype.ext
  change modelMatrix (C.isotropy k T) =
    (deckGauge C.ell (deckCircle nu k) : Matrix2) * modelMatrix T *
      ((deckGauge C.ell (deckCircle nu k))⁻¹ : KnotHolonomy.Family.SU2Representation.SU2)
  rw [modelMatrix_eq_operatorMatrix, operatorMatrix, hop]
  change LinearMap.toMatrix e.toBasis e.toBasis
    ((Matrix.toLin e.toBasis e.toBasis (deckGauge C.ell (deckCircle nu k) : Matrix2)).comp
      ((AdjointFiber.toEnd SU2Model T).toLinearMap.comp
        (Matrix.toLin e.toBasis e.toBasis (deckGauge C.ell (deckCircle nu (-k)) : Matrix2)))) = _
  rw [LinearMap.toMatrix_comp e.toBasis e.toBasis e.toBasis,
    LinearMap.toMatrix_comp e.toBasis e.toBasis e.toBasis,
    LinearMap.toMatrix_toLin, LinearMap.toMatrix_toLin]
  have hmatrix : LinearMap.toMatrix e.toBasis e.toBasis
      (AdjointFiber.toEnd SU2Model T).toLinearMap = modelMatrix T :=
    (modelMatrix_eq_operatorMatrix T).symm
  rw [original_deckGauge_neg, hmatrix]
  exact (mul_assoc _ _ _).symm

/-- The original character is the NEGATIVE meridian angle, derived from the
literal inverse killing gauge and the supplied original cover integrality. -/
theorem original_deckGauge_generator :
    deckGauge C.ell (deckCircle nu 1) =
      KnotHolonomy.Family.SU2Characters.meridian (-(2 * Real.pi * omega)) := by
  unfold deckGauge deckCircle
  simp only [Int.cast_one, mul_one]
  change circleDiagonal ((Circle.exp (2 * Real.pi / (nu : ℝ)) ^ C.ell)⁻¹) = _
  rw [← Circle.exp_natCast_mul, ← Circle.exp_neg, circleDiagonal_exp]
  congr 1
  have hn : (nu : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt C.positive_order)
  rw [← C.original_cover_integrality]
  field_simp [hn]

/-- The original noncentral parameter range forces a noncentral deck value. -/
theorem original_deck_angle_sin_ne_zero (h0 : 0 < omega) (hhalf : omega < 1/2) :
    Real.sin (-(2 * Real.pi * omega)) ≠ 0 := by
  rw [Real.sin_neg]
  apply neg_ne_zero.mpr
  apply ne_of_gt
  apply Real.sin_pos_of_pos_of_lt_pi
  · positivity
  · nlinarith [Real.pi_pos]

/-- Literal native isotropy-fixed values are diagonal in the original
matrix frame. No independently conjugated frame or diagonal value is chosen. -/
theorem original_isotropy_fixed_diagonal
    (h0 : 0 < omega) (hhalf : omega < 1/2)
    (T : AdjointModel) (hT : C.isotropy 1 T = T) :
    ∃ a : ℝ, modelMatrix T = a • H := by
  have h := original_isotropy_nativeToActual E C 1 T
  rw [hT, original_deckGauge_generator E C] at h
  obtain ⟨a,ha⟩ := (adjoint_meridian_fixed_iff (-(2 * Real.pi * omega))
    (original_deck_angle_sin_ne_zero h0 hhalf) (nativeToActual T)).mp h.symm
  refine ⟨a,?_⟩
  exact congrArg (fun X : su2 => (X : Matrix2)) ha

theorem original_isotropy_fixed_matrix
    (h0 : 0 < omega) (hhalf : omega < 1/2)
    (T : AdjointModel) (hT : C.isotropy 1 T = T) :
    modelMatrix T = !![modelMatrix T 0 0, 0; 0, -(modelMatrix T 0 0)] := by
  obtain ⟨a,ha⟩ := original_isotropy_fixed_diagonal E C h0 hhalf T hT
  rw [ha]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [H, Complex.real_smul]

/-- Every continuous actual physical lift has diagonal tangential values
on the surface in the original noncentral range. -/
theorem continuousCoverTensor_surface_diagonal {p : ℕ}
    (h0 : 0 < omega) (hhalf : omega < 1/2) (T : CovariantTensor E p)
    (f : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) AdjointModel)
    (hf : ContinuousOn f (uniformizingSource G nu C.chart))
    (heq : ∀ (z : OffAxisSource (G := G) nu C.chart) (v : Fin p → Model 4),
      f z.val v = C.fiberIsometry z (T (coverPoint nu C.chart z)
        (fun j => coverTangent nu C.chart z (v j))))
    (q : Surface d) (hq : surfaceMap d q ∈ C.chart.chart.target)
    (v : letI := G.surfaceCharts; Fin p → TangentSpace (𝓡 2) q) :
    letI := G.ambientCharts; letI := G.ambientManifold;
    letI := G.surfaceCharts; letI := G.surfaceManifold;
    let c := fun r : Surface d => C.chart.chart.symm (surfaceMap d r)
    let A := f (c q) (fun j => mfderiv (𝓡 2) 𝓘(ℝ,Model 4) c q (v j))
    modelMatrix A = !![modelMatrix A 0 0, 0; 0, -(modelMatrix A 0 0)] := by
  dsimp only
  exact original_isotropy_fixed_matrix E C h0 hhalf _
    (continuousCoverTensor_surface_fixed E C T f hf heq q hq v 1)

#print axioms original_isotropy_nativeToActual
#print axioms original_deckGauge_generator
#print axioms original_isotropy_fixed_diagonal
#print axioms continuousCoverTensor_surface_diagonal
end KnotHolonomy.ContractRevision20261029.ActualAxisDiagonalReduction
end
