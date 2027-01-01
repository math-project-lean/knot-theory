import KnotHolonomy.ContractRevision20261109.SourceActualDeckCharacter

/-!
The same literal native curvature commutator in the same deck root frame.
The lower-left root has curvature -2 times the physical upper diagonal entry.
No alternative physical curvature or eigenline is supplied by a caller.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
open Set Function Bundle Manifold
open scoped Topology ContDiff Manifold Matrix BigOperators

namespace KnotHolonomy.ContractRevision20261109.SourceActualDeckCurvature
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013 ASDSectors ASDAdjoint
open KnotHolonomy.Analysis.SU2AngularConnection
open KnotHolonomy.ContractRevision20261020.NativeAdjointModelIdentification
open KnotHolonomy.ContractRevision20261020.NativeCurvatureTraceBounds
open KnotHolonomy.ContractRevision20261029.ActualAxisDiagonalReduction
open KnotHolonomy.Dots.Development.SingularAnalysis.SU2HilbertTrace
open SourceCliffordTrace SourceIdentityHeatCurvature SourceActualDeckCharacter

theorem diagonal_native_curvature_similarity (A : AdjointModel) (w : ℂ)
    (hA : modelMatrix A = !![w, 0; 0, -w]) :
    complexRootFrame * adjointComplex A * complexRootInverse = rootScaledCurvature (-w) := by
  have h00 := congrArg (fun M : Matrix2 => M 0 0) hA
  have h01 := congrArg (fun M : Matrix2 => M 0 1) hA
  rw [← toMatrix_nativeHilbertEquiv] at h00 h01
  change Complex.I * ((nativeHilbertEquiv A).fst : ℂ) = w at h00
  change (nativeHilbertEquiv A).snd = 0 at h01
  rw [← h00]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [complexRootFrame, complexRootInverse, adjointComplex,
      SourceAdjointTrace.adjointMatrix, rootScaledCurvature, h01,
      Matrix.mul_apply, Matrix.vecMul, dotProduct, Matrix.map_apply,
      Fin.sum_univ_succ, Matrix.diagonal_apply] <;>
    ring_nf <;> norm_num

theorem rootSimilarity_mul (M N : RootMatrix) :
    complexRootFrame * (M * N) * complexRootInverse =
      (complexRootFrame * M * complexRootInverse) *
        (complexRootFrame * N * complexRootInverse) := by
  calc
    _ = complexRootFrame * M * (complexRootInverse * complexRootFrame) *
        N * complexRootInverse := by rw [complexRootInverse_frame]; simp [Matrix.mul_assoc]
    _ = _ := by simp only [Matrix.mul_assoc]

theorem trace_rootSimilarity (M : RootMatrix) :
    Matrix.trace (complexRootFrame * M * complexRootInverse) = Matrix.trace M := by
  rw [Matrix.trace_mul_cycle, complexRootInverse_frame, Matrix.one_mul]

universe u
variable {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
    (E : FramedSU2Bundle.{u} d G) {nu : ℕ} {omega : ℝ}
    (C : OrbifoldChart E nu omega)

/-- The actual axis fixed value has this diagonal form in its original chart. -/
theorem actual_axis_curvature_similarity (h0 : 0 < omega) (hhalf : omega < 1/2)
    (A : AdjointModel) (hA : C.isotropy 1 A = A) :
    complexRootFrame * adjointComplex A * complexRootInverse =
      rootScaledCurvature (-modelMatrix A 0 0) :=
  diagonal_native_curvature_similarity A _
    (original_isotropy_fixed_matrix E C h0 hhalf A hA)

/-- Trace of the original isotropy followed by the original curvature action. -/
theorem actual_axis_curvature_character (h0 : 0 < omega) (hhalf : omega < 1/2)
    (k : ℤ) (A : AdjointModel) (hA : C.isotropy 1 A = A) :
    Matrix.trace (nativeIsotropyComplex E C k * adjointComplex A) =
      virtualCurvatureCharacter (2 * C.ell) (angle nu k) (-modelMatrix A 0 0) := by
  rw [← trace_rootSimilarity, rootSimilarity_mul,
    actual_isotropy_complex_root_similarity,
    actual_axis_curvature_similarity E C h0 hhalf A hA]
  rfl

theorem actual_axis_scaled_curvature_character (h0 : 0 < omega) (hhalf : omega < 1/2)
    (k : ℤ) (A : AdjointModel) (hA : C.isotropy 1 A = A) (z : ℂ) :
    Matrix.trace (nativeIsotropyComplex E C k * (z • adjointComplex A)) =
      z * virtualCurvatureCharacter (2 * C.ell) (angle nu k) (-modelMatrix A 0 0) := by
  rw [Matrix.mul_smul, Matrix.trace_smul, actual_axis_curvature_character E C h0 hhalf k A hA]
  rfl

#print axioms diagonal_native_curvature_similarity
#print axioms actual_axis_curvature_similarity
#print axioms actual_axis_curvature_character
#print axioms actual_axis_scaled_curvature_character
end KnotHolonomy.ContractRevision20261109.SourceActualDeckCurvature
end
