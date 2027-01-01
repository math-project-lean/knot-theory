import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG17RootCoordinates
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG16RootAlgebra
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped Topology ContDiff Matrix BigOperators Matrix.Norms.Elementwise
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG17
open KnotHolonomy.FullContracts20261013 ASDSectors ASDAdjoint
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Analysis.SU2AngularConnection
open KnotHolonomy.ContractRevision20261020.NativeAdjointModelIdentification
open KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG16
open KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG13Physical
open KnotHolonomy.Dots.Development.SingularAnalysis SU2HilbertTrace

theorem original_model_upper_from_lower (T : AdjointModel) :
    modelMatrix T 0 1 = -star (modelMatrix T 1 0) := by
  have h := congrArg (fun A => A 0 1) (modelMatrix_mem_su2 T).1
  change star (modelMatrix T 1 0) = -modelMatrix T 0 1 at h
  rw [h,neg_neg]

theorem original_model_ext_diag_lower {A B : AdjointModel}
    (hd : modelMatrix A 0 0=modelMatrix B 0 0)
    (hl : modelMatrix A 1 0=modelMatrix B 1 0) : A=B := by
  apply nativeRootCoordinates_injective
  funext i
  fin_cases i
  · exact hd
  · exact hl
  · change modelMatrix A 0 1=modelMatrix B 0 1
    rw [original_model_upper_from_lower,original_model_upper_from_lower,hl]

theorem originalNativeLowerRoot_diagonal_entry (a : ℂ) :
    modelMatrix (originalNativeLowerRoot a) 0 0=0 := by
  rw [← toMatrix_nativeHilbertEquiv]
  simp only [originalNativeLowerRoot,LinearEquiv.apply_symm_apply,lowerRoot]
  rw [toMatrix_root]
  simp [X]

theorem generator_diagonal_entry {K : Representative} {d : ImmersedDisk K}
    {G : Completion.Geometry d} (E : FramedSU2Bundle d G) {nu : ℕ} {omega : ℝ}
    (C : OrbifoldChart E nu omega) (T : AdjointModel) :
    modelMatrix (C.isotropy 1 T) 0 0=modelMatrix T 0 0 := by
  have h := congrFun (actual_generator_lower_root_character E C T) 0
  simpa [nativeRootCoordinates,rootCoordinates,Matrix.mulVec,dotProduct,
    Matrix.diagonal_apply,Fin.sum_univ_succ] using h

theorem generator_lower_entry {K : Representative} {d : ImmersedDisk K}
    {G : Completion.Geometry d} (E : FramedSU2Bundle d G) {nu : ℕ} {omega : ℝ}
    (C : OrbifoldChart E nu omega) (T : AdjointModel) :
    modelMatrix (C.isotropy 1 T) 1 0=
      lowerGeneratorCharacter omega*modelMatrix T 1 0 := by
  have h := congrFun (actual_generator_lower_root_character E C T) 1
  simpa [nativeRootCoordinates,rootCoordinates,Matrix.mulVec,dotProduct,
    Matrix.diagonal_apply,Fin.sum_univ_succ] using h

universe u
variable {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
  (E : FramedSU2Bundle.{u} d G) {nu : ℕ} {omega : ℝ} (C : OrbifoldChart E nu omega)

/-- Literal original Cartan, not a chosen conjugate or a rescaled H. -/
theorem actual_generator_fixes_originalH : C.isotropy 1 originalNativeH=originalNativeH := by
  apply original_model_ext_diag_lower
  · exact generator_diagonal_entry E C originalNativeH
  · rw [generator_lower_entry,originalNativeH_matrix]
    simp [H]

/-- The positive original generator acts on the adopted lower056 complex
coordinate by the POSITIVE character. The full adjoint fibre stays real. -/
theorem actual_generator_originalLowerRoot (a : ℂ) :
    C.isotropy 1 (originalNativeLowerRoot a)=
      originalNativeLowerRoot (lowerGeneratorCharacter omega*a) := by
  apply original_model_ext_diag_lower
  · rw [generator_diagonal_entry,originalNativeLowerRoot_diagonal_entry,
      originalNativeLowerRoot_diagonal_entry]
  · rw [generator_lower_entry,originalNativeLowerRoot_lower_entry,
      originalNativeLowerRoot_lower_entry]

/-- Endpoint deck identification uses the INVERSE action. This is an actual
coefficient law, not an assumed ConnectionMeridianHolonomyOutput. -/
theorem actual_inverse_generator_originalLowerRoot (a : ℂ) :
    (C.isotropy 1).symm (originalNativeLowerRoot a)=
      originalNativeLowerRoot ((lowerGeneratorCharacter omega)⁻¹*a) := by
  apply (C.isotropy 1).injective
  rw [LinearIsometryEquiv.apply_symm_apply,actual_generator_originalLowerRoot]
  have hr : lowerGeneratorCharacter omega≠0 := scalarRotation_ne_zero _
  rw [← mul_assoc,mul_inv_cancel₀ hr,one_mul]

theorem actual_inverse_generator_fixes_originalH :
    (C.isotropy 1).symm originalNativeH=originalNativeH := by
  apply (C.isotropy 1).injective
  rw [LinearIsometryEquiv.apply_symm_apply,actual_generator_fixes_originalH]

end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG17
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG17.actual_generator_fixes_originalH
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG17.actual_generator_originalLowerRoot
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG17.actual_inverse_generator_originalLowerRoot
