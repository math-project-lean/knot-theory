import KnotHolonomy.ProofExecution20261113.OriginalWeakPolarComparisonCarriesItsActualSobolevJets
import KnotHolonomy.ProofExecution20261113.OriginalStageCocyclesReachTheirActualCommonPolarBundle

noncomputable section

open Set Filter Matrix
open scoped _root_.Topology ContDiff BigOperators Matrix
set_option autoImplicit false
set_option debug.skipKernelTC false

namespace KnotHolonomy.ProofExecution20261113.OriginalPhysicalStageJetsKeepTheirActualOperatorNorm

universe u

open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (E4)
open OriginalWeakPolarComparisonCarriesItsActualSobolevJets (derivativeRow)
open KnotHolonomy.Analysis.SU2BoundaryPlane (SU2)
open KnotHolonomy.Analysis.SU2AngularConnection (Matrix2)
open OriginalFiniteCoulombCocycleHasItsAmbientProjection
  (AmbientMatrix ActualCocycle SupportedCutoffs localProjection)
open OriginalCoulombCocycleHasItsActualSmoothProjectionAndPolarMap (IsNativeProjection)

def ExpectedActualPhysicalMatrixJetsReadTheSameOperatorNorm : Prop :=
  ∀ (m n : Type u) [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (U K : Set E4) (f : ℕ → E4 → Matrix m n ℂ) (F : E4 → Matrix m n ℂ),
    IsOpen U → K ⊆ U →
    (open scoped Matrix.Norms.Elementwise in
      ContDiffOn ℝ 1 F U ∧ (∀ a, ContDiffOn ℝ 1 (f a) U) ∧
      TendstoUniformlyOn f F atTop K ∧
      ∀ i, TendstoUniformlyOn (fun a => derivativeRow (f a) i) (derivativeRow F i) atTop K) →
    (open scoped Matrix.Norms.L2Operator in
      ContDiffOn ℝ 1 F U ∧ (∀ a, ContDiffOn ℝ 1 (f a) U) ∧
      TendstoUniformlyOn f F atTop K ∧
      ∀ i, TendstoUniformlyOn (fun a => derivativeRow (f a) i) (derivativeRow F i) atTop K) ∧
    ∀ i x, x ∈ U →
      (open scoped Matrix.Norms.L2Operator in derivativeRow F i x) =
        (open scoped Matrix.Norms.Elementwise in derivativeRow F i x) ∧
      ∀ a, (open scoped Matrix.Norms.L2Operator in derivativeRow (f a) i x) =
        (open scoped Matrix.Norms.Elementwise in derivativeRow (f a) i x)

def ExpectedActualStageProjectionReadKeepsItsSameNativeOperatorBound : Prop :=
  ∀ (I : Type u) [Fintype I] [DecidableEq I] (Ω : Set E4) (O : I → Set E4)
    (ψ : I → E4 → ℝ) (g : ℕ → I → I → E4 → SU2)
    (P : ℕ → E4 → AmbientMatrix I),
    IsOpen Ω → Ω ⊆ ⋃ i, O i → (∀ i, IsOpen (O i)) → (∀ i, ContDiff ℝ ∞ (ψ i)) →
    SupportedCutoffs O ψ → (∀ x ∈ Ω, ∃ i, 0 < ψ i x) →
    (∀ a, ActualCocycle O (g a)) →
    (open scoped Matrix.Norms.Elementwise in
      ∀ a i j, ContinuousOn (fun x => (g a i j x : Matrix2)) (O i ∩ O j)) →
    (∀ a i x, x ∈ Ω → x ∈ O i → P a x = localProjection ψ (g a) i x) →
    ∀ a x, x ∈ Ω → IsNativeProjection (P a x) ∧
      (open scoped Matrix.Norms.L2Operator in ‖P a x‖ ≤ 1)


private def EntryMatrix (m n : Type u) := Matrix m n ℂ

private instance {m n : Type u} [Fintype m] [Fintype n] :
    NormedAddCommGroup (EntryMatrix m n) :=
  Matrix.normedAddCommGroup

open scoped Matrix.Norms.Elementwise in
private instance {m n : Type u} [Fintype m] [Fintype n] :
    NormedSpace ℝ (EntryMatrix m n) :=
  Matrix.normedSpace

private instance {m n : Type u} [Fintype m] [Fintype n] :
    FiniteDimensional ℝ (EntryMatrix m n) :=
  inferInstanceAs (FiniteDimensional ℝ (Matrix m n ℂ))

private def OperatorMatrix (m n : Type u) := Matrix m n ℂ

private instance {m n : Type u} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] : NormedAddCommGroup (OperatorMatrix m n) :=
  Matrix.instL2OpNormedAddCommGroup

open scoped Matrix.Norms.L2Operator in
private instance {m n : Type u} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] : NormedSpace ℝ (OperatorMatrix m n) :=
  inferInstanceAs (NormedSpace ℝ (Matrix m n ℂ))

private instance {m n : Type u} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] : FiniteDimensional ℝ (OperatorMatrix m n) :=
  inferInstanceAs (FiniteDimensional ℝ (Matrix m n ℂ))

/-- The real-linear identity between the two normed views of the same matrix. -/
private def matrixNormEquiv (m n : Type u) [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] : EntryMatrix m n ≃L[ℝ] OperatorMatrix m n :=
  (show EntryMatrix m n ≃ₗ[ℝ] OperatorMatrix m n from
    { toFun := fun A => A
      invFun := fun A => A
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }).toContinuousLinearEquiv

theorem the_actual_physical_matrix_jets_read_the_same_operator_norm :
    ExpectedActualPhysicalMatrixJetsReadTheSameOperatorNorm.{u} := by
  intro m n _ _ _ _ U K f F hU hKU h
  let fₑ : ℕ → E4 → EntryMatrix m n := f
  let Fₑ : E4 → EntryMatrix m n := F
  change ContDiffOn ℝ 1 Fₑ U ∧ (∀ a, ContDiffOn ℝ 1 (fₑ a) U) ∧
    TendstoUniformlyOn fₑ Fₑ atTop K ∧
    (∀ i, TendstoUniformlyOn (fun a => derivativeRow (fₑ a) i) (derivativeRow Fₑ i) atTop K) at h
  obtain ⟨hF, hf, hUniform, hRows⟩ := h
  let L := (matrixNormEquiv m n).toContinuousLinearMap
  change (ContDiffOn ℝ 1 (L ∘ Fₑ) U ∧ (∀ a, ContDiffOn ℝ 1 (L ∘ fₑ a) U) ∧
    TendstoUniformlyOn (fun a => L ∘ fₑ a) (L ∘ Fₑ) atTop K ∧
    (∀ i, TendstoUniformlyOn (fun a => derivativeRow (L ∘ fₑ a) i)
      (derivativeRow (L ∘ Fₑ) i) atTop K)) ∧
    ∀ i x, x ∈ U →
      derivativeRow (L ∘ Fₑ) i x = L (derivativeRow Fₑ i x) ∧
      ∀ a, derivativeRow (L ∘ fₑ a) i x = L (derivativeRow (fₑ a) i x)
  have hRead {g : E4 → EntryMatrix m n} (hg : ContDiffOn ℝ 1 g U)
      (i : Fin 4) (x : E4) (hx : x ∈ U) :
      derivativeRow (L ∘ g) i x = L (derivativeRow g i x) := by
    have hd := (hg.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)
    rw [derivativeRow, derivativeRow, (L.hasFDerivAt.comp x hd.hasFDerivAt).fderiv]
    rfl
  refine ⟨⟨L.contDiff.comp_contDiffOn hF, fun a => L.contDiff.comp_contDiffOn (hf a),
    L.uniformContinuous.comp_tendstoUniformlyOn hUniform, ?_⟩,
    fun i x hx => ⟨hRead hF i x hx, fun a => hRead (hf a) i x hx⟩⟩
  intro i
  exact ((L.uniformContinuous.comp_tendstoUniformlyOn (hRows i)).congr
    (Eventually.of_forall fun a x hx => (hRead (hf a) i x (hKU hx)).symm)).congr_right
      (fun x hx => (hRead hF i x (hKU hx)).symm)

open scoped Matrix.Norms.L2Operator in
private theorem nativeProjection_opNorm_le_one {I : Type u} [Fintype I] [DecidableEq I]
    {A : AmbientMatrix I} (hA : IsNativeProjection A) : ‖A‖ ≤ 1 := by
  have hSquare := Matrix.l2_opNorm_conjTranspose_mul_self A
  rw [hA.1, hA.2.1] at hSquare
  by_contra! h
  nlinarith [mul_pos (zero_lt_one.trans h) (sub_pos.mpr h)]

theorem the_actual_stage_projection_read_keeps_its_same_native_operator_bound :
    ExpectedActualStageProjectionReadKeepsItsSameNativeOperatorBound.{u} := by
  intro I _ _ Ω O ψ g P hΩ hCover hO hψ hSupport hPos hCocycle hContinuous hLocal
  have hOperatorContinuous (a : ℕ) (i j : I) :
      ContinuousOn (fun x => (g a i j x : Matrix2) : E4 → OperatorMatrix (Fin 2) (Fin 2))
        (O i ∩ O j) :=
    (matrixNormEquiv (Fin 2) (Fin 2)).continuous.comp_continuousOn (hContinuous a i j)
  obtain ⟨Q, _, hNative, _, hUnique⟩ :=
    OriginalStageCocyclesReachTheirActualCommonPolarBundle.the_actual_finite_stage_cocycles_have_their_same_native_projections
      I O Ω ψ g hΩ hCover hO hψ hSupport hPos hCocycle hOperatorContinuous
  intro a x hx
  have hP : IsNativeProjection (P a x) := (hUnique P hLocal a hx) ▸ hNative a x hx
  exact ⟨hP, nativeProjection_opNorm_le_one hP⟩

end KnotHolonomy.ProofExecution20261113.OriginalPhysicalStageJetsKeepTheirActualOperatorNorm
