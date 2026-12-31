import KnotHolonomy.ProofExecution20261113.SameFundamentalSmoothComplexBundleCore
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Module.Alternating.Basic
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false

namespace KnotHolonomy.ProofExecution20261113.SameFundamentalHermitianDeterminantTransitions

open Filter Set Bundle Manifold
open scoped Topology ContDiff Manifold Matrix.Norms.Operator InnerProductSpace BigOperators Matrix

universe u v

private def recordBoundary (stage : String) : IO Unit := do
  let stamp ← IO.monoMsNow
  let message := s!"B540:{stage}:NOT_PASS {stamp}"
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_8071125b5064_B540_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else if (cwd.parent.bind (fun p => p.fileName)) == some "B540" then
    IO.FS.withFile "B540_RESIDENT_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  let out ← IO.getStderr
  out.putStrLn message
  out.flush

run_cmd recordBoundary "BEGIN"

private abbrev Fiber := EuclideanSpace ℂ (Fin 2)
private abbrev RankTwoMatrix := Matrix (Fin 2) (Fin 2) ℂ

private def coordinates : Fiber →ₗ[ℂ] (Fin 2 → ℂ) :=
  WithLp.linearEquiv 2 ℂ (Fin 2 → ℂ)

private def detAlt : Fiber [⋀^Fin 2]→ₗ[ℂ] ℂ :=
  (Matrix.detRowAlternating : (Fin 2 → ℂ) [⋀^Fin 2]→ₗ[ℂ] ℂ).compLinearMap coordinates

private theorem detAlt_pair (v w : Fiber) :
    detAlt ![v, w] = v 0 * w 1 - v 1 * w 0 := by
  calc
    detAlt ![v, w] = (Matrix.of (fun i j => (![v, w] i) j)).det := rfl
    _ = v 0 * w 1 - v 1 * w 0 := Matrix.det_fin_two _

private theorem detAlt_gram (v w : Fiber) :
    ‖detAlt ![v, w]‖ ^ 2 = ‖v‖ ^ 2 * ‖w‖ ^ 2 - ‖inner ℂ v w‖ ^ 2 := by
  rw [detAlt_pair, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, PiLp.inner_apply]
  simp only [Fin.sum_univ_two, RCLike.inner_apply', Complex.sq_norm,
    Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.add_re,
    Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im]
  ring

private theorem detAlt_bound (m : Fin 2 → Fiber) : ‖detAlt m‖ ≤ 1 * ∏ i, ‖m i‖ := by
  have hm : m = ![m 0, m 1] := by
    ext i
    fin_cases i <;> rfl
  rw [hm]
  have h := detAlt_gram (m 0) (m 1)
  have hs : ‖detAlt ![m 0, m 1]‖ ^ 2 ≤ (‖m 0‖ * ‖m 1‖) ^ 2 := by
    calc
      ‖detAlt ![m 0, m 1]‖ ^ 2 ≤ ‖m 0‖ ^ 2 * ‖m 1‖ ^ 2 :=
        h.trans_le (sub_le_self _ (sq_nonneg _))
      _ = (‖m 0‖ * ‖m 1‖) ^ 2 := by ring
  simpa [Fin.prod_univ_two] using
    (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp hs

private def determinant : Fiber [⋀^Fin 2]→L[ℂ] ℂ :=
  detAlt.mkContinuous 1 detAlt_bound

private theorem determinant_pair (v w : Fiber) :
    determinant ![v, w] = v 0 * w 1 - v 1 * w 0 :=
  detAlt_pair v w

private theorem determinant_nonzero : determinant ≠ 0 := by
  intro h
  let v : Fiber := WithLp.toLp 2 ![(1 : ℂ), 0]
  let w : Fiber := WithLp.toLp 2 ![(0 : ℂ), 1]
  have hv := congrArg (fun f : Fiber [⋀^Fin 2]→L[ℂ] ℂ => f ![v, w]) h
  simp [determinant_pair, v, w] at hv

run_cmd recordBoundary "NORMALIZED_CONTINUOUS_DETERMINANT"

private abbrev action (A : RankTwoMatrix) : Fiber →L[ℂ] Fiber :=
  (Matrix.toEuclideanLin A).toContinuousLinearMap

private theorem inner_as_dotProduct (v w : Fiber) :
    inner ℂ v w = star (WithLp.ofLp v) ⬝ᵥ WithLp.ofLp w := by
  rw [PiLp.inner_apply]
  apply Finset.sum_congr rfl
  intro i _
  change inner ℂ (v i) (w i) = star (v i) * w i
  exact RCLike.inner_apply' _ _

private theorem action_preserves_inner (A : RankTwoMatrix)
    (hA : A ∈ Matrix.unitaryGroup (Fin 2) ℂ) (v w : Fiber) :
    inner ℂ (action A v) (action A w) = inner ℂ v w := by
  rw [inner_as_dotProduct, inner_as_dotProduct]
  change star (A *ᵥ WithLp.ofLp v) ⬝ᵥ (A *ᵥ WithLp.ofLp w) =
    star (WithLp.ofLp v) ⬝ᵥ WithLp.ofLp w
  have hu : Aᴴ * A = 1 := Matrix.mem_unitaryGroup_iff'.mp hA
  rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, hu, Matrix.vecMul_one]

private theorem action_preserves_determinant (A : RankTwoMatrix) (hA : A.det = 1) (v w : Fiber) :
    determinant ![action A v, action A w] = determinant ![v, w] := by
  let rows (v w : Fiber) : RankTwoMatrix := fun i j => (![v, w] i) j
  have hRows : rows (action A v) (action A w) = rows v w * Aᵀ := by
    ext i j
    fin_cases i
    · change (A *ᵥ WithLp.ofLp v) j = (WithLp.ofLp v ᵥ* Aᵀ) j
      exact congrFun (Matrix.vecMul_transpose A (WithLp.ofLp v)).symm j
    · change (A *ᵥ WithLp.ofLp w) j = (WithLp.ofLp w ᵥ* Aᵀ) j
      exact congrFun (Matrix.vecMul_transpose A (WithLp.ofLp w)).symm j
  change (rows (action A v) (action A w)).det = (rows v w).det
  rw [hRows, Matrix.det_mul, Matrix.det_transpose, hA, mul_one]


theorem same_fundamental_cores_preserve_hermitian_and_normalized_determinant :
  let E := EuclideanSpace ℝ (Fin 4);
let F := EuclideanSpace ℂ (Fin 2);
let M := Matrix (Fin 2) (Fin 2) ℂ;
∀ (X : Type u) [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  (ι : Type v) (U : ι → Set X) (indexAt : X → ι) (h : ι → ι → X → M),
  (∀ i, IsOpen (U i)) →
  (∀ x, x ∈ U (indexAt x)) →
  (∀ i x, x ∈ U i → h i i x = 1) →
  (∀ i j k x, x ∈ U i → x ∈ U j → x ∈ U k → h i j x * h j k x = h i k x) →
  (∀ i j (a b : Fin 2), ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, ℂ) ∞
    (fun x => h i j x a b) (U i ∩ U j)) →
  (∀ i j x, x ∈ U i → x ∈ U j → h i j x ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) →
  ∃ (Zℝ : VectorBundleCore ℝ X F ι) (Zℂ : VectorBundleCore ℂ X F ι),
    Zℝ.baseSet = U ∧ Zℂ.baseSet = U ∧
    Zℝ.indexAt = indexAt ∧ Zℂ.indexAt = indexAt ∧
    (∀ i j x, Zℂ.coordChange i j x = (Matrix.toEuclideanLin (h j i x)).toContinuousLinearMap) ∧
    (∀ i j x, Zℝ.coordChange i j x = (Zℂ.coordChange i j x).restrictScalars ℝ) ∧
    Zℝ.toFiberBundleCore = Zℂ.toFiberBundleCore ∧
    Zℝ.IsContMDiff 𝓘(ℝ, E) ∞    ∧ ∃ Δ : F [⋀^Fin 2]→L[ℂ] ℂ,
      (∀ v w : F, Δ ![v,w] = v 0 * w 1 - v 1 * w 0) ∧
      Δ ≠ 0 ∧
      (∀ v w : F, ‖Δ ![v,w]‖ ^ 2 =
        ‖v‖ ^ 2 * ‖w‖ ^ 2 - ‖inner ℂ v w‖ ^ 2) ∧
      (∀ i j x, x ∈ U i → x ∈ U j → ∀ v w : F,
        inner ℂ (Zℂ.coordChange i j x v) (Zℂ.coordChange i j x w) = inner ℂ v w ∧
        Δ ![Zℂ.coordChange i j x v, Zℂ.coordChange i j x w] = Δ ![v,w]) := by
  intro E F M X _ _ _ ι U indexAt h hOpen hAt hOne hComp hEntries hUnitary
  obtain ⟨Zℝ, Zℂ, hBaseℝ, hBaseℂ, hIndexℝ, hIndexℂ, hCoordℂ, hCoordℝ, hCore, hSmooth⟩ :=
    SameFundamentalSmoothComplexBundleCore.same_rank_two_matrix_cocycle_builds_one_smooth_bundle_core
      X ι U indexAt h hOpen hAt hOne hComp hEntries
  refine ⟨Zℝ, Zℂ, hBaseℝ, hBaseℂ, hIndexℝ, hIndexℂ, hCoordℂ, hCoordℝ, hCore, hSmooth,
    determinant, determinant_pair, determinant_nonzero, detAlt_gram, ?_⟩
  intro i j x hi hj v w
  have hSU := Matrix.mem_specialUnitaryGroup_iff.mp (hUnitary j i x hj hi)
  rw [hCoordℂ i j x]
  exact ⟨action_preserves_inner (h j i x) hSU.1 v w,
    action_preserves_determinant (h j i x) hSU.2 v w⟩

run_cmd recordBoundary "SAME_HERMITIAN_DETERMINANT_TRANSITIONS"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.SameFundamentalHermitianDeterminantTransitions
