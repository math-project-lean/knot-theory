import Mathlib.Geometry.Manifold.VectorBundle.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.Analysis.Normed.Module.FiniteDimension

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false

namespace KnotHolonomy.ProofExecution20261113.SameFundamentalSmoothComplexBundleCore

open Filter Set Bundle Manifold
open scoped Topology ContDiff Manifold Matrix.Norms.Operator

universe u v

private def recordBoundary (stage : String) : IO Unit := do
  let stamp ← IO.monoMsNow
  let message := s!"B538:{stage}:NOT_PASS {stamp}"
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_046e9c00e3e7_B538_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else if (cwd.parent.bind (fun p => p.fileName)) == some "B538" then
    IO.FS.withFile "B538_RESIDENT_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  let out ← IO.getStderr
  out.putStrLn message
  out.flush

run_cmd recordBoundary "BEGIN"

private abbrev Fiber := EuclideanSpace ℂ (Fin 2)
private abbrev MatrixTwo := Matrix (Fin 2) (Fin 2) ℂ

private def complexAction :
    (Fin 2 → Fin 2 → ℂ) →L[ℂ] (Fiber →L[ℂ] Fiber) :=
  ((LinearMap.toContinuousLinearMap (𝕜 := ℂ) (E := Fiber) (F' := Fiber)).toLinearMap.comp
    ((Matrix.toEuclideanLin : MatrixTwo ≃ₗ[ℂ] (Fiber →ₗ[ℂ] Fiber)).toLinearMap.comp
      (Matrix.ofLinearEquiv ℂ).toLinearMap)).toContinuousLinearMap

private def realAction :
    (Fin 2 → Fin 2 → ℂ) →L[ℝ] (Fiber →L[ℝ] Fiber) :=
  ((ContinuousLinearMap.restrictScalarsₗ ℂ Fiber Fiber ℝ ℝ).comp
    (complexAction.restrictScalars ℝ).toLinearMap).toContinuousLinearMap

private theorem matrixAction_one (v : Fiber) :
    (Matrix.toEuclideanLin (1 : MatrixTwo)).toContinuousLinearMap v = v := by
  change (Matrix.toLpLin 2 2 (1 : MatrixTwo)) v = v
  rw [Matrix.toLpLin_one]
  rfl

private theorem matrixAction_mul (A B : MatrixTwo) (v : Fiber) :
    (Matrix.toEuclideanLin A).toContinuousLinearMap
      ((Matrix.toEuclideanLin B).toContinuousLinearMap v) =
      (Matrix.toEuclideanLin (A * B)).toContinuousLinearMap v := by
  change (Matrix.toLpLin 2 2 A) ((Matrix.toLpLin 2 2 B) v) =
    (Matrix.toLpLin 2 2 (A * B)) v
  rw [Matrix.toLpLin_mul_same]
  rfl


theorem same_rank_two_matrix_cocycle_builds_one_smooth_bundle_core :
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
  ∃ (Zℝ : VectorBundleCore ℝ X F ι) (Zℂ : VectorBundleCore ℂ X F ι),
    Zℝ.baseSet = U ∧ Zℂ.baseSet = U ∧
    Zℝ.indexAt = indexAt ∧ Zℂ.indexAt = indexAt ∧
    (∀ i j x, Zℂ.coordChange i j x = (Matrix.toEuclideanLin (h j i x)).toContinuousLinearMap) ∧
    (∀ i j x, Zℝ.coordChange i j x = (Zℂ.coordChange i j x).restrictScalars ℝ) ∧
    Zℝ.toFiberBundleCore = Zℂ.toFiberBundleCore ∧
    Zℝ.IsContMDiff 𝓘(ℝ, E) ∞ := by
  intro E F M X _ _ _ ι U indexAt h hOpen hAt hOne hComp hEntries
  have hCoefficients (i j : ι) :
      ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, Fin 2 → Fin 2 → ℂ) ∞
        (fun x a b => h j i x a b) (U i ∩ U j) := by
    apply contMDiffOn_pi_space.mpr
    intro a
    apply contMDiffOn_pi_space.mpr
    intro b
    simpa only [Set.inter_comm] using hEntries j i a b
  have hComplexContinuous (i j : ι) :
      ContinuousOn (fun x => (Matrix.toEuclideanLin (h j i x)).toContinuousLinearMap)
        (U i ∩ U j) := by
    change ContinuousOn (fun x => complexAction (fun a b => h j i x a b)) (U i ∩ U j)
    exact complexAction.continuous.comp_continuousOn (hCoefficients i j).continuousOn
  have hRealSmooth (i j : ι) :
      ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, F →L[ℝ] F) ∞
        (fun x => ((Matrix.toEuclideanLin (h j i x)).toContinuousLinearMap).restrictScalars ℝ)
          (U i ∩ U j) := by
    change ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, Fiber →L[ℝ] Fiber) ∞
      (fun x => realAction (fun a b => h j i x a b)) (U i ∩ U j)
    exact realAction.contMDiff.comp_contMDiffOn (hCoefficients i j)
  let Zℂ : VectorBundleCore ℂ X F ι :=
    { baseSet := U
      isOpen_baseSet := hOpen
      indexAt := indexAt
      mem_baseSet_at := hAt
      coordChange := fun i j x => (Matrix.toEuclideanLin (h j i x)).toContinuousLinearMap
      coordChange_self := by
        intro i x hx v
        rw [hOne i x hx]
        exact matrixAction_one v
      continuousOn_coordChange := hComplexContinuous
      coordChange_comp := by
        intro i j k x hx v
        rw [matrixAction_mul, hComp k j i x hx.2 hx.1.2 hx.1.1] }
  let Zℝ : VectorBundleCore ℝ X F ι :=
    { baseSet := U
      isOpen_baseSet := hOpen
      indexAt := indexAt
      mem_baseSet_at := hAt
      coordChange := fun i j x => (Zℂ.coordChange i j x).restrictScalars ℝ
      coordChange_self := fun i x hx v => Zℂ.coordChange_self i x hx v
      continuousOn_coordChange := fun i j => (hRealSmooth i j).continuousOn
      coordChange_comp := fun i j k x hx v => Zℂ.coordChange_comp i j k x hx v }
  refine ⟨Zℝ, Zℂ, rfl, rfl, rfl, rfl, ?_, ?_, rfl, ?_⟩
  · intro i j x
    rfl
  · intro i j x
    rfl
  · exact ⟨hRealSmooth⟩

run_cmd recordBoundary "SAME_REAL_COMPLEX_FIBER_CORE"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.SameFundamentalSmoothComplexBundleCore
