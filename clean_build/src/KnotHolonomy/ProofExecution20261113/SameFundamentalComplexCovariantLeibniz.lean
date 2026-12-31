import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Basic
import Mathlib.Geometry.Manifold.VectorBundle.MDifferentiable
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Matrix.Normed

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false

namespace KnotHolonomy.ProofExecution20261113.SameFundamentalComplexCovariantLeibniz

universe u v

open Set
open Filter
open Manifold
open Bundle
open scoped Topology
open scoped Manifold
open scoped ContDiff
open scoped Matrix.Norms.Operator

private def recordBoundary (stage : String) : IO Unit := do
  let stamp ← IO.monoMsNow
  let message := s!"B551:{stage}:NOT_PASS {stamp}"
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_2ee468435fbf_B551_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else if (cwd.parent.bind (fun p => p.fileName)) == some "B551" then
    IO.FS.withFile "B551_RESIDENT_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "BEGIN"

theorem same_fundamental_chart_connection_has_complex_leibniz :
    let E := EuclideanSpace ℝ (Fin 4);
    let I := 𝓘(ℝ, E);
    let F := EuclideanSpace ℂ (Fin 2);
    let M := Matrix (Fin 2) (Fin 2) ℂ;
    ∀ (X : Type u) [TopologicalSpace X] [ChartedSpace E X] [IsManifold I ∞ X]
      (ι : Type v) (Z : VectorBundleCore ℝ X F ι) (sm : Z.IsContMDiff I ∞)
      (h : ι → ι → X → M)
      (a : ι → Fin 2 → Fin 2 → (x : X) → TangentSpace I x →L[ℝ] ℂ),
      letI : Z.IsContMDiff I ∞ := sm;
      letI : ∀ x : X, NormedAddCommGroup (Z.Fiber x) :=
        fun _ => inferInstanceAs (NormedAddCommGroup F);
      letI : ∀ x : X, NormedSpace ℝ (Z.Fiber x) :=
        fun _ => inferInstanceAs (NormedSpace ℝ F);
      letI : ∀ x : X, NormedSpace ℂ (Z.Fiber x) :=
        fun _ => inferInstanceAs (NormedSpace ℂ F);
      let form := fun (i : ι) (x : X) (v : TangentSpace I x) =>
        Matrix.of (fun j k : Fin 2 => a i j k x v);
      let coord := fun (i : ι) (σ : (x : X) → Z.Fiber x) (x : X) =>
        ((Z.localTriv i) (⟨x, σ x⟩ : Z.TotalSpace)).2;
      ∀ A : CovariantDerivative I F Z.Fiber,
        (∀ i j x (v : F), Z.coordChange i j x v = Matrix.toEuclideanLin (h j i x) v) →
        (∀ (i : ι) (σ : (x : X) → Z.Fiber x) (x : X), x ∈ Z.baseSet i →
          MDifferentiableAt I (I.prod 𝓘(ℝ, F)) (fun y : X => (⟨y, σ y⟩ : Z.TotalSpace)) x →
          ∀ v : TangentSpace I x,
            ((Z.localTriv i) (⟨x, A σ x v⟩ : Z.TotalSpace)).2 =
              (show F from mfderiv I 𝓘(ℝ, F) (coord i σ) x v) +
              Matrix.toEuclideanLin (form i x v) (coord i σ x)) →
        ∀ (f : X → ℂ) (σ : (x : X) → Z.Fiber x) (x : X),
          MDifferentiableAt I 𝓘(ℝ, ℂ) f x →
          MDifferentiableAt I (I.prod 𝓘(ℝ, F)) (fun y : X => (⟨y, σ y⟩ : Z.TotalSpace)) x →
          ∀ v : TangentSpace I x,
            A (fun y => f y • σ y) x v = f x • A σ x v + mvfderiv I f x v • σ x := by
  intro E I F M X instX instChart instMan ι Z sm h a
  let _ : Z.IsContMDiff I ∞ := sm
  let _ : ∀ x : X, NormedAddCommGroup (Z.Fiber x) :=
    fun _ => inferInstanceAs (NormedAddCommGroup F)
  let _ : ∀ x : X, NormedSpace ℝ (Z.Fiber x) :=
    fun _ => inferInstanceAs (NormedSpace ℝ F)
  let _ : ∀ x : X, NormedSpace ℂ (Z.Fiber x) :=
    fun _ => inferInstanceAs (NormedSpace ℂ F)
  dsimp only
  intro A hTransition hConnection f σ x hf hσ v
  let i := Z.indexAt x
  have hx : x ∈ Z.baseSet i := Z.mem_baseSet_at x
  let _ : MemTrivializationAtlas (Z.localTriv i) := ⟨⟨i, rfl⟩⟩
  let read (y : X) (z : Z.Fiber y) : F :=
    ((Z.localTriv i) (⟨y, z⟩ : Z.TotalSpace)).2
  let coord (s : (y : X) → Z.Fiber y) (y : X) : F := read y (s y)
  have readValue (y : X) (z : Z.Fiber y) :
      read y z = Matrix.toEuclideanLin (h i (Z.indexAt y) y) z := by
    change ((Z.localTriv i) (⟨y, z⟩ : Z.TotalSpace)).2 = _
    rw [VectorBundleCore.localTriv_apply]
    exact hTransition (Z.indexAt y) i y z
  have readAdd (y : X) (z w : Z.Fiber y) : read y (z + w) = read y z + read y w := by
    rw [readValue y (z + w), readValue y z, readValue y w]
    exact map_add _ _ _
  have readSmul (y : X) (c : ℂ) (z : Z.Fiber y) : read y (c • z) = c • read y z := by
    rw [readValue y (c • z), readValue y z]
    let matrixAction := Matrix.toEuclideanLin (h i (Z.indexAt y) y)
    have sameScalar : (show F from (c • z : Z.Fiber y)) = c • (show F from z) := rfl
    exact (congrArg matrixAction sameScalar).trans (matrixAction.map_smul c (show F from z))
  have readInjective : Function.Injective (read x) := by
    intro z w eqRead
    calc
      z = (Z.localTriv i).symm x (read x z) :=
        ((Z.localTriv i).symm_apply_apply_mk hx z).symm
      _ = (Z.localTriv i).symm x (read x w) :=
        congrArg ((Z.localTriv i).symm x) eqRead
      _ = w := (Z.localTriv i).symm_apply_apply_mk hx w
  let τ (y : X) : Z.Fiber y := f y • σ y
  have hσCoord : MDifferentiableAt I 𝓘(ℝ, F) (coord σ) x :=
    ((Z.localTriv i).mdifferentiableAt_section_iff I σ hx).mp hσ
  have coordSmul (y : X) : coord τ y = f y • coord σ y :=
    readSmul y (f y) (σ y)
  run_tac do
    liftM (recordBoundary "COMPLEX_LINEAR_NATIVE_CHART")
  have chartDerivative {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
      {g : X → Y} {L : E →L[ℝ] Y} :
      HasMFDerivAt I 𝓘(ℝ, Y) g x L ↔
        ContinuousAt g x ∧
        HasFDerivAt (g ∘ (extChartAt I x).symm) L (extChartAt I x x) := by
    simp only [HasMFDerivAt, writtenInExtChartAt, extChartAt_model_space_eq_id,
      PartialEquiv.refl_coe, Function.id_comp, ModelWithCorners.range_eq_univ,
      hasFDerivWithinAt_univ]
    rfl
  let chart := extChartAt I x
  let df : E →L[ℝ] ℂ := mfderiv I 𝓘(ℝ, ℂ) f x
  let dσ : E →L[ℝ] F := mfderiv I 𝓘(ℝ, F) (coord σ) x
  let productDerivative : E →L[ℝ] F := f x • dσ + df.smulRight (coord σ x)
  have fChart : HasFDerivAt (f ∘ chart.symm) df (chart x) :=
    (chartDerivative.mp hf.hasMFDerivAt).2
  have σChart : HasFDerivAt (coord σ ∘ chart.symm) dσ (chart x) :=
    (chartDerivative.mp hσCoord.hasMFDerivAt).2
  have chartBack : chart.symm (chart x) = x := extChartAt_to_inv x
  have hProductChart : HasFDerivAt ((fun y => f y • coord σ y) ∘ chart.symm)
      productDerivative (chart x) := by
    have productInChart := fChart.smul σChart
    have functionValue :
        ((f ∘ chart.symm) • (coord σ ∘ chart.symm) : E → F) =
          ((fun y => f y • coord σ y) ∘ chart.symm) := rfl
    have fValue : (f ∘ chart.symm) (chart x) = f x := congrArg f chartBack
    have σValue : (coord σ ∘ chart.symm) (chart x) = coord σ x := congrArg (coord σ) chartBack
    rw [functionValue, fValue, σValue] at productInChart
    exact productInChart
  have hProduct : HasMFDerivAt I 𝓘(ℝ, F) (fun y => f y • coord σ y) x productDerivative :=
    chartDerivative.mpr ⟨hf.continuousAt.smul hσCoord.continuousAt, hProductChart⟩
  have hDerivative : HasMFDerivAt I 𝓘(ℝ, F) (coord τ) x productDerivative :=
    hProduct.congr_of_eventuallyEq_abuse (Filter.Eventually.of_forall coordSmul)
  have hτ : MDifferentiableAt I (I.prod 𝓘(ℝ, F)) (fun y : X => (⟨y, τ y⟩ : Z.TotalSpace)) x :=
    ((Z.localTriv i).mdifferentiableAt_section_iff I τ hx).mpr hDerivative.mdifferentiableAt
  have hDerivativeMap : (show E →L[ℝ] F from mfderiv I 𝓘(ℝ, F) (coord τ) x) = productDerivative :=
    hDerivative.mfderiv
  have hDerivativeValue :
      (show F from mfderiv I 𝓘(ℝ, F) (coord τ) x v) =
        f x • (show F from mfderiv I 𝓘(ℝ, F) (coord σ) x v) + mvfderiv I f x v • coord σ x :=
    DFunLike.congr_fun hDerivativeMap v
  run_tac do
    liftM (recordBoundary "REAL_DERIVATIVE_COMPLEX_PRODUCT")
  let m : M := Matrix.of (fun j k : Fin 2 => a i j k x v)
  have hAτ : read x (A τ x v) =
      (show F from mfderiv I 𝓘(ℝ, F) (coord τ) x v) + Matrix.toEuclideanLin m (coord τ x) :=
    hConnection i τ x hx hτ v
  have hAσ : read x (A σ x v) =
      (show F from mfderiv I 𝓘(ℝ, F) (coord σ) x v) + Matrix.toEuclideanLin m (coord σ x) :=
    hConnection i σ x hx hσ v
  let f₀ : ℂ := f x
  let df₀ : ℂ := mvfderiv I f x v
  let dτ₀ : F := mfderiv I 𝓘(ℝ, F) (coord τ) x v
  let dσ₀ : F := mfderiv I 𝓘(ℝ, F) (coord σ) x v
  let matrixAction : F →ₗ[ℂ] F := Matrix.toEuclideanLin m
  have hMatrix : matrixAction (coord τ x) = f₀ • matrixAction (coord σ x) :=
    (congrArg matrixAction (coordSmul x)).trans (matrixAction.map_smul f₀ (coord σ x))
  have hReadProduct :
      read x (f₀ • A σ x v + df₀ • σ x) =
        f₀ • read x (A σ x v) + df₀ • read x (σ x) :=
    (readAdd x _ _).trans (congrArg₂ (fun z w : F => z + w)
      (readSmul x f₀ (A σ x v)) (readSmul x df₀ (σ x)))
  change A τ x v = (f₀ • A σ x v + df₀ • σ x)
  apply readInjective
  calc
    read x (A τ x v) = dτ₀ + matrixAction (coord τ x) := hAτ
    _ = (f₀ • dσ₀ + df₀ • coord σ x) + f₀ • matrixAction (coord σ x) :=
      congrArg₂ (fun z w : F => z + w) hDerivativeValue hMatrix
    _ = f₀ • (dσ₀ + matrixAction (coord σ x)) + df₀ • coord σ x := by
      rw [smul_add]
      exact add_right_comm _ _ _
    _ = f₀ • read x (A σ x v) + df₀ • read x (σ x) :=
      congrArg (fun z : F => f₀ • z + df₀ • coord σ x) hAσ.symm
    _ = read x (f₀ • A σ x v + df₀ • σ x) := hReadProduct.symm

run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.SameFundamentalComplexCovariantLeibniz




