import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Geometry.Manifold.VectorBundle.Basic

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false

namespace KnotHolonomy.ProofExecution20261113.SameFundamentalSmoothCovariantDerivativeGlue

universe u v w

open Set
open Filter
open Manifold
open Bundle
open scoped Topology
open scoped Manifold
open scoped ContDiff

private def recordBoundary (stage : String) : IO Unit := do
  let stamp ← IO.monoMsNow
  let message := s!"B545:{stage}:NOT_PASS {stamp}"
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_a2c7a1021137_B545_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else if (cwd.parent.bind (fun p => p.fileName)) == some "B545" then
    IO.FS.withFile "B545_RESIDENT_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "BEGIN"

theorem same_fundamental_smooth_covariant_derivative_glues :
    let F := EuclideanSpace ℂ (Fin 2);
    ∀ (X : Type u) [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) X]
      [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ∞ X]
      (V : X → Type v) [∀ x : X, NormedAddCommGroup (V x)] [∀ x : X, NormedSpace ℝ (V x)]
      [TopologicalSpace (Bundle.TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V]
      [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))]
      (ι : Type w) (U : ι → Set X) (indexAt : X → ι)
      (C : ι → ((x : X) → V x) → (x : X) → TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) x →L[ℝ] V x),
      (∀ i : ι, IsOpen (U i)) →
      (∀ x : X, x ∈ U (indexAt x)) →
      (∀ i : ι, IsCovariantDerivativeOn F (C i) (U i)) →
      (∀ i : ι, ContMDiffCovariantDerivativeOn F ∞ (C i) (U i)) →
      (∀ (i j : ι) (σ : (x : X) → V x) (x : X), x ∈ U i → x ∈ U j →
        MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) (𝓘(ℝ, EuclideanSpace ℝ (Fin 4)).prod 𝓘(ℝ, F))
          (fun q : X => (⟨q, σ q⟩ : Bundle.TotalSpace F V)) x →
        C i σ x = C j σ x) →
      ∃ A : CovariantDerivative 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) F V,
        CovariantDerivative.ContMDiffCovariantDerivative A ∞ ∧
        ∀ (i : ι) (σ : (x : X) → V x) (x : X), x ∈ U i →
          MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) (𝓘(ℝ, EuclideanSpace ℝ (Fin 4)).prod 𝓘(ℝ, F))
            (fun q : X => (⟨q, σ q⟩ : Bundle.TotalSpace F V)) x →
          A σ x = C i σ x := by
  intro F X _ _ _ V _ _ _ _ _ _ ι U indexAt C hOpen hCover hCov hSmooth hOverlap
  classical
  let E := EuclideanSpace ℝ (Fin 4)
  let I := 𝓘(ℝ, E)
  let bundleSection (σ : (x : X) → V x) (x : X) : Bundle.TotalSpace F V :=
    ⟨x, σ x⟩
  let differentiable (σ : (x : X) → V x) (x : X) : Prop :=
    MDifferentiableAt I (I.prod 𝓘(ℝ, F)) (bundleSection σ) x
  -- A common totalized value is needed only when the input germ has no derivative.
  let normalized (i : ι) (σ : (x : X) → V x) (x : X) :
      TangentSpace I x →L[ℝ] V x := if differentiable σ x then C i σ x else 0
  have normalizedOverlap (i j : ι) (σ : (x : X) → V x) (x : X)
      (hxi : x ∈ U i) (hxj : x ∈ U j) : normalized i σ x = normalized j σ x := by
    by_cases hd : differentiable σ x
    · simpa only [normalized, if_pos hd] using hOverlap i j σ x hxi hxj hd
    · simp only [normalized, if_neg hd]
  let glued (σ : (x : X) → V x) (x : X) : TangentSpace I x →L[ℝ] V x :=
    normalized (indexAt x) σ x
  have gluedValue (i : ι) (σ : (x : X) → V x) (x : X)
      (hx : x ∈ U i) (hd : differentiable σ x) : glued σ x = C i σ x :=
    (normalizedOverlap (indexAt x) i σ x (hCover x) hx).trans (if_pos hd)
  run_tac do
    liftM (recordBoundary "COMPATIBLE_NORMALIZED_CONNECTIONS")
  have localLaw (i : ι) : IsCovariantDerivativeOn F glued (U i) := by
    constructor
    · intro σ τ x hσ hτ hx
      have hSum : differentiable (σ + τ) x := mdifferentiableAt_add_section hσ hτ
      rw [gluedValue i (σ + τ) x hx hSum, gluedValue i σ x hx hσ, gluedValue i τ x hx hτ]
      exact (hCov i).add hσ hτ hx
    · intro σ g x hσ hg hx
      have hProduct : differentiable (g • σ) x := hg.smul_section hσ
      rw [gluedValue i (g • σ) x hx hProduct, gluedValue i σ x hx hσ]
      exact (hCov i).leibniz hσ hg hx
  have covers : (⋃ i, U i) = Set.univ :=
    Set.eq_univ_of_forall fun x => Set.mem_iUnion.mpr ⟨indexAt x, hCover x⟩
  let A : CovariantDerivative I F V :=
    CovariantDerivative.ofIsCovariantDerivativeOnOfOpenCover localLaw covers
  refine ⟨A, ?_, ?_⟩
  · constructor
    constructor
    intro σ hσ
    have globalSmooth : ContMDiff I (I.prod 𝓘(ℝ, F)) ∞ (bundleSection σ) :=
      contMDiffOn_univ.mp hσ
    have globalDifferentiable (q : X) : differentiable σ q :=
      globalSmooth.mdifferentiableAt (by simp)
    intro x _
    let i := indexAt x
    have localSmooth := (hSmooth i).contMDiff (σ := σ) (hσ.mono (Set.subset_univ (U i)))
    have neighborhood : U i ∈ 𝓝 x := (hOpen i).mem_nhds (hCover x)
    let homSection
        (B : ((q : X) → V q) → (q : X) → TangentSpace I q →L[ℝ] V q) (q : X) :
        Bundle.TotalSpace (E →L[ℝ] F) (fun p : X => TangentSpace I p →L[ℝ] V p) :=
      ⟨q, B σ q⟩
    have agreesNear : homSection glued =ᶠ[𝓝 x] homSection (C i) :=
      Filter.eventuallyEq_of_mem neighborhood fun q hq =>
        congrArg (fun a => (⟨q, a⟩ : Bundle.TotalSpace (E →L[ℝ] F)
          (fun p : X => TangentSpace I p →L[ℝ] V p)))
          (gluedValue i σ q hq (globalDifferentiable q))
    exact ((localSmooth.contMDiffAt neighborhood).congr_of_eventuallyEq agreesNear).contMDiffWithinAt
  · run_tac do
      liftM (recordBoundary "GLOBAL_SMOOTH_CONNECTION")
    intro i σ x hx hd
    exact gluedValue i σ x hx hd

run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.SameFundamentalSmoothCovariantDerivativeGlue

