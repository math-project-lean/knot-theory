import Mathlib.Geometry.Manifold.VectorBundle.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Module.Alternating.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Calculus.ContDiff.Operations

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false

namespace KnotHolonomy.ProofExecution20261113.SameFundamentalSmoothNormAndDeterminant

open Set Filter Bundle Manifold
open scoped Topology ContDiff Manifold InnerProductSpace

universe u v

private def recordBoundary (stage : String) : IO Unit := do
  let stamp ← IO.monoMsNow
  let message := s!"B542:{stage}:NOT_PASS {stamp}"
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_893385c8654c_B542_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else if (cwd.parent.bind (fun p => p.fileName)) == some "B542" then
    IO.FS.withFile "B542_RESIDENT_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  let out ← IO.getStderr
  out.putStrLn message
  out.flush

run_cmd recordBoundary "BEGIN"

private theorem determinant_polynomial_smooth :
    ContDiff ℝ ∞ (fun p : EuclideanSpace ℂ (Fin 2) × EuclideanSpace ℂ (Fin 2) =>
      p.1 0 * p.2 1 - p.1 1 * p.2 0) := by
  have coord (i : Fin 2) : ContDiff ℝ ∞ (fun v : EuclideanSpace ℂ (Fin 2) => v i) :=
    ((EuclideanSpace.proj (𝕜 := ℂ) i).restrictScalars ℝ).contDiff
  exact (((coord 0).comp contDiff_fst).mul ((coord 1).comp contDiff_snd)).sub
    (((coord 1).comp contDiff_fst).mul ((coord 0).comp contDiff_snd))

run_cmd recordBoundary "MODEL_DETERMINANT_POLYNOMIAL"


theorem same_smooth_bundle_norm_square_and_normalized_determinant_are_smooth :
  let E := EuclideanSpace ℝ (Fin 4);
let F := EuclideanSpace ℂ (Fin 2);
∀ (X : Type u) [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  (I : Type v) (Z : VectorBundleCore ℝ X F I) (Zℂ : VectorBundleCore ℂ X F I)
  (smoothZ : Z.IsContMDiff 𝓘(ℝ, E) ∞)
  (Δ : F [⋀^Fin 2]→L[ℂ] ℂ),
  letI : Z.IsContMDiff 𝓘(ℝ, E) ∞ := smoothZ;
  Z.toFiberBundleCore = Zℂ.toFiberBundleCore →
  (∀ i j x, Z.coordChange i j x = (Zℂ.coordChange i j x).restrictScalars ℝ) →
  (∀ v w : F, Δ ![v,w] = v 0 * w 1 - v 1 * w 0) →
  (∀ i j x, x ∈ Z.baseSet i → x ∈ Z.baseSet j → ∀ v w : F,
    inner ℂ (Zℂ.coordChange i j x v) (Zℂ.coordChange i j x w) = inner ℂ v w ∧
    Δ ![Zℂ.coordChange i j x v,Zℂ.coordChange i j x w] = Δ ![v,w]) →
    ContMDiff (𝓘(ℝ, E).prod 𝓘(ℝ, F)) 𝓘(ℝ, ℝ) ∞
      (fun p : Z.TotalSpace => (@Norm.norm F (inferInstanceAs (Norm F)) (show F from p.snd)) ^ 2) ∧
    (∀ (σ τ : ∀ x : X, Z.Fiber x),
      ContMDiff 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, F)) ∞
        (fun x => (⟨x, σ x⟩ : Z.TotalSpace)) →
      ContMDiff 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, F)) ∞
        (fun x => (⟨x, τ x⟩ : Z.TotalSpace)) →
      ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℂ) ∞ (fun x => Δ ![(σ x : F),(τ x : F)])) := by
  intro E F X _ _ _ I Z Zℂ smoothZ Δ _hShared hScalars hDet hPres
  have : Z.IsContMDiff 𝓘(ℝ, E) ∞ := smoothZ
  have hNorm (i : I) (x : X) (hx : x ∈ Z.baseSet i) (v : F) :
      ‖Z.coordChange (Z.indexAt x) i x v‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [hScalars, ContinuousLinearMap.coe_restrictScalars']
    have h := (hPres (Z.indexAt x) i x (Z.mem_baseSet_at x) hx v v).1
    simpa only [inner_self_eq_norm_sq] using congrArg (RCLike.re : ℂ → ℝ) h
  have hDetChart (i : I) (x : X) (hx : x ∈ Z.baseSet i) (v w : F) :
      Δ ![Z.coordChange (Z.indexAt x) i x v, Z.coordChange (Z.indexAt x) i x w] = Δ ![v, w] := by
    rw [hScalars]
    exact (hPres (Z.indexAt x) i x (Z.mem_baseSet_at x) hx v w).2
  refine ⟨?_, ?_⟩
  · intro p
    let i := Z.indexAt p.proj
    let e := Z.localTriv i
    have : MemTrivializationAtlas e := ⟨⟨i, rfl⟩⟩
    have hp : p ∈ e.source := (Z.mem_localTriv_source i p).2 (Z.mem_baseSet_at p.proj)
    have hLocal : ContMDiffAt (𝓘(ℝ, E).prod 𝓘(ℝ, F)) 𝓘(ℝ, F) ∞
        (fun q : Z.TotalSpace => (e q).2) p :=
      ((e.contMDiffAt_iff (f := id) hp).mp contMDiffAt_id).2
    have hSq : ContDiff ℝ ∞ (fun v : F => ‖v‖ ^ 2) := contDiff_norm_sq ℂ
    apply (hSq.comp_contMDiffAt hLocal).congr_of_eventuallyEq
    filter_upwards [e.open_source.mem_nhds hp] with q hq
    have hqi := (Z.mem_localTriv_source i q).mp hq
    change ‖(show F from q.snd)‖ ^ 2 =
      ‖Z.coordChange (Z.indexAt q.proj) i q.proj q.snd‖ ^ 2
    exact (hNorm i q.proj hqi q.snd).symm
  · intro σ τ hσ hτ x
    let i := Z.indexAt x
    let e := Z.localTriv i
    have : MemTrivializationAtlas e := ⟨⟨i, rfl⟩⟩
    have hx : x ∈ Z.baseSet i := Z.mem_baseSet_at x
    let s (y : X) : F := (e (⟨y, σ y⟩ : Z.TotalSpace)).2
    let t (y : X) : F := (e (⟨y, τ y⟩ : Z.TotalSpace)).2
    have hs : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ s x :=
      (e.contMDiffAt_section_iff (s := σ) hx).mp (hσ x)
    have ht : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ t x :=
      (e.contMDiffAt_section_iff (s := τ) hx).mp (hτ x)
    have hp := determinant_polynomial_smooth.comp_contMDiffAt (hs.prodMk_space ht)
    apply hp.congr_of_eventuallyEq
    filter_upwards [(Z.isOpen_baseSet i).mem_nhds hx] with y hy
    change Δ ![(σ y : F), (τ y : F)] =
      s y 0 * t y 1 - s y 1 * t y 0
    rw [← hDet]
    change Δ ![(σ y : F), (τ y : F)] =
      Δ ![Z.coordChange (Z.indexAt y) i y (σ y), Z.coordChange (Z.indexAt y) i y (τ y)]
    exact (hDetChart i y hy (σ y) (τ y)).symm

run_cmd recordBoundary "SAME_NORM_AND_DETERMINANT_CHART_GERMS"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.SameFundamentalSmoothNormAndDeterminant
