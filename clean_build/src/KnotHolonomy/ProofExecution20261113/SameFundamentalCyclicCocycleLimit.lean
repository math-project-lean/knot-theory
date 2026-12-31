import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Algebra.Group.Matrix
import Mathlib.Topology.Algebra.Star.Unitary
import Mathlib.LinearAlgebra.UnitaryGroup

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false

namespace KnotHolonomy.ProofExecution20261113.SameFundamentalCyclicCocycleLimit

open Filter Set
open scoped Topology

universe u v w

private def recordBoundary (stage : String) : IO Unit := do
  let stamp ← IO.monoMsNow
  let message := s!"B537:{stage}:NOT_PASS {stamp}"
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_ead8cc126a69_B537_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else if (cwd.parent.bind (fun p => p.fileName)) == some "B537" then
    IO.FS.withFile "B537_RESIDENT_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  let out ← IO.getStderr
  out.putStrLn message
  out.flush

run_cmd recordBoundary "BEGIN"

private theorem isClosed_rankTwo_specialUnitary :
    IsClosed (Matrix.specialUnitaryGroup (Fin 2) ℂ : Set (Matrix (Fin 2) (Fin 2) ℂ)) := by
  have det_continuous : Continuous (Matrix.det : Matrix (Fin 2) (Fin 2) ℂ → ℂ) := by
    rw [show (Matrix.det : Matrix (Fin 2) (Fin 2) ℂ → ℂ) =
        (fun A => A 0 0 * A 1 1 - A 0 1 * A 1 0) from funext Matrix.det_fin_two]
    fun_prop
  have fiber_closed :
      IsClosed (Matrix.det ⁻¹' ({1} : Set ℂ) : Set (Matrix (Fin 2) (Fin 2) ℂ)) :=
    isClosed_singleton.preimage det_continuous
  rw [show (Matrix.specialUnitaryGroup (Fin 2) ℂ : Set (Matrix (Fin 2) (Fin 2) ℂ)) =
      (unitary (Matrix (Fin 2) (Fin 2) ℂ) : Set _) ∩ Matrix.det ⁻¹' ({1} : Set ℂ) by
    ext A
    exact (Matrix.mem_specialUnitaryGroup_iff (A := A)).trans
      (by rfl)]
  exact isClosed_unitary.inter fiber_closed

theorem same_fundamental_matrix_limit_preserves_cocycle_and_deck_laws :
  ∀ (X : Type u) [TopologicalSpace X] (I : Type v) (G : Type w)
  [Group G] [MulAction G X] [MulAction G I] (U : I → Set X),
  let M := Matrix (Fin 2) (Fin 2) ℂ;
  ∀ (hn : ℕ → I → I → X → M) (kn : ℕ → G → I → X → M)
    (h : I → I → X → M) (k : G → I → X → M),
  (∀ (g : G) (i : I) (x : X), x ∈ U i → g • x ∈ U (g • i)) →
  (∀ i j x, x ∈ U i → x ∈ U j → Tendsto (fun n => hn n i j x) atTop (𝓝 (h i j x))) →
  (∀ g i x, x ∈ U i → Tendsto (fun n => kn n g i x) atTop (𝓝 (k g i x))) →
  (∀ n,
    (∀ i j x, x ∈ U i → x ∈ U j → hn n i j x ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) ∧
    (∀ g i x, x ∈ U i → kn n g i x ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) ∧
    (∀ i x, x ∈ U i → hn n i i x = 1) ∧
    (∀ i j l x, x ∈ U i → x ∈ U j → x ∈ U l →
      hn n i j x * hn n j l x = hn n i l x) ∧
    (∀ i x, x ∈ U i → kn n (1 : G) i x = 1) ∧
    (∀ g d i x, x ∈ U i → kn n (g * d) i x = kn n g (d • i) (d • x) * kn n d i x) ∧
    (∀ g i j x, x ∈ U i → x ∈ U j →
      kn n g i x * hn n i j x = hn n (g • i) (g • j) (g • x) * kn n g j x)) →
    (∀ i j x, x ∈ U i → x ∈ U j → h i j x ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) ∧
    (∀ g i x, x ∈ U i → k g i x ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) ∧
    (∀ i x, x ∈ U i → h i i x = 1) ∧
    (∀ i j l x, x ∈ U i → x ∈ U j → x ∈ U l →
      h i j x * h j l x = h i l x) ∧
    (∀ i x, x ∈ U i → k (1 : G) i x = 1) ∧
    (∀ g d i x, x ∈ U i → k (g * d) i x = k g (d • i) (d • x) * k d i x) ∧
    (∀ g i j x, x ∈ U i → x ∈ U j →
      k g i x * h i j x = h (g • i) (g • j) (g • x) * k g j x) := by
  intro X _ I G _ _ _ U M hn kn h k hShift hLimit kLimit hStage
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j x hi hj
    exact isClosed_rankTwo_specialUnitary.mem_of_tendsto (hLimit i j x hi hj)
      (Eventually.of_forall fun n => (hStage n).1 i j x hi hj)
  · intro g i x hi
    exact isClosed_rankTwo_specialUnitary.mem_of_tendsto (kLimit g i x hi)
      (Eventually.of_forall fun n => (hStage n).2.1 g i x hi)
  · intro i x hi
    exact tendsto_nhds_unique_of_forall (hLimit i i x hi hi) tendsto_const_nhds
      (fun n => (hStage n).2.2.1 i x hi)
  · intro i j l x hi hj hl
    exact tendsto_nhds_unique_of_forall
      ((hLimit i j x hi hj).mul (hLimit j l x hj hl)) (hLimit i l x hi hl)
      (fun n => (hStage n).2.2.2.1 i j l x hi hj hl)
  · intro i x hi
    exact tendsto_nhds_unique_of_forall (kLimit 1 i x hi) tendsto_const_nhds
      (fun n => (hStage n).2.2.2.2.1 i x hi)
  · intro g d i x hi
    have hdi : d • x ∈ U (d • i) := hShift d i x hi
    exact tendsto_nhds_unique_of_forall (kLimit (g * d) i x hi)
      ((kLimit g (d • i) (d • x) hdi).mul (kLimit d i x hi))
      (fun n => (hStage n).2.2.2.2.2.1 g d i x hi)
  · intro g i j x hi hj
    have hgi : g • x ∈ U (g • i) := hShift g i x hi
    have hgj : g • x ∈ U (g • j) := hShift g j x hj
    exact tendsto_nhds_unique_of_forall ((kLimit g i x hi).mul (hLimit i j x hi hj))
      ((hLimit (g • i) (g • j) (g • x) hgi hgj).mul (kLimit g j x hj))
      (fun n => (hStage n).2.2.2.2.2.2 g i j x hi hj)

run_cmd recordBoundary "SAME_SU2_AND_DECK_LAWS"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.SameFundamentalCyclicCocycleLimit
