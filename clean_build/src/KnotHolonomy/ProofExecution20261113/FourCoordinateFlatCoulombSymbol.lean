import KnotHolonomy.FullContracts20261013.ASDGeometry
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Data.Matrix.Mul
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic

noncomputable section

open KnotHolonomy.FullContracts20261013
open scoped Matrix BigOperators

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option debug.skipKernelTC false
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096

namespace KnotHolonomy.ProofExecution20261113.FourCoordinateFlatCoulombSymbol

private def recordBoundary (stage : String) : IO Unit := do
  let stamp ← IO.monoMsNow
  let message := s!"B284:{stage}:NOT_PASS {stamp}"
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_d24e6e00d0ab_B284_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else if (cwd.parent.bind (fun p => p.fileName)) == some "B284" then
    IO.FS.withFile "B284_RESIDENT_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  let out ← IO.getStderr
  out.putStrLn message
  out.flush

run_cmd recordBoundary "BEGIN"

theorem flat_coulomb_symbol_normal_products :
  ∀ ξ : Fin 4 → ℝ,
    let D : Matrix (Fin 4) (Fin 4) ℝ :=
      !![-ξ 0, -ξ 1, -ξ 2, -ξ 3;
         -ξ 1,  ξ 0, -ξ 3,  ξ 2;
         -ξ 2,  ξ 3,  ξ 0, -ξ 1;
         -ξ 3, -ξ 2,  ξ 1,  ξ 0];
    let q : ℝ := ∑ k : Fin 4, (ξ k) ^ 2;
    (∀ v : Fin 4 → ℝ,
      let wedge := fun a : Fin 6 =>
        ξ (ASDGeometry.pairFirst a) * v (ASDGeometry.pairSecond a) -
        ξ (ASDGeometry.pairSecond a) * v (ASDGeometry.pairFirst a);
      let pairs : Fin 3 → Fin 6 := ![0, 1, 2];
      (D *ᵥ v) 0 = -(∑ k : Fin 4, ξ k * v k) ∧
      ∀ i : Fin 3,
        (D *ᵥ v) i.succ = wedge (pairs i) + wedge (ASDGeometry.complementaryPair (pairs i))) ∧
    D.transpose * D = Matrix.diagonal (fun _ : Fin 4 => q) ∧
    D * D.transpose = Matrix.diagonal (fun _ : Fin 4 => q) := by
  intro ξ D q
  refine ⟨?_, ?_, ?_⟩
  · intro v wedge pairs
    constructor
    · norm_num [D, Matrix.mulVec, dotProduct, Fin.sum_univ_succ] <;> ring
    · intro i
      fin_cases i <;>
        norm_num [D, wedge, pairs, ASDGeometry.pairFirst, ASDGeometry.pairSecond,
          ASDGeometry.complementaryPair, Matrix.mulVec, dotProduct, Fin.sum_univ_succ] <;> ring
  all_goals
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;>
      norm_num [D, q, Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply,
        Fin.sum_univ_succ] <;> ring

run_cmd recordBoundary "EXACT_ORIENTED_ROWS_AND_BOTH_NORMAL_PRODUCTS_END"

end KnotHolonomy.ProofExecution20261113.FourCoordinateFlatCoulombSymbol

run_cmd IO.eprintln "B284:SOURCE_EOF:NOT_PASS"
