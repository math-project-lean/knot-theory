import Mathlib.Topology.VectorBundle.Basic
import Mathlib.Basic.Complex.Basic
import Mathlib.Logic.Function.Iterate

noncomputable section
open Function Bundle
open scoped _root_.Topology

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192


private def b617Boundary (stage : String) : IO Unit := do
  let stamp ← IO.monoMsNow
  let message := s!"B617:{stage}:NOT_PASS {stamp}"
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_91ce43a4df2d_B617_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else if (cwd.parent.bind (fun p => p.fileName)) == some "B617" then
    IO.FS.withFile "B617_RESIDENT_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

run_cmd b617Boundary "BEGIN"

namespace KnotHolonomy.ProofExecution20261113.FiniteBundleTotalSpaceLiteralInverse

private theorem literal_inverse_value.{u, v, w}
    {X : Type u} {F : Type v} {V : X → Type w}
    [∀ p : X, AddCommMonoid (V p)] [∀ p : X, Module ℂ (V p)]
    (R : X → X) (D : (p : X) → V p ≃ₗ[ℂ] V (R p))
    (r p : X) (hr : R r = p) (z : V p) :
    Bundle.TotalSpace.mk' F (R r) (D r ((D r).symm (hr.symm ▸ z))) =
      Bundle.TotalSpace.mk' F p z := by
  subst p
  exact congrArg (Bundle.TotalSpace.mk' F (R r)) ((D r).apply_symm_apply z)

run_cmd b617Boundary "LITERAL_TRANSPORT"

theorem finite_total_bundle_lift_has_its_literal_right_inverse_and_continuity.{u, v, w} :
∀ (X : Type u) (F : Type v) (V : X → Type w)
  [∀ p : X, AddCommMonoid (V p)] [∀ p : X, Module ℂ (V p)]
  [TopologicalSpace (Bundle.TotalSpace F V)]
  (R Rinv : X → X) (hR : Function.RightInverse Rinv R)
  (D : (p : X) → V p ≃ₗ[ℂ] V (R p)),
  let T := Bundle.TotalSpace F V;
  let forward := fun q : T => Bundle.TotalSpace.mk' F (R q.proj) (D q.proj q.snd);
  let inverse := fun q : T =>
    Bundle.TotalSpace.mk' F (Rinv q.proj) ((D (Rinv q.proj)).symm ((hR q.proj).symm ▸ q.snd));
  ∀ (k : ℕ), 0 < k → Continuous forward → forward^[k] = id →
    Function.RightInverse inverse forward ∧ inverse = forward^[k-1] ∧ Continuous inverse
 := by
  intro X F V addV moduleV topology R Rinv hR D T forward inverse k hk hContinuous hPeriod
  have hRight : Function.RightInverse inverse forward := by
    rintro ⟨p, z⟩
    exact @literal_inverse_value X F V addV moduleV R D (Rinv p) p (hR p) z
  have hkSucc : (k - 1).succ = k := Nat.sub_add_cancel (Nat.succ_le_of_lt hk)
  have hCycle (q : T) : forward^[(k - 1).succ] q = q := by
    rw [hkSucc]
    exact congrFun hPeriod q
  have iterateLeft : Function.LeftInverse (forward^[k - 1]) forward := by
    intro q
    simpa only [Function.iterate_succ_apply] using hCycle q
  have iterateRight : Function.RightInverse (forward^[k - 1]) forward := by
    intro q
    simpa only [Function.iterate_succ_apply'] using hCycle q
  have hExact : inverse = forward^[k - 1] := by
    funext q
    exact iterateLeft.injective ((hRight q).trans (iterateRight q).symm)
  refine ⟨hRight, hExact, ?_⟩
  rw [hExact]
  exact hContinuous.iterate (k - 1)

run_cmd b617Boundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.FiniteBundleTotalSpaceLiteralInverse
