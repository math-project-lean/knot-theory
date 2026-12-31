import KnotHolonomy.ProofExecution20261113.S4NativeProjectedConnection
import KnotHolonomy.ProofExecution20261113.S4StereographicMetric
import KnotHolonomy.ProofExecution20261113.S4RoundVolume
import KnotHolonomy.ProofExecution20261113.S4NativeRoundL2Quotient
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.InnerProductSpace.LinearMap

noncomputable section

set_option linter.ambiguousOpen false
set_option linter.style.haveILetI false
open scoped KnotHolonomy.ProofExecution20261113.S4RoundVolume

namespace KnotHolonomy.ProofExecution20261113.S4ActualChosenL2EncodingAndRawArithmetic

universe u

open Set
open MeasureTheory
open Filter
open Bundle
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.ProofExecution20261113.S4StereographicMetric
open KnotHolonomy.ProofExecution20261113.S4NativeRoundL2Quotient
open KnotHolonomy.ProofExecution20261113.S4LocalTwistedCharts
open scoped InnerProductSpace
open scoped MeasureTheory
open scoped ENNReal
open scoped BigOperators
open scoped Topology
open scoped _root_.Topology

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option linter.unusedTactic false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

private def recordBoundary (stage : String) : IO Unit := do
  let stamp ← IO.monoMsNow
  let message := s!"B519:{stage}:NOT_PASS {stamp}"
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_c0aca8274b7c_B519_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else if (cwd.parent.bind (fun p => p.fileName)) == some "B519" then
    IO.FS.withFile "B519_RESIDENT_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "BEGIN"

theorem original_same_chosen_native_hilbert_encoding_has_exact_raw_arithmetic :
  ∀ (V : S4 → Type u) [∀ p, NormedAddCommGroup (V p)] [∀ p, InnerProductSpace ℂ (V p)]
    [TopologicalSpace (Bundle.TotalSpace TensorModel V)],
    let μ := S4RoundVolume.roundVolume;
    let Q := Quotient (roundL2SectionSetoid V);
    let qs := Quotient.mk (roundL2SectionSetoid V);
    ∀ (gQ : NormedAddCommGroup Q),
      letI : NormedAddCommGroup Q := gQ;
      letI : TopologicalSpace Q := gQ.toMetricSpace.toUniformSpace.toTopologicalSpace;
      ∀ [InnerProductSpace ℂ Q],
      ∀ (n : ℕ),
        let F := EuclideanSpace ℂ (Fin n);
        let H := Lp F 2 μ;
        ∀ (I : (p : S4) → V p →ₗᵢ[ℂ] F) (enc : Q → H),
          (∀ s : RoundL2Raw V,
            (fun p : S4 => enc (qs s) p) =ᵐ[μ] fun p : S4 => I p (s.1 p)) →
          (∀ s t : RoundL2Raw V, inner ℂ (qs s) (qs t) =
            ∫ p : S4, inner ℂ (s.1 p) (t.1 p) ∂μ) →
          ∃ L : Q →ₗᵢ[ℂ] H,
            (∀ q, L q = enc q) ∧
            (∃ s : RoundL2Raw V, qs s = (0 : Q) ∧ ∀ᵐ p ∂μ, s.1 p = 0) ∧
            (∀ s t : RoundL2Raw V, ∃ r : RoundL2Raw V,
              qs r = qs s + qs t ∧ ∀ᵐ p ∂μ, r.1 p = s.1 p + t.1 p) ∧
            ∀ (a : ℂ) (s : RoundL2Raw V), ∃ r : RoundL2Raw V,
              qs r = a • qs s ∧ ∀ᵐ p ∂μ, r.1 p = a • s.1 p := by
  intro V _ _ _ μ Q qs gQ
  letI : NormedAddCommGroup Q := gQ
  letI : TopologicalSpace Q := gQ.toMetricSpace.toUniformSpace.toTopologicalSpace
  dsimp only
  intro _ n
  let F := EuclideanSpace ℂ (Fin n)
  let H := Lp F 2 μ
  intro I enc hEncoding hRawPair
  have hRep (x : Q) : ∃ s : RoundL2Raw V, qs s = x := Quotient.exists_rep x
  have hInner (x y : Q) : inner ℂ (enc x) (enc y) = inner ℂ x y := by
    obtain ⟨s, rfl⟩ := hRep x
    obtain ⟨t, rfl⟩ := hRep y
    rw [MeasureTheory.L2.inner_def, hRawPair s t]
    apply integral_congr_ae
    filter_upwards [hEncoding s, hEncoding t] with p hp hq
    rw [hp, hq]
    exact (I p).inner_map_map _ _
  run_tac do
    liftM (recordBoundary "SAME_CHOSEN_ENCODING_PRESERVES_INNER")
  have hAdd (x y : Q) : enc (x + y) = enc x + enc y := by
    apply sub_eq_zero.mp
    apply (inner_self_eq_zero (𝕜 := ℂ)).mp
    simp only [inner_sub_left, inner_sub_right, inner_add_left, inner_add_right, hInner]
    ring
  have hSmul (a : ℂ) (x : Q) : enc (a • x) = a • enc x := by
    apply sub_eq_zero.mp
    apply (inner_self_eq_zero (𝕜 := ℂ)).mp
    simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, hInner]
    ring
  let T : Q →ₗ[ℂ] H :=
    { toFun := enc
      map_add' := hAdd
      map_smul' := hSmul }
  let L : Q →ₗᵢ[ℂ] H := T.isometryOfInner hInner
  run_tac do
    liftM (recordBoundary "ORIGINAL_COMPLEX_LINEAR_ISOMETRY")
  refine ⟨L, (fun _ => rfl), ?_, ?_, ?_⟩
  · obtain ⟨s, hs⟩ := hRep 0
    refine ⟨s, hs, ?_⟩
    have hEq : enc (qs s) = (0 : H) := by
      rw [hs]
      exact T.map_zero
    have hRepr := hEncoding s
    rw [hEq] at hRepr
    filter_upwards [hRepr, Lp.coeFn_zero F 2 μ] with p hp hzero
    apply (I p).injective
    calc
      I p (s.1 p) = (0 : H) p := hp.symm
      _ = 0 := hzero
      _ = I p (0 : V p) := (I p).map_zero.symm
  · intro s t
    obtain ⟨r, hr⟩ := hRep (qs s + qs t)
    refine ⟨r, hr, ?_⟩
    have hEq : enc (qs r) = enc (qs s) + enc (qs t) :=
      (congrArg enc hr).trans (hAdd (qs s) (qs t))
    have hRepr := hEncoding r
    rw [hEq] at hRepr
    filter_upwards [hRepr, Lp.coeFn_add (enc (qs s)) (enc (qs t)), hEncoding s, hEncoding t]
      with p hp hplus hs ht
    apply (I p).injective
    calc
      I p (r.1 p) = (enc (qs s) + enc (qs t)) p := hp.symm
      _ = enc (qs s) p + enc (qs t) p := hplus
      _ = I p (s.1 p) + I p (t.1 p) := congrArg₂ (· + ·) hs ht
      _ = I p (s.1 p + t.1 p) := ((I p).map_add _ _).symm
  · intro a s
    obtain ⟨r, hr⟩ := hRep (a • qs s)
    refine ⟨r, hr, ?_⟩
    have hEq : enc (qs r) = a • enc (qs s) :=
      (congrArg enc hr).trans (hSmul a (qs s))
    have hRepr := hEncoding r
    rw [hEq] at hRepr
    filter_upwards [hRepr, Lp.coeFn_smul a (enc (qs s)), hEncoding s] with p hp hsmul hs
    apply (I p).injective
    calc
      I p (r.1 p) = (a • enc (qs s)) p := hp.symm
      _ = a • enc (qs s) p := hsmul
      _ = a • I p (s.1 p) := congrArg (fun z : F => a • z) hs
      _ = I p (a • s.1 p) := ((I p).map_smul a _).symm

run_cmd recordBoundary "EXACT_NATIVE_RAW_QUOTIENT_ARITHMETIC"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.S4ActualChosenL2EncodingAndRawArithmetic
