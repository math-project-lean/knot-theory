import Mathlib.Analysis.Fourier.AddCircleMulti
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 600000
set_option linter.unusedTactic false
set_option linter.style.haveILetI false

namespace KnotHolonomy.ProofExecution20261113.FourTorusCenteredBoxFourierTransport

open MeasureTheory Set Complex Function UnitAddTorus
open scoped BigOperators ENNReal _root_.Topology InnerProductSpace

private def recordBoundary (stage : String) : IO Unit := do
  let stamp ← IO.monoMsNow
  let message := s!"B471:{stage}:NOT_PASS {stamp}"
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_323b1e865a78_B471_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else if (cwd.parent.bind (fun p => p.fileName)) == some "B471" then
    IO.FS.withFile "B471_RESIDENT_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "BEGIN"

private theorem negative_mode_on_reals (y : Fin 4 → ℝ) (k : Fin 4 → ℤ) :
    UnitAddTorus.mFourier (-k) (fun j => (y j : UnitAddCircle)) =
      Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I) *
        (∑ j : Fin 4, (k j : ℂ) * (y j : ℂ))) := by
  simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk, Pi.neg_apply]
  rw [Finset.mul_sum, Complex.exp_sum]
  apply Finset.prod_congr rfl
  intro j _
  rw [fourier_coe_apply]
  simp only [Int.cast_neg, Complex.ofReal_one, div_one, mul_neg, neg_mul, mul_assoc]

run_cmd recordBoundary "LITERAL_NEGATIVE_FOURIER_MODE"

theorem original_four_torus_centered_box_exact_fourier_transport :
  letI : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩;
    let X := UnitAddTorus (Fin 4);
    let V := Fin 4 → ℝ;
    let a := fun _ : Fin 4 => -(1 / 2 : ℝ);
    let C : Set V := {y | ∀ j, y j ∈ Set.Ioc (a j) (a j + 1)};
    let ν : Measure X := volume;
    let q : X → V := fun z => (UnitAddTorus.measurableEquivPiIoc a z).1;
    let mk : V → X := fun y j => (y j : UnitAddCircle);
    MeasurableEmbedding q ∧
    MeasurePreserving q ν ((volume : Measure V).restrict C) ∧
    (∀ z : X, q z ∈ C ∧ mk (q z) = z) ∧
    (∀ y : V, y ∈ C → q (mk y) = y) ∧
    (∀ f : V → ℂ, (MemLp (f ∘ q) 2 ν ↔ MemLp f 2 ((volume : Measure V).restrict C)) ∧
      eLpNorm (f ∘ q) 2 ν = eLpNorm f 2 ((volume : Measure V).restrict C)) ∧
    ∀ (f : V → ℂ) (k : Fin 4 → ℤ),
      UnitAddTorus.mFourierCoeff (f ∘ q) k =
        ∫ y : V in C, Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I) *
          (∑ j : Fin 4, (k j : ℂ) * (y j : ℂ))) * f y := by
  letI : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
  dsimp only
  let X := UnitAddTorus (Fin 4)
  let V := Fin 4 → ℝ
  let a := fun _ : Fin 4 => -(1 / 2 : ℝ)
  let C : Set V := {y | ∀ j, y j ∈ Set.Ioc (a j) (a j + 1)}
  let ν : Measure X := volume
  let e : X ≃ᵐ C := UnitAddTorus.measurableEquivPiIoc a
  let q : X → V := fun z => (e z).1
  let mk : V → X := fun y j => (y j : UnitAddCircle)
  have hC : MeasurableSet C := MeasurableSet.univ_pi' (fun _ => measurableSet_Ioc)
  have hVal : MeasurableEmbedding (Subtype.val : C → V) := MeasurableEmbedding.subtype_coe hC
  have hEmbed : MeasurableEmbedding q := hVal.comp e.measurableEmbedding
  have hEquiv : MeasurePreserving e ν (Measure.comap (Subtype.val : C → V) volume) :=
    UnitAddTorus.measurePreserving_equivPiIoc a
  have hInclusion : MeasurePreserving (Subtype.val : C → V)
      (Measure.comap (Subtype.val : C → V) volume) ((volume : Measure V).restrict C) :=
    ⟨measurable_subtype_coe, map_comap_subtype_coe hC volume⟩
  have hPreserve : MeasurePreserving q ν ((volume : Measure V).restrict C) :=
    hInclusion.comp hEquiv
  have hInverse (y : C) : e.symm y = mk y.1 :=
    UnitAddTorus.coe_symm_measurableEquivPiIoc_apply a y
  have hTorus (z : X) : q z ∈ C ∧ mk (q z) = z :=
    ⟨(e z).2, (hInverse (e z)).symm.trans (e.symm_apply_apply z)⟩
  have hReal (y : V) (hy : y ∈ C) : q (mk y) = y := by
    have h := e.apply_symm_apply (⟨y, hy⟩ : C)
    rw [hInverse] at h
    exact congrArg Subtype.val h
  run_tac do
    liftM (recordBoundary "ACTUAL_NORMALIZED_HAAR_EQUIVALENCE")
  refine ⟨hEmbed, hPreserve, hTorus, hReal, ?_, ?_⟩
  · intro f
    change (MemLp (f ∘ q) 2 ν ↔ MemLp f 2 ((volume : Measure V).restrict C)) ∧
      eLpNorm (f ∘ q) 2 ν = eLpNorm f 2 ((volume : Measure V).restrict C)
    rw [← hPreserve.map_eq]
    exact ⟨hEmbed.memLp_map_measure_iff.symm, hEmbed.eLpNorm_map_measure.symm⟩
  · intro f k
    rw [UnitAddTorus.mFourierCoeff_eq_integral (f ∘ q) k a]
    apply setIntegral_congr_fun hC
    intro y hy
    change UnitAddTorus.mFourier (-k) (mk y) • f (q (mk y)) =
      Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I) *
        (∑ j : Fin 4, (k j : ℂ) * (y j : ℂ))) * f y
    rw [hReal y hy, negative_mode_on_reals, smul_eq_mul]

run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.FourTorusCenteredBoxFourierTransport
