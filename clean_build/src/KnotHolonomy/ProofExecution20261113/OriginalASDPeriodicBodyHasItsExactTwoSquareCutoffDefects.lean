import KnotHolonomy.ProofExecution20261113.OriginalASDScalarBodyHasItsExactTwoPeriodicParametrixDefects
import KnotHolonomy.ProofExecution20261113.OriginalASDScalarBodyCutoffHasItsActualJetProductAndCompactCommutators
import KnotHolonomy.ProofExecution20261113.OriginalASDNormalizedScalarChartSuppliesItsActualFivePeriodicMultipliers
import KnotHolonomy.ProofExecution20261113.OriginalASDScalarPhysicalWeakCutoffHasItsActualFirstJetCommutator

noncomputable section
open Set Filter MeasureTheory Function
open scoped ContDiff BigOperators ENNReal InnerProductSpace _root_.Topology
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 22000000
namespace KnotHolonomy.ProofExecution20261113.OriginalASDPeriodicBodyHasItsExactTwoSquareCutoffDefects

open KnotHolonomy.ProofExecution20261113.OriginalASDScalarBodyHasItsExactTwoPeriodicParametrixDefects
open KnotHolonomy.ProofExecution20261113.OriginalASDScalarBodyCutoffHasItsActualJetProductAndCompactCommutators

local instance fixedUnitCircleMeasure : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩

private abbrev Physical := EuclideanSpace ℝ (Fin 4)
private abbrev Color (r : ℕ) := EuclideanSpace ℝ (Fin r)
private abbrev EndColor (r : ℕ) := Color r →L[ℝ] Color r
private abbrev Torus := UnitAddTorus (Fin 4)
private abbrev haar := (volume : Measure Torus)
private abbrev PhysicalLp (r : ℕ) := Lp (Color r) 2 haar
private abbrev physicalRead (z : Torus) : Physical :=
  WithLp.toLp 2 ((2 * Real.pi) •
    (UnitAddTorus.measurableEquivPiIoc (fun _ : Fin 4 => -(1/2 : ℝ)) z).val)

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B1177:{stage}:TIMING_ONLY {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  if (← IO.Process.getCurrentDir).fileName == some "s" then
    IO.FS.withFile ".lake/build/log_0aa256486303_B1177_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "IMPORTS_READY"

-- These typed references reuse the exact frozen B1163 pointwise L² constructor and read.
private def exactCutoffLemma (suffix : Lean.Name) : Lean.Elab.Tactic.TacticM Unit := do
  let mod := `KnotHolonomy.ProofExecution20261113.OriginalASDScalarPhysicalWeakCutoffHasItsActualFirstJetCommutator
  let name := Lean.mkPrivateNameCore mod (mod ++ suffix)
  Lean.Elab.Tactic.closeMainGoal `exact (.const name [])

private theorem physicalRead_measurable : Measurable physicalRead := by
  run_tac exactCutoffLemma `physicalRead_measurable

private def sameHaarMultiplier :
    ∀ {r : ℕ} (a : Torus → EndColor r), AEStronglyMeasurable a haar →
      ∀ K : ℝ, (∀ z, ‖a z‖ ≤ K) → PhysicalLp r →L[ℝ] PhysicalLp r := by
  run_tac exactCutoffLemma `variableMultiplier

private theorem sameHaarMultiplier_read :
    ∀ {r : ℕ} (a : Torus → EndColor r) (ha : AEStronglyMeasurable a haar)
      (K : ℝ) (hb : ∀ z, ‖a z‖ ≤ K) (u : PhysicalLp r),
      sameHaarMultiplier a ha K hb u =ᵐ[haar] fun z => a z (u z) := by
  run_tac exactCutoffLemma `variableLp_value

private def closedCell : Set Physical := {x | ∀ i : Fin 4, x i ∈ Icc (-Real.pi) Real.pi}

private theorem physicalRead_in_cell : ∀ z : Torus, physicalRead z ∈ closedCell := by
  run_tac exactCutoffLemma `physicalRead_in_cell

private theorem closedCell_compact : IsCompact closedCell := by
  run_tac exactCutoffLemma `closedCell_compact

private theorem scalar_multiplication_on_cell (r : ℕ) (a : Physical → ℝ) (ha : Continuous a) :
    ∃ M : PhysicalLp r →L[ℝ] PhysicalLp r,
      ∀ f : PhysicalLp r, (fun z => M f z) =ᵐ[haar] fun z => a (physicalRead z) • f z := by
  let A (x : Physical) : EndColor r := a x • ContinuousLinearMap.id ℝ (Color r)
  have hA : Continuous A := ha.smul continuous_const
  obtain ⟨K,hK⟩ := closedCell_compact.bddAbove_image hA.norm.continuousOn
  have hBound (z : Torus) : ‖A (physicalRead z)‖ ≤ K :=
    hK ⟨physicalRead z,physicalRead_in_cell z,rfl⟩
  let F := A ∘ physicalRead
  have hF : AEStronglyMeasurable F haar :=
    hA.aestronglyMeasurable.comp_measurable physicalRead_measurable
  exact ⟨sameHaarMultiplier F hF K hBound, sameHaarMultiplier_read F hF K hBound⟩

private theorem smooth_direction (a : Physical → ℝ) (ha : ContDiff ℝ ∞ a) (v : Physical) :
    ContDiff ℝ ∞ (fun x => fderiv ℝ a x v) :=
  (ha.fderiv_right (by simp)).clm_apply contDiff_const

run_cmd recordBoundary "ACTUAL_PHYSICAL_CUTOFF_MULTIPLIERS_CHECKED"

private theorem two_square_cutoff_defects {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (P S M R W : H →L[ℝ] H) (hPS : P.comp S = M.comp P + W) (hW : IsCompactOperator W) :
    let I := ContinuousLinearMap.id ℝ H
    let KL := I - R.comp P
    let KR := I - P.comp R
    let N := S.comp (R.comp M)
    IsCompactOperator KL → IsCompactOperator KR →
    S.comp S - N.comp P = S.comp (KL.comp S) + S.comp (R.comp W) ∧
    M.comp M - P.comp N = M.comp (KR.comp M) - W.comp (R.comp M) ∧
    IsCompactOperator (S.comp S - N.comp P : H →L[ℝ] H) ∧
    IsCompactOperator (M.comp M - P.comp N : H →L[ℝ] H) := by
  intro I KL KR N hKL hKR
  have product (x : H) : P (S x) = M (P x) + W x :=
    DFunLike.congr_fun hPS x
  have hLeft : S.comp S - N.comp P = S.comp (KL.comp S) + S.comp (R.comp W) := by
    ext x
    simp only [N, KL, I, ContinuousLinearMap.comp_apply, sub_apply,
      add_apply, ContinuousLinearMap.id_apply]
    rw [← sub_eq_of_eq_add (product x), map_sub, map_sub, map_sub]
    abel
  have hRight : M.comp M - P.comp N = M.comp (KR.comp M) - W.comp (R.comp M) := by
    ext x
    simp only [N, KR, I, ContinuousLinearMap.comp_apply, sub_apply,
      ContinuousLinearMap.id_apply]
    rw [product, map_sub]
    abel
  refine ⟨hLeft,hRight,?_,?_⟩
  · rw [hLeft]
    exact ((hKL.comp_clm S).clm_comp S).add ((hW.clm_comp R).clm_comp S)
  · rw [hRight]
    exact ((hKR.comp_clm M).clm_comp M).sub (hW.comp_clm (R.comp M))

run_cmd recordBoundary "EXACT_TWO_SQUARE_ALGEBRA_AND_COMPACTNESS_CHECKED"

theorem same_periodic_body_has_two_compact_defects_against_its_actual_square_cutoff :
∀ r : ℕ,
  letI : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩;
  let E := EuclideanSpace ℝ (Fin 4);
  let C := EuclideanSpace ℝ (Fin r);
  let A := UnitAddTorus (Fin 4);
  let μ := (volume : Measure A);
  let H := Lp C 2 μ;
  let LC := Lp ℂ 2 μ;
  let F : HilbertBasis (Fin 4 → ℤ) ℂ LC := UnitAddTorus.mFourierBasis;
  let coeff := fun s : Fin r =>
    (Complex.ofRealCLM.comp (EuclideanSpace.proj (𝕜 := ℝ) s)).compLpL 2 μ;
  let q := fun k : Fin 4 → ℤ => 1 + ∑ i : Fin 4, (k i : ℝ)^2;
  let period := 2 * Real.pi;
  let lattice := fun n : Fin 4 → ℤ => (WithLp.toLp 2 (fun i => period * (n i : ℝ)) : E);
  let physRead := fun z : A => (WithLp.toLp 2
    (period • (UnitAddTorus.measurableEquivPiIoc (fun _ : Fin 4 => -(1/2 : ℝ)) z).val) : E);
  let dir := fun i : Fin 4 => EuclideanSpace.single i (1 : ℝ);
  ∀ (J : H →L[ℝ] H) (D : Fin 4 → H →L[ℝ] H) (T : Fin 4 → Fin 4 → H →L[ℝ] H),
    (∀ (f : H) s k, F.repr (coeff s (J f)) k = ((q k : ℂ)⁻¹) * F.repr (coeff s f) k) →
    (∀ (f : H) s i k,
      F.repr (coeff s (D i f)) k = (Complex.I * (k i : ℂ)) * F.repr (coeff s (J f)) k) →
    (∀ (f : H) s i j k, F.repr (coeff s (T i j f)) k =
      (Complex.I * (k i : ℂ)) * (Complex.I * (k j : ℂ)) * F.repr (coeff s (J f)) k) →
    let I := ContinuousLinearMap.id ℝ H;
    J - (∑ i : Fin 4, T i i) = I → IsCompactOperator J → (∀ i, IsCompactOperator (D i)) →
    (∀ i j, ‖T i j‖ ≤ 1) →
    ∀ (chi : E → ℝ), ContDiff ℝ ∞ chi →
    (∀ (n : Fin 4 → ℤ) x, chi (x + lattice n) = chi x) →
    let chi1 := fun (i : Fin 4) x => fderiv ℝ chi x (dir i);
    let chi2 := fun (i j : Fin 4) x => fderiv ℝ (chi1 j) x (dir i);
    ∃ (M : H →L[ℝ] H) (M1 : Fin 4 → H →L[ℝ] H) (M2 : Fin 4 → Fin 4 → H →L[ℝ] H),
      (∀ f : H, (fun z : A => M f z) =ᵐ[μ] fun z => chi (physRead z) • f z) ∧
      (∀ (f : H) i, (fun z : A => M1 i f z) =ᵐ[μ] fun z => chi1 i (physRead z) • f z) ∧
      (∀ (f : H) i j, (fun z : A => M2 i j f z) =ᵐ[μ] fun z => chi2 i j (physRead z) • f z) ∧
      let S := M - 2 • (∑ i : Fin 4, (M1 i).comp (D i)) - (∑ i : Fin 4, (M2 i i).comp J);
      let Ct := fun i j => (M1 i).comp (D j) + (M1 j).comp (D i) + (M2 i j).comp J;
      J.comp S = M.comp J ∧
      (∀ i, (D i).comp S = M.comp (D i) + (M1 i).comp J) ∧
      (∀ i j, (T i j).comp S = M.comp (T i j) + Ct i j) ∧
      ∀ (a : Fin 4 → Fin 4 → E → ℝ) (b : Fin 4 → E → (C →L[ℝ] C)) (c : E → (C →L[ℝ] C))
        (Au : Fin 4 → Fin 4 → H →L[ℝ] H) (Bu : Fin 4 → H →L[ℝ] H) (Cu : H →L[ℝ] H),
        (∀ (f : H) i j, (fun z : A => Au i j f z) =ᵐ[μ] fun z => a i j (physRead z) • f z) →
        (∀ (f : H) i, (fun z : A => Bu i f z) =ᵐ[μ] fun z => b i (physRead z) (f z)) →
        (∀ f : H, (fun z : A => Cu f z) =ᵐ[μ] fun z => c (physRead z) (f z)) →
        ∀ ε : ℝ, 0 ≤ ε → 16 * ε < 1 → (∀ i j, ‖Au i j‖ ≤ ε) →
        let P := (-(∑ i : Fin 4, T i i)) + (∑ i : Fin 4, ∑ j : Fin 4, (Au i j).comp (T i j)) +
          (∑ i : Fin 4, (Bu i).comp (D i)) + Cu.comp J;
        let W := (∑ i : Fin 4, ∑ j : Fin 4, (Au i j - (if i = j then I else 0)).comp (Ct i j)) +
          (∑ i : Fin 4, (Bu i).comp ((M1 i).comp J));
        P.comp S = M.comp P + W ∧ IsCompactOperator W ∧
        ∃ R : H →L[ℝ] H,
          ‖R‖ ≤ (1 - 16 * ε)⁻¹ ∧
          let KL := I - R.comp P;
          let KR := I - P.comp R;
          let N := S.comp (R.comp M);
          IsCompactOperator KL ∧ IsCompactOperator KR ∧
          S.comp S - N.comp P = S.comp (KL.comp S) + S.comp (R.comp W) ∧
          M.comp M - P.comp N = M.comp (KR.comp M) - W.comp (R.comp M) ∧
          IsCompactOperator (S.comp S - N.comp P : H →L[ℝ] H) ∧
          IsCompactOperator (M.comp M - P.comp N : H →L[ℝ] H)
:= by
  classical
  intro r E C A μ H LC F coeff q period lattice physRead dir
    J D T hJ hD hT I hId hCompactJ hCompactD hNormT chi hchi hPeriod chi1 chi2
  obtain ⟨M,hM⟩ := scalar_multiplication_on_cell r chi hchi.continuous
  have hChi1 (i : Fin 4) : ContDiff ℝ ∞ (chi1 i) := smooth_direction chi hchi (dir i)
  have hChi2 (i j : Fin 4) : ContDiff ℝ ∞ (chi2 i j) :=
    smooth_direction (chi1 j) (hChi1 j) (dir i)
  choose M1 hM1 using fun i : Fin 4 => scalar_multiplication_on_cell r (chi1 i) (hChi1 i).continuous
  choose M2 hM2 using fun i j : Fin 4 => scalar_multiplication_on_cell r (chi2 i j) (hChi2 i j).continuous
  have hProduct := same_body_cutoff_preserves_all_jets_and_has_both_exact_compact_commutators
    r J D T hJ hD hT hId hCompactJ hCompactD chi hchi hPeriod M M1 M2 hM
      (fun f i => hM1 i f) (fun f i j => hM2 i j f)
  refine ⟨M,M1,M2,hM,(fun f i => hM1 i f),(fun f i j => hM2 i j f),
    hProduct.1,hProduct.2.1,hProduct.2.2.1,?_⟩
  intro a b c Au Bu Cu hAu hBu hCu ε hε hSmall hAuBound P W
  have hCut := hProduct.2.2.2 a b c Au Bu Cu hAu hBu hCu
  obtain ⟨_,_,R,_,_,hRBound,_,_,hKL,hKR,_,_⟩ :=
    same_frozen_scalar_H2_graph_gives_both_exact_actual_body_parametrix_defects
      H J D T hId hCompactJ hCompactD hNormT Au Bu Cu ε hε hSmall hAuBound
  refine ⟨hCut.1,hCut.2.1,R,hRBound,hKL,hKR,?_⟩
  exact two_square_cutoff_defects P _ M R W hCut.1 hCut.2.1 hKL hKR

run_cmd recordBoundary "ACTUAL_PERIODIC_SQUARE_CUTOFF_DEFECTS_CHECKED"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalASDPeriodicBodyHasItsExactTwoSquareCutoffDefects
