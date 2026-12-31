import KnotHolonomy.ProofExecution20261113.OriginalASDScalarPhysicalWeakCutoffHasItsActualFirstJetCommutator
import KnotHolonomy.ProofExecution20261113.OriginalASDPeriodicBodyHasItsExactTwoSquareCutoffDefects

noncomputable section
open Set Filter MeasureTheory Function
open scoped ContDiff BigOperators ENNReal InnerProductSpace _root_.Topology
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 22000000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDLeftBodyCutoffCommutesModuloTheSameCompactFirstJets

universe u

private def recordBoundary (stage : String) : IO Unit := do
  let out ← IO.getStderr
  out.putStrLn s!"B1191:{stage}:NOT_PASS {← IO.monoMsNow}"
  out.flush

run_cmd recordBoundary "ACTUAL_IMPORTS_READY"

section MeasuredMultipliers

variable {A C : Type*} [MeasurableSpace A] [NormedAddCommGroup C] [NormedSpace ℝ C]
variable {μ : Measure A}

private theorem scalar_product_read (L R : Lp C 2 μ →L[ℝ] Lp C 2 μ)
    (l r : A → ℝ)
    (hL : ∀ f, (fun z => L f z) =ᵐ[μ] fun z => l z • f z)
    (hR : ∀ f, (fun z => R f z) =ᵐ[μ] fun z => r z • f z)
    (f : Lp C 2 μ) :
    (fun z => L (R f) z) =ᵐ[μ] fun z => (l z * r z) • f z := by
  filter_upwards [hL (R f), hR f] with z hzL hzR
  rw [hzL, hzR, smul_smul]

private theorem commute_scalar_multiplier (L M : Lp C 2 μ →L[ℝ] Lp C 2 μ)
    (l : A → C →L[ℝ] C) (m : A → ℝ)
    (hL : ∀ f, (fun z => L f z) =ᵐ[μ] fun z => l z (f z))
    (hM : ∀ f, (fun z => M f z) =ᵐ[μ] fun z => m z • f z) :
    L.comp M = M.comp L := by
  apply ContinuousLinearMap.ext
  intro f
  apply Lp.ext
  change (fun z => L (M f) z) =ᵐ[μ] fun z => M (L f) z
  filter_upwards [hL (M f), hM f, hM (L f), hL f] with z hzL hzM hzM' hzL'
  rw [hzL, hzM, hzM', hzL', map_smul]

private theorem same_scalar_comp (L M : Lp C 2 μ →L[ℝ] Lp C 2 μ)
    (l m : A → ℝ)
    (hL : ∀ f, (fun z => L f z) =ᵐ[μ] fun z => l z • f z)
    (hM : ∀ f, (fun z => M f z) =ᵐ[μ] fun z => m z • f z)
    (h : ∀ z, l z * m z = l z) :
    L.comp M = L := by
  apply ContinuousLinearMap.ext
  intro f
  apply Lp.ext
  change (fun z => L (M f) z) =ᵐ[μ] fun z => L f z
  filter_upwards [scalar_product_read L M l m hL hM f, hL f] with z hz hzL
  rw [hz, hzL, h z]

private theorem zero_scalar_comp (L M : Lp C 2 μ →L[ℝ] Lp C 2 μ)
    (l m : A → ℝ)
    (hL : ∀ f, (fun z => L f z) =ᵐ[μ] fun z => l z • f z)
    (hM : ∀ f, (fun z => M f z) =ᵐ[μ] fun z => m z • f z)
    (h : ∀ z, l z * m z = 0) :
    L.comp M = 0 := by
  apply ContinuousLinearMap.ext
  intro f
  apply Lp.ext
  change (fun z => L (M f) z) =ᵐ[μ] fun z => (0 : Lp C 2 μ) z
  filter_upwards [scalar_product_read L M l m hL hM f, Lp.coeFn_zero C 2 μ] with z hz hz0
  rw [hz, hz0, h z, zero_smul]
  rfl
end MeasuredMultipliers

run_cmd recordBoundary "ACTUAL_AE_MULTIPLIER_COMPOSITIONS"

set_option linter.unusedVariables false in
set_option linter.style.haveILetI false in
set_option linter.unusedTactic false in
set_option backward.isDefEq.respectTransparency false in
set_option synthInstance.maxHeartbeats 150000 in
theorem same_body_left_graph_commutator_is_the_compact_sum_of_the_actual_first_jets :
∀ r : ℕ,
  letI : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩;
  let E := EuclideanSpace ℝ (Fin 4);
  let C := EuclideanSpace ℝ (Fin r);
  let A := UnitAddTorus (Fin 4);
  let μ := (volume : Measure A);
  let H := Lp C 2 μ;
  let physRead := fun z : A => (WithLp.toLp 2
    ((2 * Real.pi) • (UnitAddTorus.measurableEquivPiIoc (fun _ : Fin 4 => -(1/2 : ℝ)) z).val) : E);
  let dir := fun i : Fin 4 => EuclideanSpace.single i (1 : ℝ);
  let d := fun (f : E → ℝ) (i : Fin 4) (x : E) => fderiv ℝ f x (dir i);
  let dd := fun (f : E → ℝ) (i j : Fin 4) (x : E) => fderiv ℝ (d f j) x (dir i);
  let I := ContinuousLinearMap.id ℝ H;
  ∀ (X : Type u) [NormedAddCommGroup X] [NormedSpace ℝ X],
  ∀ (J : H →L[ℝ] H) (D : Fin 4 → H →L[ℝ] H) (T : Fin 4 → Fin 4 → H →L[ℝ] H),
    IsCompactOperator J → (∀ i, IsCompactOperator (D i)) →
  ∀ (χ η : E → ℝ), ContDiff ℝ ∞ χ → ContDiff ℝ ∞ η →
    (∀ x ∈ tsupport χ, η =ᶠ[𝓝 x] (fun _ => 1)) →
  ∀ (a : Fin 4 → Fin 4 → E → ℝ)
    (b : Fin 4 → E → C →L[ℝ] C) (c : E → C →L[ℝ] C),
  ∀ (Au : Fin 4 → Fin 4 → H →L[ℝ] H) (Bu : Fin 4 → H →L[ℝ] H) (Cu : H →L[ℝ] H),
    (∀ (f : H) i j, (fun z : A => Au i j f z) =ᵐ[μ] fun z => a i j (physRead z) • f z) →
    (∀ (f : H) i, (fun z : A => Bu i f z) =ᵐ[μ] fun z => b i (physRead z) (f z)) →
    (∀ f : H, (fun z : A => Cu f z) =ᵐ[μ] fun z => c (physRead z) (f z)) →
  ∀ (M Mη : H →L[ℝ] H) (M1 Mη1 : Fin 4 → H →L[ℝ] H) (M2 : Fin 4 → Fin 4 → H →L[ℝ] H),
    (∀ f : H, (fun z : A => M f z) =ᵐ[μ] fun z => χ (physRead z) • f z) →
    (∀ (f : H) i, (fun z : A => M1 i f z) =ᵐ[μ] fun z => d χ i (physRead z) • f z) →
    (∀ (f : H) i j, (fun z : A => M2 i j f z) =ᵐ[μ] fun z => dd χ i j (physRead z) • f z) →
    (∀ f : H, (fun z : A => Mη f z) =ᵐ[μ] fun z => η (physRead z) • f z) →
    (∀ (f : H) i, (fun z : A => Mη1 i f z) =ᵐ[μ] fun z => d η i (physRead z) • f z) →
  ∀ (U0 : X →L[ℝ] H) (U1 : Fin 4 → X →L[ℝ] H) (U2 : Fin 4 → Fin 4 → X →L[ℝ] H)
    (In Bigger : X →L[ℝ] H),
    J.comp In = M.comp U0 →
    (∀ i, (D i).comp In = M.comp (U1 i) + (M1 i).comp U0) →
    (∀ i j, (T i j).comp In = M.comp (U2 i j) +
      ((M1 i).comp (U1 j) + (M1 j).comp (U1 i) + (M2 i j).comp U0)) →
    J.comp Bigger = Mη.comp U0 →
    (∀ i, (D i).comp Bigger = Mη.comp (U1 i) + (Mη1 i).comp U0) →
    let A0 := fun i j => Au i j - if i = j then I else 0;
    let P := (∑ i : Fin 4, ∑ j : Fin 4, (A0 i j).comp (T i j)) +
      (∑ i : Fin 4, (Bu i).comp (D i)) + Cu.comp J;
    let PU := (∑ i : Fin 4, ∑ j : Fin 4, (A0 i j).comp (U2 i j)) +
      (∑ i : Fin 4, (Bu i).comp (U1 i)) + Cu.comp U0;
    let K0 := (∑ i : Fin 4, ∑ j : Fin 4, (A0 i j).comp (M2 i j)) +
      (∑ i : Fin 4, (Bu i).comp (M1 i));
    let K1 := fun (j : Fin 4) => ∑ i : Fin 4, (A0 i j + A0 j i).comp (M1 i);
    let W := K0.comp (J.comp Bigger) +
      ∑ j : Fin 4, (K1 j).comp ((D j).comp Bigger);
    P.comp In = M.comp PU + W ∧ IsCompactOperator W := by
  classical
  intro r E C A μ H physRead dir d dd I X _ _ J D T hJ hD χ η _ _ hη
  intro a b c Au Bu Cu hAu hBu hCu M Mη M1 Mη1 M2 hM hM1 hM2 hMη hMη1
  intro U0 U1 U2 In Bigger hIn0 hIn1 hIn2 hBig0 hBig1 A0 P PU K0 K1 W
  have hAuM (i j : Fin 4) : (Au i j).comp M = M.comp (Au i j) := by
    refine commute_scalar_multiplier (Au i j) M
      (fun z => a i j (physRead z) • ContinuousLinearMap.id ℝ C)
      (χ ∘ physRead) (fun f => ?_) hM
    simpa only [smul_apply, ContinuousLinearMap.id_apply] using hAu f i j
  have hAM (i j : Fin 4) : (A0 i j).comp M = M.comp (A0 i j) := by
    change (Au i j - (if i = j then I else 0)).comp M =
      M.comp (Au i j - (if i = j then I else 0))
    rw [ContinuousLinearMap.sub_comp, ContinuousLinearMap.comp_sub, hAuM]
    by_cases hij : i = j <;> simp [hij, I]
  have hBM (i : Fin 4) : (Bu i).comp M = M.comp (Bu i) :=
    commute_scalar_multiplier (Bu i) M (b i ∘ physRead) (χ ∘ physRead)
      (fun f => hBu f i) hM
  have hCM : Cu.comp M = M.comp Cu :=
    commute_scalar_multiplier Cu M (c ∘ physRead) (χ ∘ physRead) hCu hM
  have hηv (x : E) (hx : x ∈ tsupport χ) : η x = 1 := (hη x hx).eq_of_nhds
  have hηd (i : Fin 4) (x : E) (hx : x ∈ tsupport χ) : d η i x = 0 := by
    change fderiv ℝ η x (dir i) = 0
    rw [(hη x hx).fderiv_eq]
    simp
  have hχd (i : Fin 4) (x : E) (hx : x ∉ tsupport χ) : d χ i x = 0 := by
    change fderiv ℝ χ x (dir i) = 0
    rw [fderiv_of_notMem_tsupport ℝ hx, zero_apply]
  have hχdd (i j : Fin 4) (x : E) (hx : x ∉ tsupport χ) : dd χ i j x = 0 := by
    have hj : x ∉ tsupport (d χ j) := fun h =>
      hx (tsupport_fderiv_apply_subset ℝ (dir j) h)
    change fderiv ℝ (d χ j) x (dir i) = 0
    rw [fderiv_of_notMem_tsupport ℝ hj, zero_apply]
  have h1η (i : Fin 4) : (M1 i).comp Mη = M1 i :=
    same_scalar_comp (M1 i) Mη (d χ i ∘ physRead) (η ∘ physRead)
      (fun f => hM1 f i) hMη fun z => by
        change d χ i (physRead z) * η (physRead z) = d χ i (physRead z)
        by_cases hz : physRead z ∈ tsupport χ
        · rw [hηv _ hz, mul_one]
        · rw [hχd _ _ hz, zero_mul]
  have h2η (i j : Fin 4) : (M2 i j).comp Mη = M2 i j :=
    same_scalar_comp (M2 i j) Mη (dd χ i j ∘ physRead) (η ∘ physRead)
      (fun f => hM2 f i j) hMη fun z => by
        change dd χ i j (physRead z) * η (physRead z) = dd χ i j (physRead z)
        by_cases hz : physRead z ∈ tsupport χ
        · rw [hηv _ hz, mul_one]
        · rw [hχdd _ _ _ hz, zero_mul]
  have h1η1 (i j : Fin 4) : (M1 i).comp (Mη1 j) = 0 :=
    zero_scalar_comp (M1 i) (Mη1 j) (d χ i ∘ physRead) (d η j ∘ physRead)
      (fun f => hM1 f i) (fun f => hMη1 f j) fun z => by
        change d χ i (physRead z) * d η j (physRead z) = 0
        by_cases hz : physRead z ∈ tsupport χ
        · rw [hηd _ _ hz, mul_zero]
        · rw [hχd _ _ hz, zero_mul]
  have h1Big (i : Fin 4) : (M1 i).comp (J.comp Bigger) = (M1 i).comp U0 := by
    rw [hBig0, ← ContinuousLinearMap.comp_assoc, h1η]
  have h2Big (i j : Fin 4) : (M2 i j).comp (J.comp Bigger) = (M2 i j).comp U0 := by
    rw [hBig0, ← ContinuousLinearMap.comp_assoc, h2η]
  have hDBig (i j : Fin 4) :
      (M1 i).comp ((D j).comp Bigger) = (M1 i).comp (U1 j) := by
    rw [hBig1, ContinuousLinearMap.comp_add, ← ContinuousLinearMap.comp_assoc,
      ← ContinuousLinearMap.comp_assoc, h1η, h1η1, ContinuousLinearMap.zero_comp, add_zero]
  have hW : W = K0.comp U0 + ∑ j : Fin 4, (K1 j).comp (U1 j) := by
    dsimp only [W, K0, K1]
    simp only [ContinuousLinearMap.add_comp, ContinuousLinearMap.finsetSum_comp,
      ContinuousLinearMap.comp_assoc, h1Big, h2Big, hDBig]
  run_tac liftM (recordBoundary "EXACT_REPLACEMENT_BY_THE_SAME_BIGGER_JETS")
  have hApre (i j : Fin 4) (L : X →L[ℝ] H) :
      (A0 i j).comp (M.comp L) = M.comp ((A0 i j).comp L) := by
    rw [← ContinuousLinearMap.comp_assoc, hAM, ContinuousLinearMap.comp_assoc]
  have hBpre (i : Fin 4) (L : X →L[ℝ] H) :
      (Bu i).comp (M.comp L) = M.comp ((Bu i).comp L) := by
    rw [← ContinuousLinearMap.comp_assoc, hBM, ContinuousLinearMap.comp_assoc]
  have hCpre (L : X →L[ℝ] H) : Cu.comp (M.comp L) = M.comp (Cu.comp L) := by
    rw [← ContinuousLinearMap.comp_assoc, hCM, ContinuousLinearMap.comp_assoc]
  have hOrient :
      (∑ i : Fin 4, ∑ j : Fin 4, (A0 i j).comp ((M1 i).comp (U1 j))) =
        ∑ j : Fin 4, ∑ i : Fin 4, (A0 i j).comp ((M1 i).comp (U1 j)) :=
    Finset.sum_comm
  constructor
  · rw [hW]
    dsimp only [P, PU, K0, K1]
    simp only [ContinuousLinearMap.add_comp, ContinuousLinearMap.finsetSum_comp,
      ContinuousLinearMap.comp_assoc, hIn0, hIn1, hIn2, ContinuousLinearMap.comp_add,
      hApre, hBpre, hCpre, ContinuousLinearMap.comp_finsetSum, Finset.sum_add_distrib]
    rw [hOrient]
    abel
  · have hZeroTerm : IsCompactOperator (K0.comp (J.comp Bigger)) :=
      (hJ.comp_clm Bigger).clm_comp K0
    have hFirstTerm (j : Fin 4) : IsCompactOperator ((K1 j).comp ((D j).comp Bigger)) :=
      ((hD j).comp_clm Bigger).clm_comp (K1 j)
    have hFirstSum :
        IsCompactOperator (⇑(∑ j : Fin 4, (K1 j).comp ((D j).comp Bigger) : X →L[ℝ] H)) := by
      change (∑ j : Fin 4, (K1 j).comp ((D j).comp Bigger)) ∈
        compactOperator (RingHom.id ℝ) X H
      exact (compactOperator (RingHom.id ℝ) X H).sum_mem fun j _ => hFirstTerm j
    exact hZeroTerm.add hFirstSum

run_cmd recordBoundary "SAME_COMPACT_LEFT_GRAPH_IDENTITY"

end KnotHolonomy.ProofExecution20261113.OriginalASDLeftBodyCutoffCommutesModuloTheSameCompactFirstJets
