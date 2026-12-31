import KnotHolonomy.ProofExecution20261113.S4StereographicMetric
import KnotHolonomy.ProofExecution20261113.S4FourCoordinateSmoothGraphApproximation
import KnotHolonomy.ProofExecution20261113.S4CompactCoordinateL2Multiplier
import Mathlib.Analysis.Calculus.ContDiff.Operations

noncomputable section

open Set Function Filter MeasureTheory
open KnotHolonomy.ProofExecution20261113
open S4StereographicMetric
open scoped ContDiff Topology MeasureTheory ENNReal Pointwise BigOperators

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

namespace KnotHolonomy.ProofExecution20261113.S4SquaredCutoffCovariantL2Approximation

private def recordBoundary (stage : String) : IO Unit := do
  let stamp ← IO.monoMsNow
  let message := s!"B276:{stage}:NOT_PASS {stamp}"
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_a94b2f4d0bc3_B276_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else if (cwd.parent.bind (fun p => p.fileName)) == some "B276" then
    IO.FS.withFile "B276_RESIDENT_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  let out ← IO.getStderr
  out.putStrLn message
  out.flush

run_cmd recordBoundary "BEGIN"

private abbrev CoordinateIndex := Fin 2 × Fin 2
private abbrev Coordinates := EuclideanSpace ℂ CoordinateIndex
private abbrev μ : Measure E4 := volume
private abbrev CoordinateL2 := Lp Coordinates 2 μ

private abbrev dCutoff (χ : E4 → ℝ) (i : Fin 4) (x : E4) :=
  fderiv ℝ χ x (basis i)

private def coordinateAction (γ : CoordinateIndex → E4 → Coordinates) (x : E4)
    (z : Coordinates) : Coordinates :=
  ∑ j : CoordinateIndex, z j • γ j x

private theorem coordinateSum (z : Coordinates) :
    (∑ j : CoordinateIndex, z j • EuclideanSpace.basisFun CoordinateIndex ℂ j) = z := by
  simpa only [EuclideanSpace.basisFun_repr] using
    (EuclideanSpace.basisFun CoordinateIndex ℂ).sum_repr z

private theorem scalar_columns (r : ℝ) (z : Coordinates) (c : CoordinateIndex → Coordinates) :
    (∑ j : CoordinateIndex, z j • (r • c j)) = r • (∑ j : CoordinateIndex, z j • c j) := by
  rw [Finset.smul_sum]
  exact Finset.sum_congr rfl (fun j _ => smul_comm (z j) r (c j))

private theorem cutoff_columns (r : ℝ) (z : Coordinates) :
    (∑ j : CoordinateIndex, z j • (r • EuclideanSpace.basisFun CoordinateIndex ℂ j)) =
      r • z := by
  rw [scalar_columns, coordinateSum]

private theorem mixed_columns (r s : ℝ) (z : Coordinates)
    (γ : CoordinateIndex → E4 → Coordinates) (x : E4) :
    (∑ j : CoordinateIndex,
      z j • (r • EuclideanSpace.basisFun CoordinateIndex ℂ j + s • γ j x)) =
      r • z + s • coordinateAction γ x z := by
  simp only [smul_add, Finset.sum_add_distrib, cutoff_columns, scalar_columns, coordinateAction]

private theorem coordinateAction_smul (γ : CoordinateIndex → E4 → Coordinates)
    (x : E4) (r : ℝ) (z : Coordinates) :
    coordinateAction γ x (r • z) = r • coordinateAction γ x z := by
  unfold coordinateAction
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro j _
  change (r • z j) • γ j x = r • (z j • γ j x)
  exact smul_assoc r (z j) (γ j x)

run_cmd recordBoundary "EXACT_FINITE_COORDINATE_ALGEBRA_END"

private theorem squared_cutoff_multipliers (O : Set E4)
    (γ : Fin 4 → CoordinateIndex → E4 → Coordinates)
    (hγ : ∀ i : Fin 4, ∀ j : CoordinateIndex, ContinuousOn (γ i j) O)
    (χ : E4 → ℝ) (hχ : ContDiff ℝ ∞ χ) (hχCompact : HasCompactSupport χ)
    (hχIn : tsupport χ ⊆ O) :
    ∃ (T : CoordinateL2 →L[ℂ] CoordinateL2)
      (R : Fin 4 → CoordinateL2 →L[ℂ] CoordinateL2),
      (∀ a : CoordinateL2, (fun x : E4 => T a x) =ᵐ[μ] fun x => χ x • a x) ∧
      (∀ (i : Fin 4) (b a : CoordinateL2),
        (fun x : E4 => (T b + R i a) x) =ᵐ[μ] fun x =>
          χ x • b x + (dCutoff χ i x • a x + χ x • coordinateAction (γ i) x (a x))) := by
  classical
  let K := tsupport χ
  have hCompact : IsCompact K := hχCompact
  have hZero (x : E4) (hx : x ∉ K) : χ x = 0 :=
    Function.notMem_support.mp (fun h => hx (subset_closure h))
  have hDZero (i : Fin 4) (x : E4) (hx : x ∉ K) : dCutoff χ i x = 0 := by
    change fderiv ℝ χ x (basis i) = 0
    rw [fderiv_of_notMem_tsupport ℝ hx, zero_apply]
  have hχOne : ContDiff ℝ 1 χ := hχ.of_le (by simp)
  have hδ (i : Fin 4) : Continuous (dCutoff χ i) :=
    (hχOne.continuous_fderiv one_ne_zero).clm_apply continuous_const
  let c (j : CoordinateIndex) (x : E4) := χ x • EuclideanSpace.basisFun CoordinateIndex ℂ j
  have hc (j : CoordinateIndex) : ContinuousOn (c j) K :=
    (hχ.continuous.smul continuous_const).continuousOn
  obtain ⟨T, _, _, _, _, hT⟩ :=
    S4CompactCoordinateL2Multiplier.exists_compact_coordinate_l2_multiplier K hCompact c hc
  have hTExact (a : CoordinateL2) : (fun x : E4 => T a x) =ᵐ[μ] fun x => χ x • a x := by
    filter_upwards [hT a] with x h
    change T a x = _ at h ⊢
    rw [h]
    by_cases hx : x ∈ K
    · rw [Set.indicator_of_mem hx]
      exact cutoff_columns (χ x) (a x)
    · rw [Set.indicator_of_notMem hx, hZero x hx, zero_smul]
  let b (i : Fin 4) (j : CoordinateIndex) (x : E4) :=
    dCutoff χ i x • EuclideanSpace.basisFun CoordinateIndex ℂ j + χ x • γ i j x
  have hb (i : Fin 4) (j : CoordinateIndex) : ContinuousOn (b i j) K :=
    (((hδ i).smul continuous_const).continuousOn).add
      (hχ.continuous.continuousOn.smul ((hγ i j).mono hχIn))
  have hDirection (i : Fin 4) :
      ∃ R : CoordinateL2 →L[ℂ] CoordinateL2,
        ∀ a : CoordinateL2, (fun x : E4 => R a x) =ᵐ[μ] fun x =>
          dCutoff χ i x • a x + χ x • coordinateAction (γ i) x (a x) := by
    obtain ⟨R, _, _, _, _, hR⟩ :=
      S4CompactCoordinateL2Multiplier.exists_compact_coordinate_l2_multiplier K hCompact (b i) (hb i)
    refine ⟨R, ?_⟩
    intro a
    filter_upwards [hR a] with x h
    change R a x = _ at h ⊢
    rw [h]
    by_cases hx : x ∈ K
    · rw [Set.indicator_of_mem hx]
      exact mixed_columns (dCutoff χ i x) (χ x) (a x) (γ i) x
    · rw [Set.indicator_of_notMem hx, hDZero i x hx, hZero x hx, zero_smul, zero_smul, add_zero]
  choose R hR using hDirection
  refine ⟨T, R, hTExact, ?_⟩
  intro i b a
  filter_upwards [Lp.coeFn_add (T b) (R i a), hTExact b, hR i a] with x hAdd hValB hValA
  change (T b + R i a) x = T b x + R i a x at hAdd
  change (T b + R i a) x = _
  rw [hAdd, hValB, hValA]

run_cmd recordBoundary "ACTUAL_COMPACT_L2_MULTIPLIERS_END"

private theorem repeated_cutoff_product (r s : ℝ) (z b : Coordinates)
    (γ : CoordinateIndex → E4 → Coordinates) (x : E4) :
    r • (r • b + s • z) +
        (s • (r • z) + r • coordinateAction γ x (r • z)) =
      r ^ 2 • (b + coordinateAction γ x z) + (2 * r * s) • z := by
  rw [coordinateAction_smul]
  simp only [smul_add, smul_smul, pow_two]
  calc
    _ = (r * r) • b + (r * r) • coordinateAction γ x z +
        ((r * s) • z + (s * r) • z) := by abel
    _ = _ := by
      have h : r * s + s * r = 2 * r * s := by ring
      rw [← add_smul, h]

theorem four_coordinate_squared_cutoff_covariant_l2_approximation :
    let B := Fin 2 × Fin 2;
    let C := EuclideanSpace ℂ B;
    let μ : Measure E4 := volume;
    let H := Lp C 2 μ;
    ∀ (O : Set E4) (f : E4 → C) (w : Fin 4 → E4 → C),
      IsOpen O →
      (∀ (i : Fin 4) (K : Set E4), IsCompact K → K ⊆ O →
        MemLp f 2 (μ.restrict K) ∧ MemLp (w i) 2 (μ.restrict K)) →
      (∀ (i : Fin 4) (φ : E4 → C), ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ O →
        Integrable (fun x : E4 => inner ℂ (w i x) (φ x)) μ ∧
        Integrable (fun x : E4 => inner ℂ (f x) (fderiv ℝ φ x (basis i))) μ ∧
        (∫ x : E4, inner ℂ (w i x) (φ x) ∂μ) =
          -(∫ x : E4, inner ℂ (f x) (fderiv ℝ φ x (basis i)) ∂μ)) →
      ∀ (γ : Fin 4 → B → E4 → C), (∀ i : Fin 4, ∀ j : B, ContinuousOn (γ i j) O) →
      ∀ (χ : E4 → ℝ), ContDiff ℝ ∞ χ → HasCompactSupport χ → tsupport χ ⊆ O →
        let G := fun (i : Fin 4) (v : E4 → C) (x : E4) => ∑ j : B, v x j • γ i j x;
        let u := fun x : E4 => (χ x ^ 2) • f x;
        let v := fun (i : Fin 4) (x : E4) =>
          (χ x ^ 2) • (w i x + G i f x) + (2 * χ x * fderiv ℝ χ x (basis i)) • f x;
        ∃ (hu : MemLp u 2 μ) (hv : ∀ i : Fin 4, MemLp (v i) 2 μ)
          (φ : ℝ → E4 → C) (U : ℝ → H) (V : Fin 4 → ℝ → H),
          (∀ ε : ℝ, 0 < ε →
            ContDiff ℝ ∞ (φ ε) ∧ HasCompactSupport (φ ε) ∧
            tsupport (φ ε) ⊆ tsupport χ ∧
            (fun x : E4 => U ε x) =ᵐ[μ] φ ε ∧
            (∀ i : Fin 4, (fun x : E4 => V i ε x) =ᵐ[μ]
              fun x : E4 => fderiv ℝ (φ ε) x (basis i) + G i (φ ε) x)) ∧
          Tendsto U (𝓝 (0 : ℝ)) (𝓝 (hu.toLp u)) ∧
          (∀ i : Fin 4, Tendsto (V i) (𝓝 (0 : ℝ)) (𝓝 ((hv i).toLp (v i)))) := by
  classical
  dsimp only
  intro O f w hO hLocal hWeak γ hγ χ hχ hχCompact hχIn
  let a0 (x : E4) := χ x • f x
  let b0 (i : Fin 4) (x : E4) := χ x • w i x + dCutoff χ i x • f x
  let u (x : E4) := (χ x ^ 2) • f x
  let v (i : Fin 4) (x : E4) :=
    (χ x ^ 2) • (w i x + coordinateAction (γ i) x (f x)) +
      (2 * χ x * dCutoff χ i x) • f x
  obtain ⟨ha0, hb0, a, A, B, _, _, hPos, _, hALimit, hBLimit⟩ :=
    S4FourCoordinateSmoothGraphApproximation.four_coordinate_compact_localized_weak_graph_has_smooth_approximation
      O f w hO hLocal hWeak χ hχ hχCompact hχIn
  obtain ⟨T, R, hT, hR⟩ := squared_cutoff_multipliers O γ hγ χ hχ hχCompact hχIn
  let φ (ε : ℝ) (x : E4) := χ x • a ε x
  let U (ε : ℝ) := T (A ε)
  let V (i : Fin 4) (ε : ℝ) := T (B i ε) + R i (A ε)
  let A0 := ha0.toLp a0
  let B0 (i : Fin 4) := (hb0 i).toLp (b0 i)
  let U0 := T A0
  let V0 (i : Fin 4) := T (B0 i) + R i A0
  have hU0 : (fun x : E4 => U0 x) =ᵐ[μ] u := by
    filter_upwards [hT A0, ha0.coeFn_toLp] with x hOp hVal
    rw [hOp, hVal]
    change χ x • (χ x • f x) = (χ x ^ 2) • f x
    rw [smul_smul, pow_two]
  have hV0 (i : Fin 4) : (fun x : E4 => V0 i x) =ᵐ[μ] v i := by
    filter_upwards [hR i (B0 i) A0, ha0.coeFn_toLp, (hb0 i).coeFn_toLp] with x hOp hValA hValB
    rw [hOp, hValA, hValB]
    exact repeated_cutoff_product (χ x) (dCutoff χ i x) (f x) (w i x) (γ i) x
  have hu : MemLp u 2 μ := (Lp.memLp U0).ae_eq hU0
  have hv (i : Fin 4) : MemLp (v i) 2 μ := (Lp.memLp (V0 i)).ae_eq (hV0 i)
  have huTarget : U0 = hu.toLp u := Lp.ext (hU0.trans hu.coeFn_toLp.symm)
  have hvTarget (i : Fin 4) : V0 i = (hv i).toLp (v i) :=
    Lp.ext ((hV0 i).trans (hv i).coeFn_toLp.symm)
  refine ⟨hu, hv, φ, U, V, ?_, ?_, ?_⟩
  · intro ε hε
    obtain ⟨ha, _, _, hA, hB⟩ := hPos ε hε
    have hSupport : tsupport (φ ε) ⊆ tsupport χ := tsupport_smul_subset_left χ (a ε)
    refine ⟨hχ.smul ha, hχCompact.smul_right (f' := a ε), hSupport, ?_, ?_⟩
    · filter_upwards [hT (A ε), hA] with x hOp hVal
      change U ε x = _
      rw [hOp, hVal]
    · intro i
      filter_upwards [hR i (B i ε) (A ε), hB i, hA] with x hOp hValB hValA
      change V i ε x = fderiv ℝ (φ ε) x (basis i) + coordinateAction (γ i) x (φ ε x)
      rw [hOp, hValA, hValB]
      have hDeriv : fderiv ℝ (φ ε) x (basis i) =
          χ x • fderiv ℝ (a ε) x (basis i) + dCutoff χ i x • a ε x := by
        change fderiv ℝ (fun y => χ y • a ε y) x (basis i) = _
        rw [fderiv_fun_smul (hχ.differentiable (by simp) x) (ha.differentiable (by simp) x)]
        rfl
      rw [hDeriv]
      change χ x • fderiv ℝ (a ε) x (basis i) +
          (dCutoff χ i x • a ε x + χ x • coordinateAction (γ i) x (a ε x)) =
        (χ x • fderiv ℝ (a ε) x (basis i) + dCutoff χ i x • a ε x) +
          coordinateAction (γ i) x (χ x • a ε x)
      rw [coordinateAction_smul, add_assoc]
  · rw [← huTarget]
    exact T.continuous.continuousAt.tendsto.comp hALimit
  · intro i
    change Tendsto (V i) (𝓝 (0 : ℝ)) (𝓝 ((hv i).toLp (v i)))
    rw [← hvTarget i]
    exact (T.continuous.continuousAt.tendsto.comp (hBLimit i)).add
      ((R i).continuous.continuousAt.tendsto.comp hALimit)

run_cmd recordBoundary "EXACT_COVARIANT_SQUARED_CUTOFF_APPROXIMATION_END"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.S4SquaredCutoffCovariantL2Approximation

set_option linter.ambiguousOpen false
