import KnotHolonomy.ProofExecution20261113.SameSpectralPolynomialCountHeatSeriesSummable
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.InnerProductSpace.Dual

noncomputable section
open Set Filter
open scoped Topology ContDiff BigOperators InnerProductSpace

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 1450000
set_option debug.skipKernelTC false

namespace KnotHolonomy.ProofExecution20261113.FourCoordinateSpectralKernelSpatialSeries
universe u

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B624:{stage}:NOT_PASS {← IO.monoMsNow}"
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_09c86831abe8_B624_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else if (cwd.parent.bind (fun p => p.fileName)) == some "B624" then
    IO.FS.withFile "B624_RESIDENT_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "BEGIN"

private abbrev E4 := EuclideanSpace ℝ (Fin 4)
private abbrev ChartPair := E4 × E4
private abbrev Fiber (n : ℕ) := EuclideanSpace ℂ (Fin n)
private abbrev Operator (n : ℕ) := Fiber n →L[ℂ] Fiber n
private abbrev Jacobian (n : ℕ) := ChartPair →L[ℝ] Operator n

private abbrev direction (i : Fin 4) : E4 := EuclideanSpace.single i (1 : ℝ)

private abbrev word {n : ℕ} (a : List (Fin 4)) (f : E4 → Fiber n) : E4 → Fiber n :=
  a.foldr (fun i g x => fderiv ℝ g x (direction i)) f

private theorem word_smooth {n : ℕ} {U : Set E4} (hU : IsOpen U)
    {f : E4 → Fiber n} (hf : ContDiffOn ℝ ∞ f U) (a : List (Fin 4)) :
    ContDiffOn ℝ ∞ (word a f) U := by
  induction a with
  | nil => exact hf
  | cons i a ih =>
    exact ((contDiffOn_infty_iff_fderiv_of_isOpen hU).1 ih).2.clm_apply
      contDiffOn_const

private theorem direction_norm (i : Fin 4) : ‖direction i‖ = 1 := by
  simpa only [EuclideanSpace.basisFun_apply] using
    (EuclideanSpace.basisFun (Fin 4) ℝ).orthonormal.norm_eq_one i

private theorem direction_inner (i j : Fin 4) :
    inner ℝ (direction i) (direction j) = if i = j then 1 else 0 := by
  simpa only [EuclideanSpace.basisFun_apply] using
    (EuclideanSpace.basisFun (Fin 4) ℝ).inner_eq_ite i j

private def coordinateLift {M : Type} [NormedAddCommGroup M] [NormedSpace ℝ M] (P : ChartPair →L[ℝ] E4) (i : Fin 4) :
    M →L[ℝ] (ChartPair →L[ℝ] M) :=
  ContinuousLinearMap.smulRightL ℝ ChartPair M ((innerSL ℝ (direction i)).comp P)

private theorem coordinateLift_norm {M : Type} [NormedAddCommGroup M] [NormedSpace ℝ M] (P : ChartPair →L[ℝ] E4) (hP : ‖P‖ ≤ 1)
    (i : Fin 4) (T : M) : ‖coordinateLift P i T‖ ≤ ‖T‖ := by
  change ‖((innerSL ℝ (direction i)).comp P).smulRight T‖ ≤ ‖T‖
  have h : ‖(innerSL ℝ (direction i)).comp P‖ ≤ 1 := by
    calc
      _ ≤ ‖innerSL ℝ (direction i)‖ * ‖P‖ := (innerSL ℝ (direction i)).opNorm_comp_le P
      _ ≤ 1 := by rw [innerSL_apply_norm, direction_norm, one_mul]; exact hP
  rw [ContinuousLinearMap.norm_smulRight_apply]
  exact mul_le_of_le_one_left (norm_nonneg T) h

private abbrev leftProjection : ChartPair →L[ℝ] E4 := ContinuousLinearMap.fst ℝ E4 E4
private abbrev rightProjection : ChartPair →L[ℝ] E4 := ContinuousLinearMap.snd ℝ E4 E4

private def assemble {M : Type} [NormedAddCommGroup M] [NormedSpace ℝ M] (A B : Fin 4 → M) : (ChartPair →L[ℝ] M) :=
  (∑ i, coordinateLift leftProjection i (A i)) +
    ∑ i, coordinateLift rightProjection i (B i)

private theorem assemble_apply {M : Type} [NormedAddCommGroup M] [NormedSpace ℝ M] (A B : Fin 4 → M) (z : ChartPair) :
    assemble A B z =
      (∑ i, inner ℝ (direction i) z.1 • A i) +
        ∑ i, inner ℝ (direction i) z.2 • B i := by
  simp only [assemble, coordinateLift, add_apply, sum_apply,
    ContinuousLinearMap.smulRightL_apply_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    innerSL_apply_apply]

private theorem assemble_norm {M : Type} [NormedAddCommGroup M] [NormedSpace ℝ M] (A B : Fin 4 → M) :
    ‖assemble A B‖ ≤ (∑ i, ‖A i‖) + ∑ i, ‖B i‖ := by
  have hLeft : ‖leftProjection‖ ≤ 1 :=
    leftProjection.opNorm_le_bound zero_le_one (fun z => by
      change ‖z.1‖ ≤ 1 * ‖z‖
      rw [one_mul]
      exact norm_fst_le z)
  have hRight : ‖rightProjection‖ ≤ 1 :=
    rightProjection.opNorm_le_bound zero_le_one (fun z => by
      change ‖z.2‖ ≤ 1 * ‖z‖
      rw [one_mul]
      exact norm_snd_le z)
  have hL : ‖∑ i : Fin 4, coordinateLift leftProjection i (A i)‖ ≤ ∑ i, ‖A i‖ := by
    calc
      _ ≤ ∑ i : Fin 4, ‖coordinateLift leftProjection i (A i)‖ :=
        norm_sum_le (Finset.univ : Finset (Fin 4)) (fun i => coordinateLift leftProjection i (A i))
      _ ≤ _ := Finset.sum_le_sum fun i _ => coordinateLift_norm leftProjection hLeft i (A i)
  have hR : ‖∑ i : Fin 4, coordinateLift rightProjection i (B i)‖ ≤ ∑ i, ‖B i‖ := by
    calc
      _ ≤ ∑ i : Fin 4, ‖coordinateLift rightProjection i (B i)‖ :=
        norm_sum_le (Finset.univ : Finset (Fin 4)) (fun i => coordinateLift rightProjection i (B i))
      _ ≤ _ := Finset.sum_le_sum fun i _ => coordinateLift_norm rightProjection hRight i (B i)
  calc
    ‖assemble A B‖ ≤
        ‖∑ i : Fin 4, coordinateLift leftProjection i (A i)‖ +
          ‖∑ i : Fin 4, coordinateLift rightProjection i (B i)‖ := by
      unfold assemble
      exact norm_add_le
        (∑ i : Fin 4, coordinateLift leftProjection i (A i))
        (∑ i : Fin 4, coordinateLift rightProjection i (B i))
    _ ≤ _ := add_le_add hL hR

private theorem assemble_reconstruct {M : Type} [NormedAddCommGroup M] [NormedSpace ℝ M] (T : (ChartPair →L[ℝ] M)) :
    assemble (fun i => T (direction i, 0)) (fun i => T (0, direction i)) = T := by
  apply ContinuousLinearMap.ext
  intro z
  rw [assemble_apply]
  have hL : (∑ i, inner ℝ (direction i) z.1 • (direction i, (0 : E4))) = (z.1, 0) := by
    have h := (EuclideanSpace.basisFun (Fin 4) ℝ).sum_repr' z.1
    have h' := congrArg (ContinuousLinearMap.inl ℝ E4 E4) h
    simpa only [EuclideanSpace.basisFun_apply, map_sum, map_smul,
      ContinuousLinearMap.inl_apply] using h'
  have hR : (∑ i, inner ℝ (direction i) z.2 • ((0 : E4), direction i)) = (0, z.2) := by
    have h := (EuclideanSpace.basisFun (Fin 4) ℝ).sum_repr' z.2
    have h' := congrArg (ContinuousLinearMap.inr ℝ E4 E4) h
    simpa only [EuclideanSpace.basisFun_apply, map_sum, map_smul,
      ContinuousLinearMap.inr_apply] using h'
  simp only [← map_smul, ← map_sum, hL, hR, ← map_add, Prod.mk_add_mk, add_zero, zero_add]

private theorem assemble_left {M : Type} [NormedAddCommGroup M] [NormedSpace ℝ M] (A B : Fin 4 → M) (i : Fin 4) :
    assemble A B (direction i, 0) = A i := by
  rw [assemble_apply]
  change (∑ j, inner ℝ (direction j) (direction i) • A j) +
    ∑ j, inner ℝ (direction j) (0 : E4) • B j = A i
  simp only [direction_inner, inner_zero_right, ite_smul, one_smul, zero_smul,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_const_zero, add_zero]

private theorem assemble_right {M : Type} [NormedAddCommGroup M] [NormedSpace ℝ M] (A B : Fin 4 → M) (i : Fin 4) :
    assemble A B (0, direction i) = B i := by
  rw [assemble_apply]
  change (∑ j, inner ℝ (direction j) (0 : E4) • A j) +
    ∑ j, inner ℝ (direction j) (direction i) • B j = B i
  simp only [direction_inner, inner_zero_right, ite_smul, one_smul, zero_smul,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_const_zero, zero_add]

run_cmd recordBoundary "ORIGINAL_FOUR_PLUS_FOUR_DERIVATIVE_RECONSTRUCTION"

private theorem rankOne_real_bilinear (n : ℕ) :
    IsBoundedBilinearMap ℝ (fun z : Fiber n × Fiber n =>
      InnerProductSpace.rankOne ℂ z.1 z.2) where
  add_left x₁ x₂ y := by
    ext1 w
    simp only [InnerProductSpace.rankOne_apply, add_apply, smul_add]
  smul_left c x y := by
    ext1 w
    change inner ℂ y w • (c • x) = c • (inner ℂ y w • x)
    exact smul_comm (inner ℂ y w) c x
  add_right x y₁ y₂ := by
    ext1 w
    simp only [InnerProductSpace.rankOne_apply, add_apply, inner_add_left, add_smul]
  smul_right c x y := by
    ext1 w
    change inner ℂ (c • y) w • x = c • (inner ℂ y w • x)
    rw [(isBoundedBilinearMap_inner (𝕜 := ℂ) (E := Fiber n)).smul_left c y w, smul_assoc]
  bound := ⟨1, zero_lt_one, fun x y => by simp only [one_mul, InnerProductSpace.norm_rankOne, le_rfl]⟩

private theorem weighted_rank_hasFDerivAt {n : ℕ} (c : ℂ) {f g : E4 → Fiber n}
    (z : ChartPair) (hf : DifferentiableAt ℝ f z.1) (hg : DifferentiableAt ℝ g z.2) :
    HasFDerivAt (fun q : ChartPair => c • InnerProductSpace.rankOne ℂ (f q.1) (g q.2))
      (assemble
        (fun i => c • InnerProductSpace.rankOne ℂ (fderiv ℝ f z.1 (direction i)) (g z.2))
        (fun i => c • InnerProductSpace.rankOne ℂ (f z.1) (fderiv ℝ g z.2 (direction i)))) z := by
  let L := (fderiv ℝ f z.1).comp leftProjection
  let R := (fderiv ℝ g z.2).comp rightProjection
  have hPair : HasFDerivAt (fun q : ChartPair => (f q.1, g q.2)) (L.prod R) z :=
    (hf.hasFDerivAt.comp z leftProjection.hasFDerivAt).prodMk
      (hg.hasFDerivAt.comp z rightProjection.hasFDerivAt)
  let D : Jacobian n := c • ((rankOne_real_bilinear n).deriv (f z.1, g z.2)).comp (L.prod R)
  have hD : HasFDerivAt (fun q : ChartPair => c • InnerProductSpace.rankOne ℂ (f q.1) (g q.2))
      D z :=
    (((rankOne_real_bilinear n).hasFDerivAt (f z.1, g z.2)).comp z hPair).const_smul c
  have hL (i : Fin 4) :
      D (direction i, 0) = c • InnerProductSpace.rankOne ℂ (fderiv ℝ f z.1 (direction i)) (g z.2) := by
    simp [D, L, R]
  have hR (i : Fin 4) :
      D (0, direction i) = c • InnerProductSpace.rankOne ℂ (f z.1) (fderiv ℝ g z.2 (direction i)) := by
    simp [D, L, R]
  rw [← assemble_reconstruct D] at hD
  simpa only [hL, hR] using hD

run_cmd recordBoundary "REAL_RANK_ONE_DIFFERENTIAL"

private abbrev spectralWeight (e : ℝ) (r : ℕ) (t : ℝ) : ℂ :=
  (((-(e ^ 2)) ^ r * Real.exp (-t * e ^ 2) : ℝ) : ℂ)

private theorem spectral_weight_bound (e t δ : ℝ) (r : ℕ) (h : δ ≤ t) :
    ‖spectralWeight e r t‖ ≤ (1 + |e|) ^ (2 * r) * Real.exp (-δ * e ^ 2) := by
  have hPow : ‖((((-(e ^ 2)) ^ r : ℝ) : ℂ))‖ ≤ (1 + |e|) ^ (2 * r) := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_pow, abs_neg, abs_pow, ← pow_mul]
    exact pow_le_pow_left₀ (abs_nonneg e) (le_add_of_nonneg_left zero_le_one) _
  have hExp : Real.exp (-t * e ^ 2) ≤ Real.exp (-δ * e ^ 2) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg h) (sq_nonneg e))
  change ‖(((-(e ^ 2)) ^ r * Real.exp (-t * e ^ 2) : ℝ) : ℂ)‖ ≤ _
  rw [Complex.ofReal_mul, norm_mul, Complex.norm_real (Real.exp (-t * e ^ 2)),
    Real.norm_of_nonneg (Real.exp_nonneg _)]
  exact mul_le_mul hPow hExp (Real.exp_nonneg _) (by positivity)

private theorem weighted_rank_bound {n : ℕ} (e t δ : ℝ) (r px py : ℕ) (Cx Cy : ℝ)
    (ht : δ ≤ t) {x y : Fiber n}
    (hx : ‖x‖ ≤ Cx * (1 + |e|) ^ px) (hy : ‖y‖ ≤ Cy * (1 + |e|) ^ py) :
    ‖spectralWeight e r t • InnerProductSpace.rankOne ℂ x y‖ ≤
      (Cx * Cy) * (1 + |e|) ^ (px + py + 2 * r) * Real.exp (-δ * e ^ 2) := by
  have hRank : ‖x‖ * ‖y‖ ≤ (Cx * (1 + |e|) ^ px) * (Cy * (1 + |e|) ^ py) :=
    mul_le_mul hx hy (norm_nonneg y) ((norm_nonneg x).trans hx)
  calc
    _ = ‖spectralWeight e r t‖ * (‖x‖ * ‖y‖) := by rw [norm_smul, InnerProductSpace.norm_rankOne]
    _ ≤ ((1 + |e|) ^ (2 * r) * Real.exp (-δ * e ^ 2)) *
        ((Cx * (1 + |e|) ^ px) * (Cy * (1 + |e|) ^ py)) :=
      mul_le_mul (spectral_weight_bound e t δ r ht) hRank (mul_nonneg (norm_nonneg _) (norm_nonneg _))
        (by positivity)
    _ = _ := by simp only [pow_add]; ring

private theorem finite_linear_sum_tsum {I : Type u} {M J : Type}
    [NormedAddCommGroup M] [NormedSpace ℝ M] [NormedAddCommGroup J] [NormedSpace ℝ J]
    (L R : Fin 4 → M →L[ℝ] J) (A B : I → Fin 4 → M)
    (hA : ∀ i, Summable (fun j => A j i)) (hB : ∀ i, Summable (fun j => B j i)) :
    (∑' j, ((∑ i, L i (A j i)) + ∑ i, R i (B j i))) =
      (∑ i, L i (∑' j, A j i)) + ∑ i, R i (∑' j, B j i) := by
  have hL (i : Fin 4) : Summable (fun j => L i (A j i)) := (L i).summable (hA i)
  have hR (i : Fin 4) : Summable (fun j => R i (B j i)) := (R i).summable (hB i)
  have hLS : Summable (fun j => ∑ i, L i (A j i)) := summable_sum fun i _ => hL i
  have hRS : Summable (fun j => ∑ i, R i (B j i)) := summable_sum fun i _ => hR i
  rw [hLS.tsum_add hRS, Summable.tsum_finsetSum (fun i _ => hL i),
    Summable.tsum_finsetSum (fun i _ => hR i)]
  congr 1
  · exact Finset.sum_congr rfl (fun i _ => ((L i).map_tsum (hA i)).symm)
  · exact Finset.sum_congr rfl (fun i _ => ((R i).map_tsum (hB i)).symm)

private theorem assemble_tsum {I : Type u} {M : Type}
    [NormedAddCommGroup M] [NormedSpace ℝ M] (A B : I → Fin 4 → M)
    (hA : ∀ i, Summable (fun j => A j i)) (hB : ∀ i, Summable (fun j => B j i)) :
    (∑' j, assemble (A j) (B j)) =
      assemble (fun i => ∑' j, A j i) (fun i => ∑' j, B j i) :=
  finite_linear_sum_tsum (M := M) (J := ChartPair →L[ℝ] M)
    (coordinateLift leftProjection) (coordinateLift rightProjection) A B hA hB

private theorem finite_linear_sum_smooth {M J : Type}
    [NormedAddCommGroup M] [NormedSpace ℝ M] [NormedAddCommGroup J] [NormedSpace ℝ J]
    {S : Set ChartPair} {k : ℕ} (L R : Fin 4 → M →L[ℝ] J)
    (A B : Fin 4 → ChartPair → M)
    (hA : ∀ i, ContDiffOn ℝ k (A i) S) (hB : ∀ i, ContDiffOn ℝ k (B i) S) :
    ContDiffOn ℝ k (fun z => (∑ i, L i (A i z)) + ∑ i, R i (B i z)) S :=
  (ContDiffOn.sum fun i _ => (L i).contDiff.comp_contDiffOn (hA i)).add
    (ContDiffOn.sum fun i _ => (R i).contDiff.comp_contDiffOn (hB i))

private theorem assemble_smooth {M : Type}
    [NormedAddCommGroup M] [NormedSpace ℝ M] {S : Set ChartPair} {k : ℕ}
    (A B : Fin 4 → ChartPair → M)
    (hA : ∀ i, ContDiffOn ℝ k (A i) S) (hB : ∀ i, ContDiffOn ℝ k (B i) S) :
    ContDiffOn ℝ k (fun z => assemble (fun i => A i z) (fun i => B i z)) S :=
  finite_linear_sum_smooth (M := M) (J := ChartPair →L[ℝ] M)
    (coordinateLift leftProjection) (coordinateLift rightProjection) A B hA hB

private theorem series_derivative_of_bounds {I : Type u} {n : ℕ} {S : Set ChartPair}
    (hS : IsOpen S) (hConn : IsPreconnected S)
    {q : I → ChartPair → Operator n} {A B : I → ChartPair → Fin 4 → Operator n}
    (hq : ∀ z ∈ S, Summable (fun j => q j z))
    (hA : ∀ i, ∃ m : I → ℝ, Summable m ∧ ∀ j z, z ∈ S → ‖A j z i‖ ≤ m j)
    (hB : ∀ i, ∃ m : I → ℝ, Summable m ∧ ∀ j z, z ∈ S → ‖B j z i‖ ≤ m j)
    (hTerm : ∀ j z, z ∈ S → HasFDerivAt (q j) (assemble (A j z) (B j z)) z)
    (z : ChartPair) (hz : z ∈ S) :
    HasFDerivAt (fun w => ∑' j, q j w)
      (assemble (fun i => ∑' j, A j z i) (fun i => ∑' j, B j z i)) z := by
  classical
  choose Ax hAx hAxBound using hA
  choose By hBy hByBound using hB
  have hSumL : Summable (fun j => ∑ i, Ax i j) := summable_sum fun i _ => hAx i
  have hSumR : Summable (fun j => ∑ i, By i j) := summable_sum fun i _ => hBy i
  have hDbound (j : I) (w : ChartPair) (hw : w ∈ S) :
      ‖assemble (A j w) (B j w)‖ ≤ (∑ i, Ax i j) + ∑ i, By i j :=
    (assemble_norm _ _).trans (add_le_add (Finset.sum_le_sum fun i _ => hAxBound i j w hw)
      (Finset.sum_le_sum fun i _ => hByBound i j w hw))
  have hDeriv := hasFDerivAt_tsum_of_isPreconnected (hSumL.add hSumR) hS hConn hTerm hDbound hz
    (hq z hz) hz
  rw [assemble_tsum (fun j => A j z) (fun j => B j z)
    (fun i => (hAx i).of_norm_bounded (fun j => hAxBound i j z hz))
    (fun i => (hBy i).of_norm_bounded (fun j => hByBound i j z hz))] at hDeriv
  exact hDeriv

private theorem jointly_smooth_of_shift
    {n : ℕ} {S : Set ChartPair} (hS : IsOpen S)
    (K : List (Fin 4) → List (Fin 4) → ChartPair → Operator n)
    (hD : ∀ a b z, z ∈ S → HasFDerivAt (K a b)
      (assemble (fun i => K (i :: a) b z) (fun i => K a (i :: b) z)) z) :
    ∀ a b, ContDiffOn ℝ ∞ (K a b) S := by
  have hDiff (a b : List (Fin 4)) : DifferentiableOn ℝ (K a b) S :=
    fun z hz => (hD a b z hz).differentiableAt.differentiableWithinAt
  have hAll (k : ℕ) : ∀ a b, ContDiffOn ℝ k (K a b) S := by
    induction k with
    | zero =>
      intro a b
      exact contDiffOn_zero.mpr (hDiff a b).continuousOn
    | succ k ih =>
      intro a b
      have hField := assemble_smooth
        (fun i => K (i :: a) b) (fun i => K a (i :: b))
        (fun i => ih (i :: a) b) (fun i => ih a (i :: b))
      have hFD : ContDiffOn ℝ k (fderiv ℝ (K a b)) S :=
        hField.congr (fun z hz => (hD a b z hz).fderiv)
      have hNext : ContDiffOn ℝ ((k : WithTop ℕ∞) + 1) (K a b) S :=
        (contDiffOn_succ_iff_fderiv_of_isOpen hS).mpr ⟨hDiff a b, by simp, hFD⟩
      simpa only [Nat.cast_succ] using hNext
  exact fun a b => contDiffOn_infty.mpr (fun k => hAll k a b)

private theorem chart_partial_values {n : ℕ}
    {K : ChartPair → Operator n} {x y : E4} {A B : Fin 4 → Operator n}
    (hD : HasFDerivAt K (assemble A B) (x, y)) (i : Fin 4) :
    fderiv ℝ (fun q => K (q, y)) x (direction i) = A i ∧
      fderiv ℝ (fun q => K (x, q)) y (direction i) = B i := by
  have hL : HasFDerivAt (fun q : E4 => (q, y)) (ContinuousLinearMap.inl ℝ E4 E4) x := by
    simpa only [ContinuousLinearMap.inl_apply, Prod.mk_add_mk, add_zero, zero_add] using
      ((ContinuousLinearMap.inl ℝ E4 E4).hasFDerivAt (x := x)).add_const (0, y)
  have hR : HasFDerivAt (fun q : E4 => (x, q)) (ContinuousLinearMap.inr ℝ E4 E4) y := by
    simpa only [ContinuousLinearMap.inr_apply, Prod.mk_add_mk, add_zero, zero_add] using
      ((ContinuousLinearMap.inr ℝ E4 E4).hasFDerivAt (x := y)).add_const (x, 0)
  have hLD : fderiv ℝ (fun q => K (q, y)) x =
      (assemble A B).comp (ContinuousLinearMap.inl ℝ E4 E4) := (hD.comp x hL).fderiv
  have hRD : fderiv ℝ (fun q => K (x, q)) y =
      (assemble A B).comp (ContinuousLinearMap.inr ℝ E4 E4) := (hD.comp y hR).fderiv
  exact ⟨by rw [hLD]; exact assemble_left A B i, by rw [hRD]; exact assemble_right A B i⟩

run_cmd recordBoundary "TSUM_FINITE_RECONSTRUCTION_AND_ALL_ORDERS"

set_option linter.unusedTactic false in
theorem original_gaussian_spectral_kernel_has_the_termwise_ordered_spatial_derivatives :
∀ (I : Type u) (ev : I → ℝ) (N₀ : ℝ), 0 ≤ N₀ →
  (∀ N : ℕ, Set.Finite {j : I | |ev j| ≤ (N : ℝ)} ∧
    ((Set.ncard {j : I | |ev j| ≤ (N : ℝ)} : ℕ) : ℝ) ≤ N₀ * ((N : ℝ) + 1) ^ 4) →
  ∀ n : ℕ,
    let E4 := EuclideanSpace ℝ (Fin 4);
    let basis := fun (i : Fin 4) => EuclideanSpace.single i (1 : ℝ);
    let F := EuclideanSpace ℂ (Fin n);
    let M := F →L[ℂ] F;
    let W := fun (a : List (Fin 4)) (f : E4 → F) =>
      a.foldr (fun i g x => fderiv ℝ g x (basis i)) f;
    ∀ (cx cy : E4) (rx ry : ℝ), 0 < rx → 0 < ry →
      let U := Metric.ball cx rx;
      let V := Metric.ball cy ry;
      ∀ (ex ey : I → E4 → F),
        (∀ j, ContDiffOn ℝ ∞ (ex j) U) →
        (∀ j, ContDiffOn ℝ ∞ (ey j) V) →
        (∀ k : ℕ, ∃ (C : ℝ) (p : ℕ), 0 ≤ C ∧
          ∀ (a : List (Fin 4)), a.length ≤ k → ∀ j x, x ∈ U →
            ‖W a (ex j) x‖ ≤ C * (1 + |ev j|) ^ p) →
        (∀ k : ℕ, ∃ (C : ℝ) (p : ℕ), 0 ≤ C ∧
          ∀ (b : List (Fin 4)), b.length ≤ k → ∀ j y, y ∈ V →
            ‖W b (ey j) y‖ ≤ C * (1 + |ev j|) ^ p) →
        let term := fun (a b : List (Fin 4)) (r : ℕ) (t : ℝ) (x y : E4) (j : I) =>
          ((((-((ev j) ^ 2)) ^ r * Real.exp (-t * (ev j) ^ 2) : ℝ) : ℂ)) •
            (innerSL ℂ (W b (ey j) y)).smulRight (W a (ex j) x);
        let K := fun (a b : List (Fin 4)) (r : ℕ) (t : ℝ) (x y : E4) =>
          (∑' j, term a b r t x y j : M);
        (∀ (a b : List (Fin 4)) (r : ℕ) (δ : ℝ), 0 < δ →
          ∃ (C : ℝ) (p : ℕ), 0 ≤ C ∧
            let bound := fun j : I => C * (1 + |ev j|) ^ p * Real.exp (-δ * (ev j) ^ 2);
            Summable bound ∧
            ∀ t x y, δ ≤ t → x ∈ U → y ∈ V →
              (∀ j, ‖term a b r t x y j‖ ≤ bound j) ∧
              Summable (term a b r t x y) ∧ ‖K a b r t x y‖ ≤ ∑' j, bound j) ∧
        (∀ (a b : List (Fin 4)) (r : ℕ) (t : ℝ), 0 < t →
          ContDiffOn ℝ ∞ (fun z : E4 × E4 => K a b r t z.1 z.2) (U ×ˢ V)) ∧
        (∀ (a b : List (Fin 4)) (r : ℕ) (t : ℝ), 0 < t →
          ∀ (i : Fin 4) (x y : E4), x ∈ U → y ∈ V →
            fderiv ℝ (fun q : E4 => K a b r t q y) x (basis i) = K (i :: a) b r t x y ∧
            fderiv ℝ (fun q : E4 => K a b r t x q) y (basis i) = K a (i :: b) r t x y) := by
  classical
  intro I ev N₀ hN hCount n E4 basis F M W cx cy rx ry _hrx _hry U V ex ey hex hey hxGrowth hyGrowth
    term K
  have hU : IsOpen U := Metric.isOpen_ball
  have hV : IsOpen V := Metric.isOpen_ball
  have hS : IsOpen (U ×ˢ V) := hU.prod hV
  have hConn : IsPreconnected (U ×ˢ V) :=
    ((convex_ball cx rx).prod (convex_ball cy ry)).isPreconnected
  have hBounds (a b : List (Fin 4)) (r : ℕ) (δ : ℝ) (hδ : 0 < δ) :
      ∃ (C : ℝ) (p : ℕ), 0 ≤ C ∧
        let bound := fun j : I => C * (1 + |ev j|) ^ p * Real.exp (-δ * (ev j) ^ 2)
        Summable bound ∧
        ∀ t x y, δ ≤ t → x ∈ U → y ∈ V →
          (∀ j, ‖term a b r t x y j‖ ≤ bound j) ∧
          Summable (term a b r t x y) ∧ ‖K a b r t x y‖ ≤ ∑' j, bound j := by
    obtain ⟨Cx, px, hCx, hx⟩ := hxGrowth a.length
    obtain ⟨Cy, py, hCy, hy⟩ := hyGrowth b.length
    let p := px + py + 2 * r
    let bound (j : I) := (Cx * Cy) * (1 + |ev j|) ^ p * Real.exp (-δ * (ev j) ^ 2)
    have hCountSum :=
      SameSpectralPolynomialCountHeatSeriesSummable.original_polynomial_spectral_count_gives_all_heat_weights_summable
        I ev N₀ hN hCount δ hδ p
    have hSum : Summable bound := by
      simpa only [bound, mul_assoc] using hCountSum.mul_left (Cx * Cy)
    refine ⟨Cx * Cy, p, mul_nonneg hCx hCy, hSum, ?_⟩
    intro t x y hδt hxu hyv
    have hTerm (j : I) : ‖term a b r t x y j‖ ≤ bound j := by
      exact weighted_rank_bound (ev j) t δ r px py Cx Cy hδt
        (hx a le_rfl j x hxu) (hy b le_rfl j y hyv)
    exact ⟨hTerm, hSum.of_norm_bounded hTerm, tsum_of_norm_bounded hSum.hasSum hTerm⟩
  run_tac do liftM (recordBoundary "ACTUAL_B483_ALL_SAME_WEIGHTED_WORD_BOUNDS")
  have hDerivative (r : ℕ) (t : ℝ) (ht : 0 < t) (a b : List (Fin 4)) (z : ChartPair)
      (hz : z ∈ U ×ˢ V) :
      HasFDerivAt (fun q : ChartPair => K a b r t q.1 q.2)
        (assemble (fun i => K (i :: a) b r t z.1 z.2) (fun i => K a (i :: b) r t z.1 z.2)) z := by
    let q (j : I) (w : ChartPair) := term a b r t w.1 w.2 j
    let A (j : I) (w : ChartPair) (i : Fin 4) := term (i :: a) b r t w.1 w.2 j
    let B (j : I) (w : ChartPair) (i : Fin 4) := term a (i :: b) r t w.1 w.2 j
    have hq (w : ChartPair) (hw : w ∈ U ×ˢ V) : Summable (fun j => q j w) := by
      obtain ⟨_, _, _, _, hs⟩ := hBounds a b r t ht
      exact (hs t w.1 w.2 le_rfl hw.1 hw.2).2.1
    have hA (i : Fin 4) :
        ∃ m : I → ℝ, Summable m ∧ ∀ j w, w ∈ U ×ˢ V → ‖A j w i‖ ≤ m j := by
      obtain ⟨C, p, _, hs, hb⟩ := hBounds (i :: a) b r t ht
      refine ⟨fun j => C * (1 + |ev j|) ^ p * Real.exp (-t * (ev j) ^ 2), hs, ?_⟩
      exact fun j w hw => (hb t w.1 w.2 le_rfl hw.1 hw.2).1 j
    have hB (i : Fin 4) :
        ∃ m : I → ℝ, Summable m ∧ ∀ j w, w ∈ U ×ˢ V → ‖B j w i‖ ≤ m j := by
      obtain ⟨C, p, _, hs, hb⟩ := hBounds a (i :: b) r t ht
      refine ⟨fun j => C * (1 + |ev j|) ^ p * Real.exp (-t * (ev j) ^ 2), hs, ?_⟩
      exact fun j w hw => (hb t w.1 w.2 le_rfl hw.1 hw.2).1 j
    have hTerm (j : I) (w : ChartPair) (hw : w ∈ U ×ˢ V) :
        HasFDerivAt (q j) (assemble (A j w) (B j w)) w := by
      have hLeft : DifferentiableAt ℝ (word a (ex j)) w.1 :=
        DifferentiableWithinAt.differentiableAt
          ((word_smooth hU (hex j) a).differentiableOn (by simp) w.1 hw.1) (hU.mem_nhds hw.1)
      have hRight : DifferentiableAt ℝ (word b (ey j)) w.2 :=
        DifferentiableWithinAt.differentiableAt
          ((word_smooth hV (hey j) b).differentiableOn (by simp) w.2 hw.2) (hV.mem_nhds hw.2)
      exact weighted_rank_hasFDerivAt (spectralWeight (ev j) r t) w hLeft hRight
    exact series_derivative_of_bounds hS hConn hq hA hB hTerm z hz
  run_tac do liftM (recordBoundary "ACTUAL_SAME_TSUM_DERIVATIVE")
  refine ⟨hBounds, ?_, ?_⟩
  · intro a b r t ht
    exact jointly_smooth_of_shift hS (fun a b (w : ChartPair) => K a b r t w.1 w.2)
      (hDerivative r t ht) a b
  · intro a b r t ht i x y hx hy
    exact chart_partial_values (hDerivative r t ht a b (x, y) ⟨hx, hy⟩) i

run_cmd recordBoundary "ORIGINAL_SPATIAL_WORD_TABLE_END"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.FourCoordinateSpectralKernelSpatialSeries
