import KnotHolonomy.ProofExecution20261113.OriginalReflectedCyclicPrincipalHasTheSameSignedFourRows

noncomputable section

open Set Function
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherFullAxisSignedPrincipal
open scoped Topology ContDiff BigOperators Matrix.Norms.Elementwise Matrix

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

namespace KnotHolonomy.ProofExecution20261113.OriginalSmoothReflectedColumnsGiveTheActualSignedPrincipalAtOnePoint

open private matrixRead from
  KnotHolonomy.ProofExecution20261113.OriginalASDBodyChartParametrix
open private matrixReadRow from
  KnotHolonomy.ProofExecution20261113.OriginalASDActualBodySuppliesItsPeriodicMatrixCoefficients

private theorem smooth_mask {U : Set V} {f : V → ℝ} (p : Prop) [Decidable p]
    (hf : ContDiffOn ℝ ∞ f U) :
    ContDiffOn ℝ ∞ (fun w => if p then f w else 0) U := by
  by_cases hp : p
  · simpa only [ite_eq_left hp] using hf
  · simp only [ite_eq_right hp]
    exact contDiffOn_const

private theorem smooth_evaluation {U : Set V} {F : V → V [⋀^Fin 2]→L[ℝ] ℝ}
    (hF : ContDiffOn ℝ ∞ F U) (v : Fin 2 → V) :
    ContDiffOn ℝ ∞ (fun w => F w v) U :=
  (ContinuousAlternatingMap.apply ℝ V ℝ v).contDiff.comp_contDiffOn hF

private theorem smooth_matrix {U : Set V} (D : V → Fin 4 → Fin 4 → ℝ)
    (hD : ∀ i k, ContDiffOn ℝ ∞ (fun w => D w i k) U) :
    ContDiffOn ℝ ∞ (fun w => Matrix.toEuclideanCLM (n := I) (𝕜 := ℝ)
      (fun h k => if h.1 = k.1 then D w h.2 k.2 else 0)) U := by
  apply matrixRead.contDiff.contDiffOn.comp _ (fun _ _ => Set.mem_univ _)
  apply contDiffOn_pi.mpr
  intro h
  apply contDiffOn_pi.mpr
  intro k
  exact smooth_mask (h.1 = k.1) (hD h.2 k.2)

private theorem apply_matrix (D : Fin 4 → Fin 4 → ℝ)
    (z : C) (h : Fin 3) (i : Fin 4) :
    (Matrix.toEuclideanCLM (n := I) (𝕜 := ℝ)
      (fun a k => if a.1 = k.1 then D a.2 k.2 else 0) z).ofLp (h,i) =
        ∑ k : Fin 4, D i k * z.ofLp (h,k) := by
  change (matrixRead _ z).ofLp (h,i) = _
  rw [matrixReadRow, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single h]
  · simp
  · intro c _ hc
    simp [Ne.symm hc]
  · simp

/-- Smooth variable coefficients act in each colour by the same four
columns. Their value at the normalized point is the signed principal. -/
theorem smooth_reflected_columns_give_the_actual_signed_principal_at_one_point :
    ∀ U : Set V, IsOpen U → ∀ x ∈ U, ∀ s : ℝ, s = 1 ∨ s = -1 →
  ∀ (H : V → G4) (B : Fin 3 → V → V [⋀^Fin 2]→L[ℝ] ℝ),
  (∀ i j, ContDiffOn ℝ ∞ (fun w => H w i j) U) → H x = 1 →
  (∀ t, ContDiffOn ℝ ∞ (B t) U) →
  let b := EuclideanSpace.basisFun (Fin 4) ℝ;
  let a : Fin 4 → Fin 4 := ![1,0,0,0];
  let d : Fin 4 → Fin 4 := ![2,3,1,2];
  let u : Fin 4 → Fin 4 := ![3,2,3,1];
  let R := fun i : Fin 4 => if i = 0 then (1 : ℝ) else -1;
  (∀ t l, B t x ![b (ASDGeometry.pairFirst l), b (ASDGeometry.pairSecond l)] =
    (if l = pair3 t then 1 else 0) +
      s * (if ASDGeometry.complementaryPair l = pair3 t then 1 else 0)) →
  let Q := fun (w : V) t (i j : Fin 4) =>
    (if j = a i then B t w ![b (d i),b (u i)] else 0) -
    (if j = d i then B t w ![b (a i),b (u i)] else 0) +
    (if j = u i then B t w ![b (a i),b (d i)] else 0);
  let P := fun (w : V) (i j k : Fin 4) => Fin.cases
    (R i * H w i j) (fun t => R i * s * Q w t i j) k;
  let A := fun (w : V) (j : Fin 4) => Matrix.toEuclideanCLM (n := I) (𝕜 := ℝ)
    (fun h k => if h.1 = k.1 then P w h.2 j k.2 else 0);
  (∀ j, ContDiffOn ℝ ∞ (fun w => A w j) U) ∧
  (∀ j, A x j = signedPrincipal 1 (-s) j) ∧
  (∀ w j (z : C) (h : Fin 3) (i : Fin 4),
    (A w j z).ofLp (h,i) = ∑ k : Fin 4, P w i j k * z.ofLp (h,k)) := by
  intro U _hU x _hx s hs H B hH hHx hB b a d u R hBx Q P A
  have hQ (t : Fin 3) (i j : Fin 4) : ContDiffOn ℝ ∞ (fun w => Q w t i j) U := by
    exact ((smooth_mask (j = a i) (smooth_evaluation (hB t) ![b (d i),b (u i)])).sub
      (smooth_mask (j = d i) (smooth_evaluation (hB t) ![b (a i),b (u i)]))).add
      (smooth_mask (j = u i) (smooth_evaluation (hB t) ![b (a i),b (d i)]))
  have hP (i j k : Fin 4) : ContDiffOn ℝ ∞ (fun w => P w i j k) U := by
    refine Fin.cases ?_ (fun t => ?_) k
    · exact (contDiffOn_const (c := R i)).mul (hH i j)
    · exact (contDiffOn_const (c := R i * s)).mul (hQ t i j)
  have hcenter :=
    OriginalReflectedCyclicPrincipalHasTheSameSignedFourRows.reflected_cyclic_principal_has_the_same_signed_four_rows
      s hs (fun t => B t x) hBx
  have hPx (i j k : Fin 4) : P x i j k = signedRaw 1 (-s) i j k := by
    unfold P
    rw [hHx, Matrix.one_apply]
    exact hcenter.1 i j k
  refine ⟨?_, ?_, ?_⟩
  · intro j
    exact smooth_matrix (fun w i k => P w i j k) (fun i k => hP i j k)
  · intro j
    unfold A signedPrincipal
    congr 1
    funext h k
    rw [hPx]
  · intro w j z h i
    exact apply_matrix (fun r k => P w r j k) z h i

private theorem checkedExpected :
  ∀ U : Set V, IsOpen U → ∀ x ∈ U, ∀ s : ℝ, s = 1 ∨ s = -1 →
  ∀ (H : V → G4) (B : Fin 3 → V → V [⋀^Fin 2]→L[ℝ] ℝ),
  (∀ i j, ContDiffOn ℝ ∞ (fun w => H w i j) U) → H x = 1 →
  (∀ t, ContDiffOn ℝ ∞ (B t) U) →
  let b := EuclideanSpace.basisFun (Fin 4) ℝ;
  let a : Fin 4 → Fin 4 := ![1,0,0,0];
  let d : Fin 4 → Fin 4 := ![2,3,1,2];
  let u : Fin 4 → Fin 4 := ![3,2,3,1];
  let R := fun i : Fin 4 => if i = 0 then (1 : ℝ) else -1;
  (∀ t l, B t x ![b (ASDGeometry.pairFirst l), b (ASDGeometry.pairSecond l)] =
    (if l = pair3 t then 1 else 0) +
      s * (if ASDGeometry.complementaryPair l = pair3 t then 1 else 0)) →
  let Q := fun (w : V) t (i j : Fin 4) =>
    (if j = a i then B t w ![b (d i),b (u i)] else 0) -
    (if j = d i then B t w ![b (a i),b (u i)] else 0) +
    (if j = u i then B t w ![b (a i),b (d i)] else 0);
  let P := fun (w : V) (i j k : Fin 4) => Fin.cases
    (R i * H w i j) (fun t => R i * s * Q w t i j) k;
  let A := fun (w : V) (j : Fin 4) => Matrix.toEuclideanCLM (n := I) (𝕜 := ℝ)
    (fun h k => if h.1 = k.1 then P w h.2 j k.2 else 0);
  (∀ j, ContDiffOn ℝ ∞ (fun w => A w j) U) ∧
  (∀ j, A x j = signedPrincipal 1 (-s) j) ∧
  (∀ w j (z : C) (h : Fin 3) (i : Fin 4),
    (A w j z).ofLp (h,i) = ∑ k : Fin 4, P w i j k * z.ofLp (h,k)) := smooth_reflected_columns_give_the_actual_signed_principal_at_one_point

end KnotHolonomy.ProofExecution20261113.OriginalSmoothReflectedColumnsGiveTheActualSignedPrincipalAtOnePoint
