import GeometryCovariantRecurrence
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 80000
open Set Function Filter MeasureTheory
open scoped Topology ENNReal ContDiff BigOperators
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open NativeFiniteJets
namespace P038.CovariantControl
universe u v
variable {D : ℕ}
private theorem frameCoordinates_sq_sum (b : Module.Basis (Fin D) ℝ (NativeE D))
    (G : NativeE D →L[ℝ] NativeE D →L[ℝ] ℝ)
    (hb : ∀ a k, G (b a) (b k) = if a = k then 1 else 0) (w : NativeE D) :
    ∑ k : Fin D, (b.repr w k)^2 = G w w := by
  classical
  let c := b.repr w
  have h (k : Fin D) : G w (b k) = c k := by
    nth_rewrite 1 [← b.sum_repr w]
    simp only [map_sum, ContinuousLinearMap.sum_apply, map_smul, ContinuousLinearMap.smul_apply,
      smul_eq_mul, hb, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq' Finset.univ k _]
    simp [c]
  calc
    _ = ∑ k : Fin D, c k * G w (b k) := by
      apply Finset.sum_congr rfl
      intro k _
      rw [h, sq]
    _ = G w (∑ k, c k • b k) := by
      simp only [map_sum,map_smul,smul_eq_mul]
    _ = G w w := by rw [show (∑ k, c k • b k) = w from b.sum_repr w]

private theorem eval_ord_norm_bound {F : Type v} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {q : ℕ} (b : Module.Basis (Fin D) ℝ (NativeE D)) (B : ℝ) (hB : 1 ≤ B)
    (T : NativeOrdered D q F) (a : Fin q → NativeE D)
    (hcoords : ∀ (j : Fin q) (k : Fin D), |b.repr (a j) k| ≤ B) :
    ‖T a‖ ≤ ((D : ℝ)^q * B^q) *
      Real.sqrt (orderedCoefficientEnergy (fun k => b k) T) := by
  classical
  let Q := orderedCoefficientEnergy (fun k => b k) T
  have hQ : 0 ≤ Q := orderedCoefficientEnergy_nonneg _ _
  let C (z : Fin q → Fin D) := ∏ j : Fin q, b.repr (a j) (z j)
  have hC (z : Fin q → Fin D) : |C z| ≤ B^q := by
    unfold C
    rw [Finset.abs_prod]
    calc
      _ ≤ ∏ _ : Fin q, B := by
        have h (s : Finset (Fin q)) : (∏ j ∈ s, |b.repr (a j) (z j)|) ≤ ∏ _ ∈ s, B := by
          induction s using Finset.induction_on with
          | empty => simp
          | @insert j s hj ih =>
            simp only [Finset.prod_insert hj]
            exact mul_le_mul (hcoords j (z j)) ih (Finset.prod_nonneg (fun _ _ => abs_nonneg _)) (by linarith)
        exact h Finset.univ
      _ = _ := by simp
  have hT (z : Fin q → Fin D) : ‖T (fun j => b (z j))‖ ≤ Real.sqrt Q := by
    apply (Real.le_sqrt (norm_nonneg _) hQ).mpr
    exact Finset.single_le_sum (fun k _ => sq_nonneg ‖T (fun j => b (k j))‖) (Finset.mem_univ z)
  have hexp : T a = ∑ z : Fin q → Fin D, C z • T (fun j => b (z j)) := by
    calc
      _ = T (fun j => ∑ k : Fin D, b.repr (a j) k • b k) :=
        congrArg (fun w : Fin q → NativeE D => T w) (funext (fun j => (b.sum_repr (a j)).symm))
      _ = _ := by rw [T.map_sum]; apply Finset.sum_congr rfl; intro z _
                  exact T.map_smul_univ _ _
  calc
    _ = ‖∑ z : Fin q → Fin D, C z • T (fun j => b (z j))‖ := by rw [hexp]
    _ ≤ ∑ z : Fin q → Fin D, ‖C z • T (fun j => b (z j))‖ := norm_sum_le _ _
    _ ≤ ∑ _ : Fin q → Fin D, B^q * Real.sqrt Q := by
      apply Finset.sum_le_sum
      intro z _
      rw [norm_smul,Real.norm_eq_abs]
      exact mul_le_mul (hC z) (hT z) (norm_nonneg _) (pow_nonneg (by linarith) _)
    _ = _ := by simp [Fintype.card_fun,Fintype.card_fin,mul_assoc,Q]

private theorem compact_bound_typed {Y : Type v} [SeminormedAddCommGroup Y]
    (f : NativeE D → Y) (Q : Set (NativeE D)) (hQ : IsCompact Q) (hf : ContinuousOn f Q) :
    ∃ B : ℝ, ∀ x ∈ Q, ‖f x‖ ≤ B :=
  hQ.exists_bound_of_continuousOn hf


variable {M : Type u} [TopologicalSpace M] [T2Space M] {A : NativeAtlasData M}
  {V : A.Chart → Type v} [∀ i, NormedAddCommGroup (V i)]
  [∀ i, InnerProductSpace ℝ (V i)]
  (Adj : NativeAdjointData A V) (C : LocalConnectionCoefficients A V)
  (g : NativeMetricData A)
theorem compact_control
    (i : (A).Chart)
    (q m : ℕ)
    (Rq : NativeOrderedTensorData (A) (V)
      (Adj) q)
    (Q : Set (A.Model)) (hQ : IsCompact Q)
    (hQU : Q ⊆ (A).domain i) :
    ∃ B : ℝ, 0 < B ∧
      ∀ (s : NativeCompactCore.Core (A)
          (fun a => NativeOrdered A.dimension q (V a)) Rq.toNativeLinearTransport)
        (n : ℕ) (hn : n ≤ m) (a : Fin (q+n) → Fin A.dimension) (x : A.Model) (hx : x ∈ Q),
        ‖P038.CovariantComparison.basisCoefficient Adj C s n i a x‖ ≤
          B * Real.sqrt (nativeJetPairing C g s s m i x) := by
  classical
  let Fibre := V i
  let e (k : Fin A.dimension) : A.Model := EuclideanSpace.basisFun (Fin A.dimension) ℝ k
  have hgQ : ContinuousOn (g.tensor i) Q := (g.smooth i).continuousOn.mono hQU
  obtain ⟨B₀,hB₀⟩ := compact_bound_typed (Y := A.Model →L[ℝ] A.Model →L[ℝ] ℝ) (g.tensor i) Q hQ hgQ
  let M : ℝ := max 1 B₀
  have hM : 1 ≤ M := le_max_left _ _
  have hpos : 0 < ((A.dimension : ℝ)+1) * M := by positivity
  refine ⟨(((A.dimension : ℝ)+1)*M)^(q+m),pow_pos hpos _,?_⟩
  intro s n hn a x hx
  have hX : x ∈ A.domain i := hQU hx
  let G := g.tensor i x
  let frame := Geometry.GG37.nativeMetricFrame A g i x
  let F := Geometry.GG37.nativeMetricFrameCLE A g i x hX
  let b := (EuclideanSpace.basisFun (Fin A.dimension) ℝ).toBasis.map F.toLinearEquiv
  have hmetric : ‖G‖ ≤ M := (hB₀ x hx).trans (le_max_right _ _)
  have hb (k : Fin A.dimension) : b k = frame k := by
    rw [Module.Basis.map_apply]
    exact Geometry.GG37.nativeMetricFrameCLE_apply_basis A g i x hX k
  have horth (j k : Fin A.dimension) : G (b j) (b k) = if j = k then 1 else 0 := by
    rw [hb,hb]
    exact Geometry.GG37.nativeMetricFrame_orthonormal A g i x hX j k
  have coord_le (w : A.Model) (D : ℝ) (hD : 0 ≤ D) (h : G w w ≤ D^2) (k : Fin A.dimension) :
      |b.repr w k| ≤ D := by
    have hs := (Finset.single_le_sum (fun t _ => sq_nonneg (b.repr w t)) (Finset.mem_univ k)).trans
      ((frameCoordinates_sq_sum b G horth w).le.trans h)
    rw [← sq_abs] at hs
    nlinarith [abs_nonneg (b.repr w k)]
  have hnorm (k : Fin A.dimension) : ‖e k‖ = 1 := (EuclideanSpace.basisFun (Fin A.dimension) ℝ).norm_eq_one k
  have hG (w : A.Model) : G w w ≤ M * ‖w‖^2 := by
    have h₁ := (G w).le_opNorm w
    have h₂ := G.le_opNorm w
    have h₂' := mul_le_mul_of_nonneg_right h₂ (norm_nonneg w)
    have h₃ := mul_le_mul_of_nonneg_right hmetric (sq_nonneg ‖w‖)
    rw [Real.norm_eq_abs] at h₁
    have h4 := (le_abs_self (G w w)).trans h₁
    nlinarith only [h4,h₂',h₃]
  have hz (k l : Fin A.dimension) : |b.repr (e k) l| ≤ M := by
    apply coord_le _ _ (by linarith)
    have h := hG (e k)
    rw [hnorm k] at h
    nlinarith [mul_nonneg (show 0 ≤ M by linarith) (show 0 ≤ M-1 by linarith)]
  let T : NativeOrdered A.dimension (q+n) Fibre := orderedCovariantTensorJet C s n i x
  let w : Fin (q+n) → A.Model := fun j => e (a j)
  let E := nativeJetPairing C g s s m i x
  let Φ (k : ℕ) := nativeOrderedPairing g i x
    (orderedCovariantTensorJet C s k i x) (orderedCovariantTensorJet C s k i x)
  have hEnEq : orderedCoefficientEnergy frame T = Φ n :=
    nativeOrderedEnergy_eq_intrinsic (V := V) (q := q+n) g i x hX T
  have hEn : Φ n ≤ E := by
    change Φ n ≤ ∑ k ∈ Finset.range (m+1), Φ k
    have hnon (k : ℕ) (_ : k ∈ Finset.range (m+1)) : 0 ≤ Φ k :=
      (orderedCoefficientEnergy_nonneg frame (orderedCovariantTensorJet C s k i x)).trans_eq
        (nativeOrderedEnergy_eq_intrinsic (V := V) (q := q+k) g i x hX _)
    exact Finset.single_le_sum (f := Φ) hnon (Finset.mem_range.mpr (Nat.lt_succ_of_le hn))
  have hE : orderedCoefficientEnergy frame T ≤ E := hEnEq.le.trans hEn
  have hb' : (fun k => b k) = frame := funext hb
  have ht := eval_ord_norm_bound b M hM T w (fun j k => hz (a j) k)
  have he : orderedCoefficientEnergy (fun k => b k) T ≤ E := by simpa only [hb'] using hE
  have hm₁ : 1 ≤ ((A.dimension : ℝ)+1)*M := by nlinarith [Nat.cast_nonneg (α := ℝ) A.dimension]
  have hm₂ : ((A.dimension:ℝ)^(q+n) * M^(q+n)) ≤ (((A.dimension : ℝ)+1)*M)^(q+m) := by
    rw [← mul_pow]
    calc
      ((A.dimension : ℝ)*M)^(q+n) ≤ (((A.dimension : ℝ)+1)*M)^(q+n) := by
        gcongr
        nlinarith
      _ ≤ _ := pow_le_pow_right₀ hm₁ (Nat.add_le_add_left hn q)
  let c := Geometry.GG37.nativeColour A (V) (Adj) i
  have hcol : ‖P038.CovariantComparison.basisCoefficient Adj C s n i a x‖ = ‖T w‖ := by
    change ‖c (T w)‖ = ‖T w‖
    exact c.norm_map _
  rw [hcol]
  exact ht.trans (mul_le_mul hm₂ (Real.sqrt_le_sqrt he) (Real.sqrt_nonneg _) (pow_nonneg hpos.le _))

end P038.CovariantControl
