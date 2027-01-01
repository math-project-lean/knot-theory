import KnotHolonomy.ContractRevision20261125.P003.P033OriginalSourceH1NormalControl

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 80000
open Set Function Filter MeasureTheory
open scoped Topology ENNReal ContDiff BigOperators Manifold
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.P002I02
open KnotHolonomy.P002I02.OriginalActualQuotients
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open NativeFiniteJets
open KnotHolonomy.ContractRevision20261125.P003.P033I10NativeNormalizedCover
open KnotHolonomy.ContractRevision20261125.P003.P033I10NativeNormalizedCoverActual
open KnotHolonomy.ContractRevision20261125.P003.P033I10NativeCoverDensity

namespace KnotHolonomy.ContractRevision20261125.P003.P033OriginalOrderedCovariantBasisRecurrence
universe u v
attribute [local instance] originalAmbientMeasurableSpace originalAmbientBorelSpace
  originalComplementMeasurableSpace originalComplementBorelSpace
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
private abbrev X := NativeE 4

private theorem frameCoordinates_sq_sum (b : Module.Basis (Fin 4) ℝ X)
    (G : X →L[ℝ] X →L[ℝ] ℝ)
    (hb : ∀ a k, G (b a) (b k) = if a = k then 1 else 0) (w : X) :
    ∑ k : Fin 4, (b.repr w k)^2 = G w w := by
  classical
  let c := b.repr w
  have h (k : Fin 4) : G w (b k) = c k := by
    nth_rewrite 1 [← b.sum_repr w]
    simp only [map_sum, ContinuousLinearMap.sum_apply, map_smul, ContinuousLinearMap.smul_apply,
      smul_eq_mul, hb, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq' Finset.univ k _]
    simp [c]
  calc
    _ = ∑ k : Fin 4, c k * G w (b k) := by
      apply Finset.sum_congr rfl
      intro k _
      rw [h, sq]
    _ = G w (∑ k, c k • b k) := by
      simp only [map_sum,map_smul,smul_eq_mul]
    _ = G w w := by rw [show (∑ k, c k • b k) = w from b.sum_repr w]

private theorem eval_ord_norm_bound {F : Type v} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {q : ℕ} (b : Module.Basis (Fin 4) ℝ X) (B : ℝ) (hB : 1 ≤ B)
    (T : NativeOrdered 4 q F) (a : Fin q → X)
    (hcoords : ∀ (j : Fin q) (k : Fin 4), |b.repr (a j) k| ≤ B) :
    ‖T a‖ ≤ ((4 : ℝ)^q * B^q) *
      Real.sqrt (orderedCoefficientEnergy (fun k => b k) T) := by
  classical
  let Q := orderedCoefficientEnergy (fun k => b k) T
  have hQ : 0 ≤ Q := orderedCoefficientEnergy_nonneg _ _
  let C (z : Fin q → Fin 4) := ∏ j : Fin q, b.repr (a j) (z j)
  have hC (z : Fin q → Fin 4) : |C z| ≤ B^q := by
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
  have hT (z : Fin q → Fin 4) : ‖T (fun j => b (z j))‖ ≤ Real.sqrt Q := by
    apply (Real.le_sqrt (norm_nonneg _) hQ).mpr
    exact Finset.single_le_sum (fun k _ => sq_nonneg ‖T (fun j => b (k j))‖) (Finset.mem_univ z)
  have hexp : T a = ∑ z : Fin q → Fin 4, C z • T (fun j => b (z j)) := by
    calc
      _ = T (fun j => ∑ k : Fin 4, b.repr (a j) k • b k) :=
        congrArg (fun w : Fin q → X => T w) (funext (fun j => (b.sum_repr (a j)).symm))
      _ = _ := by rw [T.map_sum]; apply Finset.sum_congr rfl; intro z _
                  exact T.map_smul_univ _ _
  calc
    _ = ‖∑ z : Fin q → Fin 4, C z • T (fun j => b (z j))‖ := by rw [hexp]
    _ ≤ ∑ z : Fin q → Fin 4, ‖C z • T (fun j => b (z j))‖ := norm_sum_le _ _
    _ ≤ ∑ _ : Fin q → Fin 4, B^q * Real.sqrt Q := by
      apply Finset.sum_le_sum
      intro z _
      rw [norm_smul,Real.norm_eq_abs]
      exact mul_le_mul (hC z) (hT z) (norm_nonneg _) (pow_nonneg (by linarith) _)
    _ = _ := by simp [Fintype.card_fun,Fintype.card_fin,mul_assoc,Q]

private theorem compact_bound_typed {Y : Type v} [SeminormedAddCommGroup Y]
    (f : X → Y) (Q : Set X) (hQ : IsCompact Q) (hf : ContinuousOn f Q) :
    ∃ B : ℝ, ∀ x ∈ Q, ‖f x‖ ≤ B :=
  hQ.exists_bound_of_continuousOn hf


def originalOrderedCovariantBasisCoefficient
    (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)
    (i : (originalNativeAtlas S).Chart)
    (q : ℕ)
    (Rq : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S)
      (originalNativeAdjoint S) q)
    (s : NativeCompactCore.Core (originalNativeAtlas S)
      (fun a => NativeOrdered 4 q (OriginalNativeColour S a)) Rq.toNativeLinearTransport)
    (n : ℕ) (a : Fin (q+n) → Fin 4) (x : NativeE 4) : NativeE 3 :=
  let c := Geometry.GG37.nativeColour (originalNativeAtlas S) (OriginalNativeColour S)
    (originalNativeAdjoint S) i
  c (orderedCovariantTensorJet (originalNativeConnection S hS) s n i x
    (fun j => EuclideanSpace.basisFun (Fin 4) ℝ (a j)))

theorem originalOrderedCovariantBasisCoefficient_direction
    (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)
    (i : (originalNativeAtlas S).Chart)
    (q : ℕ)
    (Rq : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S)
      (originalNativeAdjoint S) q)
    (s : NativeCompactCore.Core (originalNativeAtlas S)
      (fun a => NativeOrdered 4 q (OriginalNativeColour S a)) Rq.toNativeLinearTransport)
    (n : ℕ) (a : Fin (q+n) → Fin 4) (j : Fin 4)
    (x : NativeE 4) (hx : x ∈ (originalNativeAtlas S).domain i) :
    let C := originalNativeConnection S hS
    let c := Geometry.GG37.nativeColour (originalNativeAtlas S) (OriginalNativeColour S)
      (originalNativeAdjoint S) i
    let e := EuclideanSpace.basisFun (Fin 4) ℝ
    let f := originalOrderedCovariantBasisCoefficient S hS i q Rq s
    fderiv ℝ (f n a) x (e j) =
      f (n+1) (Fin.cons j a) x -
        c (C.coefficient i x (e j) (c.symm (f n a x))) +
        ∑ k : Fin (q+n), ∑ t : Fin 4,
          (e.toBasis.repr (C.christoffel i x (e j) (e (a k))) t) •
            f n (Function.update a k t) x := by
  classical
  letI : T2Space (Completion.Ambient d) := S.completion.ambientT2
  intro C c e f
  let V := OriginalNativeColour S i
  let T : X → NativeOrdered 4 (q+n) V := orderedCovariantTensorJet C s n i
  let w : Fin (q+n) → X := fun k => e (a k)
  let W : Fin ((q+n)+1) → X := Fin.cons (e j) w
  let ev := orderedEvaluation (V := V) w
  let cₗ := c.toContinuousLinearEquiv.toContinuousLinearMap
  have hs : ContDiffOn ℝ ∞ T ((originalNativeAtlas S).domain i) :=
    orderedCovariantTensorJet_smooth C s (originalNativeConnection_colour_smooth S hS)
      (originalNativeConnection_tangent_smooth S hS) n i
  have hd : DifferentiableAt ℝ T x :=
    (hs.contDiffAt (((originalNativeAtlas S).domain_open i).mem_nhds hx)).differentiableAt (by simp)
  have hDer : fderiv ℝ (f n a) x (e j) = c ((fderiv ℝ T x (e j)) w) := by
    change fderiv ℝ (cₗ ∘ (ev ∘ T)) x (e j) = _
    have hE := ev.hasFDerivAt.comp x hd.hasFDerivAt
    rw [(cₗ.hasFDerivAt.comp x hE).fderiv] <;> rfl
  have hW0 : W 0 = e j := @Fin.cons_zero (q+n) (fun _ : Fin ((q+n)+1) => X) (e j) w
  have hWT : Fin.tail W = w := @Fin.tail_cons (q+n) (fun _ : Fin ((q+n)+1) => X) (e j) w
  have hWcomp : (fun k : Fin ((q+n)+1) => e ((Fin.cons j a : Fin ((q+n)+1) → Fin 4) k)) = W := by
    funext k
    refine Fin.cases ?_ (fun l => ?_) k
    · simp only [W, Fin.cons_zero]
    · simp only [W, w, Fin.cons_succ]
  let G (k : Fin (q+n)) := C.christoffel i x (e j) (w k)
  let col := C.coefficient i x (e j) (T x w)
  let cor : V := ∑ k : Fin (q+n), T x (Function.update w k (G k))
  have hTang : tangentSlotDifferential (A := originalNativeAtlas S) (V := OriginalNativeColour S) (q := q+n) i (T x) (fun _ => C.christoffel i x (e j)) w = cor := by
    exact tangentSlotDifferential_apply (A := originalNativeAtlas S) (V := OriginalNativeColour S) (q := q+n) i (T x) (fun _ => C.christoffel i x (e j)) w
  have hEq : orderedCovariantTensorJet C s (n+1) i x W =
      (fderiv ℝ T x (e j)) w + col - cor := by
    calc
      _ = orderedCovariantTensor C i T x W :=
        congrArg (fun L : NativeOrdered 4 ((q+n)+1) V => L W) (orderedCovariantTensorJet_succ C s n i x)
      _ = (fderiv ℝ T x (W 0)) (Fin.tail W) +
          C.coefficient i x (W 0) (T x (Fin.tail W)) -
          tangentSlotDifferential (A := originalNativeAtlas S) (V := OriginalNativeColour S) (q := q+n) i (T x) (fun _ => C.christoffel i x (W 0)) (Fin.tail W) :=
        orderedCovariantTensor_apply C i T x W
      _ = _ := by
        rw [hW0, hWT, hTang] <;> rfl
  have hnxt : f (n+1) (Fin.cons j a) x = c (orderedCovariantTensorJet C s (n+1) i x W) :=
    congrArg (fun u : Fin ((q+n)+1) → X => c (orderedCovariantTensorJet C s (n+1) i x u)) hWcomp
  have hBack : c.symm (f n a x) = T x w := c.symm_apply_apply (T x w)
  have hUp (k : Fin (q+n)) (t : Fin 4) :
      Function.update w k (e t) = fun l => e ((Function.update a k t) l) := by
    funext l
    by_cases hl : l = k
    · subst l
      simp only [Function.update_self]
    · simp only [Function.update_of_ne hl, w]
  have hSlot (k : Fin (q+n)) :
      c (T x (Function.update w k (G k))) =
        ∑ t : Fin 4, (e.toBasis.repr (G k) t) • f n (Function.update a k t) x := by
    let L := (T x).toContinuousLinearMap w k
    have hL (u : X) : L u = T x (Function.update w k u) :=
      ContinuousMultilinearMap.toContinuousLinearMap_apply _ _ _ _
    calc
      _ = c (L (G k)) := congrArg (fun z : V => c z) (hL (G k)).symm
      _ = c (L (∑ t : Fin 4, (e.toBasis.repr (G k) t) • e t)) :=
        congrArg (fun z : X => c (L z)) (e.toBasis.sum_repr (G k)).symm
      _ = ∑ t : Fin 4, (e.toBasis.repr (G k) t) • c (L (e t)) := by
        simp only [map_sum, map_smul]
      _ = _ := by
        apply Finset.sum_congr rfl
        intro t _
        rw [hL, hUp] <;> rfl
  have hOrd : (fderiv ℝ T x (e j)) w =
      orderedCovariantTensorJet C s (n+1) i x W - col + cor := by
    rw [hEq]
    abel
  have hCor : c cor =
      ∑ k : Fin (q+n), ∑ t : Fin 4, (e.toBasis.repr (G k) t) • f n (Function.update a k t) x := by
    change c (∑ k : Fin (q+n), T x (Function.update w k (G k))) = _
    rw [map_sum]
    exact Finset.sum_congr rfl (fun k _ => hSlot k)
  calc
    fderiv ℝ (f n a) x (e j) = c ((fderiv ℝ T x (e j)) w) := hDer
    _ = c (orderedCovariantTensorJet C s (n+1) i x W - col + cor) :=
      congrArg (fun z : V => c z) hOrd
    _ = _ := by
      rw [map_add, map_sub, ← hnxt, hBack, hCor] <;> rfl

theorem originalOrderedCovariantBasisCoefficient_compact_control
    (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)
    (i : (originalNativeAtlas S).Chart)
    (q m : ℕ)
    (Rq : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S)
      (originalNativeAdjoint S) q)
    (Q : Set (NativeE 4)) (hQ : IsCompact Q)
    (hQU : Q ⊆ (originalNativeAtlas S).domain i) :
    let C := originalNativeConnection S hS
    let g := originalNativeMetric S hS
    ∃ B : ℝ, 0 < B ∧
      ∀ (s : NativeCompactCore.Core (originalNativeAtlas S)
          (fun a => NativeOrdered 4 q (OriginalNativeColour S a)) Rq.toNativeLinearTransport)
        (n : ℕ) (hn : n ≤ m) (a : Fin (q+n) → Fin 4) (x : NativeE 4) (hx : x ∈ Q),
        ‖originalOrderedCovariantBasisCoefficient S hS i q Rq s n a x‖ ≤
          B * Real.sqrt (nativeJetPairing C g s s m i x) := by
  classical
  letI : T2Space (Completion.Ambient d) := S.completion.ambientT2
  intro C g
  let A := originalNativeAtlas S
  let V := OriginalNativeColour S i
  let e (k : Fin 4) : X := EuclideanSpace.basisFun (Fin 4) ℝ k
  have hgQ : ContinuousOn (g.tensor i) Q := (g.smooth i).continuousOn.mono hQU
  obtain ⟨B₀,hB₀⟩ := compact_bound_typed (Y := X →L[ℝ] X →L[ℝ] ℝ) (g.tensor i) Q hQ hgQ
  let M : ℝ := max 1 B₀
  have hM : 1 ≤ M := le_max_left _ _
  have hpos : 0 < (4 : ℝ) * M := by linarith
  refine ⟨(4*M)^(q+m),pow_pos hpos _,?_⟩
  intro s n hn a x hx
  have hX : x ∈ A.domain i := hQU hx
  let G := g.tensor i x
  let frame := Geometry.GG37.nativeMetricFrame A g i x
  let F := Geometry.GG37.nativeMetricFrameCLE A g i x hX
  let b := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.map F.toLinearEquiv
  have hmetric : ‖G‖ ≤ M := (hB₀ x hx).trans (le_max_right _ _)
  have hb (k : Fin 4) : b k = frame k := by
    rw [Module.Basis.map_apply]
    exact Geometry.GG37.nativeMetricFrameCLE_apply_basis A g i x hX k
  have horth (j k : Fin 4) : G (b j) (b k) = if j = k then 1 else 0 := by
    rw [hb,hb]
    exact Geometry.GG37.nativeMetricFrame_orthonormal A g i x hX j k
  have coord_le (w : X) (D : ℝ) (hD : 0 ≤ D) (h : G w w ≤ D^2) (k : Fin 4) :
      |b.repr w k| ≤ D := by
    have hs := (Finset.single_le_sum (fun t _ => sq_nonneg (b.repr w t)) (Finset.mem_univ k)).trans
      ((frameCoordinates_sq_sum b G horth w).le.trans h)
    rw [← sq_abs] at hs
    nlinarith [abs_nonneg (b.repr w k)]
  have hnorm (k : Fin 4) : ‖e k‖ = 1 := (EuclideanSpace.basisFun (Fin 4) ℝ).norm_eq_one k
  have hG (w : X) : G w w ≤ M * ‖w‖^2 := by
    have h₁ := (G w).le_opNorm w
    have h₂ := G.le_opNorm w
    have h₂' := mul_le_mul_of_nonneg_right h₂ (norm_nonneg w)
    have h₃ := mul_le_mul_of_nonneg_right hmetric (sq_nonneg ‖w‖)
    rw [Real.norm_eq_abs] at h₁
    have h4 := (le_abs_self (G w w)).trans h₁
    nlinarith only [h4,h₂',h₃]
  have hz (k l : Fin 4) : |b.repr (e k) l| ≤ M := by
    apply coord_le _ _ (by linarith)
    have h := hG (e k)
    rw [hnorm k] at h
    nlinarith [mul_nonneg (show 0 ≤ M by linarith) (show 0 ≤ M-1 by linarith)]
  let T : NativeOrdered 4 (q+n) V := orderedCovariantTensorJet C s n i x
  let w : Fin (q+n) → X := fun j => e (a j)
  let E := nativeJetPairing C g s s m i x
  let Φ (k : ℕ) := nativeOrderedPairing g i x
    (orderedCovariantTensorJet C s k i x) (orderedCovariantTensorJet C s k i x)
  have hEnEq : orderedCoefficientEnergy frame T = Φ n :=
    nativeOrderedEnergy_eq_intrinsic (V := OriginalNativeColour S) (q := q+n) g i x hX T
  have hEn : Φ n ≤ E := by
    change Φ n ≤ ∑ k ∈ Finset.range (m+1), Φ k
    have hnon (k : ℕ) (_ : k ∈ Finset.range (m+1)) : 0 ≤ Φ k :=
      (orderedCoefficientEnergy_nonneg frame (orderedCovariantTensorJet C s k i x)).trans_eq
        (nativeOrderedEnergy_eq_intrinsic (V := OriginalNativeColour S) (q := q+k) g i x hX _)
    exact Finset.single_le_sum (f := Φ) hnon (Finset.mem_range.mpr (Nat.lt_succ_of_le hn))
  have hE : orderedCoefficientEnergy frame T ≤ E := hEnEq.le.trans hEn
  have hb' : (fun k => b k) = frame := funext hb
  have ht := eval_ord_norm_bound b M hM T w (fun j k => hz (a j) k)
  have he : orderedCoefficientEnergy (fun k => b k) T ≤ E := by simpa only [hb'] using hE
  have hm₁ : 1 ≤ 4*M := by linarith
  have hm₂ : ((4:ℝ)^(q+n) * M^(q+n)) ≤ (4*M)^(q+m) := by
    rw [← mul_pow]
    exact pow_le_pow_right₀ hm₁ (Nat.add_le_add_left hn q)
  let c := Geometry.GG37.nativeColour A (OriginalNativeColour S) (originalNativeAdjoint S) i
  have hcol : ‖originalOrderedCovariantBasisCoefficient S hS i q Rq s n a x‖ = ‖T w‖ := by
    change ‖c (T w)‖ = ‖T w‖
    exact c.norm_map _
  rw [hcol]
  exact ht.trans (mul_le_mul hm₂ (Real.sqrt_le_sqrt he) (Real.sqrt_nonneg _) (pow_nonneg hpos.le _))

end KnotHolonomy.ContractRevision20261125.P003.P033OriginalOrderedCovariantBasisRecurrence

#check KnotHolonomy.ContractRevision20261125.P003.P033OriginalOrderedCovariantBasisRecurrence.originalOrderedCovariantBasisCoefficient
#print axioms KnotHolonomy.ContractRevision20261125.P003.P033OriginalOrderedCovariantBasisRecurrence.originalOrderedCovariantBasisCoefficient
#check KnotHolonomy.ContractRevision20261125.P003.P033OriginalOrderedCovariantBasisRecurrence.originalOrderedCovariantBasisCoefficient_compact_control
#print axioms KnotHolonomy.ContractRevision20261125.P003.P033OriginalOrderedCovariantBasisRecurrence.originalOrderedCovariantBasisCoefficient_compact_control
#check KnotHolonomy.ContractRevision20261125.P003.P033OriginalOrderedCovariantBasisRecurrence.originalOrderedCovariantBasisCoefficient_direction
#print axioms KnotHolonomy.ContractRevision20261125.P003.P033OriginalOrderedCovariantBasisRecurrence.originalOrderedCovariantBasisCoefficient_direction
