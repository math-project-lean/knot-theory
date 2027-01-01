import KnotHolonomy.P002I02.OriginalActualQuotients
import KnotHolonomy.ContractRevision20261125.P003.P033I10NativeNormalizedCoverActual

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 80000
set_option profiler false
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

namespace KnotHolonomy.ContractRevision20261125.P003.P033OriginalSourceH1NormalControl
universe u v
attribute [local instance] originalAmbientMeasurableSpace originalAmbientBorelSpace
  originalComplementMeasurableSpace originalComplementBorelSpace
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
private abbrev X := NativeE 4
private abbrev e (j : Fin 4) : X := EuclideanSpace.basisFun (Fin 4) ℝ j
private abbrev idx (S : ASDSetup.Raw.{u} d nu omega) (p : Completion.Surface d) :
    (originalNativeAtlas S).Chart := (Sum.inl p : OriginalNativeChart S)

private theorem originalChart_contains (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)
    (p : Completion.Surface d) (Q : Set X)
    (hQV : Q ⊆ ASDGeometry.uniformizingSource S.completion nu (S.metricData.normalCharts p)) :
    Q ⊆ (originalNativeAtlas S).domain (idx S p) := by
  change Q ⊆ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts p).chart
  rw [hS.atlasReduction.1 p]
  exact hQV

def originalH1SourceCoefficient
    (S : ASDSetup.Raw.{u} d nu omega) (p : Completion.Surface d)
    (R1 : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S)
      (originalNativeAdjoint S) 1) (α : Fin 4) (s : sourceCore S R1) : X → NativeE 3 :=
  fun x => Geometry.GG37.nativeColour (originalNativeAtlas S) (OriginalNativeColour S)
    (originalNativeAdjoint S) (idx S p) (s.val (idx S p) x (fun _ : Fin 1 => e α))

def originalH1OrdinaryDirection
    (S : ASDSetup.Raw.{u} d nu omega) (p : Completion.Surface d)
    (R1 : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S)
      (originalNativeAdjoint S) 1) (α j : Fin 4) (s : sourceCore S R1) : X → NativeE 3 :=
  fun x => fderiv ℝ (originalH1SourceCoefficient S p R1 α s) x (e j)

private theorem sourceCoefficient_smooth
    (S : ASDSetup.Raw.{u} d nu omega) (p : Completion.Surface d)
    (R1 : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S)
      (originalNativeAdjoint S) 1) (α : Fin 4) (s : sourceCore S R1) :
    ContDiffOn ℝ ∞ (originalH1SourceCoefficient S p R1 α s) ((originalNativeAtlas S).domain (idx S p)) := by
  let A := originalNativeAtlas S
  let i : A.Chart := idx S p
  let ℓ := (Geometry.GG37.nativeColour A (OriginalNativeColour S) (originalNativeAdjoint S) i).toContinuousLinearEquiv.toContinuousLinearMap
  change ContDiffOn ℝ ∞ (ℓ ∘ fun x => s.val i x (fun _ : Fin 1 => e α)) (A.domain i)
  exact (ℓ.contDiff (n := ∞)).comp_contDiffOn
    (orderedEvaluation_smooth (s.val i) (A.domain i) (NativeCompactCore.core_smooth s i) _)

/-- Degree-one ordinary evaluation in any basis whose vectors are metric orthonormal;
the norm bound will be used with the *actual* GG37 constructed pointwise frame. -/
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

private theorem source_direction_readback
    (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)
    (p : Completion.Surface d)
    (R1 : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S)
      (originalNativeAdjoint S) 1) (α j : Fin 4) (s : sourceCore S R1)
    (x : X) (hx : x ∈ (originalNativeAtlas S).domain (idx S p)) :
    let i : (originalNativeAtlas S).Chart := idx S p
    let C := originalNativeConnection S hS
    let colour := Geometry.GG37.nativeColour (originalNativeAtlas S) (OriginalNativeColour S)
      (originalNativeAdjoint S) i
    let a := fun _ : Fin 1 => e α
    let w : Fin 2 → X := fun k => if k = 0 then e j else e α
    originalH1OrdinaryDirection S p R1 α j s x =
      colour (orderedCovariantTensorJet C s 1 i x w -
        C.coefficient i x (e j) (s.val i x a) +
        s.val i x (fun _ : Fin 1 => C.christoffel i x (e j) (e α))) := by
  letI := S.completion.ambientT2
  let A := originalNativeAtlas S
  let i : A.Chart := idx S p
  let C := originalNativeConnection S hS
  let colour := Geometry.GG37.nativeColour A (OriginalNativeColour S) (originalNativeAdjoint S) i
  let ℓ := colour.toContinuousLinearEquiv.toContinuousLinearMap
  let a := fun _ : Fin 1 => e α
  let w : Fin 2 → X := fun k => if k = 0 then e j else e α
  let T : X → NativeOrdered 4 1 (OriginalNativeColour S i) := s.val i
  have hc : ContDiffOn ℝ ∞ T (A.domain i) := NativeCompactCore.core_smooth s i
  have hd : DifferentiableAt ℝ T x := (hc.contDiffAt ((A.domain_open i).mem_nhds hx)).differentiableAt (by simp)
  let E := orderedEvaluation (V := OriginalNativeColour S i) a
  have hd' : HasFDerivAt (E ∘ T) (E.comp (fderiv ℝ T x)) x := E.hasFDerivAt.comp x hd.hasFDerivAt
  have df : originalH1OrdinaryDirection S p R1 α j s x =
      colour ((fderiv ℝ T x (e j)) a) := by
    change fderiv ℝ (ℓ ∘ (E ∘ T)) x (e j) = _
    rw [(ℓ.hasFDerivAt.comp x hd').fderiv]
    rfl
  have hj : orderedCovariantTensorJet C s 1 i x w =
      (fderiv ℝ T x (e j)) a + C.coefficient i x (e j) (T x a) -
        T x (fun _ : Fin 1 => C.christoffel i x (e j) (e α)) := by
    change orderedCovariantTensorJet C s (0+1) i x w = _
    rw [orderedCovariantTensorJet_succ C s 0 i x]
    have he : orderedCovariantTensorJet C s 0 i = T := by
      funext y
      exact orderedCovariantTensorJet_zero C s i y
    rw [he, orderedCovariantTensor_apply, tangentSlotDifferential_apply]
    have hw0 : w 0 = e j := by simp [w]
    have hwt : Fin.tail w = a := by funext k; simp [Fin.tail,w,a,Fin.succ_ne_zero]
    rw [hw0,hwt]
    have heq : Function.update a 0 (C.christoffel i x (e j) (w (Fin.succ 0))) =
        (fun _ : Fin 1 => C.christoffel i x (e j) (e α)) := by
      funext k
      have hk : k = (0 : Fin 1) := Subsingleton.elim _ _
      subst k
      simp [w,Fin.succ_ne_zero]
    have hs : (∑ k : Fin 1, T x
        (Function.update a k (C.christoffel i x (e j) (w k.succ)))) =
          T x (fun _ : Fin 1 => C.christoffel i x (e j) (e α)) := by
      rw [Fin.sum_univ_one]
      exact congrArg (fun v => T x v) heq
    exact congrArg (fun z : OriginalNativeColour S i =>
      (fderiv ℝ T x (e j)) a + C.coefficient i x (e j) (T x a) - z) hs
  let u₀ : OriginalNativeColour S i := (fderiv ℝ T x (e j)) a
  let b₀ : OriginalNativeColour S i := C.coefficient i x (e j) (T x a)
  let c₀ : OriginalNativeColour S i := T x (fun _ : Fin 1 => C.christoffel i x (e j) (e α))
  have hCanc (a b c : OriginalNativeColour S i) : a = (a + b - c) - b + c := by
    abel
  have hj' : orderedCovariantTensorJet C s 1 i x w = u₀ + b₀ - c₀ := hj
  change originalH1OrdinaryDirection S p R1 α j s x =
    colour (orderedCovariantTensorJet C s 1 i x w - b₀ + c₀)
  exact df.trans
    ((congrArg (fun z : OriginalNativeColour S i => colour z) (hCanc u₀ b₀ c₀)).trans
      (congrArg (fun z : OriginalNativeColour S i => colour (z - b₀ + c₀)) hj'.symm))

/-- Same underlying pointwise tensor energies, in the original chart only. -/
private theorem frame_energy_le_H1
    (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)
    (p : Completion.Surface d)
    (R1 : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S)
      (originalNativeAdjoint S) 1) (s : sourceCore S R1)
    (x : X) (hx : x ∈ (originalNativeAtlas S).domain (idx S p)) (n : Fin 2) :
    let A := originalNativeAtlas S
    let i : A.Chart := idx S p
    let g := originalNativeMetric S hS
    let C := originalNativeConnection S hS
    orderedCoefficientEnergy (Geometry.GG37.nativeMetricFrame A g i x)
      (orderedCovariantTensorJet C s n.val i x) ≤ nativeJetPairing C g s s 1 i x := by
  let := S.completion.ambientT2
  dsimp only
  rw [nativeOrderedEnergy_eq_intrinsic _ _ _ hx]
  let C := originalNativeConnection S hS
  let g := originalNativeMetric S hS
  let i : (originalNativeAtlas S).Chart := idx S p
  let f : ℕ → ℝ := fun k => nativeOrderedPairing g i x
      (orderedCovariantTensorJet C s k i x) (orderedCovariantTensorJet C s k i x)
  change f n.val ≤ ∑ k ∈ Finset.range 2, f k
  have hnon (k : ℕ) (_ : k ∈ Finset.range 2) : 0 ≤ f k := by
    change 0 ≤ nativeOrderedPairing g i x
      (orderedCovariantTensorJet C s k i x) (orderedCovariantTensorJet C s k i x)
    exact (orderedCoefficientEnergy_nonneg (Geometry.GG37.nativeMetricFrame (originalNativeAtlas S) g i x)
      (orderedCovariantTensorJet C s k i x)).trans_eq (nativeOrderedEnergy_eq_intrinsic g i x hx _)
  exact Finset.single_le_sum (f := f) hnon (Finset.mem_range.mpr n.isLt)

private theorem norm_three_bound {Y : Type v} [SeminormedAddCommGroup Y] (u v w : Y) :
    ‖u - v + w‖ ≤ (‖u‖ + ‖v‖) + ‖w‖ := by
  exact (norm_add_le (u-v) w).trans (add_le_add (norm_sub_le u v) (le_refl ‖w‖))

private theorem pointwise_control
    (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)
    (p : Completion.Surface d)
    (R1 : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S)
      (originalNativeAdjoint S) 1) (s : sourceCore S R1) (α j : Fin 4)
    (x : X) (hx : x ∈ (originalNativeAtlas S).domain (idx S p)) (B : ℝ) (hB : 1 ≤ B)
    (hmetric : ‖(originalNativeMetric S hS).tensor (idx S p) x‖ ≤ B)
    (hcolour : ‖(originalNativeConnection S hS).coefficient (idx S p) x‖ ≤ B)
    (htangent : ‖(originalNativeConnection S hS).christoffel (idx S p) x‖ ≤ B) :
    let energy := nativeJetPairing (originalNativeConnection S hS) (originalNativeMetric S hS)
      s s 1 (idx S p) x
    ‖originalH1SourceCoefficient S p R1 α s x‖ ≤ 24 * B^2 * Real.sqrt energy ∧
    ‖originalH1OrdinaryDirection S p R1 α j s x‖ ≤ 24 * B^2 * Real.sqrt energy := by
  letI := S.completion.ambientT2
  let A := originalNativeAtlas S
  let i : A.Chart := idx S p
  let g := originalNativeMetric S hS
  let C := originalNativeConnection S hS
  let G := g.tensor i x
  let frame := Geometry.GG37.nativeMetricFrame A g i x
  let F := Geometry.GG37.nativeMetricFrameCLE A g i x hx
  let b := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.map F.toLinearEquiv
  have hb (k : Fin 4) : b k = frame k := by
    rw [Module.Basis.map_apply]
    exact Geometry.GG37.nativeMetricFrameCLE_apply_basis A g i x hx k
  have horth (a k : Fin 4) : G (b a) (b k) = if a = k then 1 else 0 := by
    rw [hb,hb]
    exact Geometry.GG37.nativeMetricFrame_orthonormal A g i x hx a k
  have coord_le (w : X) (D : ℝ) (hD : 0 ≤ D) (h : G w w ≤ D^2) (k : Fin 4) :
      |b.repr w k| ≤ D := by
    have hs := (Finset.single_le_sum (fun t _ => sq_nonneg (b.repr w t)) (Finset.mem_univ k)).trans
      ((frameCoordinates_sq_sum b G horth w).le.trans h)
    rw [← sq_abs] at hs
    nlinarith [abs_nonneg (b.repr w k)]
  have hnorm (k : Fin 4) : ‖e k‖ = 1 := (EuclideanSpace.basisFun (Fin 4) ℝ).norm_eq_one k
  have hM (w : X) : G w w ≤ B * ‖w‖^2 := by
    have h₁ := (G w).le_opNorm w
    have h₂ := G.le_opNorm w
    have h₂' := mul_le_mul_of_nonneg_right h₂ (norm_nonneg w)
    have h₃ := mul_le_mul_of_nonneg_right hmetric (sq_nonneg ‖w‖)
    rw [Real.norm_eq_abs] at h₁
    have h4 := (le_abs_self (G w w)).trans h₁
    nlinarith only [h4,h₂',h₃]
  have hz (k l : Fin 4) : |b.repr (e k) l| ≤ B := by
    apply coord_le _ _ (by linarith)
    have h := hM (e k)
    rw [hnorm k] at h
    nlinarith [mul_nonneg (show 0 ≤ B by linarith) (show 0 ≤ B-1 by linarith)]
  let a := fun _ : Fin 1 => e α
  let w : Fin 2 → X := fun k => if k = 0 then e j else e α
  let y := C.christoffel i x (e j) (e α)
  let T : NativeOrdered 4 1 (OriginalNativeColour S i) := s.val i x
  let D : NativeOrdered 4 2 (OriginalNativeColour S i) := orderedCovariantTensorJet C s 1 i x
  let E := nativeJetPairing C g s s 1 i x
  have hE0 := frame_energy_le_H1 S hS p R1 s x hx (0 : Fin 2)
  have hE1 := frame_energy_le_H1 S hS p R1 s x hx (1 : Fin 2)
  change orderedCoefficientEnergy frame (orderedCovariantTensorJet C s 0 i x) ≤ E at hE0
  rw [orderedCovariantTensorJet_zero] at hE0
  change orderedCoefficientEnergy frame D ≤ E at hE1
  have hE : 0 ≤ E := (orderedCoefficientEnergy_nonneg frame D).trans hE1
  have ff (q : ℕ) (H : NativeOrdered 4 q (OriginalNativeColour S i)) (z : Fin q → X)
      (J : ℝ) (hJ : 1 ≤ J) (hc : ∀ j : Fin q, ∀ k : Fin 4, |b.repr (z j) k| ≤ J)
      (he : orderedCoefficientEnergy frame H ≤ E) :
      ‖H z‖ ≤ ((4 : ℝ)^q * J^q) * Real.sqrt E := by
    apply (eval_ord_norm_bound b J hJ H z hc).trans
    have hb' : (fun k => b k) = frame := funext hb
    have hEq := congrArg (fun t : Fin 4 → X => orderedCoefficientEnergy t H) hb'
    exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hEq.le.trans he)) (by positivity)
  have hT : ‖T a‖ ≤ (4*B)*Real.sqrt E := by
    simpa only [pow_one] using ff 1 T a B hB (fun _ k => hz α k) hE0
  have hd : ‖D w‖ ≤ (16*B^2)*Real.sqrt E := by
    have hc : ∀ (k : Fin 2) (l : Fin 4), |b.repr (w k) l| ≤ B := by
      intro k l
      by_cases hk : k = 0
      · change |b.repr (if k = 0 then e j else e α) l| ≤ B
        rw [if_pos hk]
        exact hz j l
      · change |b.repr (if k = 0 then e j else e α) l| ≤ B
        rw [if_neg hk]
        exact hz α l
    simpa only [show (4:ℝ)^2 = 16 by norm_num] using ff 2 D w B hB hc hE1
  have hy : ‖y‖ ≤ B := by
    have h₁ := ((C.christoffel i x) (e j)).le_opNorm (e α)
    have h₂ := (C.christoffel i x).le_opNorm (e j)
    simp only [hnorm,mul_one] at h₁ h₂
    exact h₁.trans (h₂.trans htangent)
  have hyc (k : Fin 4) : |b.repr y k| ≤ B^2 := by
    apply coord_le _ _ (sq_nonneg _)
    have rr : ‖y‖^2 ≤ B^2 := by gcongr
    have le₁ : B * ‖y‖^2 ≤ B * B^2 := mul_le_mul_of_nonneg_left rr (by linarith)
    have le₂ : B * B^2 ≤ (B^2)^2 := by
      have hB' : B ≤ B^2 := by nlinarith [mul_nonneg (show 0 ≤ B by linarith) (show 0 ≤ B-1 by linarith)]
      nlinarith [mul_le_mul_of_nonneg_right hB' (sq_nonneg B)]
    exact (hM y).trans (le₁.trans le₂)
  have hB2 : 1 ≤ B^2 := by nlinarith
  have ht : ‖T (fun _ : Fin 1 => y)‖ ≤ (4*B^2)*Real.sqrt E := by
    simpa only [pow_one] using ff 1 T (fun _ : Fin 1 => y) (B^2) hB2 (fun _ => hyc) hE0
  have hcl : ‖C.coefficient i x (e j) (T a)‖ ≤ (4*B^2)*Real.sqrt E := by
    have h₁ := (C.coefficient i x (e j)).le_opNorm (T a)
    have h₂ := (C.coefficient i x).le_opNorm (e j)
    simp only [hnorm,mul_one] at h₂
    have h₃ := mul_le_mul_of_nonneg_right (h₂.trans hcolour) (norm_nonneg (T a))
    have h₄ := mul_le_mul_of_nonneg_left hT (show 0 ≤ B by linarith)
    nlinarith only [h₁,h₃,h₄]
  change ‖originalH1SourceCoefficient S p R1 α s x‖ ≤ _ ∧ ‖originalH1OrdinaryDirection S p R1 α j s x‖ ≤ 24 * B^2 * Real.sqrt E
  refine ⟨?_,?_⟩
  · unfold originalH1SourceCoefficient
    rw [Geometry.GG37.nativeColour_norm]
    change ‖T a‖ ≤ 24 * B^2 * Real.sqrt E
    apply hT.trans
    have hB' : B ≤ B^2 := by nlinarith [mul_nonneg (show 0 ≤ B by linarith) (show 0 ≤ B-1 by linarith)]
    exact mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)
  · let W₁ : OriginalNativeColour S i := D w
    let W₂ : OriginalNativeColour S i := C.coefficient i x (e j) (T a)
    let W₃ : OriginalNativeColour S i := T (fun _ : Fin 1 => y)
    let colour := Geometry.GG37.nativeColour A (OriginalNativeColour S) (originalNativeAdjoint S) i
    have h0 : originalH1OrdinaryDirection S p R1 α j s x = colour (W₁ - W₂ + W₃) :=
      source_direction_readback S hS p R1 α j s x hx
    have h1 : ‖originalH1OrdinaryDirection S p R1 α j s x‖ = ‖W₁ - W₂ + W₃‖ :=
      (congrArg (fun t : NativeE 3 => ‖t‖) h0).trans
        (Geometry.GG37.nativeColour_norm A (OriginalNativeColour S) (originalNativeAdjoint S) i _)
    have hn : ‖W₁ - W₂ + W₃‖ ≤ (‖W₁‖ + ‖W₂‖) + ‖W₃‖ :=
      norm_three_bound W₁ W₂ W₃
    have hSum : (‖W₁‖ + ‖W₂‖) + ‖W₃‖ ≤
        ((16*B^2)*Real.sqrt E + (4*B^2)*Real.sqrt E) + (4*B^2)*Real.sqrt E :=
      add_le_add (add_le_add hd hcl) ht
    have hR : ((16*B^2)*Real.sqrt E + (4*B^2)*Real.sqrt E) + (4*B^2)*Real.sqrt E =
        24 * B^2 * Real.sqrt E := by ring
    exact h1.le.trans (hn.trans (hSum.trans_eq hR))

private theorem l2_integrated_bound {μ : Measure X} (v : X → NativeE 3)
    (hv : AEStronglyMeasurable v μ) (F : X → ℝ) (hF : Integrable F μ)
    (hFpos : ∀ᵐ x ∂μ, 0 ≤ F x) (B N : ℝ) (hB : 0 ≤ B) (hN : 0 ≤ N)
    (hpoint : ∀ᵐ x ∂μ, ‖v x‖ ≤ B * Real.sqrt (F x))
    (hInt : ∫ x, F x ∂μ ≤ N^2) :
    MemLp v 2 μ ∧ (eLpNorm v 2 μ).toReal ≤ B*N := by
  have hsq : (fun x => ‖v x‖^2) ≤ᵐ[μ] fun x => B^2 * F x := by
    filter_upwards [hFpos,hpoint] with x hx hp
    have hn : 0 ≤ B * Real.sqrt (F x) := mul_nonneg hB (Real.sqrt_nonneg _)
    have hs : ‖v x‖ ^ 2 ≤ (B * Real.sqrt (F x)) ^ 2 := by gcongr
    simpa only [mul_pow,Real.sq_sqrt hx] using hs
  have hi : Integrable (fun x => ‖v x‖ ^ 2) μ := by
    apply (hF.const_mul (B^2)).mono' (hv.norm.pow 2)
    filter_upwards [hsq] with x hx
    change ‖‖v x‖ ^ 2‖ ≤ B^2 * F x
    rwa [Real.norm_of_nonneg (sq_nonneg _)]
  have hm := (memLp_two_iff_integrable_sq_norm hv).mpr hi
  let z := hm.toLp v
  have hz : ‖z‖ = (eLpNorm v 2 μ).toReal := by
    rw [Lp.norm_def,eLpNorm_congr_ae hm.coeFn_toLp]
  have hnorm : ‖z‖^2 = ∫ x, ‖v x‖^2 ∂μ := by
    rw [← real_inner_self_eq_norm_sq,L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hm.coeFn_toLp] with x hx
    change inner ℝ (z x) (z x) = _
    rw [hx,real_inner_self_eq_norm_sq]
  have hle := integral_mono_ae hi (hF.const_mul (B^2)) hsq
  rw [← hnorm,integral_const_mul] at hle
  have hle' : ‖z‖^2 ≤ (B*N)^2 := by
    have h' := mul_le_mul_of_nonneg_left hInt (sq_nonneg B)
    nlinarith only [hle,h']
  have hr : ‖z‖ ≤ B*N := by
    have h := (Real.le_sqrt (norm_nonneg z) (sq_nonneg (B*N))).mpr hle'
    rwa [Real.sqrt_sq (mul_nonneg hB hN)] at h
  exact ⟨hm,hz ▸ hr⟩

private theorem physical_comparator
    (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)
    (L : NativeAtlasLaws (originalNativeAtlas S))
    (R1 : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S)
      (originalNativeAdjoint S) 1) (s : sourceCore S R1)
    (p : Completion.Surface d) (Q : Set X) :
    let μ := (originalNormalNormalizedCoverMeasure S p).restrict Q
    let F := pairingField S hS L 1 s s
    let π := (originalNativeAtlas S).projection (idx S p)
    Integrable (F ∘ π) μ ∧
      (∀ x, 0 ≤ F (π x)) ∧
      (∀ x ∈ (originalNativeAtlas S).domain (idx S p),
        F (π x) = nativeJetPairing (originalNativeConnection S hS) (originalNativeMetric S hS)
          s s 1 (idx S p) x) ∧
      (∫ x, F (π x) ∂μ) ≤ ‖sourceInsertion S hS L 1 R1 s‖^2 := by
  letI := S.completion.ambientT2
  letI := originalFullMeasure_finiteOnCompacts S hS
  let A := originalNativeAtlas S
  let i : A.Chart := idx S p
  let F := pairingField S hS L 1 s s
  let π : X → Completion.Ambient d := A.projection i
  let μ := originalNormalNormalizedCoverMeasure S p
  let ν := originalFullMeasure S
  let V := (S.metricData.normalCharts p).chart.target
  have Fspec := globalJetPairingField_spec (R := R1) L
    (originalNativeConnection S hS) (originalNativeMetric S hS)
    (originalNativeConnection_colour_smooth S hS) (originalNativeConnection_tangent_smooth S hS)
    (originalNativeConnection_firstArrow S hS) 1 ν s s
  have hF : Integrable F ν := Fspec.2.2.1
  have hFpos : ∀ y, 0 ≤ F y :=
    globalJetPairingField_nonneg (R := R1) L (originalNativeConnection S hS) (originalNativeMetric S hS)
      (originalNativeConnection_colour_smooth S hS) (originalNativeConnection_tangent_smooth S hS)
      (originalNativeConnection_firstArrow S hS) 1 ν s
  have hπ : AEMeasurable π μ := by
    change AEMeasurable (ASDGeometry.uniformizingMap S.completion nu (S.atlas.charts p).chart) μ
    rw [hS.atlasReduction.1 p]
    let U := ASDGeometry.normalUniformizingCoordinates nu
    let C := (S.metricData.normalCharts p).chart
    change AEMeasurable (C ∘ U) μ
    have hU : AEMeasurable U μ := (ASDGeometry.normalUniformizingCoordinates_continuous nu).measurable.aemeasurable
    have hC : AEMeasurable C (Measure.map U μ) := by
      rw [originalNormalNormalizedCoverMeasure_map S hS p]
      exact originalNormalChart_aemeasurable S p
    exact hC.comp_aemeasurable hU
  have hmap : Measure.map π μ = ν.restrict V :=
    originalNativeUniformizer_normalizedMeasure_actual S hS p
  have hFmap : AEStronglyMeasurable F (Measure.map π μ) := by
    rw [hmap]
    exact (hF.mono_measure Measure.restrict_le_self).aestronglyMeasurable
  have hFc : Integrable (F ∘ π) μ := by
    apply (integrable_map_measure hFmap hπ).mp
    rw [hmap]
    exact hF.mono_measure Measure.restrict_le_self
  change Integrable (F ∘ π) (μ.restrict Q) ∧ _ ∧ _ ∧
    (∫ x, F (π x) ∂μ.restrict Q) ≤ _
  refine ⟨hFc.mono_measure Measure.restrict_le_self,fun x => hFpos (π x),Fspec.2.2.2 i,?_⟩
  have hnorm : (∫ y, F y ∂ν) = ‖sourceInsertion S hS L 1 R1 s‖^2 := by
    rw [originalFullMeasure_integral]
    exact (source_norm_sq_originalMeasure S hS L 1 R1 s).symm
  calc
    (∫ x, F (π x) ∂μ.restrict Q) ≤ ∫ x, F (π x) ∂μ :=
      integral_mono_measure Measure.restrict_le_self (Eventually.of_forall (fun x => hFpos (π x))) hFc
    _ = ∫ y, F y ∂(Measure.map π μ) := (integral_map hπ hFmap).symm
    _ = ∫ y, F y ∂ν.restrict V := congrArg (fun (m : Measure (Completion.Ambient d)) => ∫ y, F y ∂m) hmap
    _ ≤ ∫ y, F y ∂ν := integral_mono_measure Measure.restrict_le_self (Eventually.of_forall hFpos) hF
    _ = _ := hnorm

private theorem compact_bound_typed {Y : Type v} [SeminormedAddCommGroup Y]
    (f : X → Y) (Q : Set X) (hQ : IsCompact Q) (hf : ContinuousOn f Q) :
    ∃ B : ℝ, ∀ x ∈ Q, ‖f x‖ ≤ B :=
  hQ.exists_bound_of_continuousOn hf

theorem originalSourceH1_normalCompact_controls
    (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)
    (L : NativeAtlasLaws (originalNativeAtlas S))
    (R1 : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S)
      (originalNativeAdjoint S) 1)
    (p : Completion.Surface d) (Q : Set X) (hQ : IsCompact Q)
    (hQV : Q ⊆ ASDGeometry.uniformizingSource S.completion nu (S.metricData.normalCharts p)) :
    ∃ Bc : ℝ, 0 < Bc ∧
      ∀ (s : sourceCore S R1) (α j : Fin 4),
        MemLp (originalH1SourceCoefficient S p R1 α s) 2 ((originalNormalNormalizedCoverMeasure S p).restrict Q) ∧
        MemLp (originalH1OrdinaryDirection S p R1 α j s) 2 ((originalNormalNormalizedCoverMeasure S p).restrict Q) ∧
        (eLpNorm (originalH1SourceCoefficient S p R1 α s) 2 ((originalNormalNormalizedCoverMeasure S p).restrict Q)).toReal ≤
          Bc * ‖sourceInsertion S hS L 1 R1 s‖ ∧
        (eLpNorm (originalH1OrdinaryDirection S p R1 α j s) 2 ((originalNormalNormalizedCoverMeasure S p).restrict Q)).toReal ≤
          Bc * ‖sourceInsertion S hS L 1 R1 s‖ := by
  let A := originalNativeAtlas S
  let i : A.Chart := idx S p
  let g := originalNativeMetric S hS
  let C := originalNativeConnection S hS
  have hU : Q ⊆ A.domain i := originalChart_contains S hS p Q hQV
  let M := (originalNativeAtlas S).Model
  let W := OriginalNativeColour S i
  have hgQ : ContinuousOn (g.tensor i) Q := (g.smooth i).continuousOn.mono hU
  have hcQ : ContinuousOn (C.coefficient i) Q :=
    (originalNativeConnection_colour_smooth S hS i).continuousOn.mono hU
  have htQ : ContinuousOn (C.christoffel i) Q :=
    (originalNativeConnection_tangent_smooth S hS i).continuousOn.mono hU
  obtain ⟨P,hP⟩ := compact_bound_typed (Y := M →L[ℝ] M →L[ℝ] ℝ) (g.tensor i) Q hQ hgQ
  obtain ⟨U,hUc⟩ := compact_bound_typed (Y := M →L[ℝ] W →L[ℝ] W) (C.coefficient i) Q hQ hcQ
  obtain ⟨V,hVc⟩ := compact_bound_typed (Y := M →L[ℝ] M →L[ℝ] M) (C.christoffel i) Q hQ htQ
  let B := 1 + max 0 P + max 0 U + max 0 V
  have hmax (z : ℝ) : 0 ≤ max 0 z := le_max_left 0 z
  have hB : 1 ≤ B := by dsimp only [B]; linarith [hmax P,hmax U,hmax V]
  have hPB : P ≤ B := by dsimp only [B]; linarith [le_max_right 0 P,hmax U,hmax V]
  have hUB : U ≤ B := by dsimp only [B]; linarith [hmax P,le_max_right 0 U,hmax V]
  have hVB : V ≤ B := by dsimp only [B]; linarith [hmax P,hmax U,le_max_right 0 V]
  let Bc := 24 * B^2
  have hBc : 0 < Bc := mul_pos (by norm_num) (pow_pos (show 0 < B by linarith) 2)
  refine ⟨Bc,hBc,?_⟩
  intro s α j
  let μ := (originalNormalNormalizedCoverMeasure S p).restrict Q
  let F := pairingField S hS L 1 s s ∘ A.projection i
  obtain ⟨hF,hFpos,hEval,hInt⟩ := physical_comparator S hS L R1 s p Q
  let f := originalH1SourceCoefficient S p R1 α s
  let u := originalH1OrdinaryDirection S p R1 α j s
  have hf0 := sourceCoefficient_smooth S p R1 α s
  have hf : AEStronglyMeasurable f μ := (hf0.continuousOn.mono hU).aestronglyMeasurable hQ.isClosed.measurableSet
  have huc : ContinuousOn u Q :=
    ((hf0.continuousOn_fderiv_of_isOpen (A.domain_open i) (by simp)).clm_apply continuousOn_const).mono hU
  have hu : AEStronglyMeasurable u μ := huc.aestronglyMeasurable hQ.isClosed.measurableSet
  have hv : ∀ x ∈ Q, ‖f x‖ ≤ Bc * Real.sqrt (F x) ∧ ‖u x‖ ≤ Bc * Real.sqrt (F x) := by
    intro x hx
    have h := pointwise_control S hS p R1 s α j x (hU hx) B hB ((hP x hx).trans hPB)
      ((hUc x hx).trans hUB) ((hVc x hx).trans hVB)
    have hh : F x = nativeJetPairing C g s s 1 i x := hEval x (hU hx)
    rw [hh]
    exact h
  have hmem : ∀ᵐ x ∂μ, x ∈ Q := ae_restrict_mem hQ.isClosed.measurableSet
  have hvf : ∀ᵐ x ∂μ, ‖f x‖ ≤ Bc * Real.sqrt (F x) := hmem.mono (fun x hx => (hv x hx).1)
  have hvu : ∀ᵐ x ∂μ, ‖u x‖ ≤ Bc * Real.sqrt (F x) := hmem.mono (fun x hx => (hv x hx).2)
  let Z := ‖sourceInsertion S hS L 1 R1 s‖
  obtain ⟨hmf,hbf⟩ := l2_integrated_bound f hf F hF (Eventually.of_forall hFpos) Bc Z hBc.le (norm_nonneg _) hvf hInt
  obtain ⟨hmu,hbu⟩ := l2_integrated_bound u hu F hF (Eventually.of_forall hFpos) Bc Z hBc.le (norm_nonneg _) hvu hInt
  exact ⟨hmf,hmu,hbf,hbu⟩

private theorem coefficient_sub
    (S : ASDSetup.Raw.{u} d nu omega) (p : Completion.Surface d)
    (R1 : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S)
      (originalNativeAdjoint S) 1) (α : Fin 4) (s t : sourceCore S R1) :
    originalH1SourceCoefficient S p R1 α (s-t) =
      originalH1SourceCoefficient S p R1 α s - originalH1SourceCoefficient S p R1 α t := by
  funext x
  let c := Geometry.GG37.nativeColour (originalNativeAtlas S) (OriginalNativeColour S)
    (originalNativeAdjoint S) (idx S p)
  let a := fun _ : Fin 1 => e α
  change c (s.val (idx S p) x a - t.val (idx S p) x a) =
    c (s.val (idx S p) x a) - c (t.val (idx S p) x a)
  exact c.map_sub _ _

private theorem direction_sub_on
    (S : ASDSetup.Raw.{u} d nu omega) (p : Completion.Surface d)
    (R1 : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S)
      (originalNativeAdjoint S) 1) (α j : Fin 4) (s t : sourceCore S R1)
    (x : X) (hx : x ∈ (originalNativeAtlas S).domain (idx S p)) :
    originalH1OrdinaryDirection S p R1 α j (s-t) x =
      originalH1OrdinaryDirection S p R1 α j s x - originalH1OrdinaryDirection S p R1 α j t x := by
  let A := originalNativeAtlas S
  let i : A.Chart := idx S p
  have hN := (A.domain_open i).mem_nhds hx
  have hs := ((sourceCoefficient_smooth S p R1 α s).contDiffAt hN).differentiableAt (by simp)
  have ht := ((sourceCoefficient_smooth S p R1 α t).contDiffAt hN).differentiableAt (by simp)
  unfold originalH1OrdinaryDirection
  rw [coefficient_sub,fderiv_sub hs ht]
  rfl

theorem originalSourceH1_normalCompact_cauchy
    (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)
    (L : NativeAtlasLaws (originalNativeAtlas S))
    (R1 : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S)
      (originalNativeAdjoint S) 1)
    (p : Completion.Surface d) (Q : Set X) (hQ : IsCompact Q)
    (hQV : Q ⊆ ASDGeometry.uniformizingSource S.completion nu (S.metricData.normalCharts p))
    (s : ℕ → sourceCore S R1)
    (hC : CauchySeq (fun N => sourceInsertion S hS L 1 R1 (s N)))
    (α j : Fin 4) :
    (∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ k l : ℕ, N ≤ k → N ≤ l →
      (eLpNorm (fun x => originalH1SourceCoefficient S p R1 α (s k) x -
        originalH1SourceCoefficient S p R1 α (s l) x) 2 ((originalNormalNormalizedCoverMeasure S p).restrict Q)).toReal < ε) ∧
    (∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ k l : ℕ, N ≤ k → N ≤ l →
      (eLpNorm (fun x => originalH1OrdinaryDirection S p R1 α j (s k) x -
        originalH1OrdinaryDirection S p R1 α j (s l) x) 2 ((originalNormalNormalizedCoverMeasure S p).restrict Q)).toReal < ε) := by
  let μ := (originalNormalNormalizedCoverMeasure S p).restrict Q
  let I := sourceInsertion S hS L 1 R1
  obtain ⟨B,hB,hBound⟩ := originalSourceH1_normalCompact_controls S hS L R1 p Q hQ hQV
  have hU := originalChart_contains S hS p Q hQV
  have hmem : ∀ᵐ x ∂μ, x ∈ Q := ae_restrict_mem hQ.isClosed.measurableSet
  have h (ε : ℝ) (he : 0 < ε) : ∃ N : ℕ, ∀ k l : ℕ, N ≤ k → N ≤ l → B * ‖I (s k - s l)‖ < ε := by
    obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp hC (ε/B) (div_pos he hB)
    refine ⟨N,fun k l hk hl => ?_⟩
    have hh : dist (I (s k)) (I (s l)) < ε/B := hN k hk l hl
    rw [dist_eq_norm,← map_sub] at hh
    simpa only [mul_comm B] using (lt_div_iff₀ hB).mp hh
  constructor
  · intro ε hε
    obtain ⟨N,hN⟩ := h ε hε
    refine ⟨N,fun k l hk hl => ?_⟩
    have hEq : (fun x => originalH1SourceCoefficient S p R1 α (s k) x -
        originalH1SourceCoefficient S p R1 α (s l) x) =
          originalH1SourceCoefficient S p R1 α (s k - s l) := (coefficient_sub S p R1 α (s k) (s l)).symm
    rw [hEq]
    exact (hBound (s k - s l) α j).2.2.1.trans_lt (hN k l hk hl)
  · intro ε hε
    obtain ⟨N,hN⟩ := h ε hε
    refine ⟨N,fun k l hk hl => ?_⟩
    have hEq : (fun x => originalH1OrdinaryDirection S p R1 α j (s k) x -
        originalH1OrdinaryDirection S p R1 α j (s l) x) =ᵐ[μ]
          originalH1OrdinaryDirection S p R1 α j (s k - s l) :=
      hmem.mono (fun x hx => (direction_sub_on S p R1 α j (s k) (s l) x (hU hx)).symm)
    rw [eLpNorm_congr_ae hEq]
    exact (hBound (s k - s l) α j).2.2.2.trans_lt (hN k l hk hl)

set_option pp.universes true
#check @originalH1SourceCoefficient
#check @originalH1OrdinaryDirection
#check @originalSourceH1_normalCompact_controls
#check @originalSourceH1_normalCompact_cauchy
#print axioms originalH1SourceCoefficient
#print axioms originalH1OrdinaryDirection
#print axioms originalSourceH1_normalCompact_controls
#print axioms originalSourceH1_normalCompact_cauchy

end KnotHolonomy.ContractRevision20261125.P003.P033OriginalSourceH1NormalControl
