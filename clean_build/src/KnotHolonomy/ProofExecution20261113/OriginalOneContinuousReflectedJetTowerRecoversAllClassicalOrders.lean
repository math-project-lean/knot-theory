import KnotHolonomy.ProofExecution20261113.OriginalAllTheContinuousReflectedSlotsKeepTheirActualInnerTests
import KnotHolonomy.ProofExecution20261113.OriginalASDWeakStabilizerRecoversItsSmoothParallelLine
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherFixedReadWeakJets

noncomputable section

open Set Filter MeasureTheory
open scoped _root_.Topology ContDiff BigOperators
open KnotHolonomy.ProofExecution20261113
open OriginalASDRegularSourcePRO002HigherFixedReadWeakJets (E4 Flat OrderedWeakJets)
local notation "C" => EuclideanSpace ℝ (Fin 3 × Fin 4)

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 900000
set_option maxHeartbeats 20000000
set_option backward.isDefEq.respectTransparency false

open OriginalAllTheContinuousReflectedSlotsKeepTheirActualInnerTests
open private weak_local_hasFDerivAt coordBasis from
  KnotHolonomy.ProofExecution20261113.OriginalASDWeakStabilizerRecoversItsSmoothParallelLine

namespace KnotHolonomy.ProofExecution20261113.OriginalOneContinuousReflectedJetTowerRecoversAllClassicalOrders

-- A scalar test in one fixed target direction. All identities below use
-- ambient volume, including the right-hand side with the differentiated test.
private def slotTest (ℓ : Fin 3 × Fin 4) (φ : E4 → ℝ) (z : E4) : C :=
  φ z • EuclideanSpace.single ℓ (1 : ℝ)

private theorem slotTest_support (ℓ : Fin 3 × Fin 4) (φ : E4 → ℝ) :
    tsupport (slotTest ℓ φ) ⊆ tsupport φ :=
  tsupport_smul_subset_left φ (fun _ => EuclideanSpace.single ℓ (1 : ℝ))

private theorem slotTest_compact (ℓ : Fin 3 × Fin 4) {φ : E4 → ℝ}
    (hc : HasCompactSupport φ) : HasCompactSupport (slotTest ℓ φ) := by
  exact hc.smul_right (f' := fun _ => EuclideanSpace.single ℓ (1 : ℝ))

private theorem slotTest_smooth (ℓ : Fin 3 × Fin 4) {φ : E4 → ℝ}
    (hφ : ContDiff ℝ ∞ φ) : ContDiff ℝ ∞ (slotTest ℓ φ) :=
  hφ.smul (contDiff_const (c := EuclideanSpace.single ℓ (1 : ℝ)))

private theorem slotTest_fderiv (ℓ : Fin 3 × Fin 4) {φ : E4 → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (z v : E4) :
    fderiv ℝ (slotTest ℓ φ) z v =
      fderiv ℝ φ z v • EuclideanSpace.single ℓ (1 : ℝ) := by
  have hd : DifferentiableAt ℝ φ z :=
    hφ.differentiable (by simp) z
  have ht : HasFDerivAt (slotTest ℓ φ)
      ((fderiv ℝ φ z).smulRight (EuclideanSpace.single ℓ (1 : ℝ))) z :=
    hd.hasFDerivAt.smul_const _
  rw [ht.fderiv]
  rfl

private theorem inner_slot (ℓ : Fin 3 × Fin 4) (x : C) (r : ℝ) :
    inner ℝ x (r • EuclideanSpace.single ℓ (1 : ℝ)) = x ℓ * r := by
  rw [real_inner_smul_right, EuclideanSpace.inner_single_right]
  simp [mul_comm]

private theorem slotTest_left (ℓ : Fin 3 × Fin 4) (φ : E4 → ℝ) (g : E4 → C) :
    (∫ z, inner ℝ (g z) (slotTest ℓ φ z)) = (∫ z, g z ℓ * φ z) := by
  apply integral_congr_ae
  refine Eventually.of_forall ?_
  intro z
  exact inner_slot ℓ (g z) (φ z)

private theorem slotTest_right (ℓ : Fin 3 × Fin 4) {φ : E4 → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (f : E4 → C) (v : E4) :
    (∫ z, inner ℝ (f z) (fderiv ℝ (slotTest ℓ φ) z v)) =
      (∫ z, f z ℓ * fderiv ℝ φ z v) := by
  apply integral_congr_ae
  refine Eventually.of_forall ?_
  intro z
  change inner ℝ (f z) (fderiv ℝ (slotTest ℓ φ) z v) = f z ℓ * fderiv ℝ φ z v
  rw [slotTest_fderiv ℓ hφ, inner_slot]

private theorem coordBasis_single (i : Fin 4) :
    coordBasis i = EuclideanSpace.single i (1 : ℝ) := by
  change EuclideanSpace.basisFun (Fin 4) ℝ i = _
  exact EuclideanSpace.basisFun_apply _ _ _

private def testRow (V : Set E4) (f g : E4 → C) (i : Fin 4) : Prop :=
  ∀ v : E4 → C, ContDiff ℝ ∞ v → HasCompactSupport v → tsupport v ⊆ V →
    (∫ z, inner ℝ (g z) (v z)) =
      -(∫ z, inner ℝ (f z) (fderiv ℝ v z (EuclideanSpace.single i (1 : ℝ))))

private theorem scalar_test_row {V : Set E4} {f g : E4 → C} {i : Fin 4}
    (hw : testRow V f g i) (ℓ : Fin 3 × Fin 4)
    (φ : E4 → ℝ) (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (hs : tsupport φ ⊆ V) :
    (∫ z, g z ℓ * φ z) = -(∫ z, f z ℓ * fderiv ℝ φ z (coordBasis i)) := by
  have hsub := (slotTest_support ℓ φ).trans hs
  have ht := hw (slotTest ℓ φ) (slotTest_smooth ℓ hφ) (slotTest_compact ℓ hc) hsub
  rw [slotTest_left, slotTest_right ℓ hφ] at ht
  rw [coordBasis_single]
  exact ht

-- Assemble the scalar Jacobian from the four actual children of a word.
private def rowDerivative (g : Fin 4 → E4 → C) (ℓ : Fin 3 × Fin 4)
    (z : E4) : E4 →L[ℝ] ℝ :=
  ∑ i : Fin 4, g i z ℓ • EuclideanSpace.proj (𝕜 := ℝ) i

private theorem rowDerivative_apply (g : Fin 4 → E4 → C)
    (ℓ : Fin 3 × Fin 4) (z v : E4) :
    rowDerivative g ℓ z v = ∑ i : Fin 4, g i z ℓ * v i := by
  unfold rowDerivative
  rw [_root_.sum_apply]
  rfl

private theorem rowDerivative_basis (g : Fin 4 → E4 → C)
    (ℓ : Fin 3 × Fin 4) (z : E4) (i : Fin 4) :
    rowDerivative g ℓ z (coordBasis i) = g i z ℓ := by
  rw [coordBasis_single, rowDerivative_apply]
  simp

private theorem rowDerivative_regular {V : Set E4} {g : Fin 4 → E4 → C}
    (ℓ : Fin 3 × Fin 4) (n : ℕ)
    (hg : ∀ i, ContDiffOn ℝ n (fun z => g i z ℓ) V) :
    ContDiffOn ℝ n (rowDerivative g ℓ) V := by
  unfold rowDerivative
  apply ContDiffOn.sum
  intro i _
  exact (hg i).smul (contDiffOn_const (c := EuclideanSpace.proj (𝕜 := ℝ) i))

private theorem slot_continuous {V : Set E4} {f : E4 → C}
    (hf : Continuous f) (ℓ : Fin 3 × Fin 4) :
    ContinuousOn (fun z => f z ℓ) V :=
  ((EuclideanSpace.proj (𝕜 := ℝ) ℓ).continuous.comp hf).continuousOn

private theorem rowDerivative_continuous {V : Set E4} {g : Fin 4 → E4 → C}
    (hg : ∀ i, Continuous (g i)) (ℓ : Fin 3 × Fin 4) :
    ContinuousOn (rowDerivative g ℓ) V := by
  have hzero (i : Fin 4) : ContDiffOn ℝ (0 : ℕ) (fun z => g i z ℓ) V := by
    exact contDiffOn_zero.mpr (slot_continuous (hg i) ℓ)
  exact (rowDerivative_regular ℓ 0 hzero).continuousOn

private theorem row_hasFDerivAt {V : Set E4} (hV : IsOpen V)
    {f : E4 → C} {g : Fin 4 → E4 → C}
    (hf : Continuous f) (hg : ∀ i, Continuous (g i))
    (hw : ∀ i, testRow V f (g i) i) (ℓ : Fin 3 × Fin 4) :
    ∀ z ∈ V, HasFDerivAt (fun y => f y ℓ) (rowDerivative g ℓ z) z := by
  have hf' : ContinuousOn (fun z => f z ℓ) V := slot_continuous hf ℓ
  have hg' : ContinuousOn (rowDerivative g ℓ) V := rowDerivative_continuous hg ℓ
  refine weak_local_hasFDerivAt hV hf' hg' ?_
  intro i φ hφ hc hs
  calc
    (∫ z, rowDerivative g ℓ z (coordBasis i) * φ z) =
        (∫ z, g i z ℓ * φ z) := by
      apply integral_congr_ae
      refine Eventually.of_forall ?_
      intro z
      exact congrArg (fun r : ℝ => r * φ z) (rowDerivative_basis g ℓ z i)
    _ = -(∫ z, f z ℓ * fderiv ℝ φ z (coordBasis i)) :=
      scalar_test_row (hw i) ℓ φ hφ hc hs

private theorem row_regular_succ {V : Set E4} (hV : IsOpen V)
    {f : E4 → C} {g : Fin 4 → E4 → C}
    (hf : Continuous f) (hg : ∀ i, Continuous (g i))
    (hw : ∀ i, testRow V f (g i) i) (ℓ : Fin 3 × Fin 4)
    (n : ℕ) (hn : ∀ i, ContDiffOn ℝ n (fun z => g i z ℓ) V) :
    ContDiffOn ℝ (n + 1 : ℕ) (fun z => f z ℓ) V := by
  have hd := row_hasFDerivAt hV hf hg hw ℓ
  have hdiff : DifferentiableOn ℝ (fun z => f z ℓ) V := by
    intro z hz
    exact (hd z hz).differentiableAt.differentiableWithinAt
  have heq : EqOn (fderiv ℝ (fun z => f z ℓ)) (rowDerivative g ℓ) V := by
    intro z hz
    exact (hd z hz).fderiv
  rw [Nat.cast_succ, contDiffOn_succ_iff_fderiv_of_isOpen hV]
  refine ⟨hdiff, ?_, (rowDerivative_regular ℓ n hn).congr heq⟩
  intro h
  simp at h

-- The induction spends one unit of remaining order and prepends exactly
-- one direction. No permutation of the weak words is used.
private theorem tower_slot_orders {V : Set E4} (hV : IsOpen V)
    (G : List (Fin 4) → E4 → C) (k : ℕ)
    (hc : ∀ w : List (Fin 4), w.length ≤ k → Continuous (G w))
    (hw : ∀ (w : List (Fin 4)) (i : Fin 4), w.length < k →
      testRow V (G w) (G (i :: w)) i)
    (ℓ : Fin 3 × Fin 4) (n : ℕ) :
    ∀ w : List (Fin 4), w.length + n ≤ k →
      ContDiffOn ℝ n (fun z => G w z ℓ) V := by
  induction n with
  | zero =>
    intro w hwk
    have hle : w.length ≤ k := by simpa using hwk
    exact contDiffOn_zero.mpr (slot_continuous (hc w hle) ℓ)
  | succ n ih =>
    intro w hwk
    let g : Fin 4 → E4 → C := fun i => G (i :: w)
    have hlt : w.length < k := by omega
    have hg (i : Fin 4) : Continuous (g i) := by
      apply hc (i :: w)
      rw [List.length_cons]
      omega
    have htest (i : Fin 4) : testRow V (G w) (g i) i :=
      hw w i hlt
    have hn (i : Fin 4) : ContDiffOn ℝ n (fun z => g i z ℓ) V := by
      apply ih (i :: w)
      rw [List.length_cons]
      omega
    exact row_regular_succ hV (hc w hlt.le) hg htest ℓ n hn

private theorem tower_zero_word {V : Set E4} (hV : IsOpen V)
    (G : List (Fin 4) → E4 → C) (k : ℕ)
    (hc : ∀ w : List (Fin 4), w.length ≤ k → Continuous (G w))
    (hw : ∀ (w : List (Fin 4)) (i : Fin 4), w.length < k →
      testRow V (G w) (G (i :: w)) i) :
    ContDiffOn ℝ k (G []) V := by
  apply (contDiffOn_piLp 2).2
  intro ℓ
  exact tower_slot_orders hV G k hc hw ℓ k [] (by simp)

theorem one_continuous_reflected_jet_tower_recovers_all_classical_orders :
  ∀ t : ℝ, 0 < t → ∀ Y : E4 → C,
    let O := Metric.ball (0 : E4) (3 * t)
    let L := Metric.closedBall (0 : E4) t
    let μ := Flat O
    (∀ n : ℕ, ∃ jets : List (Fin 4) → Lp C 2 μ,
      OrderedWeakJets O (n + 1) jets ∧ ((fun z => jets [] z) =ᵐ[μ.restrict L] Y)) →
    ∃ s : ℝ, 0 < s ∧ s < t ∧
      let V := Metric.ball (0 : E4) s
      ∀ k : ℕ, ∃ f : E4 → C, (f =ᵐ[Flat V] Y) ∧ ContDiffOn ℝ k f V := by
  intro t ht Y O L μ h
  obtain ⟨s, hs, hst, hfamily⟩ :=
    all_the_continuous_reflected_slots_keep_their_actual_inner_tests t ht Y h
  refine ⟨s, hs, hst, ?_⟩
  intro V k
  obtain ⟨G, hG, hc, hw⟩ := hfamily k
  have hV : IsOpen V := Metric.isOpen_ball
  exact ⟨G [], hG, tower_zero_word hV G k hc hw⟩

private theorem checkedExpected :
  ∀ t : ℝ, 0 < t → ∀ Y : E4 → C,
    let O := Metric.ball (0 : E4) (3 * t)
    let L := Metric.closedBall (0 : E4) t
    let μ := Flat O
    (∀ n : ℕ, ∃ jets : List (Fin 4) → Lp C 2 μ,
      OrderedWeakJets O (n + 1) jets ∧ ((fun z => jets [] z) =ᵐ[μ.restrict L] Y)) →
    ∃ s : ℝ, 0 < s ∧ s < t ∧
      let V := Metric.ball (0 : E4) s
      ∀ k : ℕ, ∃ f : E4 → C, (f =ᵐ[Flat V] Y) ∧ ContDiffOn ℝ k f V := one_continuous_reflected_jet_tower_recovers_all_classical_orders

end KnotHolonomy.ProofExecution20261113.OriginalOneContinuousReflectedJetTowerRecoversAllClassicalOrders
