import KnotHolonomy.ProofExecution20261113.OriginalCompactGaugeLimitKeepsItsActualDeckAction
import KnotHolonomy.ProofExecution20261113.OriginalFirstWeakGraphHasItsActualMixedGaugeMultiplications
import KnotHolonomy.ProofExecution20261113.OriginalUnitBallWeakJetsKeepTheirActualLinearReads

noncomputable section
open Set Filter MeasureTheory
open scoped _root_.Topology ENNReal ContDiff BigOperators InnerProductSpace
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option maxHeartbeats 3400000
set_option synthInstance.maxHeartbeats 200000

namespace KnotHolonomy.ProofExecution20261113.OriginalOrthogonalPullbackKeepsItsActualWeakJets

universe u

open OriginalUnitBallSecondWeakJetsHaveTheirActualSymmetry (E4 Ball μ L3 Jet weak weakJet)
open OriginalFirstWeakGraphHasItsActualMixedGaugeMultiplications (FirstJet firstRows)

local instance : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩

def rotationEntry (R : E4 ≃ₗᵢ[ℝ] E4) (j i : Fin 4) : ℝ :=
  inner ℝ (S4StereographicMetric.basis j) (R (S4StereographicMetric.basis i))

def ExpectedActualOrthogonalPullbackActsOnFirstAndSecondWeakGraphs : Prop :=
  letI : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
  ∀ (W : Type u) [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
    (X : Submodule ℝ (FirstJet W)) (Y : Submodule ℝ (Jet W)),
    (X : Set (FirstJet W)) = {a | firstRows a} → (Y : Set (Jet W)) = {a | weakJet a} →
    ∀ (R : E4 ≃ₗᵢ[ℝ] E4) (C : W →L[ℝ] W),
      ∃ (P₁ : X →L[ℝ] X) (P₂ : Y →L[ℝ] Y),
        (∀ a : X,
          ((fun x : E4 => (P₁ a).val.1 x) =ᵐ[μ] fun x => C (a.val.1 (R x))) ∧
          ∀ i, (fun x : E4 => (P₁ a).val.2 i x) =ᵐ[μ] fun x =>
            ∑ j : Fin 4, rotationEntry R j i • C (a.val.2 j (R x))) ∧
        (∀ a : Y,
          ((fun x : E4 => (P₂ a).val.1 x) =ᵐ[μ] fun x => C (a.val.1 (R x))) ∧
          (∀ i, (fun x : E4 => (P₂ a).val.2.1 i x) =ᵐ[μ] fun x =>
            ∑ j : Fin 4, rotationEntry R j i • C (a.val.2.1 j (R x))) ∧
          (∀ i k, (fun x : E4 => (P₂ a).val.2.2 i k x) =ᵐ[μ] fun x =>
            ∑ j : Fin 4, ∑ l : Fin 4,
              (rotationEntry R j i * rotationEntry R l k) • C (a.val.2.2 j l (R x))) ∧
          (∫ x : E4, (P₂ a).val.1 x ∂μ) = C (∫ x : E4, a.val.1 x ∂μ)) ∧
        ∀ (avg : Y →L[ℝ] W),
          (∀ a : Y, avg a = (μ Set.univ).toReal⁻¹ • (∫ x : E4, a.val.1 x ∂μ)) →
          ∃ P₀ : LinearMap.ker avg.toLinearMap →L[ℝ] LinearMap.ker avg.toLinearMap,
            ∀ a : LinearMap.ker avg.toLinearMap, (P₀ a).val = P₂ a.val


open OriginalUnitBallSecondWeakJetsHaveTheirActualSymmetry (TestDerivative)
open OriginalUnitBallWeakJetsKeepTheirActualLinearReads
  (mapL3 the_same_actual_linear_read_preserves_the_weak_rows)
open OriginalCompactGaugeLimitKeepsItsActualDeckAction
  (the_actual_orthogonal_unit_ball_preserves_its_restricted_volume)
open Function

open private test_derivative_smooth l3_integrable from
  KnotHolonomy.ProofExecution20261113.OriginalUnitBallSecondWeakJetsHaveTheirActualSymmetry

set_option Elab.async false
set_option maxRecDepth 8192

private abbrev Orthogonal := E4 ≃ₗᵢ[ℝ] E4

private theorem ball_preimage (R : Orthogonal) : R ⁻¹' Ball = Ball := by
  ext x
  simp only [Set.mem_preimage, Metric.mem_ball, dist_zero_right, LinearIsometryEquiv.norm_map]

private theorem basis_rotation (R : Orthogonal) (i : Fin 4) :
    (∑ j : Fin 4, rotationEntry R j i • S4StereographicMetric.basis j) =
      R (S4StereographicMetric.basis i) := by
  let b := EuclideanSpace.basisFun (Fin 4) ℝ
  have hb (j : Fin 4) : b j = S4StereographicMetric.basis j := EuclideanSpace.basisFun_apply _ _ j
  simpa only [rotationEntry, hb] using b.sum_repr' (R (S4StereographicMetric.basis i))

private theorem inverse_test_chain (R : Orthogonal) {ψ : E4 → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (i : Fin 4) (x : E4) :
    TestDerivative ψ i (R.symm x) =
      ∑ j : Fin 4, rotationEntry R j i * TestDerivative (ψ ∘ R.symm) j x := by
  let T : E4 →L[ℝ] E4 := R.symm.toContinuousLinearEquiv.toContinuousLinearMap
  have hD : DifferentiableAt ℝ ψ (R.symm x) := (hψ.differentiable (by norm_num)).differentiableAt
  have h : HasFDerivAt (ψ ∘ R.symm) ((fderiv ℝ ψ (R.symm x)).comp T) x :=
    hD.hasFDerivAt.comp x T.hasFDerivAt
  calc
    _ = fderiv ℝ (ψ ∘ R.symm) x (R (S4StereographicMetric.basis i)) := by
      rw [h.fderiv]
      change _ = fderiv ℝ ψ (R.symm x) (R.symm (R (S4StereographicMetric.basis i)))
      rw [R.symm_apply_apply]
    _ = _ := by
      rw [← basis_rotation R i, map_sum]
      simp only [map_smul, smul_eq_mul]

section WeakTests

variable {W : Type u} [NormedAddCommGroup W] [NormedSpace ℝ W]

private theorem compact_ball_test_integrable {ψ : E4 → ℝ} (hψ : Continuous ψ) (f : L3 W) :
    Integrable (fun x : E4 => ψ x • f x) μ := by
  obtain ⟨z, _, hz⟩ := (isCompact_closedBall (0 : E4) 1).exists_isMaxOn
    ⟨0, by simp⟩ hψ.norm.continuousOn
  apply (l3_integrable f).bdd_smul ‖ψ z‖ hψ.aestronglyMeasurable
  filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with x hx
  exact hz (Metric.ball_subset_closedBall hx)

private def testPair (ψ : E4 → ℝ) (hψ : Continuous ψ) : L3 W →ₗ[ℝ] W where
  toFun f := ∫ x : E4, ψ x • f x ∂μ
  map_add' f g := by
    change (∫ x : E4, ψ x • (f + g) x ∂μ) =
      (∫ x : E4, ψ x • f x ∂μ) + ∫ x : E4, ψ x • g x ∂μ
    rw [← integral_add (compact_ball_test_integrable hψ f) (compact_ball_test_integrable hψ g)]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_add f g] with x hx
    rw [show (f + g) x = f x + g x from hx, smul_add]
  map_smul' r f := by
    change (∫ x : E4, ψ x • (r • f) x ∂μ) = r • ∫ x : E4, ψ x • f x ∂μ
    rw [← integral_smul]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_smul r f] with x hx
    change ψ x • (r • f) x = r • (ψ x • f x)
    rw [show (r • f) x = r • f x from hx, smul_comm]

private theorem testPair_read (ψ : E4 → ℝ) (hψ : Continuous ψ) (f : L3 W) :
    testPair ψ hψ f = ∫ x : E4, ψ x • f x ∂μ := rfl

private def pullLp (R : Orthogonal) : L3 W →L[ℝ] L3 W :=
  (Lp.compMeasurePreservingₗᵢ ℝ (fun x : E4 => R x)
    (the_actual_orthogonal_unit_ball_preserves_its_restricted_volume R)).toContinuousLinearMap

private theorem pull_read (R : Orthogonal) (f : L3 W) :
    (fun x : E4 => pullLp R f x) =ᵐ[μ] fun x => f (R x) :=
  Lp.coeFn_compMeasurePreserving f (the_actual_orthogonal_unit_ball_preserves_its_restricted_volume R)

private theorem pull_test_integral [CompleteSpace W] (R : Orthogonal) (ψ : E4 → ℝ) (f : L3 W) :
    (∫ x : E4, ψ x • pullLp R f x ∂μ) = ∫ y : E4, ψ (R.symm y) • f y ∂μ := by
  let H (y : E4) : W := ψ (R.symm y) • f y
  calc
    _ = ∫ x : E4, H (R x) ∂μ := by
      apply integral_congr_ae
      filter_upwards [pull_read R f] with x hx
      change ψ x • pullLp R f x = ψ (R.symm (R x)) • f (R x)
      rw [hx, R.symm_apply_apply]
    _ = _ := (the_actual_orthogonal_unit_ball_preserves_its_restricted_volume R).integral_comp
      R.toHomeomorph.measurableEmbedding H

private theorem derivative_test_integral (R : Orthogonal) {ψ : E4 → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (f : L3 W) (i : Fin 4) :
    (∫ x : E4, TestDerivative ψ i (R.symm x) • f x ∂μ) =
      ∑ j : Fin 4, rotationEntry R j i • ∫ x : E4, TestDerivative (ψ ∘ R.symm) j x • f x ∂μ := by
  let φ := ψ ∘ R.symm
  have hφ : ContDiff ℝ ∞ φ := hψ.comp R.symm.toContinuousLinearEquiv.contDiff
  calc
    _ = ∫ x : E4, ∑ j : Fin 4, rotationEntry R j i • (TestDerivative φ j x • f x) ∂μ := by
      apply integral_congr_ae
      exact Eventually.of_forall (fun x => by
        simp only [inverse_test_chain R hψ i x, Finset.sum_smul, smul_smul, φ])
    _ = ∑ j : Fin 4, ∫ x : E4, rotationEntry R j i • (TestDerivative φ j x • f x) ∂μ := by
      apply integral_finsetSum
      intro j _
      exact (compact_ball_test_integrable (test_derivative_smooth hφ j).continuous f).smul _
    _ = _ := by simp only [integral_smul, φ]

private theorem pull_weak [CompleteSpace W] (R : Orthogonal) (f : L3 W) (d : Fin 4 → L3 W)
    (h : ∀ j, weak f (d j) j) (i : Fin 4) :
    weak (pullLp R f) (∑ j : Fin 4, rotationEntry R j i • pullLp R (d j)) i := by
  intro ψ hψ hK hB
  let φ := ψ ∘ R.symm
  have hφ : ContDiff ℝ ∞ φ := hψ.comp R.symm.toContinuousLinearEquiv.contDiff
  have hKφ : HasCompactSupport φ := hK.comp_homeomorph R.symm.toHomeomorph
  have hBφ : tsupport φ ⊆ Ball := by
    change tsupport (ψ ∘ R.symm.toHomeomorph) ⊆ Ball
    rw [tsupport_comp_eq_preimage]
    exact (preimage_mono hB).trans_eq (ball_preimage R.symm)
  calc
    _ = ∑ j : Fin 4, rotationEntry R j i • (∫ x : E4, ψ x • pullLp R (d j) x ∂μ) := by
      rw [← testPair_read ψ hψ.continuous, map_sum]
      simp only [map_smul, testPair_read]
    _ = ∑ j : Fin 4, rotationEntry R j i • (∫ x : E4, φ x • d j x ∂μ) := by
      exact Finset.sum_congr rfl (fun j _ =>
        congrArg (fun z : W => rotationEntry R j i • z) (pull_test_integral R ψ (d j)))
    _ = -(∑ j : Fin 4, rotationEntry R j i • (∫ x : E4, TestDerivative φ j x • f x ∂μ)) := by
      simp only [fun j => h j φ hφ hKφ hBφ, smul_neg, Finset.sum_neg_distrib]
    _ = _ := by rw [← derivative_test_integral R hψ f i, pull_test_integral R (TestDerivative ψ i) f]

private theorem weak_weighted_sum (c : Fin 4 → ℝ) (f d : Fin 4 → L3 W) (i : Fin 4)
    (h : ∀ j, weak (f j) (d j) i) :
    weak (∑ j : Fin 4, c j • f j) (∑ j : Fin 4, c j • d j) i := by
  intro ψ hψ hK hB
  rw [← testPair_read ψ hψ.continuous,
    ← testPair_read (TestDerivative ψ i) (test_derivative_smooth hψ i).continuous]
  simp only [map_sum, map_smul, testPair_read, fun j => h j ψ hψ hK hB,
    smul_neg, Finset.sum_neg_distrib]

private def pullSlot (R : Orthogonal) (C : W →L[ℝ] W) : L3 W →L[ℝ] L3 W :=
  (pullLp R).comp (mapL3 C)

private theorem slot_read (R : Orthogonal) (C : W →L[ℝ] W) (f : L3 W) :
    (fun x : E4 => pullSlot R C f x) =ᵐ[μ] fun x => C (f (R x)) := by
  have hC : (fun x : E4 => mapL3 C f x) =ᵐ[μ] fun x => C (f x) := C.coeFn_compLpL f
  exact (pull_read R (mapL3 C f)).trans
    ((the_actual_orthogonal_unit_ball_preserves_its_restricted_volume R).quasiMeasurePreserving.ae_eq_comp hC)

private theorem slot_weak [CompleteSpace W] (R : Orthogonal) (C : W →L[ℝ] W)
    (f : L3 W) (d : Fin 4 → L3 W) (h : ∀ j, weak f (d j) j) (i : Fin 4) :
    weak (pullSlot R C f) (∑ j : Fin 4, rotationEntry R j i • pullSlot R C (d j)) i := by
  have hC := (the_same_actual_linear_read_preserves_the_weak_rows W W C).2.1
  exact pull_weak R (mapL3 C f) (fun j => mapL3 C (d j)) (fun j => hC _ _ j (h j)) i

private theorem slot_integral [CompleteSpace W] (R : Orthogonal) (C : W →L[ℝ] W) (f : L3 W) :
    (∫ x : E4, pullSlot R C f x ∂μ) = C (∫ x : E4, f x ∂μ) := by
  calc
    _ = ∫ x : E4, C (f (R x)) ∂μ := integral_congr_ae (slot_read R C f)
    _ = ∫ y : E4, C (f y) ∂μ :=
      (the_actual_orthogonal_unit_ball_preserves_its_restricted_volume R).integral_comp
        R.toHomeomorph.measurableEmbedding (fun y => C (f y))
    _ = _ := C.integral_comp_comm (l3_integrable f)

private theorem weighted_read (c : Fin 4 → ℝ) (f : Fin 4 → L3 W) (F : Fin 4 → E4 → W)
    (h : ∀ j, (fun x : E4 => f j x) =ᵐ[μ] F j) :
    (fun x : E4 => (∑ j : Fin 4, c j • f j) x) =ᵐ[μ]
      fun x => ∑ j : Fin 4, c j • F j x := by
  have hTerms : ∀ᵐ x ∂μ, ∀ j, (c j • f j) x = c j • F j x :=
    eventually_all.2 (fun j => (Lp.coeFn_smul (c j) (f j)).trans
      ((h j).mono (fun x hx => congrArg (fun v : W => c j • v) hx)))
  filter_upwards [Lp.coeFn_finsetSum Finset.univ (fun j => c j • f j), hTerms] with x hs ht
  rw [Finset.sum_apply] at hs
  exact hs.trans (Finset.sum_congr rfl (fun j _ => ht j))

end WeakTests

private def rotateRows {A B : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] (R : Orthogonal) (T : A →L[ℝ] B) :
    (Fin 4 → A) →L[ℝ] (Fin 4 → B) :=
  ContinuousLinearMap.pi fun i =>
    ∑ j : Fin 4, rotationEntry R j i • T.comp (ContinuousLinearMap.proj j)

private theorem rotateRows_apply {A B : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] (R : Orthogonal) (T : A →L[ℝ] B)
    (f : Fin 4 → A) (i : Fin 4) :
    rotateRows R T f i = ∑ j : Fin 4, rotationEntry R j i • T (f j) := by
  simp only [rotateRows, ContinuousLinearMap.pi_apply, _root_.sum_apply,
    _root_.smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply]

section Graphs

variable {W : Type u} [NormedAddCommGroup W] [NormedSpace ℝ W]

private def firstAction (R : Orthogonal) (C : W →L[ℝ] W) : FirstJet W →L[ℝ] FirstJet W :=
  (pullSlot R C).prodMap (rotateRows R (pullSlot R C))

private def secondAction (R : Orthogonal) (C : W →L[ℝ] W) : Jet W →L[ℝ] Jet W :=
  (pullSlot R C).prodMap
    ((rotateRows R (pullSlot R C)).prodMap (rotateRows R (rotateRows R (pullSlot R C))))

private theorem firstAction_weak [CompleteSpace W] (R : Orthogonal) (C : W →L[ℝ] W) {a : FirstJet W}
    (h : firstRows a) : firstRows (firstAction R C a) := by
  intro i
  change weak (pullSlot R C a.1) (rotateRows R (pullSlot R C) a.2 i) i
  rw [rotateRows_apply]
  exact slot_weak R C a.1 a.2 h i

private theorem secondAction_weak [CompleteSpace W] (R : Orthogonal) (C : W →L[ℝ] W) {a : Jet W}
    (h : weakJet a) : weakJet (secondAction R C a) := by
  constructor
  · intro i
    change weak (pullSlot R C a.1) (rotateRows R (pullSlot R C) a.2.1 i) i
    rw [rotateRows_apply]
    exact slot_weak R C a.1 a.2.1 h.1 i
  · intro i k
    change weak (rotateRows R (pullSlot R C) a.2.1 i)
      (rotateRows R (rotateRows R (pullSlot R C)) a.2.2 i k) k
    rw [rotateRows_apply, rotateRows_apply]
    simp only [Finset.sum_apply, Pi.smul_apply]
    apply weak_weighted_sum
    intro j
    rw [rotateRows_apply]
    exact slot_weak R C (a.2.1 j) (a.2.2 j) (h.2 j) k

private theorem rotated_first_read (R : Orthogonal) (C : W →L[ℝ] W)
    (f : Fin 4 → L3 W) (i : Fin 4) :
    (fun x : E4 => rotateRows R (pullSlot R C) f i x) =ᵐ[μ]
      fun x => ∑ j : Fin 4, rotationEntry R j i • C (f j (R x)) := by
  rw [rotateRows_apply]
  exact weighted_read (fun j => rotationEntry R j i) (fun j => pullSlot R C (f j))
    (fun j x => C (f j (R x))) (fun j => slot_read R C (f j))

private theorem rotated_second_read (R : Orthogonal) (C : W →L[ℝ] W)
    (d : Fin 4 → Fin 4 → L3 W) (i k : Fin 4) :
    (fun x : E4 => rotateRows R (rotateRows R (pullSlot R C)) d i k x) =ᵐ[μ] fun x =>
      ∑ j : Fin 4, ∑ l : Fin 4, (rotationEntry R j i * rotationEntry R l k) • C (d j l (R x)) := by
  rw [rotateRows_apply]
  simp only [Finset.sum_apply, Pi.smul_apply]
  have h := weighted_read (fun j => rotationEntry R j i)
    (fun j => rotateRows R (pullSlot R C) (d j) k)
    (fun j x => ∑ l : Fin 4, rotationEntry R l k • C (d j l (R x)))
    (fun j => rotated_first_read R C (d j) k)
  simpa only [Finset.smul_sum, smul_smul] using h

end Graphs

set_option backward.isDefEq.respectTransparency false in
theorem the_same_orthogonal_pullback_acts_on_its_actual_first_and_second_weak_graphs :
    ExpectedActualOrthogonalPullbackActsOnFirstAndSecondWeakGraphs.{u} := by
  intro W hW hNW hComplete X Y hX hY R C
  let S₁ : X →L[ℝ] FirstJet W := (firstAction R C).comp X.subtypeL
  let S₂ : Y →L[ℝ] Jet W := (secondAction R C).comp Y.subtypeL
  have hS₁ (a : X) : S₁ a ∈ X := by
    change S₁ a ∈ (X : Set (FirstJet W))
    rw [hX]
    have ha : a.val ∈ (X : Set (FirstJet W)) := a.property
    rw [hX] at ha
    exact firstAction_weak R C ha
  have hS₂ (a : Y) : S₂ a ∈ Y := by
    change S₂ a ∈ (Y : Set (Jet W))
    rw [hY]
    have ha : a.val ∈ (Y : Set (Jet W)) := a.property
    rw [hY] at ha
    exact secondAction_weak R C ha
  let P₁ : X →L[ℝ] X := S₁.codRestrict X hS₁
  let P₂ : Y →L[ℝ] Y := S₂.codRestrict Y hS₂
  have hMean (a : Y) :
      (∫ x : E4, (P₂ a).val.1 x ∂μ) = C (∫ x : E4, a.val.1 x ∂μ) :=
    slot_integral R C a.val.1
  refine ⟨P₁, P₂, ?_, ?_, ?_⟩
  · intro a
    exact ⟨slot_read R C a.val.1, fun i => rotated_first_read R C a.val.2 i⟩
  · intro a
    exact ⟨slot_read R C a.val.1, fun i => rotated_first_read R C a.val.2.1 i,
      fun i k => rotated_second_read R C a.val.2.2 i k, hMean a⟩
  · intro avg hAvg
    let Z := LinearMap.ker avg.toLinearMap
    let S : Z →L[ℝ] Y := P₂.comp Z.subtypeL
    have hKer (a : Z) : S a ∈ Z := by
      change avg (P₂ a.val) = 0
      rw [hAvg (P₂ a.val), hMean a.val, ← map_smul, ← hAvg a.val]
      have h : avg a.val = 0 := a.property
      rw [h, map_zero]
    exact ⟨S.codRestrict Z hKer, fun a => rfl⟩

end KnotHolonomy.ProofExecution20261113.OriginalOrthogonalPullbackKeepsItsActualWeakJets
