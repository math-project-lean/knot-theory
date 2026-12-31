import KnotHolonomy.ProofExecution20261113.OriginalUnitBallNeumannInverseCommutesWithItsActualOrthogonalDomainAction

noncomputable section
open MeasureTheory Filter Set Function Metric
open scoped ContDiff InnerProductSpace BigOperators ENNReal NNReal Topology

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 18000000

namespace KnotHolonomy.ProofExecution20261113.OriginalUnitBallP3WeakJetsHaveTheirActualOrthogonalPullback

universe u

open private bulk bulk_preserving bulk_ball chain coeff_ortho ob_eq
  from KnotHolonomy.ProofExecution20261113.OriginalUnitBallNeumannInverseCommutesWithItsActualOrthogonalDomainAction

private abbrev X := S4StereographicMetric.E4
private abbrev B := ball (0 : X) 1
private abbrev μ : Measure X := (volume : Measure X).restrict B
private abbrev O := X ≃ₗᵢ[ℝ] X
private abbrev b := S4StereographicMetric.basis
private abbrev dir (ψ : X → ℝ) (i : Fin 4) (x : X) := fderiv ℝ ψ x (b i)
private abbrev entry (R : O) (k i : Fin 4) := inner ℝ (b k) (R (b i))

private theorem entry_inverse (R : O) (k i : Fin 4) :
    entry R.symm k i = entry R i k := by
  calc
    _ = inner ℝ (R (b k)) (R (R.symm (b i))) := (R.inner_map_map (b k) _).symm
    _ = _ := by rw [R.apply_symm_apply, real_inner_comm]

private theorem entry_abs_le (R : O) (k i : Fin 4) : |entry R k i| ≤ 1 := by
  have hNorm (j : Fin 4) : ‖b j‖ = 1 := by
    have hj := ob_eq j
    change EuclideanSpace.basisFun (Fin 4) ℝ j = b j at hj
    rw [← hj]
    exact (EuclideanSpace.basisFun (Fin 4) ℝ).norm_eq_one j
  calc
    _ ≤ ‖b k‖ * ‖R (b i)‖ := abs_real_inner_le_norm _ _
    _ = 1 := by rw [R.norm_map, hNorm, hNorm, one_mul]

private def rotate {A : Type*} [AddCommMonoid A] [Module ℝ A] (R : O) :
    (Fin 4 → A) →ₗ[ℝ] (Fin 4 → A) where
  toFun g i := ∑ k : Fin 4, entry R k i • g k
  map_add' g h := by
    funext i
    change (∑ k : Fin 4, entry R k i • (g k + h k)) = _
    simp only [smul_add, Finset.sum_add_distrib]
    rfl
  map_smul' c g := by
    funext i
    change (∑ k : Fin 4, entry R k i • (c • g k)) = c • ∑ k : Fin 4, entry R k i • g k
    simp only [Finset.smul_sum, smul_smul, mul_comm]

private theorem rotate_apply {A : Type*} [AddCommMonoid A] [Module ℝ A]
    (R : O) (g : Fin 4 → A) (i : Fin 4) :
    rotate R g i = ∑ k : Fin 4, entry R k i • g k := rfl

private theorem rotate_linear {A C : Type*} [AddCommMonoid A] [Module ℝ A]
    [AddCommMonoid C] [Module ℝ C] (R : O) (L : A →ₗ[ℝ] C) (g : Fin 4 → A) (i : Fin 4) :
    L (rotate R g i) = rotate R (fun k => L (g k)) i := by
  simp only [rotate_apply, map_sum, map_smul]

private theorem rotate_inverse {A : Type*} [AddCommMonoid A] [Module ℝ A]
    (R : O) (g : Fin 4 → A) : rotate R.symm (rotate R g) = g := by
  classical
  funext i
  simp only [rotate_apply, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  simp_rw [entry_inverse, ← Finset.sum_smul, coeff_ortho]
  simp

private def rotateTwo {A : Type*} [AddCommMonoid A] [Module ℝ A] (R : O) :
    (Fin 4 → Fin 4 → A) →ₗ[ℝ] (Fin 4 → Fin 4 → A) :=
  (rotate R).comp (LinearMap.pi fun k => (rotate R).comp (LinearMap.proj k))

private theorem rotateTwo_apply {A : Type*} [AddCommMonoid A] [Module ℝ A]
    (R : O) (h : Fin 4 → Fin 4 → A) :
    rotateTwo R h = rotate R (fun k => rotate R (h k)) := rfl

private theorem rotateTwo_entry {A : Type*} [AddCommMonoid A] [Module ℝ A]
    (R : O) (h : Fin 4 → Fin 4 → A) (i j : Fin 4) :
    rotateTwo R h i j = ∑ k : Fin 4, ∑ l : Fin 4, (entry R k i * entry R l j) • h k l := by
  rw [rotateTwo_apply, rotate_apply, Finset.sum_apply]
  simp only [Pi.smul_apply, rotate_apply, Finset.smul_sum, smul_smul]

private theorem rotateTwo_linear {A C : Type*} [AddCommMonoid A] [Module ℝ A]
    [AddCommMonoid C] [Module ℝ C] (R : O) (L : A →ₗ[ℝ] C)
    (h : Fin 4 → Fin 4 → A) (i j : Fin 4) :
    L (rotateTwo R h i j) = rotateTwo R (fun k l => L (h k l)) i j := by
  simp only [rotateTwo_entry, map_sum, map_smul]

private theorem rotateTwo_inverse {A : Type*} [AddCommMonoid A] [Module ℝ A]
    (R : O) (h : Fin 4 → Fin 4 → A) :
    rotateTwo R.symm (rotateTwo R h) = h := by
  simp only [rotateTwo_apply]
  have hrows : (fun k => rotate R.symm (rotate R (fun l => rotate R (h l)) k)) =
      rotate R h := by
    funext k
    rw [rotate_linear R (rotate R.symm), show
      (fun l => rotate R.symm (rotate R (h l))) = h from funext (fun l => rotate_inverse R (h l))]
  rw [hrows, rotate_inverse]

private theorem rotateTwo_trace {A : Type*} [AddCommMonoid A] [Module ℝ A]
    (R : O) (h : Fin 4 → Fin 4 → A) :
    (∑ i : Fin 4, rotateTwo R h i i) = ∑ i : Fin 4, h i i := by
  classical
  simp only [rotateTwo_entry]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_smul, coeff_ortho]
  simp

private theorem rotate_bound {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    (R : O) (g : Fin 4 → A) : ‖rotate R g‖ ≤ 4 * ‖g‖ := by
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  rw [rotate_apply]
  calc
    ‖∑ k : Fin 4, entry R k i • g k‖ ≤ ∑ k : Fin 4, ‖entry R k i • g k‖ :=
      norm_sum_le _ _
    _ ≤ ∑ _ : Fin 4, ‖g‖ := by
      apply Finset.sum_le_sum
      intro k _
      rw [norm_smul, Real.norm_eq_abs]
      exact (mul_le_of_le_one_left (norm_nonneg _) (entry_abs_le R k i)).trans
        (norm_le_pi_norm g k)
    _ = 4 * ‖g‖ := by simp

private theorem rotateTwo_bound {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    (R : O) (h : Fin 4 → Fin 4 → A) : ‖rotateTwo R h‖ ≤ 16 * ‖h‖ := by
  rw [rotateTwo_apply]
  have hrow : ‖fun k => rotate R (h k)‖ ≤ 4 * ‖h‖ :=
    (pi_norm_le_iff_of_nonneg (by positivity)).mpr (fun k =>
      (rotate_bound R (h k)).trans (mul_le_mul_of_nonneg_left (norm_le_pi_norm h k) (by norm_num)))
  calc
    _ ≤ 4 * ‖fun k => rotate R (h k)‖ := rotate_bound R _
    _ ≤ 4 * (4 * ‖h‖) := mul_le_mul_of_nonneg_left hrow (by norm_num)
    _ = _ := by ring


local instance ball_finite : IsFiniteMeasure μ :=
  ⟨by exact MeasureTheory.measure_lt_top _ _⟩

local instance exponentThree : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩

private abbrev U (V : Type*) [NormedAddCommGroup V] := Lp V 3 μ
private abbrev Jets (V : Type*) [NormedAddCommGroup V] :=
  U V × ((Fin 4 → U V) × (Fin 4 → Fin 4 → U V))

section WeakCalculus

variable {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

private abbrev Weak (f g : U V) (i : Fin 4) :=
  ∀ ψ : X → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ B →
    (∫ x : X, ψ x • g x ∂μ) = -(∫ x : X, dir ψ i x • f x ∂μ)

private abbrev Reads (R : O) (Q : V ≃ₗᵢ[ℝ] V) (P : U V ≃ₗᵢ[ℝ] U V) :=
  ∀ f : U V, (fun x : X => P f x) =ᵐ[μ] fun x => Q (f (R x))

private theorem dir_contDiff {ψ : X → ℝ} (hψ : ContDiff ℝ ∞ ψ) (i : Fin 4) :
    ContDiff ℝ ∞ (dir ψ i) :=
  (hψ.fderiv_right (show (∞ : ℕ∞ω) + 1 ≤ (∞ : ℕ∞ω) by simp)).clm_apply contDiff_const

private theorem test_integrable {ψ : X → ℝ} (hψ : Continuous ψ) (f : U V) :
    Integrable (fun x : X => ψ x • f x) μ := by
  obtain ⟨z, _, hz⟩ := (isCompact_closedBall (0 : X) 1).exists_isMaxOn
    ⟨0, by simp⟩ hψ.norm.continuousOn
  have hf : Integrable (f : X → V) μ := (Lp.memLp f).integrable (by norm_num)
  apply hf.bdd_smul ‖ψ z‖ hψ.aestronglyMeasurable
  filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with x hx
  exact hz (Metric.ball_subset_closedBall hx)

private def testPair (ψ : X → ℝ) (hψ : Continuous ψ) : U V →ₗ[ℝ] V where
  toFun f := ∫ x : X, ψ x • f x ∂μ
  map_add' f g := by
    change (∫ x : X, ψ x • (f + g) x ∂μ) = (∫ x : X, ψ x • f x ∂μ) + ∫ x : X, ψ x • g x ∂μ
    rw [← integral_add (test_integrable hψ f) (test_integrable hψ g)]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_add f g] with x hx
    rw [show (f + g) x = f x + g x from hx, smul_add]
  map_smul' t f := by
    change (∫ x : X, ψ x • (t • f) x ∂μ) = t • ∫ x : X, ψ x • f x ∂μ
    rw [← integral_smul]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_smul t f] with x hx
    change ψ x • (t • f) x = t • (ψ x • f x)
    rw [show (t • f) x = t • f x from hx, smul_comm]

private theorem testPair_read (ψ : X → ℝ) (hψ : Continuous ψ) (f : U V) :
    testPair ψ hψ f = ∫ x : X, ψ x • f x ∂μ := rfl

private theorem pull_test_integral [CompleteSpace V] (R : O) (Q : V ≃ₗᵢ[ℝ] V) (P : U V ≃ₗᵢ[ℝ] U V)
    (hP : Reads R Q P) (ψ : X → ℝ) (f : U V) :
    (∫ x : X, ψ x • P f x ∂μ) =
      Q (∫ y : X, ψ (R.symm y) • f y ∂μ) := by
  let H (y : X) : V := ψ (R.symm y) • f y
  calc
    _ = ∫ x : X, Q (H (bulk R x)) ∂μ := by
      apply integral_congr_ae
      filter_upwards [hP f] with x hx
      change ψ x • P f x = Q (ψ (R.symm (R x)) • f (R x))
      rw [hx, R.symm_apply_apply, map_smul]
    _ = ∫ y : X, Q (H y) ∂μ := (bulk_preserving R).integral_comp' (fun y => Q (H y))
    _ = _ := Q.toLinearIsometry.integral_comp_comm H

private theorem inverse_reads (R : O) (Q : V ≃ₗᵢ[ℝ] V) (P : U V ≃ₗᵢ[ℝ] U V)
    (hP : Reads R Q P) : Reads R.symm Q.symm P.symm := by
  intro f
  have h := (bulk_preserving R.symm).quasiMeasurePreserving.ae_eq_comp (hP (P.symm f))
  filter_upwards [h] with x hx
  change P (P.symm f) (R.symm x) = Q (P.symm f (R (R.symm x))) at hx
  rw [P.apply_symm_apply, R.apply_symm_apply] at hx
  exact ((Q.symm_apply_eq).2 hx).symm

private theorem derivative_test_integral (R : O) {ψ : X → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (f : U V) (i : Fin 4) :
    (∫ x : X, dir ψ i (R.symm x) • f x ∂μ) =
      ∑ k : Fin 4, entry R k i • ∫ x : X, dir (ψ ∘ R.symm) k x • f x ∂μ := by
  let φ := ψ ∘ R.symm
  have hφ : ContDiff ℝ ∞ φ := hψ.comp R.symm.toContinuousLinearEquiv.contDiff
  have hComp : φ ∘ R = ψ := by funext x; simp [φ]
  have hChain (x : X) : dir ψ i (R.symm x) =
      ∑ k : Fin 4, entry R k i * dir φ k x := by
    simpa only [hComp, R.apply_symm_apply] using chain R hφ i (R.symm x)
  calc
    _ = ∫ x : X, ∑ k : Fin 4, entry R k i • (dir φ k x • f x) ∂μ := by
      apply integral_congr_ae
      refine .of_forall (fun x => ?_)
      simp only [hChain, Finset.sum_smul, smul_smul]
    _ = ∑ k : Fin 4, ∫ x : X, entry R k i • (dir φ k x • f x) ∂μ := by
      apply integral_finsetSum
      intro k _
      exact (test_integrable (dir_contDiff hφ k).continuous f).smul _
    _ = _ := by simp only [integral_smul, φ]

private theorem rotate_weak_row [CompleteSpace V] (R : O) (Q : V ≃ₗᵢ[ℝ] V) (P : U V ≃ₗᵢ[ℝ] U V)
    (hP : Reads R Q P) (f : U V) (g : Fin 4 → U V)
    (h : ∀ k, Weak f (g k) k) (i : Fin 4) :
    Weak (P f) (rotate R (fun k => P (g k)) i) i := by
  intro ψ hψ hcompact hsupport
  let φ := ψ ∘ R.symm
  have hφ : ContDiff ℝ ∞ φ := hψ.comp R.symm.toContinuousLinearEquiv.contDiff
  have hcφ : HasCompactSupport φ := hcompact.comp_homeomorph R.symm.toHomeomorph
  have hsφ : tsupport φ ⊆ B := by
    change tsupport (ψ ∘ R.symm.toHomeomorph) ⊆ B
    rw [tsupport_comp_eq_preimage]
    have hsub : R.symm.toHomeomorph ⁻¹' tsupport ψ ⊆ R.symm.toHomeomorph ⁻¹' B :=
      preimage_mono hsupport
    exact hsub.trans_eq (bulk_ball R.symm)
  calc
    _ = ∑ k : Fin 4, entry R k i • ∫ x : X, ψ x • P (g k) x ∂μ := by
      rw [← testPair_read ψ hψ.continuous, rotate_apply, map_sum]
      simp only [map_smul, testPair_read]
    _ = Q (∑ k : Fin 4, entry R k i • ∫ x : X, φ x • g k x ∂μ) := by
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro k _
      rw [map_smul, pull_test_integral R Q P hP]
      rfl
    _ = -Q (∑ k : Fin 4, entry R k i • ∫ x : X, dir φ k x • f x ∂μ) := by
      simp only [fun k => h k φ hφ hcφ hsφ, smul_neg, Finset.sum_neg_distrib, map_neg]
    _ = -(∫ x : X, dir ψ i x • P f x ∂μ) := by
      rw [← derivative_test_integral R hψ f i, pull_test_integral R Q P hP]

private theorem weak_weighted_sum (c : Fin 4 → ℝ) (f g : Fin 4 → U V) (i : Fin 4)
    (h : ∀ k, Weak (f k) (g k) i) :
    Weak (∑ k : Fin 4, c k • f k) (∑ k : Fin 4, c k • g k) i := by
  intro ψ hψ hc hs
  rw [← testPair_read ψ hψ.continuous, ← testPair_read (dir ψ i) (dir_contDiff hψ i).continuous]
  simp only [map_sum, map_smul, testPair_read, fun k => h k ψ hψ hc hs,
    smul_neg, Finset.sum_neg_distrib]

private def jetAction (R : O) (P : U V ≃ₗᵢ[ℝ] U V) : Jets V →ₗ[ℝ] Jets V where
  toFun a := (P a.1, rotate R (fun k => P (a.2.1 k)), rotateTwo R (fun k l => P (a.2.2 k l)))
  map_add' a c := by
    have h₁ : (fun k => P ((a + c).2.1 k)) =
        (fun k => P (a.2.1 k)) + (fun k => P (c.2.1 k)) := funext (fun _ => map_add P _ _)
    have h₂ : (fun k l => P ((a + c).2.2 k l)) =
        (fun k l => P (a.2.2 k l)) + (fun k l => P (c.2.2 k l)) :=
      funext (fun _ => funext (fun _ => map_add P _ _))
    change (P (a.1 + c.1), rotate R _, rotateTwo R _) = _
    rw [map_add, h₁, h₂, map_add, map_add]
    rfl
  map_smul' t a := by
    have h₁ : (fun k => P ((t • a).2.1 k)) = t • (fun k => P (a.2.1 k)) :=
      funext (fun _ => map_smul P _ _)
    have h₂ : (fun k l => P ((t • a).2.2 k l)) = t • (fun k l => P (a.2.2 k l)) :=
      funext (fun _ => funext (fun _ => map_smul P _ _))
    change (P (t • a.1), rotate R _, rotateTwo R _) = _
    rw [map_smul, h₁, h₂, map_smul, map_smul]
    rfl

private theorem jet_action_inverse (R : O) (P : U V ≃ₗᵢ[ℝ] U V) (a : Jets V) :
    jetAction R.symm P.symm (jetAction R P a) = a := by
  refine Prod.ext (P.symm_apply_apply _) (Prod.ext ?_ ?_)
  · change rotate R.symm (fun k => P.symm (rotate R (fun l => P (a.2.1 l)) k)) = _
    have h (k : Fin 4) : P.symm (rotate R (fun l => P (a.2.1 l)) k) = rotate R a.2.1 k := by
      simpa only [LinearEquiv.coe_coe, LinearIsometryEquiv.coe_toLinearEquiv, P.symm_apply_apply]
        using rotate_linear R P.symm.toLinearEquiv.toLinearMap (fun l => P (a.2.1 l)) k
    rw [funext h, rotate_inverse]
  · change rotateTwo R.symm
      (fun k l => P.symm (rotateTwo R (fun i j => P (a.2.2 i j)) k l)) = _
    have h (k l : Fin 4) :
        P.symm (rotateTwo R (fun i j => P (a.2.2 i j)) k l) = rotateTwo R a.2.2 k l := by
      simpa only [LinearEquiv.coe_coe, LinearIsometryEquiv.coe_toLinearEquiv, P.symm_apply_apply]
        using rotateTwo_linear R P.symm.toLinearEquiv.toLinearMap (fun i j => P (a.2.2 i j)) k l
    rw [funext fun k => funext (h k), rotateTwo_inverse]

private theorem jet_action_bound (R : O) (P : U V ≃ₗᵢ[ℝ] U V) (a : Jets V) :
    ‖jetAction R P a‖ ≤ 16 * ‖a‖ := by
  have hg : ‖fun k => P (a.2.1 k)‖ ≤ ‖a‖ :=
    (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i =>
      (P.norm_map _).le.trans ((norm_le_pi_norm _ i).trans
        ((norm_fst_le a.2).trans (norm_snd_le a)))
  have hh : ‖fun k l => P (a.2.2 k l)‖ ≤ ‖a‖ :=
    (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i =>
      (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun j =>
        (P.norm_map _).le.trans ((norm_le_pi_norm (a.2.2 i) j).trans
          ((norm_le_pi_norm a.2.2 i).trans ((norm_snd_le a.2).trans (norm_snd_le a))))
  change max ‖P a.1‖
    (max ‖rotate R (fun k => P (a.2.1 k))‖ ‖rotateTwo R (fun k l => P (a.2.2 k l))‖) ≤ _
  refine max_le ?_ (max_le ?_ ?_)
  · rw [P.norm_map]
    exact (norm_fst_le _).trans (by nlinarith [norm_nonneg a])
  · calc
      _ ≤ 4 * ‖fun k => P (a.2.1 k)‖ := rotate_bound R _
      _ ≤ 4 * ‖a‖ := mul_le_mul_of_nonneg_left hg (by norm_num)
      _ ≤ _ := by nlinarith [norm_nonneg a]
  · exact (rotateTwo_bound R _).trans (mul_le_mul_of_nonneg_left hh (by norm_num))

private theorem jet_action_preserves [CompleteSpace V] (R : O) (Q : V ≃ₗᵢ[ℝ] V) (P : U V ≃ₗᵢ[ℝ] U V)
    (hP : Reads R Q P) (a : Jets V)
    (h₁ : ∀ i, Weak a.1 (a.2.1 i) i) (h₂ : ∀ i j, Weak (a.2.1 i) (a.2.2 i j) j) :
    (∀ i, Weak (jetAction R P a).1 ((jetAction R P a).2.1 i) i) ∧
    (∀ i j, Weak ((jetAction R P a).2.1 i) ((jetAction R P a).2.2 i j) j) := by
  constructor
  · exact rotate_weak_row R Q P hP a.1 a.2.1 h₁
  · intro i j
    have h := weak_weighted_sum (fun k => entry R k i) (fun k => P (a.2.1 k))
      (fun k => rotate R (fun l => P (a.2.2 k l)) j) j
      (fun k => rotate_weak_row R Q P hP (a.2.1 k) (a.2.2 k) (h₂ k) j)
    change Weak (rotate R (fun k => P (a.2.1 k)) i)
      (rotateTwo R (fun k l => P (a.2.2 k l)) i j) j
    simpa only [rotate_apply, rotateTwo_entry, Finset.smul_sum, smul_smul] using h

end WeakCalculus


private def boundedRestriction {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    (W : Submodule ℝ A) (F G : A →ₗ[ℝ] A)
    (hF : MapsTo F (W : Set A) W) (hG : MapsTo G (W : Set A) W)
    (hGF : ∀ a, G (F a) = a) (hFG : ∀ a, F (G a) = a)
    (hFn : ∀ a, ‖F a‖ ≤ 16 * ‖a‖) (hGn : ∀ a, ‖G a‖ ≤ 16 * ‖a‖) :
    W ≃L[ℝ] W := by
  let f : W →ₗ[ℝ] W :=
    { toFun := fun a => ⟨F a.val, hF a.property⟩
      map_add' := fun a c => Subtype.ext (F.map_add a.val c.val)
      map_smul' := fun t a => Subtype.ext (F.map_smul t a.val) }
  let g : W →ₗ[ℝ] W :=
    { toFun := fun a => ⟨G a.val, hG a.property⟩
      map_add' := fun a c => Subtype.ext (G.map_add a.val c.val)
      map_smul' := fun t a => Subtype.ext (G.map_smul t a.val) }
  exact
    { toLinearEquiv :=
        { f with
          invFun := g
          left_inv := fun a => Subtype.ext (hGF a.val)
          right_inv := fun a => Subtype.ext (hFG a.val) }
      continuous_toFun := (f.mkContinuous 16 (fun a => hFn a.val)).continuous
      continuous_invFun := (g.mkContinuous 16 (fun a => hGn a.val)).continuous }


theorem the_same_unit_ball_p3_weak_jets_have_their_actual_orthogonal_pullback :
  ∀ (V : Type u) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V],
    let E4 := S4StereographicMetric.E4
    let B := Metric.ball (0 : E4) 1
    let μ := (volume : Measure E4).restrict B
    letI : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
    let U := Lp V 3 μ
    let Jets := U × ((Fin 4 → U) × (Fin 4 → Fin 4 → U))
    let basis := S4StereographicMetric.basis
    let d := fun (f : E4 → ℝ) (i : Fin 4) (x : E4) => fderiv ℝ f x (basis i)
    let Weak := fun (f g : U) (i : Fin 4) =>
      ∀ ψ : E4 → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ B →
        (∫ x : E4, ψ x • g x ∂μ) = -(∫ x : E4, d ψ i x • f x ∂μ)
    ∀ (W : Submodule ℝ Jets) (avgV : W →L[ℝ] V) (lapV : W →L[ℝ] U),
      (W : Set Jets) = {a | (∀ i : Fin 4, Weak a.1 (a.2.1 i) i) ∧
        (∀ i j : Fin 4, Weak (a.2.1 i) (a.2.2 i j) j)} →
      (∀ a : W, avgV a = ((μ Set.univ).toReal)⁻¹ • (∫ x : E4, a.val.1 x ∂μ)) →
      (∀ a : W, lapV a = ∑ i : Fin 4, a.val.2.2 i i) →
      ∀ (R : E4 ≃ₗᵢ[ℝ] E4) (Q : V ≃ₗᵢ[ℝ] V) (pullBulk : U ≃ₗᵢ[ℝ] U),
        (∀ f : U, (fun x : E4 => pullBulk f x) =ᵐ[μ] fun x => Q (f (R x))) →
        let r := fun k i : Fin 4 => inner ℝ (basis k) (R (basis i))
        let Wa := LinearMap.ker avgV.toLinearMap
        ∃ (pullW : W ≃L[ℝ] W) (pullWa : Wa ≃L[ℝ] Wa),
          (∀ a : W,
            (pullW a).val.1 = pullBulk a.val.1 ∧
            (∀ i : Fin 4, (pullW a).val.2.1 i =
              ∑ k : Fin 4, r k i • pullBulk (a.val.2.1 k)) ∧
            (∀ i j : Fin 4, (pullW a).val.2.2 i j =
              ∑ k : Fin 4, ∑ l : Fin 4, (r k i * r l j) • pullBulk (a.val.2.2 k l))) ∧
          (∀ a : W, avgV (pullW a) = Q (avgV a) ∧ lapV (pullW a) = pullBulk (lapV a)) ∧
          (∀ a : W, ‖pullW a‖ ≤ 16 * ‖a‖ ∧ ‖pullW.symm a‖ ≤ 16 * ‖a‖) ∧
          ∀ a : Wa, (pullWa a).val = pullW a.val := by
  intro V _ _ _
  dsimp only
  intro W avgV lapV hW hAvg hLap R Q P hP
  let F := jetAction R P
  let G := jetAction R.symm P.symm
  have hWF : MapsTo F (W : Set (Jets V)) (W : Set (Jets V)) := by
    intro a ha
    rw [hW] at ha ⊢
    exact jet_action_preserves R Q P hP a ha.1 ha.2
  have hWG : MapsTo G (W : Set (Jets V)) (W : Set (Jets V)) := by
    intro a ha
    rw [hW] at ha ⊢
    exact jet_action_preserves R.symm Q.symm P.symm (inverse_reads R Q P hP) a ha.1 ha.2
  have hGF : ∀ a, G (F a) = a := jet_action_inverse R P
  have hFG : ∀ a, F (G a) = a := by
    intro a
    simpa only [LinearIsometryEquiv.symm_symm] using jet_action_inverse R.symm P.symm a
  let pullW := boundedRestriction W F G hWF hWG hGF hFG
    (jet_action_bound R P) (jet_action_bound R.symm P.symm)
  have hCov (a : W) : avgV (pullW a) = Q (avgV a) ∧
      lapV (pullW a) = P (lapV a) := by
    constructor
    · rw [hAvg, hAvg, map_smul]
      have h := pull_test_integral R Q P hP (fun _ : X => 1) a.val.1
      simp only [one_smul] at h
      change ((μ univ).toReal)⁻¹ • (∫ x : X, P a.val.1 x ∂μ) =
        ((μ univ).toReal)⁻¹ • Q (∫ x : X, a.val.1 x ∂μ)
      rw [h]
    · rw [hLap, hLap, map_sum]
      exact rotateTwo_trace R (fun i j => P (a.val.2.2 i j))
  have hBound (a : W) : ‖pullW a‖ ≤ 16 * ‖a‖ ∧ ‖pullW.symm a‖ ≤ 16 * ‖a‖ :=
    ⟨jet_action_bound R P a.val, jet_action_bound R.symm P.symm a.val⟩
  let Wa := LinearMap.ker avgV.toLinearMap
  have hWaF : MapsTo pullW (Wa : Set W) (Wa : Set W) := by
    intro a ha
    change avgV a = 0 at ha
    change avgV (pullW a) = 0
    rw [(hCov a).1, ha, map_zero]
  have hWaG : MapsTo pullW.symm (Wa : Set W) (Wa : Set W) := by
    intro a ha
    change avgV a = 0 at ha
    change avgV (pullW.symm a) = 0
    apply Q.injective
    rw [← (hCov (pullW.symm a)).1, pullW.apply_symm_apply, ha, map_zero]
  let pullWa := boundedRestriction Wa pullW.toLinearEquiv.toLinearMap
    pullW.symm.toLinearEquiv.toLinearMap hWaF hWaG
    pullW.symm_apply_apply pullW.apply_symm_apply
    (fun a => (hBound a).1) (fun a => (hBound a).2)
  refine ⟨pullW, pullWa, ?_, hCov, hBound, fun _ => rfl⟩
  intro a
  exact ⟨rfl, rotate_apply R (fun k => P (a.val.2.1 k)),
    rotateTwo_entry R (fun k l => P (a.val.2.2 k l))⟩

#print axioms the_same_unit_ball_p3_weak_jets_have_their_actual_orthogonal_pullback

end KnotHolonomy.ProofExecution20261113.OriginalUnitBallP3WeakJetsHaveTheirActualOrthogonalPullback

