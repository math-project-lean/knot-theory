import KnotHolonomy.ProofExecution20261113.OriginalSphereRelativeStokesAcrossTheActualThinAxis
import KnotHolonomy.ProofExecution20261113.OriginalTubeCoversTheFixedAxisWithItsExactRetraction
import KnotHolonomy.ProofExecution20261113.OriginalAngularFormKeepsItsExactTubeCutoff

noncomputable section
open Set Filter MeasureTheory Function KnotHolonomy.ProofExecution20261113
open scoped BigOperators _root_.Topology ContDiff ENNReal
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 6500000

namespace KnotHolonomy.ProofExecution20261113.OriginalTubeTransgressionBoundsTransferToStereographicBalls

open scoped BigOperators
open _root_.KnotHolonomy.ProofExecution20261113.S4StereographicMetric hiding S4

private abbrev Form := E4 [⋀^Fin 3]→L[ℝ] ℂ

private def z4 (x : E4) : ℂ := (x 2 : ℂ) + (x 3 : ℂ) * Complex.I

private def z5 (p : S4StereographicMetric.S4) : ℂ :=
  ((p : E5) 3 : ℂ) + ((p : E5) 4 : ℂ) * Complex.I

private def coeff (T : Form) : Fin 4 → ℂ :=
  ![T ![basis 1,basis 2,basis 3],-T ![basis 0,basis 2,basis 3],
    T ![basis 0,basis 1,basis 3],-T ![basis 0,basis 1,basis 2]]

private def recordBoundary (label : String) : IO Unit :=
  IO.eprintln ("B907:" ++ label ++ ":NOT_PASS")

#eval recordBoundary "FINITE_TRIPLES_BEGIN"

private def orders : Fin 6 → Equiv.Perm (Fin 3) :=
  ![1, Equiv.swap 0 1, Equiv.swap 0 2, Equiv.swap 1 2,
    (Equiv.swap 0 1).trans (Equiv.swap 1 2), (Equiv.swap 1 2).trans (Equiv.swap 0 1)]

private theorem enumerate_triples :
    ∀ k : Fin 3 → Fin 4, (∀ a b : Fin 3, a ≠ b → k a ≠ k b) →
      ∃ i : Fin 4, ∃ p : Fin 6, ∀ a : Fin 3, k a = i.succAbove (orders p a) := by
  decide

private theorem omitted_triple_norm (T : Form) (i : Fin 4) :
    ‖T (fun a : Fin 3 => basis (i.succAbove a))‖ = ‖coeff T i‖ := by
  have h0 : (fun a : Fin 3 => basis ((0 : Fin 4).succAbove a)) =
      ![basis 1,basis 2,basis 3] := by funext a; fin_cases a <;> rfl
  have h1 : (fun a : Fin 3 => basis ((1 : Fin 4).succAbove a)) =
      ![basis 0,basis 2,basis 3] := by funext a; fin_cases a <;> rfl
  have h2 : (fun a : Fin 3 => basis ((2 : Fin 4).succAbove a)) =
      ![basis 0,basis 1,basis 3] := by funext a; fin_cases a <;> rfl
  have h3 : (fun a : Fin 3 => basis ((3 : Fin 4).succAbove a)) =
      ![basis 0,basis 1,basis 2] := by funext a; fin_cases a <;> rfl
  fin_cases i
  · change ‖T (fun a => basis ((0 : Fin 4).succAbove a))‖ = _
    rw [h0]
    rfl
  · simp [coeff, h1]
  · simp [coeff, h2]
  · simp [coeff, h3]

private theorem all_basis_triples (T : Form) (A : ℝ) (hA : 0 ≤ A)
    (h : ∀ i, ‖coeff T i‖ ≤ A) (k : Fin 3 → Fin 4) :
    ‖T (fun a => basis (k a))‖ ≤ A := by
  classical
  by_cases hk : Function.Injective k
  · obtain ⟨i, p, hkp⟩ := enumerate_triples k (fun a b hab he => hab (hk he))
    let w : Fin 3 → E4 := fun a => basis (i.succAbove a)
    have heq : (fun a => basis (k a)) = w ∘ orders p := by
      funext a
      exact congrArg basis (hkp a)
    rw [heq]
    change ‖T.toAlternatingMap (w ∘ orders p)‖ ≤ A
    rw [T.toAlternatingMap.map_perm]
    rcases Int.units_eq_one_or (Equiv.Perm.sign (orders p)) with hs | hs
    · simpa [hs, w, omitted_triple_norm] using h i
    · simpa [hs, w, omitted_triple_norm] using h i
  · obtain ⟨a, b, hab, hne⟩ := Function.not_injective_iff.mp hk
    rw [T.map_eq_zero_of_eq _ (congrArg basis hab) hne, norm_zero]
    exact hA

private theorem bounded_evaluation (T : Form) (A B : ℝ) (hA : 0 ≤ A)
    (hB : 0 ≤ B) (h : ∀ i, ‖coeff T i‖ ≤ A) (v : Fin 3 → E4)
    (hv : ∀ a, ‖v a‖ ≤ B) : ‖T v‖ ≤ 64 * (B ^ 3 * A) := by
  classical
  have expand (x : E4) : ∑ i : Fin 4, x i • basis i = x := by
    simpa [basis, ← EuclideanSpace.basisFun_apply, OrthonormalBasis.coe_toBasis_repr_apply] using
      (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.sum_repr x
  let f : MultilinearMap ℝ (fun _ : Fin 3 => E4) ℂ := T.toAlternatingMap.toMultilinearMap
  have hsum : f v = ∑ k : Fin 3 → Fin 4,
      (∏ a, v a (k a)) • f (fun a => basis (k a)) := by
    calc
      f v = f (fun a => ∑ j : Fin 4, v a j • basis j) := by simp only [expand]
      _ = ∑ k : Fin 3 → Fin 4, f (fun a => v a (k a) • basis (k a)) :=
        f.map_sum (fun a j => v a j • basis j)
      _ = _ := by simp only [f.map_smul_univ]
  change ‖f v‖ ≤ _
  rw [hsum]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _k : Fin 3 → Fin 4, B ^ 3 * A := by
      apply Finset.sum_le_sum
      intro k _
      have hprod : ‖∏ a, v a (k a)‖ ≤ B ^ 3 := by
        rw [norm_prod]
        calc
          _ ≤ ∏ _a : Fin 3, B := Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
            (fun a _ => (PiLp.norm_apply_le (v a) (k a)).trans (hv a))
          _ = _ := by simp
      rw [norm_smul]
      exact mul_le_mul hprod (all_basis_triples T A hA h k) (norm_nonneg _) (pow_nonneg hB _)
    _ = _ := by norm_num [Fintype.card_fun]

#eval recordBoundary "RADIUS_AND_NEIGHBORHOODS_BEGIN"

private theorem normal_radius (c : Bool) (x : E4) :
    ‖z5 (sphereMap c x)‖ ≤ 2 * ‖z4 x‖ := by
  have htail (i : Fin 4) (hi : i ≠ 0) :
      ((sphereMap c x : S4StereographicMetric.S4) : E5) i.succ = conformalFactor x * x i := by
    cases c
    · change 2 * x i / denominator x = conformalFactor x * x i
      unfold conformalFactor
      ring
    · change 2 * (if i = 0 then -x i else x i) / denominator x = conformalFactor x * x i
      simp only [hi, ite_false]
      unfold conformalFactor
      ring
  have h3 : ((sphereMap c x : S4StereographicMetric.S4) : E5) 3 =
      conformalFactor x * x 2 := htail 2 (by decide)
  have h4 : ((sphereMap c x : S4StereographicMetric.S4) : E5) 4 =
      conformalFactor x * x 3 := htail 3 (by decide)
  have hf : conformalFactor x ≤ 2 := by
    unfold conformalFactor
    apply (div_le_iff₀ (denominator_positive x)).2
    unfold denominator
    nlinarith [sq_nonneg ‖x‖]
  have hcomplex : z5 (sphereMap c x) = (conformalFactor x : ℂ) * z4 x := by
    simp only [z5, z4, h3, h4, Complex.ofReal_mul]
    ring
  rw [hcomplex, norm_mul, Complex.norm_real, Real.norm_of_nonneg (conformalFactor_positive x).le]
  exact mul_le_mul_of_nonneg_right hf (norm_nonneg _)

private theorem basis_unit (i : Fin 4) : ‖basis i‖ = 1 := by
  rw [basis, PiLp.norm_single, norm_one]

private theorem signed_pullback_bound (T S : Form) (L : E4 →L[ℝ] E4)
    (h : ∀ v, T v = S (fun a => L (v a)))
    (A B : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B) (hL : ‖L‖ ≤ B)
    (hS : ∀ i, ‖coeff S i‖ ≤ A) (i : Fin 4) :
    ‖coeff T i‖ ≤ 64 * (B ^ 3 * A) := by
  rw [← omitted_triple_norm, h]
  apply bounded_evaluation S A B hA hB hS
  intro a
  simpa only [basis_unit, mul_one] using
    (L.le_opNorm (basis (i.succAbove a))).trans (mul_le_mul_of_nonneg_right hL (norm_nonneg _))

theorem original_tube_transgression_bounds_transfer_to_stereographic_balls :
let E4 := S4StereographicMetric.E4;
let E5 := S4StereographicMetric.E5;
let S := S4StereographicMetric.S4;
let b := S4StereographicMetric.basis;
let z4 := fun x : E4 => (x 2 : ℂ) + (x 3 : ℂ) * Complex.I;
let z5 := fun p : S => ((p : E5) 3 : ℂ) + ((p : E5) 4 : ℂ) * Complex.I;
let O := {x : E4 | z4 x ≠ 0};
let Form := E4 [⋀^Fin 3]→L[ℝ] ℂ;
let coeff := fun (T : Form) =>
  (![T ![b 1,b 2,b 3],-T ![b 0,b 2,b 3],T ![b 0,b 1,b 3],-T ![b 0,b 1,b 2]] : Fin 4 → ℂ);
let σ := S4StereographicMetric.sphereMap;
∀ Tg : Bool → E4 → Form,
  (∀ c x, x ∉ O → Tg c x = 0) →
  (∀ c i, ContinuousOn (fun x => coeff (Tg c x) i) O) →
  (∀ c x₀, x₀ ∉ O →
    ∃ (W : Set E4) (φ : E4 → E4) (N : E4 → S) (Tloc : E4 → Form) (M : ℝ),
      IsOpen W ∧ x₀ ∈ W ∧ ContDiffOn ℝ ∞ φ W ∧ 0 ≤ M ∧
      (∀ x ∈ W, N (φ x) = σ c x ∧
        ‖z4 (φ x)‖ < Real.pi / 2 ∧ ‖z5 (N (φ x))‖ = Real.sin ‖z4 (φ x)‖) ∧
      (∀ x ∈ W ∩ O, ∀ i, ‖coeff (Tloc (φ x)) i‖ ≤ M * ‖z4 (φ x)‖) ∧
      (∀ x ∈ W ∩ O, ∀ v : Fin 3 → E4,
        Tg c x v = Tloc (φ x) (fun i => fderiv ℝ φ x (v i)))) →
  ∀ (c : Bool) (R : ℝ), 0 < R → ∃ C ≥ (0 : ℝ), ∀ (i : Fin 4) x,
    x ∈ Metric.closedBall (0 : E4) R → ‖coeff (Tg c x) i‖ ≤ C * ‖z4 x‖
:= by
  classical
  dsimp only
  intro Tg hzero hcont hcharts c R _hR
  change (∀ c x, x ∉ {x : E4 | z4 x ≠ 0} → Tg c x = 0) at hzero
  let O : Set E4 := {x | z4 x ≠ 0}
  change (∀ c i, ContinuousOn (fun x => coeff (Tg c x) i) O) at hcont
  change ∃ C ≥ (0 : ℝ), ∀ i x, x ∈ Metric.closedBall (0 : E4) R →
    ‖coeff (Tg c x) i‖ ≤ C * ‖z4 x‖
  have hz4 : Continuous z4 := by
    unfold z4
    exact (Complex.continuous_ofReal.comp (PiLp.continuous_apply 2 _ 2)).add
      ((Complex.continuous_ofReal.comp (PiLp.continuous_apply 2 _ 3)).mul continuous_const)
  have hO : IsOpen O := isOpen_ne_fun hz4 continuous_const
  have localBound (x₀ : E4) : ∃ (U : Set E4) (C : ℝ), IsOpen U ∧ x₀ ∈ U ∧ 0 ≤ C ∧
      ∀ x ∈ U, ∀ i, ‖coeff (Tg c x) i‖ ≤ C * ‖z4 x‖ := by
    by_cases hx₀ : x₀ ∈ O
    · let r : Fin 4 → E4 → ℝ := fun i x => ‖coeff (Tg c x) i‖ / ‖z4 x‖
      let C : ℝ := 1 + ∑ i, r i x₀
      have hpos (i : Fin 4) : 0 ≤ r i x₀ := div_nonneg (norm_nonneg _) (norm_nonneg _)
      have hC : 0 ≤ C := by
        exact add_nonneg (by norm_num) (Finset.sum_nonneg fun j _ => hpos j)
      have hevent : ∀ᶠ x in 𝓝 x₀, ∀ i, r i x < C := by
        rw [Filter.eventually_all]
        intro i
        have hr : ContinuousAt (r i) x₀ :=
          ((hcont c i x₀ hx₀).continuousAt (hO.mem_nhds hx₀)).norm.div hz4.norm.continuousAt
            (norm_ne_zero_iff.mpr hx₀)
        have hi : r i x₀ ≤ ∑ j, r j x₀ :=
          Finset.single_le_sum (fun j _ => hpos j) (Finset.mem_univ i)
        exact hr.eventually_lt continuousAt_const (by dsimp [C]; linarith)
      have hmem : ∀ᶠ x in 𝓝 x₀, x ∈ O := hO.mem_nhds hx₀
      obtain ⟨U, hU, hoU, hu₀⟩ := mem_nhds_iff.mp (hmem.and hevent)
      refine ⟨U, C, hoU, hu₀, hC, ?_⟩
      intro x hx i
      have hx' := hU hx
      exact (div_lt_iff₀ (norm_pos_iff.mpr (show z4 x ≠ 0 from hx'.1))).mp (hx'.2 i) |>.le
    · obtain ⟨W, φ, N, Tloc, M, hW, hxW, hφ, hM, hgeom, hloc, hpull⟩ := hcharts c x₀ hx₀
      let B : ℝ := ‖fderiv ℝ φ x₀‖ + 1
      have hB : 0 ≤ B := by dsimp [B]; positivity
      have hdf : ContinuousAt (fun x => ‖fderiv ℝ φ x‖) x₀ :=
        (((hφ x₀ hxW).contDiffAt (hW.mem_nhds hxW)).continuousAt_fderiv (by simp)).norm
      have hnear : ∀ᶠ x in 𝓝 x₀, ‖fderiv ℝ φ x‖ < B :=
        hdf.eventually_lt continuousAt_const (lt_add_one _)
      have hmem : ∀ᶠ x in 𝓝 x₀, x ∈ W := hW.mem_nhds hxW
      obtain ⟨U, hU, hoU, hu₀⟩ := mem_nhds_iff.mp (hmem.and hnear)
      let C : ℝ := 64 * (B ^ 3 * (M * Real.pi))
      refine ⟨U, C, hoU, hu₀, by dsimp [C]; positivity, ?_⟩
      intro x hx i
      have hx' := hU hx
      by_cases hxO : x ∈ O
      · obtain ⟨hN, hr, hsin⟩ := hgeom x hx'.1
        change ‖z4 (φ x)‖ < Real.pi / 2 at hr
        change ‖z5 (N (φ x))‖ = Real.sin ‖z4 (φ x)‖ at hsin
        rw [hN] at hsin
        have hs : 2 / Real.pi * ‖z4 (φ x)‖ ≤ 2 * ‖z4 x‖ :=
          (Real.mul_le_sin (norm_nonneg _) hr.le).trans (hsin ▸ normal_radius c x)
        have hradius : ‖z4 (φ x)‖ ≤ Real.pi * ‖z4 x‖ := by
          rw [div_mul_eq_mul_div, div_le_iff₀ Real.pi_pos] at hs
          nlinarith
        have ht : ∀ j, ‖coeff (Tloc (φ x)) j‖ ≤ M * ‖z4 (φ x)‖ := hloc x ⟨hx'.1, hxO⟩
        calc
          ‖coeff (Tg c x) i‖ ≤ 64 * (B ^ 3 * (M * ‖z4 (φ x)‖)) :=
            signed_pullback_bound (Tg c x) (Tloc (φ x)) (fderiv ℝ φ x)
              (hpull x ⟨hx'.1, hxO⟩) _ _ (mul_nonneg hM (norm_nonneg _)) hB hx'.2.le ht i
          _ ≤ 64 * (B ^ 3 * (M * (Real.pi * ‖z4 x‖))) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hradius hM) (pow_nonneg hB _))
              (by norm_num)
          _ = C * ‖z4 x‖ := by dsimp [C]; ring
      · rw [hzero c x hxO]
        have hz : coeff (0 : Form) i = 0 := by fin_cases i <;> simp [coeff]
        rw [hz, norm_zero]
        dsimp [C]
        positivity
  choose U C ho hx hCn hb using localBound
  obtain ⟨t, ht⟩ := (isCompact_closedBall (0 : E4) R).elim_finite_subcover U ho
    (fun x _ => mem_iUnion.mpr ⟨x, hx x⟩)
  refine ⟨∑ a ∈ t, C a, Finset.sum_nonneg fun a _ => hCn a, ?_⟩
  intro i x hxR
  obtain ⟨a, ha⟩ := mem_iUnion.mp (ht hxR)
  obtain ⟨hat, hax⟩ := mem_iUnion.mp ha
  exact (hb a x hax i).trans <|
    mul_le_mul_of_nonneg_right (Finset.single_le_sum (fun a _ => hCn a) hat) (norm_nonneg _)

#eval recordBoundary "PUBLIC_DECLARATION_END"

end KnotHolonomy.ProofExecution20261113.OriginalTubeTransgressionBoundsTransferToStereographicBalls

#eval IO.eprintln "B907:SOURCE_EOF:NOT_PASS"

