import KnotHolonomy.ProofExecution20261113.OriginalWeakUnitBallDifferenceQuotientHasItsDirectionalNorm
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.Analysis.Calculus.FDeriv.Mul
import KnotHolonomy.ProofExecution20261113.OriginalUnitBallActualWeakJetsHaveSmoothCoreDensity

noncomputable section
open Filter Set MeasureTheory
open scoped _root_.Topology MeasureTheory ContDiff BigOperators ENNReal NNReal InnerProductSpace
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 12000000

namespace KnotHolonomy.ProofExecution20261113.OriginalWeakBallHasTheActualEllipticDifferenceQuotientTestJet

private def recordBoundary (label : String) : Lean.Elab.Command.CommandElabM Unit := do
  let t ← IO.monoMsNow
  let err ← IO.getStderr
  err.putStrLn s!"B961_BOUNDARY {label} {t}"
  err.flush

run_cmd recordBoundary "SOURCE_BEGIN"

private abbrev X := S4StereographicMetric.E4
private abbrev b := S4StereographicMetric.basis
private abbrev U (r : ℝ) := Metric.ball (0 : X) r
private abbrev m : Measure X := volume
private abbrev μ := m.restrict (U 1)
private abbrev F := Lp ℝ 2 μ
private abbrev A := PiLp 2 (fun _ : Fin 5 => F)
private abbrev d (f : X → ℝ) (i : Fin 4) (x : X) := fderiv ℝ f x (b i)
private abbrev shift (v : X) (x : X) := x + v
private abbrev quot (i : Fin 4) (h : ℝ) (f : X → ℝ) (x : X) :=
  (f (shift (h • b i) x) - f x) / h

private def WeakOn (S : Set X) (u : X → ℝ) (g : Fin 4 → X → ℝ) : Prop :=
  ∀ φ : X → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ S →
  ∀ j : Fin 4, (∫ x, g j x * φ x ∂(m.restrict S)) = -(∫ x, u x * d φ j x ∂(m.restrict S))

private theorem test_derivative_smooth {φ : X → ℝ} (hφ : ContDiff ℝ ∞ φ) (j : Fin 4) :
    ContDiff ℝ ∞ (d φ j) :=
  (hφ.fderiv_right (by simp)).clm_apply contDiff_const

private theorem zero_outside {φ : X → ℝ} {S : Set X} (h : tsupport φ ⊆ S)
    {x : X} (hx : x ∉ S) : φ x = 0 := by
  by_contra h'
  exact hx (h (subset_closure h'))

private theorem norm_step (k : Fin 4) (h : ℝ) : ‖h • b k‖ = |h| := by
  have hb : ‖b k‖ = 1 := by
    change ‖PiLp.single (β := fun _ : Fin 4 => ℝ) 2 k (1 : ℝ)‖ = 1
    rw [PiLp.norm_single, norm_one]
  rw [norm_smul, Real.norm_eq_abs, hb, mul_one]

private theorem quot_as_mul (k : Fin 4) (h : ℝ) (φ : X → ℝ) :
    quot k h φ = fun x => h⁻¹ * (φ (shift (h • b k) x) - φ x) := by
  funext x
  exact div_eq_inv_mul _ _

private theorem quot_smooth {φ : X → ℝ} (hφ : ContDiff ℝ ∞ φ) (k : Fin 4) (h : ℝ) :
    ContDiff ℝ ∞ (quot k h φ) := by
  rw [quot_as_mul]
  exact contDiff_const.mul ((hφ.comp (contDiff_id.add contDiff_const)).sub hφ)

private theorem quot_compact {φ : X → ℝ} (hc : HasCompactSupport φ) (k : Fin 4) (h : ℝ) :
    HasCompactSupport (quot k h φ) := by
  rw [quot_as_mul]
  have ht : HasCompactSupport (φ ∘ shift (h • b k)) :=
    hc.comp_homeomorph (Homeomorph.addRight _)
  exact (ht.sub hc).comp_left (g := fun t : ℝ => h⁻¹ * t) (mul_zero _)

private theorem support_quot {φ : X → ℝ} {r : ℝ} (hs : tsupport φ ⊆ U r)
    (k : Fin 4) (h : ℝ) : tsupport (quot k h φ) ⊆ U (r + |h|) := by
  let v : X := h • b k
  let S := tsupport φ ∪ (shift v ⁻¹' tsupport φ)
  have hShift : Continuous (shift v) := continuous_id.add continuous_const
  have hClosed : IsClosed S := (isClosed_tsupport φ).union ((isClosed_tsupport φ).preimage hShift)
  have hSub : tsupport (quot k h φ) ⊆ S := by
    apply closure_minimal _ hClosed
    intro x hx
    by_contra hn
    have h₁ : x ∉ tsupport φ := fun hx₁ => hn (Or.inl hx₁)
    have h₂ : shift v x ∉ tsupport φ := fun hx₂ => hn (Or.inr hx₂)
    have he : quot k h φ x = 0 := by
      change (φ (shift v x) - φ x) / h = 0
      rw [zero_outside (subset_refl _) h₁, zero_outside (subset_refl _) h₂, sub_self, zero_div]
    exact hx he
  apply hSub.trans
  intro x hx
  change dist x 0 < r + |h|
  rw [dist_zero_right]
  rcases hx with hx | hx
  · have hx' : dist x 0 < r := hs hx
    rw [dist_zero_right] at hx'
    exact hx'.trans_le (le_add_of_nonneg_right (abs_nonneg _))
  · have hx' : dist (shift v x) 0 < r := hs hx
    rw [dist_zero_right] at hx'
    have hv : ‖v‖ = |h| := norm_step k h
    have hNorm : ‖x‖ ≤ ‖shift v x‖ + ‖v‖ := by
      calc
        ‖x‖ = ‖shift v x + (-v)‖ := by simp [shift, add_assoc]
        _ ≤ ‖shift v x‖ + ‖-v‖ := norm_add_le _ _
        _ = ‖shift v x‖ + ‖v‖ := by rw [norm_neg]
    rw [hv] at hNorm
    exact hNorm.trans_lt (by linarith)

private theorem d_quot {φ : X → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (k j : Fin 4) (h : ℝ) (x : X) : d (quot k h φ) j x = quot k h (d φ j) x := by
  let v := h • b k
  have hShift : HasFDerivAt (shift v) (ContinuousLinearMap.id ℝ X) x :=
    (hasFDerivAt_id x).add_const v
  have hD (x' : X) : HasFDerivAt φ (fderiv ℝ φ x') x' :=
    (hφ.differentiable (by simp) x').hasFDerivAt
  have hS : HasFDerivAt (φ ∘ shift v) (fderiv ℝ φ (shift v x)) x := by
    simpa only [ContinuousLinearMap.comp_id] using (hD (shift v x)).comp x hShift
  have h := ((hS.sub (hD x)).const_mul h⁻¹).fderiv
  rw [quot_as_mul, quot_as_mul]
  have h' := congrArg (fun L : X →L[ℝ] ℝ => L (b j)) h
  exact h'.trans (by simp only [smul_apply, sub_apply,
    smul_eq_mul, d, v])

private theorem quot_weak_ball (a : A)
    (ha : WeakOn (U 1) ((a 0 : F) : X → ℝ) (fun j => ((a j.succ : F) : X → ℝ)))
    (r : ℝ) (hr : 0 < r) (hr1 : r < 1) (k : Fin 4)
    (h : ℝ) (hNZ : h ≠ 0) (hRadius : r + |h| < 1) :
    MemLp (quot k h ((a 0 : F) : X → ℝ)) 2 (m.restrict (U r)) ∧
    (∀ j : Fin 4, MemLp (quot k h ((a j.succ : F) : X → ℝ)) 2 (m.restrict (U r))) ∧
    WeakOn (U r) (quot k h ((a 0 : F) : X → ℝ))
      (fun j => quot k h ((a j.succ : F) : X → ℝ)) := by
  have hStep : |h| < 1 - r := by linarith
  have hSource :=
    (OriginalWeakUnitBallDifferenceQuotientHasItsDirectionalNorm.the_same_weak_unit_ball_jet_controls_its_actual_difference_quotient
      r hr hr1 k h hNZ hStep).1
  refine ⟨(hSource (a 0)).1, fun j => (hSource (a j.succ)).1, ?_⟩
  intro φ hφ hc hs j
  have hds : tsupport (d φ j) ⊆ U r :=
    (tsupport_fderiv_apply_subset ℝ (b j)).trans hs
  have hQsupport : tsupport (quot k (-h) φ) ⊆ U 1 := by
    apply (support_quot hs k (-h)).trans
    exact Metric.ball_subset_ball (by rw [abs_neg]; exact hRadius.le)
  have hJ := ha (quot k (-h) φ) (quot_smooth hφ k (-h)) (quot_compact hc k (-h)) hQsupport j
  have hG := (hSource (a j.succ)).2 φ hφ hc hs
  have hU := (hSource (a 0)).2 (d φ j) (test_derivative_smooth hφ j)
    (hc.fderiv_apply ℝ (b j)) hds
  have hd : d (quot k (-h) φ) j = quot k (-h) (d φ j) :=
    funext (d_quot hφ k j (-h))
  change (∫ x, quot k h ((a j.succ : F) : X → ℝ) x * φ x ∂(m.restrict (U r))) =
    -(∫ x, quot k h ((a 0 : F) : X → ℝ) x * d φ j x ∂(m.restrict (U r)))
  rw [hG, hU, hJ, hd]

run_cmd recordBoundary "SAME_B958_QUOTIENT_WEAK_JET_END"


private theorem support_product_left (f g : X → ℝ) :
    tsupport (fun x => f x * g x) ⊆ tsupport f :=
  tsupport_mul_subset_left (f := f) (g := g)

private theorem support_sum_in {f g : X → ℝ} {K : Set X} (hK : IsClosed K)
    (hf : tsupport f ⊆ K) (hg : tsupport g ⊆ K) :
    tsupport (fun x => f x + g x) ⊆ K := by
  apply closure_minimal _ hK
  intro x hx
  by_contra hn
  apply hx
  change f x + g x = 0
  rw [zero_outside hf hn, zero_outside hg hn, add_zero]

private theorem d_product {c φ : X → ℝ} (hc : ContDiff ℝ ∞ c) (hφ : ContDiff ℝ ∞ φ)
    (j : Fin 4) (x : X) :
    d (fun y => c y * φ y) j x = c x * d φ j x + φ x * d c j x := by
  change fderiv ℝ (fun y => c y * φ y) x (b j) = _
  rw [fderiv_fun_mul (hc.differentiable (by simp) x) (hφ.differentiable (by simp) x)]
  rfl

private theorem product_extended_memLp {S : Set X} (hS : MeasurableSet S)
    {c f : X → ℝ} (hc : Continuous c) (hcK : HasCompactSupport c) (hcs : tsupport c ⊆ S)
    (hf : MemLp f 2 (m.restrict S)) : MemLp (fun x => c x * f x) 2 m := by
  have hc' : MemLp c ⊤ m := hc.memLp_top_of_hasCompactSupport hcK m
  have hf' : MemLp (S.indicator f) 2 m := (memLp_indicator_iff_restrict hS).2 hf
  have hprod : MemLp (fun x => c x * (S.indicator f) x) 2 m := hc'.fun_mul hf'
  apply hprod.ae_eq
  refine Eventually.of_forall fun x => ?_
  change c x * S.indicator f x = c x * f x
  by_cases hx : x ∈ S
  · rw [indicator_of_mem hx]
  · simp only [zero_outside hcs hx, zero_mul]

private theorem cutoff_weak {S : Set X} (hS : MeasurableSet S)
    {u : X → ℝ} {g : Fin 4 → X → ℝ} (hu : MemLp u 2 (m.restrict S))
    (hg : ∀ j, MemLp (g j) 2 (m.restrict S)) (hWeak : WeakOn S u g)
    {c : X → ℝ} (hc : ContDiff ℝ ∞ c) (hcK : HasCompactSupport c) (hcs : tsupport c ⊆ S) :
    let z := fun x => c x * u x;
    let Z := fun (j : Fin 4) x => c x * g j x + d c j x * u x;
    MemLp z 2 m ∧ (∀ j, MemLp (Z j) 2 m) ∧ WeakOn univ z Z ∧
      tsupport z ⊆ tsupport c ∧ ∀ j, tsupport (Z j) ⊆ tsupport c := by
  intro z Z
  have hds (j : Fin 4) : tsupport (d c j) ⊆ tsupport c :=
    tsupport_fderiv_apply_subset ℝ (b j)
  have hz : MemLp z 2 m := product_extended_memLp hS hc.continuous hcK hcs hu
  have hg₁ (j : Fin 4) : MemLp (fun x => c x * g j x) 2 m :=
    product_extended_memLp hS hc.continuous hcK hcs (hg j)
  have hg₂ (j : Fin 4) : MemLp (fun x => d c j x * u x) 2 m :=
    product_extended_memLp hS (test_derivative_smooth hc j).continuous
      (hcK.fderiv_apply ℝ (b j)) ((hds j).trans hcs) hu
  have hsz : tsupport z ⊆ tsupport c := support_product_left c u
  have hsZ (j : Fin 4) : tsupport (Z j) ⊆ tsupport c :=
    support_sum_in (isClosed_tsupport c) (support_product_left c (g j))
      ((support_product_left (d c j) u).trans (hds j))
  refine ⟨hz, fun j => (hg₁ j).add (hg₂ j), ?_, hsz, hsZ⟩
  intro φ hφ hp _ j
  have hPair := hWeak (fun x => c x * φ x) (hc.mul hφ) hcK.mul_right
    ((support_product_left c φ).trans hcs) j
  have hφLp : MemLp φ 2 m := hφ.continuous.memLp_of_hasCompactSupport hp
  have hdφLp : MemLp (d φ j) 2 m :=
    (test_derivative_smooth hφ j).continuous.memLp_of_hasCompactSupport (hp.fderiv_apply ℝ (b j))
  have hL1 : Integrable (fun x => (c x * g j x) * φ x) (m.restrict S) :=
    ((hg₁ j).restrict S).integrable_mul (hφLp.restrict S)
  have hL2 : Integrable (fun x => (d c j x * u x) * φ x) (m.restrict S) :=
    ((hg₂ j).restrict S).integrable_mul (hφLp.restrict S)
  have hR : Integrable (fun x => z x * d φ j x) (m.restrict S) :=
    (hz.restrict S).integrable_mul (hdφLp.restrict S)
  have hLeft : (fun x => g j x * (c x * φ x)) = fun x => (c x * g j x) * φ x := by
    funext x
    ring
  have hRight : (fun x => u x * d (fun y => c y * φ y) j x) =
      fun x => z x * d φ j x + (d c j x * u x) * φ x := by
    funext x
    rw [d_product hc hφ]
    dsimp only [z]
    ring
  rw [hLeft, hRight, integral_add hR hL2] at hPair
  have hSum : (fun x => Z j x * φ x) =
      fun x => (c x * g j x) * φ x + (d c j x * u x) * φ x := by
    funext x
    dsimp only [Z]
    ring
  have hLoc : (∫ x, Z j x * φ x ∂(m.restrict S)) =
      -(∫ x, z x * d φ j x ∂(m.restrict S)) := by
    rw [hSum, integral_add hL1 hL2, hPair]
    ring
  have hOffZ : ∀ x ∉ S, Z j x * φ x = 0 := fun x hx => by
    rw [zero_outside ((hsZ j).trans hcs) hx, zero_mul]
  have hOffz : ∀ x ∉ S, z x * d φ j x = 0 := fun x hx => by
    rw [zero_outside (hsz.trans hcs) hx, zero_mul]
  rw [Measure.restrict_univ]
  exact (setIntegral_eq_integral_of_forall_compl_eq_zero hOffZ).symm.trans
    (hLoc.trans (congrArg Neg.neg (setIntegral_eq_integral_of_forall_compl_eq_zero hOffz)))

private theorem d_square {χ : X → ℝ} (hχ : ContDiff ℝ ∞ χ) (j : Fin 4) (x : X) :
    d (fun y => χ y ^ 2) j x = 2 * χ x * d χ j x := by
  simp only [pow_two, d_product hχ hχ]
  ring

run_cmd recordBoundary "LOCAL_LEIBNIZ_AND_SAME_ZERO_EXTENSION_END"

private theorem shift_memLp_global {f : X → ℝ} (hf : MemLp f 2 m) (v : X) :
    MemLp (f ∘ shift v) 2 m := by
  apply MemLp.comp_of_map _ (MeasurableEquiv.addRight v).measurable.aemeasurable
  change MemLp f 2 (Measure.map (shift v) m)
  rw [map_add_right_eq_self]
  exact hf

private theorem quot_memLp_global {f : X → ℝ} (hf : MemLp f 2 m) (k : Fin 4) (h : ℝ) :
    MemLp (quot k h f) 2 m := by
  rw [quot_as_mul]
  exact ((shift_memLp_global hf (h • b k)).sub hf).const_mul h⁻¹

private theorem quot_pair_global (k : Fin 4) (h : ℝ) {f φ : X → ℝ}
    (hf : MemLp f 2 m) (hφ : MemLp φ 2 m) :
    (∫ x, quot k h f x * φ x ∂m) = -(∫ x, f x * quot k (-h) φ x ∂m) := by
  let v : X := h • b k
  let φback := φ ∘ shift (-v)
  have hLeft : (fun x => quot k h f x * φ x) =
      fun x => h⁻¹ * (f (shift v x) * φ x - f x * φ x) := by
    rw [quot_as_mul]
    funext x
    dsimp only [v]
    ring
  have hRight : (fun x => f x * quot k (-h) φ x) =
      fun x => (-h)⁻¹ * (f x * φback x - f x * φ x) := by
    rw [quot_as_mul]
    funext x
    dsimp only [φback, Function.comp_apply, v]
    rw [neg_smul]
    ring
  have hPair : (∫ x, f (shift v x) * φ x ∂m) = ∫ x, f x * φback x ∂m := by
    simpa only [φback, Function.comp_apply, shift, add_assoc, add_neg_cancel, add_zero] using
      (integral_add_right_eq_self (μ := m) (fun x => f x * φback x) v)
  have hL : Integrable (fun x => f (shift v x) * φ x) m :=
    (shift_memLp_global hf v).integrable_mul hφ
  have hR : Integrable (fun x => f x * φback x) m :=
    hf.integrable_mul (shift_memLp_global hφ (-v))
  have hS : Integrable (fun x => f x * φ x) m := hf.integrable_mul hφ
  rw [hLeft, hRight, integral_const_mul, integral_const_mul, integral_sub hL hS,
    integral_sub hR hS, hPair, inv_neg, neg_mul, neg_neg]

private theorem neg_quot_weak_global {z : X → ℝ} {Z : Fin 4 → X → ℝ}
    (hz : MemLp z 2 m) (hZ : ∀ j, MemLp (Z j) 2 m)
    (hWeak : WeakOn univ z Z) (k : Fin 4) (h : ℝ) :
    let v := fun x => -quot k (-h) z x;
    let V := fun (j : Fin 4) x => -quot k (-h) (Z j) x;
    MemLp v 2 m ∧ (∀ j, MemLp (V j) 2 m) ∧ WeakOn univ v V := by
  intro v V
  refine ⟨(quot_memLp_global hz k (-h)).neg,
    fun j => (quot_memLp_global (hZ j) k (-h)).neg, ?_⟩
  intro φ hφ hc _ j
  have hφLp : MemLp φ 2 m := hφ.continuous.memLp_of_hasCompactSupport hc
  have hdLp : MemLp (d φ j) 2 m :=
    (test_derivative_smooth hφ j).continuous.memLp_of_hasCompactSupport (hc.fderiv_apply ℝ (b j))
  have hTest := hWeak (quot k h φ) (quot_smooth hφ k h) (quot_compact hc k h)
    (subset_univ _) j
  have hD : d (quot k h φ) j = quot k h (d φ j) := funext (d_quot hφ k j h)
  rw [Measure.restrict_univ, hD] at hTest
  have hL : (fun x => V j x * φ x) = fun x => -(quot k (-h) (Z j) x * φ x) := by
    funext x
    exact neg_mul _ _
  have hR : (fun x => v x * d φ j x) = fun x => -(quot k (-h) z x * d φ j x) := by
    funext x
    exact neg_mul _ _
  rw [Measure.restrict_univ, hL, hR, integral_neg, integral_neg,
    quot_pair_global k (-h) (hZ j) hφLp, quot_pair_global k (-h) hz hdLp, neg_neg h,
    neg_neg, neg_neg, hTest]

private theorem global_weak_restrict (S : Set X) {v : X → ℝ} {V : Fin 4 → X → ℝ}
    (hWeak : WeakOn univ v V) : WeakOn S v V := by
  intro φ hφ hc hs j
  have hφD : tsupport (d φ j) ⊆ S := (tsupport_fderiv_apply_subset ℝ (b j)).trans hs
  have hLeft : ∀ x ∉ S, V j x * φ x = 0 := fun x hx => by
    rw [zero_outside hs hx, mul_zero]
  have hRight : ∀ x ∉ S, v x * d φ j x = 0 := fun x hx => by
    rw [zero_outside hφD hx, mul_zero]
  have h := hWeak φ hφ hc (subset_univ _) j
  rw [Measure.restrict_univ] at h
  exact (setIntegral_eq_integral_of_forall_compl_eq_zero hLeft).trans
    (h.trans (congrArg Neg.neg (setIntegral_eq_integral_of_forall_compl_eq_zero hRight).symm))

private theorem support_neg_quot {z : X → ℝ} {r : ℝ} (hz : tsupport z ⊆ U r)
    (k : Fin 4) (h : ℝ) :
    tsupport (fun x => -quot k (-h) z x) ⊆ U (r + |h|) := by
  refine (tsupport_comp_subset (g := fun s : ℝ => -s) (neg_zero) (quot k (-h) z)).trans ?_
  rw [← abs_neg h]
  exact support_quot hz k (-h)

run_cmd recordBoundary "ACTUAL_BACKWARD_GLOBAL_TEST_AND_SUPPORT_END"

run_cmd recordBoundary "EXACT_PUBLIC_TYPE_BEGIN"

theorem the_original_elliptic_cutoff_difference_quotient_is_an_actual_weak_test_jet :
let E4 := S4StereographicMetric.E4;
  let b := S4StereographicMetric.basis;
  let B := Metric.ball (0 : E4) 1;
  let m : Measure E4 := volume;
  let μ := m.restrict B;
  let F := Lp ℝ 2 μ;
  let A := PiLp 2 (fun _ : Fin 5 => F);
  let d := fun (f : E4 → ℝ) (i : Fin 4) (x : E4) => fderiv ℝ f x (b i);
  let q := fun (i : Fin 4) (h : ℝ) (f : E4 → ℝ) (x : E4) =>
    (f (x + h • b i) - f x) / h;
  let W := fun (V : Set E4) (u : E4 → ℝ) (g : Fin 4 → E4 → ℝ) =>
    ∀ φ : E4 → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ V →
      ∀ j : Fin 4, (∫ x : E4, g j x * φ x ∂(m.restrict V)) =
        -(∫ x : E4, u x * d φ j x ∂(m.restrict V));
  ∀ (a : A), W B ((a 0 : F) : E4 → ℝ) (fun j => ((a j.succ : F) : E4 → ℝ)) →
  ∀ (r : ℝ), 0 < r → r < 1 →
    let U := Metric.ball (0 : E4) r;
    ∀ (k : Fin 4) (h : ℝ), h ≠ 0 → r + |h| < 1 →
      ∀ χ : E4 → ℝ, ContDiff ℝ ∞ χ → HasCompactSupport χ → tsupport χ ⊆ U →
        let u := ((a 0 : F) : E4 → ℝ);
        let g := fun j : Fin 4 => ((a j.succ : F) : E4 → ℝ);
        let z := fun x : E4 => χ x ^ 2 * q k h u x;
        let Z := fun (j : Fin 4) (x : E4) =>
          χ x ^ 2 * q k h (g j) x + 2 * χ x * d χ j x * q k h u x;
        let v := fun x : E4 => -q k (-h) z x;
        let V := fun (j : Fin 4) (x : E4) => -q k (-h) (Z j) x;
        MemLp (q k h u) 2 (m.restrict U) ∧
        (∀ j : Fin 4, MemLp (q k h (g j)) 2 (m.restrict U)) ∧
        W U (q k h u) (fun j => q k h (g j)) ∧
        MemLp z 2 m ∧ (∀ j : Fin 4, MemLp (Z j) 2 m) ∧ W Set.univ z Z ∧
        MemLp v 2 m ∧ (∀ j : Fin 4, MemLp (V j) 2 m) ∧ W Set.univ v V ∧
        tsupport v ⊆ Metric.ball (0 : E4) (r + |h|) ∧
        (∀ j : Fin 4, tsupport (V j) ⊆ Metric.ball (0 : E4) (r + |h|)) ∧
        W B v V
:= by
  intro E4 b₀ B₀ m₀ μ₀ F₀ A₀ d₀ q₀ W₀ a hWeak r hr hr1 U₀ k h hNZ hRadius χ hχ hχK hχS
    u g z Z v V
  have hOrig : WeakOn (U 1) ((a 0 : F) : X → ℝ) (fun j => ((a j.succ : F) : X → ℝ)) :=
    hWeak
  obtain ⟨hu, hg, hQuot⟩ := quot_weak_ball a hOrig r hr hr1 k h hNZ hRadius
  let c : X → ℝ := fun x => χ x ^ 2
  have hc : ContDiff ℝ ∞ c := hχ.pow 2
  have hcK : HasCompactSupport c :=
    hχK.comp_left (g := fun t : ℝ => t ^ 2) (by simp)
  have hcχ : tsupport c ⊆ tsupport χ :=
    tsupport_comp_subset (g := fun t : ℝ => t ^ 2) (by simp) χ
  obtain ⟨hz, hG, hW, hzs, hGs⟩ :=
    cutoff_weak Metric.isOpen_ball.measurableSet hu hg hQuot hc hcK (hcχ.trans hχS)
  have hJet :
      (fun (j : Fin 4) (x : X) => c x * quot k h (g j) x + d c j x * quot k h u x) = Z := by
    funext j x
    change χ x ^ 2 * quot k h (g j) x + d (fun y => χ y ^ 2) j x * quot k h u x =
      χ x ^ 2 * quot k h (g j) x + 2 * χ x * d χ j x * quot k h u x
    rw [d_square hχ]
  change (∀ j, MemLp ((fun (j : Fin 4) (x : X) =>
      c x * quot k h (g j) x + d c j x * quot k h u x) j) 2 m) at hG
  change WeakOn univ z (fun (j : Fin 4) (x : X) =>
      c x * quot k h (g j) x + d c j x * quot k h u x) at hW
  change (∀ j, tsupport ((fun (j : Fin 4) (x : X) =>
      c x * quot k h (g j) x + d c j x * quot k h u x) j) ⊆ tsupport c) at hGs
  rw [hJet] at hG hW hGs
  obtain ⟨hv, hV, hVW⟩ := neg_quot_weak_global hz hG hW k h
  refine ⟨hu, hg, hQuot, hz, hG, hW, hv, hV, hVW, ?_, ?_, ?_⟩
  · exact support_neg_quot (hzs.trans (hcχ.trans hχS)) k h
  · intro j
    exact support_neg_quot ((hGs j).trans (hcχ.trans hχS)) k h
  · exact global_weak_restrict (U 1) hVW

run_cmd recordBoundary "EXACT_ORIGINAL_TEST_JET_CHECKED"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalWeakBallHasTheActualEllipticDifferenceQuotientTestJet
