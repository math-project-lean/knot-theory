import KnotHolonomy.ProofExecution20261113.TheActualFreeBallNeumannSplittingCarriesOneCompactPrimitiveOneCriticalReadingAndTheSharpDivCurlEstimate
import KnotHolonomy.ProofExecution20261113.TheOriginalFiniteFiltrationIsDenseOnTheClosedThreeBallInTheTrueFirstJetNorm
import KnotHolonomy.ProofExecution20261113.TheActualThreeSpaceCoordinateFiltrationIsFiniteSmoothAndClosedUnderDegreeLowering
import KnotHolonomy.ProofExecution20261113.WholeBallWeakTestingCommutesWithTheActualOrthogonalChangeOfVariablesAndAllFirstSlots
import Mathlib.Analysis.Quaternion
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 159000
set_option maxHeartbeats 780000000
set_option synthInstance.maxHeartbeats 5000000
set_option synthInstance.maxSize 8100

open Set Filter MeasureTheory NormedSpace
open scoped _root_.Topology ContDiff RealInnerProductSpace Quaternion ENNReal
open KnotHolonomy.ProofExecution20261113
open TheActualFreeBallNeumannSplittingCarriesOneCompactPrimitiveOneCriticalReadingAndTheSharpDivCurlEstimate
open TheOriginalFiniteFiltrationIsDenseOnTheClosedThreeBallInTheTrueFirstJetNorm
open TheActualThreeSpaceCoordinateFiltrationIsFiniteSmoothAndClosedUnderDegreeLowering
open private coordinate_pairing from
  KnotHolonomy.ProofExecution20261113.WholeBallWeakTestingCommutesWithTheActualOrthogonalChangeOfVariablesAndAllFirstSlots

namespace KnotHolonomy.ProofExecution20261113.OriginalTheSameThreeBallJetSuppliesASmoothQuaternionApproximation

private abbrev E := EuclideanSpace ℝ (Fin 3)
private abbrev e (i : Fin 3) : E := EuclideanSpace.single i (1 : ℝ)
private abbrev K := Metric.closedBall (0 : E) 1
private abbrev μ := (volume : Measure E).restrict (Metric.ball (0 : E) 1)
private abbrev V := PiLp 2 (fun _ : Fin 4 => E)
private abbrev H := Lp V 2 μ
private abbrev X := C(↥K, ℝ)
local instance sixFact : Fact (1 ≤ (6 : ℝ≥0∞)) := ⟨by norm_num⟩
private abbrev J6 := H →L[ℝ] Lp E 6 μ
private abbrev jet (b : E → E) (p : E) : V :=
  WithLp.toLp 2 (Fin.cases (motive := fun _ : Fin 4 => E)
    (b p) (fun i => fderiv ℝ b p (e i)))
private abbrev Z : Set H := {z | ∃ b : E → E, ContDiff ℝ 1 b ∧ (⇑z =ᵐ[μ] jet b)}
private abbrev grad (f : E → ℝ) (p : E) : E :=
  WithLp.toLp 2 (fun i => fderiv ℝ f p (e i))
private abbrev S : Set (X × H) := {q | ∃ f : E → ℝ, ContDiff ℝ 2 f ∧
  (∀ x : ↥K, q.1 x = f x.val) ∧ (⇑q.2 =ᵐ[μ] jet (grad f))}
private abbrev dir (z : H) (p v : E) : ℝ := ∑ i : Fin 3, v i * z p 0 i

private theorem six : ∃ J : J6, ∀ z ∈ closure Z, ⇑(J z) =ᵐ[μ] (fun p => z p 0) := by
  obtain ⟨_,_,_,_,hc,_,_,_,_,_,_,_,_,⟨_,_,J,_,hJ,_⟩,_⟩ :=
    the_same_neumann_projection_on_the_full_three_ball_jet_has_the_compact_primitive_critical_embedding_and_div_curl_bound
  exact ⟨J,fun z hz => hJ z (hc.symm ▸ hz)⟩

private theorem gradient_smooth {f : E → ℝ} (h : ContDiff ℝ 2 f) :
    ContDiff ℝ 1 (grad f) := by
  have hd : ContDiff ℝ 1 (fderiv ℝ f) := h.fderiv_right (by norm_num)
  have hs : ContDiff ℝ 1 (fun p i => fderiv ℝ f p (e i)) :=
    contDiff_pi.2 fun i => hd.clm_apply contDiff_const
  have ht : ContDiff ℝ 1 (@WithLp.toLp 2 (Fin 3 → ℝ)) := PiLp.contDiff_toLp
  exact ht.comp hs

private theorem second : ∀ q ∈ closure S, q.2 ∈ closure Z := by
  have h : S ⊆ Prod.snd ⁻¹' closure Z := by
    rintro q ⟨f,hf,_,he⟩
    exact subset_closure (show q.2 ∈ Z from ⟨grad f,gradient_smooth hf,he⟩)
  exact fun _ hq => closure_minimal h (isClosed_closure.preimage continuous_snd) hq

private theorem grad_pair (f : E → ℝ) (p v : E) :
    ⟪grad f p,v⟫ = fderiv ℝ f p v := by
  rw [← coordinate_pairing]
  conv_rhs => rw [← (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr v]
  simp only [map_sum,map_smul,EuclideanSpace.basisFun_repr,
    EuclideanSpace.basisFun_apply,smul_eq_mul]

private theorem scalar (J : J6) (hJ : ∀ z ∈ closure Z, ⇑(J z) =ᵐ[μ] (fun p => z p 0))
    (q : X × H) (hq : q ∈ closure S) (ε : ℝ) (hε : 0 < ε) :
    ∃ (g : E → ℝ) (r : Lp E 6 μ), ContDiff ℝ ∞ g ∧ ‖r‖ ≤ ‖J‖ * ε ∧
      (∀ p : ↥K, ‖g p.val - q.1 p‖ ≤ 2 * ε) ∧
      ∀ᵐ p ∂μ, ∀ v : E, ‖fderiv ℝ g p v - dir q.2 p v‖ ≤ (ε + ‖r p‖) * ‖v‖ := by
  obtain ⟨z,hz,hd⟩ := Metric.mem_closure_iff.mp hq ε hε
  rw [dist_comm,Prod.dist_eq,dist_eq_norm,dist_eq_norm] at hd
  have hv := (max_lt_iff.mp hd).1
  have hw := (max_lt_iff.mp hd).2
  have hz₂ := second z (subset_closure hz)
  obtain ⟨f,hf,he,hj⟩ := hz
  obtain ⟨n,g,hg,_,hb⟩ :=
    the_exact_three_ball_polynomial_filtration_approximates_each_scalar_value_and_frechet_derivative_uniformly
      f (hf.of_le (by norm_num)) ε hε
  have hs : ContDiff ℝ ∞ g :=
    (the_three_space_polynomial_filtration_contains_every_polynomial_and_lowers_degree_under_derivatives
      0).2.2.2.1 n g hg
  let r := J z.2 - J q.2
  refine ⟨g,r,hs,?_,?_,?_⟩
  · dsimp only [r]
    rw [← map_sub]
    exact (J.le_opNorm _).trans (mul_le_mul_of_nonneg_left hw.le (norm_nonneg _))
  · intro p
    have h : ‖f p.val - q.1 p‖ ≤ ε := by
      rw [← he]
      exact (ContinuousMap.norm_coe_le_norm (z.1 - q.1) p).trans hv.le
    exact (norm_sub_le_norm_sub_add_norm_sub _ (f p.val) _).trans (by linarith [(hb p.val p.property).1])
  · filter_upwards [Lp.coeFn_sub (J z.2) (J q.2), hJ z.2 hz₂, hJ q.2 (second q hq),
      hj,ae_restrict_mem (μ := (volume : Measure E))
        (s := Metric.ball (0 : E) 1) Metric.isOpen_ball.measurableSet] with p hr h₁ h₂ hj' hp
    intro v
    have hrv : r p = grad f p - q.2 p 0 := by
      change (J z.2 - J q.2) p = _
      rw [hr]
      change J z.2 p - J q.2 p = _
      rw [h₁,h₂,hj']
      rfl
    have hm : fderiv ℝ f p v - dir q.2 p v = ⟪r p,v⟫ := by
      rw [hrv,inner_sub_left,grad_pair,← coordinate_pairing]
    have hv' : ‖fderiv ℝ g p v - fderiv ℝ f p v‖ ≤ ε * ‖v‖ :=
      (fderiv ℝ g p - fderiv ℝ f p).le_of_opNorm_le
        (hb p (Metric.ball_subset_closedBall hp)).2.le v
    refine (norm_sub_le_norm_sub_add_norm_sub _ (fderiv ℝ f p v) _).trans ?_
    rw [hm,add_mul]
    exact add_le_add hv' (norm_inner_le_norm _ _)

private abbrev G := Fin 4 → X × H
private abbrev W := Fin 3 → H
private def unitQ : Fin 4 → ℍ :=
  ![⟨1,0,0,0⟩,⟨0,1,0,0⟩,⟨0,0,1,0⟩,⟨0,0,0,1⟩]
private def pack (a : Fin 4 → ℝ) : ℍ := ∑ i, a i • unitQ i
private def val (x : G) (p : ↥K) := pack (fun i => (x i).1 p)
private def dval (x : G) (p v : E) := pack (fun i => dir (x i).2 p v)
private def field (w : W) (p v : E) : ℍ := ∑ i, dir (w i) p v • unitQ i.succ

private theorem pack_eq (a : Fin 4 → ℝ) : pack a = ⟨a 0,a 1,a 2,a 3⟩ := by
  ext <;> simp [pack,Fin.sum_univ_four,unitQ]

private theorem field_eq (w : W) (p v : E) :
    field w p v = ⟨0,dir (w 0) p v,dir (w 1) p v,dir (w 2) p v⟩ := by
  ext <;> simp [field,Fin.sum_univ_three,unitQ]

private theorem unit_norm (i : Fin 4) : ‖unitQ i‖ = 1 := by
  rw [norm_eq_sqrt_real_inner, Quaternion.inner_self,Quaternion.normSq_def']
  fin_cases i <;> norm_num [unitQ]

private theorem pack_error (a b : Fin 4 → ℝ) (c : Fin 4 → ℝ)
    (hc : ∀ i, ‖a i - b i‖ ≤ c i) : ‖pack a - pack b‖ ≤ ∑ i, c i := by
  rw [pack,pack,← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum ?_)
  intro i _
  rw [← sub_smul,norm_smul,unit_norm,mul_one]
  exact hc i

private theorem four (J : J6) (hJ : ∀ z ∈ closure Z, ⇑(J z) =ᵐ[μ] (fun p => z p 0))
    (x : G) (hx : ∀ i, x i ∈ closure S) (ε : ℝ) (hε : 0 < ε) :
    ∃ (g : E → ℍ) (r : Fin 4 → Lp E 6 μ),
      ContDiff ℝ ∞ g ∧ (∀ i, ‖r i‖ ≤ ‖J‖ * ε) ∧
      (∀ p : ↥K, ‖g p.val - val x p‖ ≤ 8 * ε) ∧
      ∀ᵐ p ∂μ, ∀ v : E, ‖fderiv ℝ g p v - dval x p v‖ ≤
        (4 * ε + ∑ i, ‖r i p‖) * ‖v‖ := by
  choose g r hg hr hv hd using fun i => scalar J hJ (x i) (hx i) ε hε
  let F := fun p : E => pack (fun i => g i p)
  have hF : ContDiff ℝ ∞ F :=
    ContDiff.sum (f := fun i p => g i p • unitQ i) fun i _ => (hg i).smul contDiff_const
  have hf (p v : E) : fderiv ℝ F p v = pack (fun i => fderiv ℝ (g i) p v) := by
    have h : HasFDerivAt F (∑ i, (fderiv ℝ (g i) p).smulRight (unitQ i)) p :=
      HasFDerivAt.fun_sum (A := fun i p => g i p • unitQ i)
        fun i _ => ((hg i).differentiable (by simp) p).hasFDerivAt.smul_const _
    rw [h.fderiv,_root_.sum_apply]
    rfl
  refine ⟨F,r,hF,hr,?_,?_⟩
  · intro p
    refine (pack_error (fun i => g i p.val) (fun i => (x i).1 p)
       (fun _ => 2 * ε) (fun i => hv i p)).trans ?_
    simp
    linarith
  · filter_upwards [Filter.eventually_all.mpr hd] with p hp
    intro v
    rw [hf]
    refine (pack_error _ (fun i => dir (x i).2 p v)
      (fun i => (ε + ‖r i p‖) * ‖v‖) (fun i => hp i v)).trans ?_
    rw [← Finset.sum_mul,Finset.sum_add_distrib]
    simp

private theorem field_bound (J : J6) (hJ : ∀ z ∈ closure Z, ⇑(J z) =ᵐ[μ] (fun p => z p 0))
    (w : W) (hw : ∀ i, w i ∈ closure Z) :
    ∀ᵐ p ∂μ, ∀ v : E, ‖field w p v‖ ≤ (∑ i, ‖J (w i) p‖) * ‖v‖ := by
  filter_upwards [Filter.eventually_all.mpr (fun i => hJ (w i) (hw i))] with p hp
  intro v
  unfold field
  rw [Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum ?_)
  intro i _
  rw [norm_smul,unit_norm,mul_one,dir,coordinate_pairing,hp i]
  exact norm_inner_le_norm _ _

private theorem small_residual (J : J6)
    (hJ : ∀ z ∈ closure Z, ⇑(J z) =ᵐ[μ] (fun p => z p 0))
    (A : E → E → ℍ) (C : ℝ) (hC : 0 ≤ C)
    (hA : ∀ p : ↥K, ∀ v : E, ‖A p.val v‖ ≤ C * ‖v‖)
    (x : G) (hx : ∀ i, x i ∈ closure S) (hu : ∀ p : ↥K, ‖val x p‖ = 1)
    (w : W) (hw : ∀ i, w i ∈ closure Z)
    (hf : ∀ᵐ p ∂μ, ∀ hp : p ∈ K, ∀ v : E,
      dval x p v = val x ⟨p,hp⟩ * A p v - field w p v * val x ⟨p,hp⟩)
    (η : ℝ) (hη : 0 < η) :
    ∃ (g : E → ℍ) (r : Fin 4 → Lp E 6 μ),
      ContDiff ℝ ∞ g ∧ (∀ i, ‖r i‖ ≤ ‖J‖ * η) ∧
      (∀ p : ↥K, ‖g p.val - val x p‖ ≤ η) ∧
      ∀ᵐ p ∂μ, ∀ v : E, ‖fderiv ℝ g p v - g p * A p v‖ ≤
        (η + (∑ i, ‖r i p‖) + ∑ i, ‖J (w i) p‖) * ‖v‖ := by
  let ε := η / (8 * (1+C))
  have hε : 0 < ε := by unfold ε; positivity
  have hCp : 0 < 1+C := by linarith
  have he : 8 * ε * (1+C) = η := by unfold ε; field_simp
  have hs : 8 * ε ≤ η := by nlinarith
  obtain ⟨g,r,hg,hr,hv,hd⟩ := four J hJ x hx ε hε
  refine ⟨g,r,hg,fun i => (hr i).trans (mul_le_mul_of_nonneg_left (by linarith)
    (norm_nonneg _)),fun p => (hv p).trans hs,?_⟩
  filter_upwards [hd,hf,field_bound J hJ w hw,ae_restrict_mem (μ := (volume : Measure E))
    (s := Metric.ball (0 : E) 1) Metric.isOpen_ball.measurableSet] with p hd' hf' hw' hp
  intro v
  let y : ↥K := ⟨p,Metric.ball_subset_closedBall hp⟩
  have hv' : ‖(g p - val x y) * A p v‖ ≤ (8*ε*C) * ‖v‖ := by
    rw [norm_mul,mul_assoc]
    exact mul_le_mul (hv y) (hA y v) (norm_nonneg _) (by positivity)
  have hw'' : ‖field w p v * val x y‖ ≤ (∑ i, ‖J (w i) p‖) * ‖v‖ := by
    rw [norm_mul,hu,mul_one]
    exact hw' v
  have hid : fderiv ℝ g p v - g p * A p v =
      (fderiv ℝ g p v - dval x p v) - (g p - val x y) * A p v - field w p v * val x y := by
    rw [hf' y.property,sub_mul]
    dsimp only [y]
    abel
  rw [hid]
  refine (norm_sub_le _ _).trans ((add_le_add
    ((norm_sub_le _ _).trans (add_le_add (hd' v) hv')) hw'').trans ?_)
  rw [← add_mul,← add_mul]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  linarith

local instance finite_ball : IsFiniteMeasure μ := by
  constructor
  rw [show μ = (volume : Measure E).restrict (Metric.ball (0 : E) 1) from rfl,
    Measure.restrict_apply_univ]
  exact measure_ball_lt_top

private abbrev vol6 := μ.real univ ^ ((6 : ℝ≥0∞).toReal⁻¹)

private theorem sum_control.{u₁} {I : Type u₁} [Fintype I] (m : I → E → ℝ)
    (hm : ∀ i, MemLp (m i) 6 μ) (B : ℝ) (hb : ∀ i, lpNorm (m i) 6 μ ≤ B) :
    MemLp (fun p => ∑ i, m i p) 6 μ ∧
    lpNorm (fun p => ∑ i, m i p) 6 μ ≤ (Fintype.card I : ℝ) * B := by
  have he : (fun p => ∑ i, m i p) = ∑ i, m i := by funext p; rw [Finset.sum_apply]
  refine ⟨memLp_finsetSum _ (fun i _ => hm i),?_⟩
  rw [he]
  refine (lpNorm_sum_le (fun i _ => hm i) (by norm_num)).trans ?_
  simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => hb i)

private theorem lp_rows.{u₁} {I : Type u₁} [Fintype I] (r : I → Lp E 6 μ)
    (B : ℝ) (hr : ∀ i, ‖r i‖ ≤ B) :
    MemLp (fun p => ∑ i, ‖r i p‖) 6 μ ∧
    lpNorm (fun p => ∑ i, ‖r i p‖) 6 μ ≤ (Fintype.card I : ℝ) * B :=
  sum_control (fun i p => ‖r i p‖) (fun i => (Lp.memLp (r i)).norm) B fun i => by
    rw [lpNorm_norm (Lp.memLp (r i)).aestronglyMeasurable]
    exact hr i

private theorem small_majorant (J : J6)
    (hJ : ∀ z ∈ closure Z, ⇑(J z) =ᵐ[μ] (fun p => z p 0))
    (A : E → E → ℍ) (C : ℝ) (hC : 0 ≤ C)
    (hA : ∀ p : ↥K, ∀ v : E, ‖A p.val v‖ ≤ C * ‖v‖)
    (x : G) (hx : ∀ i, x i ∈ closure S) (hu : ∀ p : ↥K, ‖val x p‖ = 1)
    (w : W) (hw : ∀ i, w i ∈ closure Z)
    (hf : ∀ᵐ p ∂μ, ∀ hp : p ∈ K, ∀ v : E,
      dval x p v = val x ⟨p,hp⟩ * A p v - field w p v * val x ⟨p,hp⟩)
    (η : ℝ) (hη : 0 < η) (c₀ : ℝ) (hw₀ : ‖w‖ ≤ c₀ * η) :
    ∃ (g : E → ℍ) (m : E → ℝ),
      ContDiff ℝ ∞ g ∧ (∀ p : ↥K, ‖g p.val - val x p‖ ≤ η) ∧
      MemLp m 6 μ ∧ lpNorm m 6 μ ≤ (vol6 + 4 * ‖J‖ + 3 * ‖J‖ * c₀) * η ∧
      ∀ᵐ p ∂μ, ∀ v : E, ‖fderiv ℝ g p v - g p * A p v‖ ≤ m p * ‖v‖ := by
  obtain ⟨g,r,hg,hr,hv,hd⟩ := small_residual J hJ A C hC hA x hx hu w hw hf η hη
  let m₀ : E → ℝ := fun _ => η
  let m₁ : E → ℝ := fun p => ∑ i, ‖r i p‖
  let m₂ : E → ℝ := fun p => ∑ i, ‖J (w i) p‖
  have h₀ : MemLp m₀ 6 μ := memLp_const _
  obtain ⟨h₁,b₁⟩ := lp_rows r _ hr
  obtain ⟨h₂,b₂⟩ := lp_rows (fun i => J (w i)) (‖J‖ * (c₀*η)) (fun i =>
    (J.le_opNorm _).trans (mul_le_mul_of_nonneg_left
      ((norm_le_pi_norm _ i).trans hw₀) (norm_nonneg _)))
  refine ⟨g,m₀+m₁+m₂,hg,hv,(h₀.add h₁).add h₂,?_,hd⟩
  have b₀ : lpNorm m₀ 6 μ = η * vol6 := by
    unfold m₀ vol6
    rw [lpNorm_const' (by norm_num) (by norm_num), Real.norm_of_nonneg hη.le]
  have b₃ := lpNorm_add_le (g := m₁) h₀ (by norm_num)
  have b₄ := lpNorm_add_le (g := m₂) (h₀.add (show MemLp m₁ 6 μ from h₁)) (by norm_num)
  change lpNorm m₁ 6 μ ≤ (Fintype.card (Fin 4) : ℝ) * (‖J‖ * η) at b₁
  change lpNorm m₂ 6 μ ≤ (Fintype.card (Fin 3) : ℝ) * (‖J‖ * (c₀*η)) at b₂
  norm_num at b₁ b₂
  linarith

theorem the_same_three_ball_jet_supplies_a_smooth_quaternion_approximation :
  let E₃ := EuclideanSpace ℝ (Fin 3)
  let e₃ := fun i : Fin 3 => EuclideanSpace.single i (1 : ℝ)
  let K₃ := Metric.closedBall (0 : E₃) 1
  let μ₃ := (volume : Measure E₃).restrict (Metric.ball (0 : E₃) 1)
  let V₃ := PiLp 2 (fun _ : Fin 4 => E₃)
  let H₃ := Lp V₃ 2 μ₃
  let X₃ := C(↥K₃, ℝ)
  letI : Fact (1 ≤ (6 : ℝ≥0∞)) := ⟨by norm_num⟩
  let J6₃ := H₃ →L[ℝ] Lp E₃ 6 μ₃
  let jet₃ := fun (b : E₃ → E₃) (p : E₃) =>
    (WithLp.toLp 2 (Fin.cases (motive := fun _ : Fin 4 => E₃)
      (b p) (fun i => fderiv ℝ b p (e₃ i))) : V₃)
  let Z₃ := {z : H₃ | ∃ b : E₃ → E₃, ContDiff ℝ 1 b ∧ (⇑z =ᵐ[μ₃] jet₃ b)}
  let grad₃ := fun (f : E₃ → ℝ) (p : E₃) =>
    (WithLp.toLp 2 (fun i : Fin 3 => fderiv ℝ f p (e₃ i)) : E₃)
  let S₃ := {q : X₃ × H₃ | ∃ f : E₃ → ℝ, ContDiff ℝ 2 f ∧
    (∀ x : ↥K₃, q.1 x = f x.val) ∧ (⇑q.2 =ᵐ[μ₃] jet₃ (grad₃ f))}
  let dir₃ := fun (z : H₃) (p v : E₃) => ∑ i : Fin 3, v i * z p 0 i
  let G₃ := Fin 4 → X₃ × H₃
  let W₃ := Fin 3 → H₃
  let unitQ₃ : Fin 4 → ℍ := ![⟨1,0,0,0⟩,⟨0,1,0,0⟩,⟨0,0,1,0⟩,⟨0,0,0,1⟩]
  let pack₃ := fun a : Fin 4 → ℝ => ∑ i, a i • unitQ₃ i
  let val₃ := fun (x : G₃) (p : ↥K₃) => pack₃ (fun i => (x i).1 p)
  let dval₃ := fun (x : G₃) (p v : E₃) => pack₃ (fun i => dir₃ (x i).2 p v)
  let field₃ := fun (w : W₃) (p v : E₃) => ∑ i, dir₃ (w i) p v • unitQ₃ i.succ
  let vol6₃ := μ₃.real univ ^ ((6 : ℝ≥0∞).toReal⁻¹)
  ∃ J : J6₃, (∀ z ∈ closure Z₃, ⇑(J z) =ᵐ[μ₃] (fun p => z p 0)) ∧
    ∀ (A : E₃ → E₃ → ℍ) (C : ℝ) (_hC : 0 ≤ C)
    (_hA : ∀ p : ↥K₃, ∀ v : E₃, ‖A p.val v‖ ≤ C * ‖v‖)
    (x : G₃) (_hx : ∀ i, x i ∈ closure S₃) (_hu : ∀ p : ↥K₃, ‖val₃ x p‖ = 1)
    (w : W₃) (_hw : ∀ i, w i ∈ closure Z₃)
    (_hf : ∀ᵐ p ∂μ₃, ∀ hp : p ∈ K₃, ∀ v : E₃,
      dval₃ x p v = val₃ x ⟨p,hp⟩ * A p v - field₃ w p v * val₃ x ⟨p,hp⟩)
    (η : ℝ) (_hη : 0 < η) (c₀ : ℝ) (_hw₀ : ‖w‖ ≤ c₀ * η),
    ∃ (g : E₃ → ℍ) (m : E₃ → ℝ),
      ContDiff ℝ ∞ g ∧ (∀ p : ↥K₃, ‖g p.val - val₃ x p‖ ≤ η) ∧
      MemLp m 6 μ₃ ∧ lpNorm m 6 μ₃ ≤ (vol6₃ + 4 * ‖J‖ + 3 * ‖J‖ * c₀) * η ∧
      ∀ᵐ p ∂μ₃, ∀ v : E₃, ‖fderiv ℝ g p v - g p * A p v‖ ≤ m p * ‖v‖ := by
  obtain ⟨J, hJ⟩ := six
  exact ⟨J, hJ, small_majorant J hJ⟩

private theorem checkedExpected :
  let E₃ := EuclideanSpace ℝ (Fin 3)
  let e₃ := fun i : Fin 3 => EuclideanSpace.single i (1 : ℝ)
  let K₃ := Metric.closedBall (0 : E₃) 1
  let μ₃ := (volume : Measure E₃).restrict (Metric.ball (0 : E₃) 1)
  let V₃ := PiLp 2 (fun _ : Fin 4 => E₃)
  let H₃ := Lp V₃ 2 μ₃
  let X₃ := C(↥K₃, ℝ)
  letI : Fact (1 ≤ (6 : ℝ≥0∞)) := ⟨by norm_num⟩
  let J6₃ := H₃ →L[ℝ] Lp E₃ 6 μ₃
  let jet₃ := fun (b : E₃ → E₃) (p : E₃) =>
    (WithLp.toLp 2 (Fin.cases (motive := fun _ : Fin 4 => E₃)
      (b p) (fun i => fderiv ℝ b p (e₃ i))) : V₃)
  let Z₃ := {z : H₃ | ∃ b : E₃ → E₃, ContDiff ℝ 1 b ∧ (⇑z =ᵐ[μ₃] jet₃ b)}
  let grad₃ := fun (f : E₃ → ℝ) (p : E₃) =>
    (WithLp.toLp 2 (fun i : Fin 3 => fderiv ℝ f p (e₃ i)) : E₃)
  let S₃ := {q : X₃ × H₃ | ∃ f : E₃ → ℝ, ContDiff ℝ 2 f ∧
    (∀ x : ↥K₃, q.1 x = f x.val) ∧ (⇑q.2 =ᵐ[μ₃] jet₃ (grad₃ f))}
  let dir₃ := fun (z : H₃) (p v : E₃) => ∑ i : Fin 3, v i * z p 0 i
  let G₃ := Fin 4 → X₃ × H₃
  let W₃ := Fin 3 → H₃
  let unitQ₃ : Fin 4 → ℍ := ![⟨1,0,0,0⟩,⟨0,1,0,0⟩,⟨0,0,1,0⟩,⟨0,0,0,1⟩]
  let pack₃ := fun a : Fin 4 → ℝ => ∑ i, a i • unitQ₃ i
  let val₃ := fun (x : G₃) (p : ↥K₃) => pack₃ (fun i => (x i).1 p)
  let dval₃ := fun (x : G₃) (p v : E₃) => pack₃ (fun i => dir₃ (x i).2 p v)
  let field₃ := fun (w : W₃) (p v : E₃) => ∑ i, dir₃ (w i) p v • unitQ₃ i.succ
  let vol6₃ := μ₃.real univ ^ ((6 : ℝ≥0∞).toReal⁻¹)
  ∃ J : J6₃, (∀ z ∈ closure Z₃, ⇑(J z) =ᵐ[μ₃] (fun p => z p 0)) ∧
    ∀ (A : E₃ → E₃ → ℍ) (C : ℝ) (_hC : 0 ≤ C)
    (_hA : ∀ p : ↥K₃, ∀ v : E₃, ‖A p.val v‖ ≤ C * ‖v‖)
    (x : G₃) (_hx : ∀ i, x i ∈ closure S₃) (_hu : ∀ p : ↥K₃, ‖val₃ x p‖ = 1)
    (w : W₃) (_hw : ∀ i, w i ∈ closure Z₃)
    (_hf : ∀ᵐ p ∂μ₃, ∀ hp : p ∈ K₃, ∀ v : E₃,
      dval₃ x p v = val₃ x ⟨p,hp⟩ * A p v - field₃ w p v * val₃ x ⟨p,hp⟩)
    (η : ℝ) (_hη : 0 < η) (c₀ : ℝ) (_hw₀ : ‖w‖ ≤ c₀ * η),
    ∃ (g : E₃ → ℍ) (m : E₃ → ℝ),
      ContDiff ℝ ∞ g ∧ (∀ p : ↥K₃, ‖g p.val - val₃ x p‖ ≤ η) ∧
      MemLp m 6 μ₃ ∧ lpNorm m 6 μ₃ ≤ (vol6₃ + 4 * ‖J‖ + 3 * ‖J‖ * c₀) * η ∧
      ∀ᵐ p ∂μ₃, ∀ v : E₃, ‖fderiv ℝ g p v - g p * A p v‖ ≤ m p * ‖v‖ := the_same_three_ball_jet_supplies_a_smooth_quaternion_approximation

end KnotHolonomy.ProofExecution20261113.OriginalTheSameThreeBallJetSuppliesASmoothQuaternionApproximation
