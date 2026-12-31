import KnotHolonomy.ProofExecution20261113.OriginalSmoothRadialCutoffsLoseNoPhysicalEnergyOnTheCodimensionTwoAxis
import KnotHolonomy.ProofExecution20261113.OriginalCoulombOverlapHasItsActualRelativeGauge
import KnotHolonomy.ProofExecution20261113.OriginalEndFlatScalarCurlDivControlsItsActualFirstJet

noncomputable section
open Set Function MeasureTheory Filter NormedSpace
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise ENNReal
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development
open BoundaryTransport GaugeGeometry ManifoldConnections
attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology
open KnotHolonomy.ProofExecution20261113.OriginalSmoothRadialCutoffsLoseNoPhysicalEnergyOnTheCodimensionTwoAxis
open private mulBoundConst mulBoundConst_pos norm_matrix_mul_le from
  KnotHolonomy.ProofExecution20261113.OriginalCoulombOverlapHasItsActualRelativeGauge
open private toLp_sq_norm_integral from
  KnotHolonomy.ProofExecution20261113.OriginalEndFlatScalarCurlDivControlsItsActualFirstJet
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 90000
set_option maxHeartbeats 180000000
set_option synthInstance.maxHeartbeats 5000000
set_option synthInstance.maxSize 8100

namespace KnotHolonomy.ProofExecution20261113.OriginalThePuncturedCutCostsOnlyOneSmallError

section

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]

private theorem bounded_to_zero (p : ℝ≥0∞) (hp : p ≠ 0) (ht : p ≠ ⊤)
    (f : ℕ → Ω → ℝ) (hm : ∀ n, Measurable (f n))
    (hb : ∀ n x, 0 ≤ f n x ∧ f n x ≤ 1)
    (hf : ∀ᵐ x ∂μ, Tendsto (fun n => f n x) atTop (𝓝 0)) :
    (∀ n, MemLp (f n) p μ) ∧ Tendsto (fun n => lpNorm (f n) p μ) atTop (𝓝 0) := by
  have hs n : AEStronglyMeasurable (f n) μ := (hm n).aestronglyMeasurable
  have h₁ n x : ‖f n x‖ ≤ 1 := by rw [Real.norm_of_nonneg (hb n x).1]; exact (hb n x).2
  refine ⟨fun n => MemLp.of_bound (hs n) 1 (Eventually.of_forall (h₁ n)),?_⟩
  have hr : 0 < p.toReal := ENNReal.toReal_pos hp ht
  let g := fun n x => ‖f n x‖ ^ p.toReal
  have hgm (n) : AEStronglyMeasurable (g n) μ := by
    exact ((hm n).norm.pow_const _).aestronglyMeasurable
  have hgb (n) : ∀ᵐ x ∂μ, ‖g n x‖ ≤ (1 : ℝ) := by
    refine Eventually.of_forall fun x => ?_
    unfold g
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    exact Real.rpow_le_one (norm_nonneg _) (h₁ n x) hr.le
  have hgt : ∀ᵐ x ∂μ, Tendsto (fun n => g n x) atTop (𝓝 0) := by
    filter_upwards [hf] with x hx
    simpa only [norm_zero,Real.zero_rpow hr.ne'] using hx.norm.rpow_const (Or.inr hr.le)
  have hi : Tendsto (fun n => ∫ x, g n x ∂μ) atTop (𝓝 0) := by
    simpa only [integral_zero] using
      tendsto_integral_of_dominated_convergence (μ := μ) (F := g) (f := fun _ => (0 : ℝ))
        (fun _ => (1 : ℝ)) hgm (integrable_const _) hgb hgt
  have hi' := hi.rpow_const (Or.inr (inv_pos.mpr hr).le)
  rw [Real.zero_rpow (inv_pos.mpr hr).ne'] at hi'
  refine hi'.congr' (Eventually.of_forall fun n => ?_)
  exact (lpNorm_eq_integral_norm_rpow_toReal hp ht (hs n)).symm

omit [IsFiniteMeasure μ] in
private theorem scale_zero {p : ℝ≥0∞} (a : ℝ) (F : ℕ → Ω → ℝ)
    (h : Tendsto (fun n => lpNorm (F n) p μ) atTop (𝓝 0)) :
    Tendsto (fun n => lpNorm (a • F n) p μ) atTop (𝓝 0) := by
  simp_rw [lpNorm_const_smul]
  simpa only [mul_zero] using (tendsto_const_nhds (x := (‖a‖₊ : ℝ))).mul h

private theorem choose_cut (r : Ω → ℝ) (hr : Measurable r) (hr₀ : ∀ᵐ x ∂μ, 0 < r x)
    (C : ℝ) (hC : 0 ≤ C)
    (hvol : ∀ k : ℕ, μ {p | r p ≤ ((2:ℝ)^k)⁻¹} ≤
      ENNReal.ofReal (C * (((2:ℝ)^k)⁻¹)^2))
    (a b c η : ℝ) (hη : 0 < η) :
    ∃ f : ℝ → ℝ, ContDiff ℝ ∞ f ∧ (∀ t, 0 ≤ f t ∧ f t ≤ 1) ∧
      (∃ s : ℝ, 0 < s ∧ ∀ t ≤ s, f t = 0) ∧
      let e := fun p => a * |deriv f (r p)| + b * (1 - f (r p))
      let m := fun p => c * (1 - f (r p))
      MemLp e 2 μ ∧ lpNorm e 2 μ ≤ η ∧ MemLp m 6 μ ∧ lpNorm m 6 μ ≤ η := by
  obtain ⟨χ,hχ,hχt,hd,hdt⟩ :=
    one_smooth_sequence_of_radial_cutoffs_has_vanishing_l_two_derivative_for_the_actual_quadratic_tube_bound
      Ω μ r C hr hr₀ hC hvol
  let z := fun n p => 1 - χ n (r p)
  have hm (n) : Measurable (z n) :=
    measurable_const.sub ((hχ n).1.continuous.measurable.comp hr)
  have hb (n p) : 0 ≤ z n p ∧ z n p ≤ 1 := by
    obtain ⟨h0,h1⟩ := (hχ n).2.1 (r p)
    unfold z
    exact ⟨sub_nonneg.mpr h1,sub_le_self _ h0⟩
  have ht : ∀ᵐ p ∂μ, Tendsto (fun n => z n p) atTop (𝓝 0) := by
    filter_upwards [hr₀] with p hp
    simpa only [sub_self] using (tendsto_const_nhds (x := (1 : ℝ))).sub (hχt _ hp)
  obtain ⟨m2,t2⟩ := bounded_to_zero 2 (by norm_num) (by norm_num) z hm hb ht
  obtain ⟨m6,t6⟩ := bounded_to_zero 6 (by norm_num) (by norm_num) z hm hb ht
  let d := fun n p => |deriv (χ n) (r p)|
  have md (n) : MemLp (d n) 2 μ := (hd n).norm
  have td : Tendsto (fun n => lpNorm (d n) 2 μ) atTop (𝓝 0) := by
    have ht₀ := (ENNReal.tendsto_toReal (show (0 : ℝ≥0∞) ≠ ⊤ by simp)).comp hdt
    rw [ENNReal.toReal_zero] at ht₀
    refine ht₀.congr' (Eventually.of_forall fun n => ?_)
    exact (lpNorm_fun_abs (hd n).aestronglyMeasurable 2).symm
  have hs : Tendsto (fun n => lpNorm (a • d n) 2 μ + lpNorm (b • z n) 2 μ)
      atTop (𝓝 0) := by simpa using (scale_zero a d td).add (scale_zero b z t2)
  obtain ⟨n,hn,hc⟩ := ((hs.eventually (Iio_mem_nhds hη)).and
    ((scale_zero c z t6).eventually (Iio_mem_nhds hη))).exists
  refine ⟨χ n,(hχ n).1,(hχ n).2.1,(hχ n).2.2.1,?_⟩
  exact ⟨((md n).const_smul a).add ((m2 n).const_smul b),
    (lpNorm_add_le (g := b • z n) ((md n).const_smul a)
      (by norm_num : 1 ≤ (2 : ℝ≥0∞))).trans (le_of_lt hn),
    (m6 n).const_smul c,le_of_lt hc⟩

end

private abbrev E := EuclideanSpace ℝ (Fin 3)
private abbrev e (i : Fin 3) : E := EuclideanSpace.single i (1 : ℝ)
private abbrev AM := E → E →L[ℝ] Matrix2
private abbrev U := Metric.ball (0 : E) 1
private abbrev μ := (volume : Measure E).restrict U
local instance finite : IsFiniteMeasure μ := by
  exact ⟨by simpa only [μ,Measure.restrict_apply_univ] using
    (measure_ball_lt_top (μ := (volume : Measure E)) (x := 0) (r := 1))⟩

private def size (A : AM) (x : E) : ℝ :=
  ‖fun i j : Fin 3 => matrixFormCurvature A x (e i) (e j)‖

private theorem curvature_formula (A : AM) (t : E → ℝ) (x u v : E)
    (ht : DifferentiableAt ℝ t x) (hA : DifferentiableAt ℝ A x) :
    matrixFormCurvature (fun z => t z • A z) x u v =
    t x • matrixFormCurvature A x u v +
      (fderiv ℝ t x u • A x v - fderiv ℝ t x v • A x u) +
      (t x * t x - t x) • (A x u * A x v - A x v * A x u) := by
  unfold matrixFormCurvature
  rw [fderiv_fun_smul ht hA]
  simp only [_root_.add_apply,ContinuousLinearMap.smulRight_apply,
    _root_.smul_apply,smul_mul_assoc,mul_smul_comm,smul_smul,sub_smul,
    smul_add,smul_sub]
  abel

private theorem curvature_bound (A : AM) (t : E → ℝ) (x : E)
    (ht : DifferentiableAt ℝ t x) (hA : DifferentiableAt ℝ A x)
    (hn : 0 ≤ t x) (hle : t x ≤ 1)
    (R M : ℝ) (hR : ‖A x‖ ≤ R) (hM : ‖fderiv ℝ t x‖ ≤ M) :
    size (fun z => t z • A z) x ≤ size A x +
      (2 * R * M + (2 * mulBoundConst * R * R) * (1 - t x)) := by
  have hR₀ := (norm_nonneg _).trans hR
  have hM₀ := (norm_nonneg _).trans hM
  have ht₀ := sub_nonneg.mpr hle
  have hK := mulBoundConst_pos
  have hnorm (i) : ‖e i‖ = 1 := by simp [e]
  have ha (i) : ‖A x (e i)‖ ≤ R := ((A x).le_opNorm _).trans (by rwa [hnorm,mul_one])
  have hd (i) : ‖fderiv ℝ t x (e i)‖ ≤ M :=
    ((fderiv ℝ t x).le_opNorm _).trans (by rwa [hnorm,mul_one])
  have hb (i j) : ‖A x (e i) * A x (e j)‖ ≤ mulBoundConst * R * R :=
    (norm_matrix_mul_le ..).trans (mul_le_mul (mul_le_mul_of_nonneg_left (ha i) hK.le)
      (ha j) (norm_nonneg _) (by positivity))
  have hu : ‖t x * t x - t x‖ ≤ 1 - t x := by
    rw [show t x * t x - t x = -(t x * (1-t x)) by ring,norm_neg,
      Real.norm_of_nonneg (mul_nonneg hn ht₀)]
    exact mul_le_of_le_one_left ht₀ hle
  have hs : 0 ≤ size A x := norm_nonneg _
  unfold size at hs ⊢
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i =>
    (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun j => ?_
  have hf : ‖matrixFormCurvature A x (e i) (e j)‖ ≤ size A x :=
    (norm_le_pi_norm (fun j => matrixFormCurvature A x (e i) (e j)) j).trans
      (norm_le_pi_norm (fun i j => matrixFormCurvature A x (e i) (e j)) i)
  have hf' : ‖t x • matrixFormCurvature A x (e i) (e j)‖ ≤ size A x := by
    rw [norm_smul,Real.norm_of_nonneg hn]
    exact (mul_le_of_le_one_left (norm_nonneg _) hle).trans hf
  have hg (i j) : ‖fderiv ℝ t x (e i) • A x (e j)‖ ≤ M * R := by
    rw [norm_smul]
    exact mul_le_mul (hd i) (ha j) (norm_nonneg _) hM₀
  rw [curvature_formula A t x _ _ ht hA]
  refine (norm_add_le _ _).trans ?_
  refine (add_le_add (norm_add_le _ _) le_rfl).trans ?_
  rw [norm_smul (t x * t x - t x)]
  have hcomm := (norm_sub_le _ _).trans (add_le_add (hb i j) (hb j i))
  have herr := (norm_sub_le _ _).trans (add_le_add (hg i j) (hg j i))
  have hmul := mul_le_mul hu hcomm (norm_nonneg _) ht₀
  exact (add_le_add (add_le_add hf' herr) hmul).trans_eq (by unfold size; ring)

private theorem scaled_bound (A : AM) (r : E → ℝ) (f : ℝ → ℝ) (x : E)
    (hA : DifferentiableAt ℝ A x) (hr : DifferentiableAt ℝ r x)
    (hf : ContDiff ℝ ∞ f) (h01 : ∀ s, 0 ≤ f s ∧ f s ≤ 1)
    (R L : ℝ) (hR : ‖A x‖ ≤ R) (hL : ‖fderiv ℝ r x‖ ≤ L) :
    size (fun z => f (r z) • A z) x ≤ size A x +
      (2 * R * L * |deriv f (r x)| + (2 * mulBoundConst * R * R) * (1 - f (r x))) := by
  have hd := ((hf.differentiable (by simp) (r x)).hasDerivAt.comp_hasFDerivAt x
    hr.hasFDerivAt)
  have hb : ‖fderiv ℝ (f ∘ r) x‖ ≤ |deriv f (r x)| * L := by
    rw [hd.fderiv,norm_smul,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left hL (abs_nonneg _)
  refine (curvature_bound A (f ∘ r) x hd.differentiableAt hA (h01 _).1 (h01 _).2
    R _ hR hb).trans_eq ?_
  dsimp only [comp_apply]
  ring

private theorem integral_of_le (g m : E → ℝ) (hm : MemLp m 2 μ)
    (hg : ∀ᵐ x ∂μ, 0 ≤ g x ∧ g x ≤ m x) :
    (∫ x, (g x)^2 ∂μ) ≤ (lpNorm m 2 μ)^2 := by
  have he : lpNorm m 2 μ = ‖hm.toLp m‖ := (Lp.norm_toLp _ _).symm
  rw [he,toLp_sq_norm_integral hm]
  refine integral_mono_of_nonneg (Eventually.of_forall fun x => sq_nonneg _)
    hm.norm.integrable_sq ?_
  filter_upwards [hg] with x hx
  exact pow_le_pow_left₀ hx.1 (hx.2.trans (le_abs_self _)) 2

private theorem small_cut (r : E → ℝ) (hr : Continuous r) (hr₀ : ∀ᵐ x ∂μ, 0 < r x)
    (L : ℝ) (hrd : ∀ x ∈ U, 0 < r x →
      DifferentiableAt ℝ r x ∧ ‖fderiv ℝ r x‖ ≤ L)
    (C : ℝ) (hC : 0 ≤ C)
    (hvol : ∀ k : ℕ, μ {p | r p ≤ ((2:ℝ)^k)⁻¹} ≤
      ENNReal.ofReal (C * (((2:ℝ)^k)⁻¹)^2))
    (A : AM) (R : ℝ) (hA : ∀ x ∈ U, 0 < r x → DifferentiableAt ℝ A x ∧ ‖A x‖ ≤ R)
    (q : E → ℝ) (hq : MemLp q 2 μ) (hqa : ∀ᵐ x ∂μ, size A x ≤ q x)
    {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] (ψ : Matrix2 →L[ℝ] Y) (η : ℝ) (hη : 0 < η) :
    ∃ (f : ℝ → ℝ) (m : E → ℝ),
      ContDiff ℝ ∞ f ∧ (∃ s : ℝ, 0 < s ∧ ∀ t ≤ s, f t = 0) ∧
      (∫ x, size (fun z => f (r z) • A z) x ^ 2 ∂μ) ≤ (lpNorm q 2 μ + η)^2 ∧
      MemLp m 6 μ ∧ lpNorm m 6 μ ≤ η ∧
      ∀ᵐ x ∂μ, ∀ v : E, ‖ψ (f (r x) • A x v) - ψ (A x v)‖ ≤ m x * ‖v‖ := by
  obtain ⟨f,hf,h01,hcut,herr⟩ := choose_cut r hr.measurable hr₀ C hC hvol
    (2 * R * L) (2 * mulBoundConst * R * R) (‖ψ‖ * R) η hη
  let e₂ := fun x => 2 * R * L * |deriv f (r x)| + (2*mulBoundConst*R*R) * (1 - f (r x))
  let e₆ := fun x => ‖ψ‖ * R * (1 - f (r x))
  change MemLp e₂ 2 μ ∧ lpNorm e₂ 2 μ ≤ η ∧ MemLp e₆ 6 μ ∧ lpNorm e₆ 6 μ ≤ η at herr
  have hU := ae_restrict_mem (μ := (volume : Measure E)) (s := U) Metric.isOpen_ball.measurableSet
  refine ⟨f,e₆,hf,hcut,?_,herr.2.2.1,herr.2.2.2,?_⟩
  · have hdom : ∀ᵐ x ∂μ, 0 ≤ size (fun z => f (r z) • A z) x ∧
        size (fun z => f (r z) • A z) x ≤ (q + e₂) x := by
      filter_upwards [hU,hr₀,hqa] with x hx hx' hqx
      obtain ⟨hax,hR⟩ := hA x hx hx'
      obtain ⟨hrx,hL⟩ := hrd x hx hx'
      exact ⟨norm_nonneg _,(scaled_bound A r f x hax hrx hf h01 R L hR hL).trans
        (add_le_add hqx le_rfl)⟩
    refine (integral_of_le _ _ (hq.add herr.1) hdom).trans ?_
    exact pow_le_pow_left₀ lpNorm_nonneg
      ((lpNorm_add_le (g := e₂) hq (by norm_num)).trans (add_le_add le_rfl herr.2.1)) _
  · filter_upwards [hU,hr₀] with x hx hx'
    intro v
    have hh := (hA x hx hx').2
    have ht := sub_nonneg.mpr (h01 (r x)).2
    rw [map_smul,norm_sub_rev]
    have he : ψ (A x v) - f (r x) • ψ (A x v) =
        (1-f (r x)) • ψ (A x v) := by simp [sub_smul]
    rw [he,norm_smul,Real.norm_of_nonneg ht]
    have hh' := (A x).le_opNorm v
    refine (mul_le_mul_of_nonneg_left ((ψ.le_opNorm _).trans
      (mul_le_mul_of_nonneg_left (hh'.trans (mul_le_mul_of_nonneg_right hh (norm_nonneg _)))
        (norm_nonneg _))) ht).trans_eq ?_
    unfold e₆
    ring

private structure Radius (r : E → ℝ) : Prop where
  cont : Continuous r
  ae : ∀ᵐ x ∂μ, 0 < r x
  sm : ∀ x, 0 < r x → ContDiffAt ℝ 1 r x
  slope : ∃ L : ℝ, ∀ x ∈ U, 0 < r x → ‖fderiv ℝ r x‖ ≤ L
  tube : ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℕ, μ {p | r p ≤ ((2:ℝ)^k)⁻¹} ≤
    ENNReal.ofReal (C * (((2:ℝ)^k)⁻¹)^2)

private theorem grid (N : ℕ) (hN : 0 < N) (t : ℝ) (ht : |t| < 1) :
    ∃ i ∈ Finset.range (2*N), |t - ((i : ℝ) * (N : ℝ)⁻¹ - 1)| < (N : ℝ)⁻¹ := by
  have hn : 0 < (N : ℝ) := by exact_mod_cast hN
  obtain ⟨ht₁,ht₂⟩ := abs_lt.mp ht
  let i := ⌊(t+1) * (N : ℝ)⌋₊
  have h₁ : (i : ℝ) ≤ (t+1) * (N : ℝ) :=
    Nat.floor_le (mul_nonneg (by linarith) hn.le)
  have h₂ : (t+1) * (N : ℝ) < (i : ℝ) + 1 := Nat.lt_floor_add_one _
  have hi : i < 2*N := by
    have h := h₁.trans_lt (mul_lt_mul_of_pos_right (show t+1 < 2 by linarith) hn)
    exact_mod_cast h
  have h₁' := mul_le_mul_of_nonneg_right h₁ (inv_pos.mpr hn).le
  have h₂' := mul_lt_mul_of_pos_right h₂ (inv_pos.mpr hn)
  rw [mul_assoc,mul_inv_cancel₀ hn.ne',mul_one] at h₁' h₂'
  rw [add_mul,one_mul] at h₂'
  refine ⟨i,Finset.mem_range.mpr hi,?_⟩
  rw [abs_of_nonneg (by linarith : 0 ≤ t - ((i : ℝ) * (N : ℝ)⁻¹ - 1))]
  linarith

private theorem tube (r : E → ℝ) (hr : Continuous r)
    (u : E) (hu : ‖u‖ ≤ 1)
    (h : ∀ x ∈ U, ∃ t : ℝ, |t| < 1 ∧ ‖x - t • u‖ ≤ r x) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℕ, μ {p | r p ≤ ((2:ℝ)^k)⁻¹} ≤
      ENNReal.ofReal (C * (((2:ℝ)^k)⁻¹)^2) := by
  let V := (volume : Measure E) U
  have hV : V ≠ ⊤ := measure_ball_lt_top.ne
  refine ⟨54 * V.toReal,by positivity,?_⟩
  intro k
  let N : ℕ := 2^k
  have hN : 0 < N := by unfold N; positivity
  have hNr : 0 < (N : ℝ) := by exact_mod_cast hN
  let s := (N : ℝ)⁻¹
  have hs : 0 < s := inv_pos.mpr hNr
  have hsk : ((2:ℝ)^k)⁻¹ = s := by simp [s,N]
  rw [hsk]
  let c := fun i : ℕ => ((i : ℝ) * s - 1) • u
  let J := Finset.range (2*N)
  let A := fun i => Metric.ball (c i) (3*s)
  have hcover : {x | r x ≤ s} ∩ U ⊆ ⋃ i ∈ J, A i := by
    intro x hx
    obtain ⟨t,ht,hxt⟩ := h x hx.2
    obtain ⟨i,hi,hit⟩ := grid N hN t ht
    refine mem_iUnion.mpr ⟨i,mem_iUnion.mpr ⟨hi,?_⟩⟩
    have htc : ‖t • u - c i‖ < s := by
      dsimp only [c]
      rw [← sub_smul,norm_smul,Real.norm_eq_abs]
      exact (mul_le_of_le_one_right (abs_nonneg _) hu).trans_lt hit
    apply Metric.mem_ball.mpr
    rw [dist_eq_norm]
    refine (norm_sub_le_norm_sub_add_norm_sub _ (t • u) _).trans_lt ?_
    have hx' : r x ≤ s := hx.1
    linarith
  have hA (i : ℕ) : (volume : Measure E) (A i) =
      ENNReal.ofReal ((3*s)^3 * V.toReal) := by
    have dim : Module.finrank ℝ E = 3 := by simp [E]
    dsimp only [A]
    rw [Measure.addHaar_ball_of_pos _ _ (by positivity),dim,ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_toReal hV]
  unfold μ
  rw [Measure.restrict_apply (measurableSet_le hr.measurable measurable_const)]
  calc
    _ ≤ (volume : Measure E) (⋃ i ∈ J, A i) := measure_mono hcover
    _ ≤ ∑ i ∈ J, (volume : Measure E) (A i) := measure_biUnion_finset_le _ _
    _ = ENNReal.ofReal (∑ _i ∈ J, ((3*s)^3 * V.toReal)) := by
      have hnn : ∀ _i ∈ J, 0 ≤ (3*s)^3 * V.toReal := by intros; positivity
      rw [ENNReal.ofReal_sum_of_nonneg hnn]
      simp only [hA]
    _ = _ := by
      congr 1
      rw [Finset.sum_const,nsmul_eq_mul]
      simp only [J,Finset.card_range,Nat.cast_mul,Nat.cast_ofNat,s]
      field_simp
      ring

private theorem positive {r : E → ℝ} {C : ℝ}
    (hb : ∀ k : ℕ, μ {p | r p ≤ ((2:ℝ)^k)⁻¹} ≤
      ENNReal.ofReal (C * (((2:ℝ)^k)⁻¹)^2)) : ∀ᵐ x ∂μ, 0 < r x := by
  have ht : Tendsto (fun k : ℕ => ((2:ℝ)^k)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))
  have hs : Tendsto (fun k : ℕ => ENNReal.ofReal (C * (((2:ℝ)^k)⁻¹)^2))
      atTop (𝓝 0) := by
    have hlim := (ENNReal.continuous_ofReal.tendsto _).comp ((ht.pow 2).const_mul C)
    rw [zero_pow (by norm_num : (2 : ℕ) ≠ 0), mul_zero, ENNReal.ofReal_zero] at hlim
    exact hlim
  rw [ae_iff]
  refine le_antisymm (ge_of_tendsto hs (Eventually.of_forall fun k => ?_)) bot_le
  refine (measure_mono ?_).trans (hb k)
  intro x hx
  exact (le_of_not_gt (show ¬ 0 < r x from hx)).trans (by positivity)

private theorem normal (L : E →L[ℝ] ℂ) (u : E) (hu : ‖u‖ ≤ 1)
    (h : ∀ x ∈ U, ∃ t : ℝ, |t| < 1 ∧ ‖x - t • u‖ ≤ ‖L x‖) :
    Radius (fun x => ‖L x‖) := by
  obtain ⟨C,hC,hb⟩ := tube _ L.continuous.norm u hu h
  have hl : LipschitzWith (1 * ‖L‖₊) (fun x => ‖L x‖) :=
    lipschitzWith_one_norm.comp L.lipschitzWith
  refine ⟨L.continuous.norm,positive hb,?_,⟨↑(1 * ‖L‖₊),fun _ _ _ => norm_fderiv_le_of_lipschitz ℝ hl⟩,
    C,hC,hb⟩
  intro x hx
  exact L.contDiff.contDiffAt.norm ℝ (norm_pos_iff.mp hx)

private theorem ordinary : Radius (fun _ => (1 : ℝ)) := by
  refine ⟨continuous_const,Eventually.of_forall fun _ => zero_lt_one,
    fun _ _ => contDiffAt_const,⟨0,?_⟩,?_⟩
  · intro x _ _
    simp
  · refine tube _ continuous_const 0 (by simp) ?_
    intro x hx
    rw [Metric.mem_ball,dist_zero_right] at hx
    exact ⟨0,by simp,by simpa using hx.le⟩

theorem actual_cut :
    let V := EuclideanSpace ℝ (Fin 3)
    let basis₁ : Fin 3 → V := fun i => EuclideanSpace.single i (1 : ℝ)
    let Forms := V → V →L[ℝ] Matrix2
    let ball₁ := Metric.ball (0 : V) 1
    let vol₁ := (volume : Measure V).restrict ball₁
    let curv := fun (A : Forms) (x : V) =>
      ‖fun i j : Fin 3 => matrixFormCurvature A x (basis₁ i) (basis₁ j)‖
    let radial := fun r : V → ℝ =>
      Continuous r ∧ (∀ᵐ x ∂vol₁, 0 < r x) ∧
      (∀ x, 0 < r x → ContDiffAt ℝ 1 r x) ∧
      (∃ L : ℝ, ∀ x ∈ ball₁, 0 < r x → ‖fderiv ℝ r x‖ ≤ L) ∧
      (∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℕ, vol₁ {p | r p ≤ ((2:ℝ)^k)⁻¹} ≤
        ENNReal.ofReal (C * (((2:ℝ)^k)⁻¹)^2))
    (∀ (r : V → ℝ), Continuous r → (∀ᵐ x ∂vol₁, 0 < r x) →
      ∀ L : ℝ, (∀ x ∈ ball₁, 0 < r x →
        DifferentiableAt ℝ r x ∧ ‖fderiv ℝ r x‖ ≤ L) →
      ∀ C : ℝ, 0 ≤ C →
      (∀ k : ℕ, vol₁ {p | r p ≤ ((2:ℝ)^k)⁻¹} ≤
        ENNReal.ofReal (C * (((2:ℝ)^k)⁻¹)^2)) →
      ∀ (A : Forms) (R : ℝ), (∀ x ∈ ball₁, 0 < r x → DifferentiableAt ℝ A x ∧ ‖A x‖ ≤ R) →
      ∀ (q : V → ℝ), MemLp q 2 vol₁ → (∀ᵐ x ∂vol₁, curv A x ≤ q x) →
      ∀ {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] (ψ : Matrix2 →L[ℝ] Y) (η : ℝ), 0 < η →
    ∃ (f : ℝ → ℝ) (m : V → ℝ),
      ContDiff ℝ ∞ f ∧ (∃ s : ℝ, 0 < s ∧ ∀ t ≤ s, f t = 0) ∧
      (∫ x, curv (fun z => f (r z) • A z) x ^ 2 ∂vol₁) ≤ (lpNorm q 2 vol₁ + η)^2 ∧
      MemLp m 6 vol₁ ∧ lpNorm m 6 vol₁ ≤ η ∧
      ∀ᵐ x ∂vol₁, ∀ v : V, ‖ψ (f (r x) • A x v) - ψ (A x v)‖ ≤ m x * ‖v‖) ∧
    (∀ (L : V →L[ℝ] ℂ) (u : V), ‖u‖ ≤ 1 →
      (∀ x ∈ ball₁, ∃ t : ℝ, |t| < 1 ∧ ‖x - t • u‖ ≤ ‖L x‖) →
      radial (fun x => ‖L x‖)) ∧
    radial (fun _ => 1) := by
  dsimp only
  refine ⟨small_cut, ?_, ?_⟩
  · intro L u hu h
    have H := normal L u hu h
    exact ⟨H.cont, H.ae, H.sm, H.slope, H.tube⟩
  · exact ⟨ordinary.cont, ordinary.ae, ordinary.sm, ordinary.slope, ordinary.tube⟩

private theorem checkedExpected :
  let V := EuclideanSpace ℝ (Fin 3)
    let basis₁ : Fin 3 → V := fun i => EuclideanSpace.single i (1 : ℝ)
    let Forms := V → V →L[ℝ] Matrix2
    let ball₁ := Metric.ball (0 : V) 1
    let vol₁ := (volume : Measure V).restrict ball₁
    let curv := fun (A : Forms) (x : V) =>
      ‖fun i j : Fin 3 => matrixFormCurvature A x (basis₁ i) (basis₁ j)‖
    let radial := fun r : V → ℝ =>
      Continuous r ∧ (∀ᵐ x ∂vol₁, 0 < r x) ∧
      (∀ x, 0 < r x → ContDiffAt ℝ 1 r x) ∧
      (∃ L : ℝ, ∀ x ∈ ball₁, 0 < r x → ‖fderiv ℝ r x‖ ≤ L) ∧
      (∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℕ, vol₁ {p | r p ≤ ((2:ℝ)^k)⁻¹} ≤
        ENNReal.ofReal (C * (((2:ℝ)^k)⁻¹)^2))
    (∀ (r : V → ℝ), Continuous r → (∀ᵐ x ∂vol₁, 0 < r x) →
      ∀ L : ℝ, (∀ x ∈ ball₁, 0 < r x →
        DifferentiableAt ℝ r x ∧ ‖fderiv ℝ r x‖ ≤ L) →
      ∀ C : ℝ, 0 ≤ C →
      (∀ k : ℕ, vol₁ {p | r p ≤ ((2:ℝ)^k)⁻¹} ≤
        ENNReal.ofReal (C * (((2:ℝ)^k)⁻¹)^2)) →
      ∀ (A : Forms) (R : ℝ), (∀ x ∈ ball₁, 0 < r x → DifferentiableAt ℝ A x ∧ ‖A x‖ ≤ R) →
      ∀ (q : V → ℝ), MemLp q 2 vol₁ → (∀ᵐ x ∂vol₁, curv A x ≤ q x) →
      ∀ {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] (ψ : Matrix2 →L[ℝ] Y) (η : ℝ), 0 < η →
    ∃ (f : ℝ → ℝ) (m : V → ℝ),
      ContDiff ℝ ∞ f ∧ (∃ s : ℝ, 0 < s ∧ ∀ t ≤ s, f t = 0) ∧
      (∫ x, curv (fun z => f (r z) • A z) x ^ 2 ∂vol₁) ≤ (lpNorm q 2 vol₁ + η)^2 ∧
      MemLp m 6 vol₁ ∧ lpNorm m 6 vol₁ ≤ η ∧
      ∀ᵐ x ∂vol₁, ∀ v : V, ‖ψ (f (r x) • A x v) - ψ (A x v)‖ ≤ m x * ‖v‖) ∧
    (∀ (L : V →L[ℝ] ℂ) (u : V), ‖u‖ ≤ 1 →
      (∀ x ∈ ball₁, ∃ t : ℝ, |t| < 1 ∧ ‖x - t • u‖ ≤ ‖L x‖) →
      radial (fun x => ‖L x‖)) ∧
    radial (fun _ => 1) := actual_cut

end KnotHolonomy.ProofExecution20261113.OriginalThePuncturedCutCostsOnlyOneSmallError
