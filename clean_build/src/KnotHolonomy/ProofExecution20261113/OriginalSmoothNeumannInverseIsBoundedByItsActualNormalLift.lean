import KnotHolonomy.ProofExecution20261113.OriginalUnitBallNeumannInverseHasTheActualSmoothPoissonAndFlux
import KnotHolonomy.ProofExecution20261113.OriginalHomogeneousNeumannHasItsActualGlobalW2pEstimate

noncomputable section
open Filter Set MeasureTheory
open scoped _root_.Topology MeasureTheory ContDiff BigOperators ENNReal NNReal InnerProductSpace Matrix
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 12000000

namespace KnotHolonomy.ProofExecution20261113.OriginalSmoothNeumannInverseIsBoundedByItsActualNormalLift

#eval IO.eprintln "B1048:BEGIN:NOT_PASS"

private abbrev E := S4StereographicMetric.E4
private abbrev b := S4StereographicMetric.basis
private abbrev ball := Metric.ball (0 : E) 1
private abbrev closed := Metric.closedBall (0 : E) 1
private abbrev volB := (volume : Measure E).restrict ball

private theorem finite_ball_measure : IsFiniteMeasure volB := by
  refine ⟨?_⟩
  rw [Measure.restrict_apply_univ]
  have hc : IsCompact closed := isCompact_closedBall _ _
  exact (measure_mono Metric.ball_subset_closedBall).trans_lt (hc.measure_lt_top (μ := volume))

private theorem closed_unique : UniqueDiffOn ℝ closed := by
  apply uniqueDiffOn_convex (convex_closedBall (0 : E) 1)
  exact ⟨0, Metric.ball_subset_interior_closedBall (by simp)⟩

private theorem closed_extension (f : E → ℝ) (hf : ContinuousOn f closed) :
    Measurable (closed.indicator f) ∧ ∃ M : ℝ, 0 ≤ M ∧ ∀ x, |closed.indicator f x| ≤ M := by
  classical
  have hm : Measurable (closed.indicator f) :=
    hf.measurable_piecewise continuousOn_const Metric.isClosed_closedBall.measurableSet
  have hc : IsCompact closed := isCompact_closedBall _ _
  obtain ⟨M,hM⟩ := hc.bddAbove_image hf.abs
  refine ⟨hm, max M 0,le_max_right _ _,?_⟩
  intro x
  by_cases hx : x ∈ closed
  · rw [Set.indicator_of_mem hx]
    exact (hM ⟨x,hx,rfl⟩).trans (le_max_left _ _)
  · rw [Set.indicator_of_notMem hx,abs_zero]
    exact le_max_right _ _

private theorem memLp_on_closed (f : E → ℝ) (hf : ContinuousOn f closed) (p : ℝ≥0∞) :
    MemLp f p volB := by
  let := finite_ball_measure
  obtain ⟨hm,M,_,hM⟩ := closed_extension f hf
  have hExt : MemLp (closed.indicator f) p volB := MemLp.of_bound hm.aestronglyMeasurable M
    (Eventually.of_forall hM)
  have hEq : closed.indicator f =ᵐ[volB] f := by
    filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with x hx
    exact Set.indicator_of_mem (Metric.ball_subset_closedBall hx) _
  exact (memLp_congr_ae hEq).mp hExt


private abbrev diff (u : E → ℝ) (i : Fin 4) (x : E) := fderivWithin ℝ u closed x (b i)
private abbrev ordinaryDiff (u : E → ℝ) (i : Fin 4) (x : E) := fderiv ℝ u x (b i)
private abbrev lap (u : E → ℝ) (x : E) := ∑ i : Fin 4, ordinaryDiff (ordinaryDiff u i) i x
private abbrev lapWithin (u : E → ℝ) (x : E) := ∑ i : Fin 4, diff (diff u i) i x
private abbrev N (p : ℝ) (f : E → ℝ) := (eLpNorm f (ENNReal.ofReal p) volB).toReal
private abbrev N₂ (f : E → ℝ) := (eLpNorm f 2 volB).toReal
private abbrev W₂ (p : ℝ) (f : E → ℝ) := N p f + (∑ i : Fin 4, N p (diff f i)) +
  ∑ i : Fin 4, ∑ j : Fin 4, N p (diff (diff f i) j)
private abbrev Body := Lp ℝ 2 volB
private abbrev Sphere := ↥(Metric.sphere (0 : E) 1)
private abbrev Surface := (volume : Measure E).toSphere
private abbrev Flux := Lp ℝ 2 Surface

private theorem ae_closed : ∀ᵐ x ∂volB, x ∈ closed :=
  (ae_restrict_mem Metric.isOpen_ball.measurableSet).mono fun _ hx => Metric.ball_subset_closedBall hx

private theorem sphere_in_closed (θ : Sphere) : (θ : E) ∈ closed :=
  Metric.sphere_subset_closedBall θ.property

private theorem partial_smooth {u : E → ℝ} (hu : ContDiff ℝ ∞ u) (i : Fin 4) :
    ContDiff ℝ ∞ (ordinaryDiff u i) :=
  (hu.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

private theorem diff_smooth {u : E → ℝ} (hu : ContDiffOn ℝ ∞ u closed) (i : Fin 4) :
    ContDiffOn ℝ ∞ (diff u i) closed :=
  (hu.fderivWithin closed_unique (m := ∞) (by simp)).clm_apply contDiffOn_const

private theorem diff_global {u : E → ℝ} (hu : ContDiff ℝ ∞ u) (i : Fin 4) :
    EqOn (diff u i) (ordinaryDiff u i) closed := by
  intro x hx
  exact congrArg (fun D : E →L[ℝ] ℝ => D (b i))
    ((hu.differentiable (by simp) x).fderivWithin (closed_unique x hx))

private theorem diff_add {u v : E → ℝ}
    (hu : ContDiffOn ℝ ∞ u closed) (hv : ContDiffOn ℝ ∞ v closed) (i : Fin 4) :
    EqOn (diff (u+v) i) (fun x => diff u i x + diff v i x) closed := by
  intro x hx
  have hu' := hu.differentiableOn (by simp) x hx
  have hv' := hv.differentiableOn (by simp) x hx
  change fderivWithin ℝ (u+v) closed x (b i) = _
  rw [(hu'.hasFDerivWithinAt.add hv'.hasFDerivWithinAt).fderivWithin (closed_unique x hx)]
  rfl

private theorem diff_sub {u v : E → ℝ}
    (hu : ContDiffOn ℝ ∞ u closed) (hv : ContDiffOn ℝ ∞ v closed) (i : Fin 4) :
    EqOn (diff (u-v) i) (fun x => diff u i x - diff v i x) closed := by
  intro x hx
  have hu' := hu.differentiableOn (by simp) x hx
  have hv' := hv.differentiableOn (by simp) x hx
  change fderivWithin ℝ (u-v) closed x (b i) = _
  rw [(hu'.hasFDerivWithinAt.sub hv'.hasFDerivWithinAt).fderivWithin (closed_unique x hx)]
  rfl

private theorem hess_add {u v : E → ℝ} (hu : ContDiffOn ℝ ∞ u closed)
    (hv : ContDiffOn ℝ ∞ v closed) (i j : Fin 4) :
    EqOn (diff (diff (u+v) i) j)
      (fun x => diff (diff u i) j x + diff (diff v i) j x) closed := by
  intro x hx
  change fderivWithin ℝ (diff (u+v) i) closed x (b j) = _
  rw [fderivWithin_congr' (diff_add hu hv i) hx]
  exact diff_add (diff_smooth hu i) (diff_smooth hv i) j hx

private theorem hess_sub {u v : E → ℝ} (hu : ContDiffOn ℝ ∞ u closed)
    (hv : ContDiffOn ℝ ∞ v closed) (i j : Fin 4) :
    EqOn (diff (diff (u-v) i) j)
      (fun x => diff (diff u i) j x - diff (diff v i) j x) closed := by
  intro x hx
  change fderivWithin ℝ (diff (u-v) i) closed x (b j) = _
  rw [fderivWithin_congr' (diff_sub hu hv i) hx]
  exact diff_sub (diff_smooth hu i) (diff_smooth hv i) j hx

private theorem hess_global {u : E → ℝ} (hu : ContDiff ℝ ∞ u) (i j : Fin 4) :
    EqOn (diff (diff u i) j) (ordinaryDiff (ordinaryDiff u i) j) closed := by
  intro x hx
  change fderivWithin ℝ (diff u i) closed x (b j) = _
  rw [fderivWithin_congr' (diff_global hu i) hx]
  exact diff_global (partial_smooth hu i) j hx

private theorem derivative_jet_memLp {u : E → ℝ}
    (hu : ContDiffOn ℝ ∞ u closed) (p : ℝ≥0∞) :
    MemLp u p volB ∧ (∀ i : Fin 4, MemLp (diff u i) p volB) ∧
      (∀ i j : Fin 4, MemLp (diff (diff u i) j) p volB) :=
  ⟨memLp_on_closed u hu.continuousOn p,
    fun i => memLp_on_closed _ (diff_smooth hu i).continuousOn p,
    fun i j => memLp_on_closed _ (diff_smooth (diff_smooth hu i) j).continuousOn p⟩

private theorem size_add (p : ℝ) (hp : 1 ≤ ENNReal.ofReal p) {f g : E → ℝ}
    (hf : MemLp f (ENNReal.ofReal p) volB) (hg : MemLp g (ENNReal.ofReal p) volB) :
    N p (f+g) ≤ N p f + N p g := by
  unfold N
  rw [← ENNReal.toReal_add hf.eLpNorm_ne_top hg.eLpNorm_ne_top]
  exact (ENNReal.toReal_le_toReal (hf.add hg).eLpNorm_ne_top
    (ENNReal.add_ne_top.2 ⟨hf.eLpNorm_ne_top,hg.eLpNorm_ne_top⟩)).2 (eLpNorm_add_le hp)

private theorem size_smul (p a : ℝ) (ha : 0 ≤ a) (f : E → ℝ) :
    N p (a • f) = a * N p f := by
  unfold N
  rw [eLpNorm_const_smul, ENNReal.toReal_mul, toReal_enorm, Real.norm_of_nonneg ha]

private theorem size_sum (p : ℝ) (hp : 1 ≤ ENNReal.ofReal p) {I : Type*} [Fintype I]
    (f : I → E → ℝ) (hf : ∀ i, MemLp (f i) (ENNReal.ofReal p) volB) :
    N p (∑ i, f i) ≤ ∑ i, N p (f i) := by
  unfold N
  rw [← ENNReal.toReal_sum (fun i _ => (hf i).eLpNorm_ne_top)]
  apply (ENNReal.toReal_le_toReal (memLp_finsetSum' _ (fun i _ => hf i)).eLpNorm_ne_top
    (ENNReal.sum_ne_top.2 (fun i _ => (hf i).eLpNorm_ne_top))).2
  exact eLpNorm_sum_le hp

private theorem norm_eq_on_closed {p : ℝ} {u v : E → ℝ} (h : EqOn u v closed) :
    N p u = N p v := congrArg ENNReal.toReal (eLpNorm_congr_ae (ae_closed.mono h))

private theorem size_nonneg (p : ℝ) (u : E → ℝ) : 0 ≤ N p u := ENNReal.toReal_nonneg

private theorem W₂_nonneg (p : ℝ) (u : E → ℝ) : 0 ≤ W₂ p u := by
  exact add_nonneg (add_nonneg (size_nonneg _ _) (Finset.sum_nonneg fun _ _ => size_nonneg _ _))
    (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => size_nonneg _ _)

private theorem physical_triangle {p : ℝ} (hp : 1 ≤ ENNReal.ofReal p)
    {u v : E → ℝ} (hu : ContDiffOn ℝ ∞ u closed) (hv : ContDiffOn ℝ ∞ v closed) :
    W₂ p (u+v) ≤ W₂ p u + W₂ p v := by
  obtain ⟨hu₀,hu₁,hu₂⟩ := derivative_jet_memLp hu (ENNReal.ofReal p)
  obtain ⟨hv₀,hv₁,hv₂⟩ := derivative_jet_memLp hv (ENNReal.ofReal p)
  have h₁ (i : Fin 4) : N p (diff (u+v) i) ≤ N p (diff u i) + N p (diff v i) :=
    (norm_eq_on_closed (diff_add hu hv i)).le.trans (size_add p hp (hu₁ i) (hv₁ i))
  have h₂ (i j : Fin 4) : N p (diff (diff (u+v) i) j) ≤
      N p (diff (diff u i) j) + N p (diff (diff v i) j) :=
    (norm_eq_on_closed (hess_add hu hv i j)).le.trans (size_add p hp (hu₂ i j) (hv₂ i j))
  have a₁ := Finset.sum_le_sum fun i (_ : i ∈ (Finset.univ : Finset (Fin 4))) => h₁ i
  have a₂ := Finset.sum_le_sum fun i (_ : i ∈ (Finset.univ : Finset (Fin 4))) =>
    Finset.sum_le_sum fun j (_ : j ∈ (Finset.univ : Finset (Fin 4))) => h₂ i j
  simp only [Finset.sum_add_distrib] at a₁ a₂
  have a₀ := size_add p hp hu₀ hv₀
  dsimp only [W₂]
  linarith

private theorem lapWithin_le_W₂ {p : ℝ} (hp : 1 ≤ ENNReal.ofReal p) {u : E → ℝ}
    (hu : ContDiffOn ℝ ∞ u closed) : N p (lapWithin u) ≤ W₂ p u := by
  obtain ⟨_,_,hd⟩ := derivative_jet_memLp hu (ENNReal.ofReal p)
  have h : N p (lapWithin u) ≤ ∑ i : Fin 4, N p (diff (diff u i) i) := by
    exact size_sum p hp (fun i => diff (diff u i) i) fun i => hd i i
  refine h.trans ?_
  have hdg : (∑ i : Fin 4, N p (diff (diff u i) i)) ≤
      ∑ i : Fin 4, ∑ j : Fin 4, N p (diff (diff u i) j) := by
    apply Finset.sum_le_sum
    intro i _
    exact Finset.single_le_sum (fun j _ => size_nonneg p (diff (diff u i) j)) (Finset.mem_univ i)
  exact hdg.trans (le_add_of_nonneg_left
    (add_nonneg (size_nonneg p u) (Finset.sum_nonneg fun _ _ => size_nonneg _ _)))

#eval IO.eprintln "B1048:CLOSED_BALL_JETS:NOT_PASS"



private abbrev volumeR := (volB Set.univ).toReal
private abbrev compareFactor (q : ℝ≥0∞) (p : ℝ) :=
  (volB Set.univ ^ (1 / q.toReal - 1 / (ENNReal.ofReal p).toReal)).toReal
private abbrev meanFactor (p : ℝ) :=
  1 + N p (fun _ => 1) * compareFactor 1 p / volumeR
private abbrev inverseBound := (65 : ℝ) * (1 + Real.sqrt 32)

private theorem volume_compare {p : ℝ} {q : ℝ≥0∞} (hV : 0 < volumeR)
    (hq : q ≤ ENNReal.ofReal p) {f : E → ℝ}
    (hf : MemLp f (ENNReal.ofReal p) volB) :
    (eLpNorm f q volB).toReal ≤ compareFactor q p * N p f := by
  let := finite_ball_measure
  have hn : volB univ ≠ 0 := by
    intro hh
    change 0 < (volB univ).toReal at hV
    rw [hh,ENNReal.toReal_zero] at hV
    exact (lt_irrefl _) hV
  have hTop : volB univ ≠ (⊤ : ℝ≥0∞) := (measure_lt_top _ _).ne
  have hPow : (volB univ ^ (1 / q.toReal - 1 / (ENNReal.ofReal p).toReal)) ≠ (⊤ : ℝ≥0∞) :=
    ENNReal.rpow_ne_top_of_ne_zero hn hTop
  have h := ENNReal.toReal_mono (ENNReal.mul_ne_top hf.eLpNorm_ne_top hPow)
    (eLpNorm_le_eLpNorm_mul_rpow_measure_univ hq hf.aestronglyMeasurable)
  rwa [ENNReal.toReal_mul, mul_comm] at h

private theorem centered_partial (f : E → ℝ) (m : ℝ) (i : Fin 4) :
    ordinaryDiff (fun x => f x - m) i = ordinaryDiff f i := by
  funext x
  change fderiv ℝ (fun x => f x - m) x (b i) = fderiv ℝ f x (b i)
  rw [fderiv_sub_const]

private theorem centered_hess {f : E → ℝ} (hf : ContDiff ℝ ∞ f) (m : ℝ) (i j : Fin 4) :
    EqOn (diff (diff (fun x => f x - m) i) j) (diff (diff f i) j) closed := by
  intro x hx
  have hw : ContDiff ℝ ∞ (fun x => f x - m) := hf.sub contDiff_const
  rw [hess_global hw i j hx, hess_global hf i j hx, centered_partial f m i]

private theorem centered_W₂ {p : ℝ} (hp : 1 ≤ ENNReal.ofReal p) (hV : 0 < volumeR)
    {f : E → ℝ} (hf : ContDiff ℝ ∞ f) :
    let m := (∫ x, f x ∂volB) / volumeR
    W₂ p (fun x => f x - m) ≤ meanFactor p * W₂ p f := by
  let := finite_ball_measure
  intro m
  let ep := ENNReal.ofReal p
  let w : E → ℝ := fun x => f x - m
  have hw : ContDiff ℝ ∞ w := hf.sub contDiff_const
  have hfP := memLp_on_closed f hf.continuous.continuousOn ep
  have hmean : |m| ≤ compareFactor 1 p * N p f / volumeR := by
    have hInt1 := norm_integral_le_integral_norm (μ := volB) f
    rw [Real.norm_eq_abs, integral_norm_eq_lintegral_enorm hfP.aestronglyMeasurable,
      ← eLpNorm_one_eq_lintegral_enorm hfP.aestronglyMeasurable] at hInt1
    have hcmp := (hInt1.trans (volume_compare hV hp hfP))
    change |(∫ x, f x ∂volB) / volumeR| ≤ _
    rw [abs_div, abs_of_pos hV]
    exact div_le_div_of_nonneg_right hcmp hV.le
  have hconstant : N p (fun _ : E => -m) = |m| * N p (fun _ => 1) := by
    rw [show (fun _ : E => -m) = (-m) • (fun _ : E => (1 : ℝ)) by
      funext x; change -m = -m * 1; rw [mul_one]]
    simp only [N, eLpNorm_const_smul, ENNReal.toReal_mul, toReal_enorm, Real.norm_eq_abs, abs_neg]
  have hSizeW : N p w ≤ N p f + |m| * N p (fun _ => 1) := by
    have hc : MemLp (fun _ : E => -m) ep volB := memLp_const _
    change N p (f + fun _ : E => -m) ≤ _
    simpa only [hconstant] using size_add p hp hfP hc
  have hD (i : Fin 4) : N p (diff w i) = N p (diff f i) := by
    apply norm_eq_on_closed
    intro x hx
    rw [diff_global hw i hx, diff_global hf i hx]
    exact congrFun (centered_partial f m i) x
  have hH (i j : Fin 4) : N p (diff (diff w i) j) = N p (diff (diff f i) j) :=
    norm_eq_on_closed (centered_hess hf m i j)
  have hNF : N p f ≤ W₂ p f :=
    le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => size_nonneg p _) |>.trans
      (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => size_nonneg p _))
  have hMF : 0 ≤ N p (fun _ => 1) * compareFactor 1 p / volumeR :=
    div_nonneg (mul_nonneg (size_nonneg _ _) ENNReal.toReal_nonneg) hV.le
  have hmN := mul_le_mul_of_nonneg_right hmean (size_nonneg p (fun _ => 1))
  have hW := mul_le_mul_of_nonneg_left hNF hMF
  have hh : |m| * N p (fun _ => 1) ≤
      (N p (fun _ => 1) * compareFactor 1 p / volumeR) * N p f := by
    convert hmN using 1
    ring
  change W₂ p w ≤ _
  unfold W₂ at *
  simp only [hD,hH]
  dsimp only [meanFactor]
  linarith only [hSizeW,hh,hW]

private theorem meanFactor_eq_two {p : ℝ} (hp : 1 ≤ ENNReal.ofReal p)
    (hV : 0 < volumeR) : meanFactor p = 2 := by
  let := finite_ball_measure
  have hpos : volB univ ≠ 0 := by
    intro h
    change 0 < (volB univ).toReal at hV
    rw [h, ENNReal.toReal_zero] at hV
    exact (lt_irrefl _) hV
  have hfin : volB univ ≠ (⊤ : ℝ≥0∞) := (measure_lt_top _ _).ne
  have hmu : volB ≠ 0 := by
    intro h
    apply hpos
    simp [h]
  have hep : ENNReal.ofReal p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  unfold meanFactor N compareFactor
  rw [eLpNorm_const (1 : ℝ) hep hmu]
  simp only [enorm_one, one_mul, ENNReal.toReal_one, div_one]
  rw [← ENNReal.toReal_mul, ← ENNReal.rpow_add _ _ hpos hfin]
  rw [show (1 / (ENNReal.ofReal p).toReal + (1 - 1 / (ENNReal.ofReal p).toReal)) = 1 by ring,
    ENNReal.rpow_one]
  change 1 + volumeR / volumeR = 2
  rw [div_self hV.ne']
  norm_num

#eval IO.eprintln "B1048:SAME_FINITE_VOLUME_AND_CENTERED_LIFT_NORM:NOT_PASS"



theorem the_same_mean_zero_neumann_inverse_has_an_estimate_for_every_actual_smooth_normal_lift :
let E4 := S4StereographicMetric.E4;
  let B := Metric.ball (0 : E4) 1;
  let S := ↥(Metric.sphere (0 : E4) 1);
  let μ := (volume : Measure E4).restrict B;
  let σ : Measure S := (volume : Measure E4).toSphere;
  let F := Lp ℝ 2 μ;
  let M := Lp ℝ 2 σ;
  let A := PiLp 2 (fun _ : Fin 5 => F);
  let G := WithLp 2 (F × M);
  let V := (μ Set.univ).toReal;
  let b := S4StereographicMetric.basis;
  let d := fun (f : E4 → ℝ) (i : Fin 4) (x : E4) => fderiv ℝ f x (b i);
  let Smooth : Set A := {a | ∃ f : E4 → ℝ, ContDiff ℝ ∞ f ∧
    ((a 0 : F) : E4 → ℝ) =ᵐ[μ] f ∧
    ∀ i : Fin 4, ((a i.succ : F) : E4 → ℝ) =ᵐ[μ] d f i};
  let Weak : Set A := {a | ∀ φ : E4 → ℝ,
    ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ B →
    ∀ i : Fin 4, (∫ x : E4, (a i.succ : F) x * φ x ∂μ) =
      -(∫ x : E4, (a 0 : F) x * d φ i x ∂μ)};
  let C := Metric.closedBall (0 : E4) 1;
  let dc := fun (u : E4 → ℝ) (i : Fin 4) (x : E4) => fderivWithin ℝ u C x (b i);
  let lapC := fun (u : E4 → ℝ) (x : E4) =>
    ∑ i : Fin 4, fderivWithin ℝ (dc u i) C x (b i);
  let normalC := fun (u : E4 → ℝ) (θ : S) =>
    fderivWithin ℝ u C (θ : E4) (θ : E4);
  let normal := fun (u : E4 → ℝ) (θ : S) => fderiv ℝ u (θ : E4) (θ : E4);
  let lap := fun (u : E4 → ℝ) (x : E4) => ∑ i : Fin 4, fderiv ℝ (d u i) x (b i);
  0 < V ∧
  ∃ (H : Submodule ℝ A) (avg : H →L[ℝ] ℝ) (constant : ℝ →L[ℝ] H) (trace : H →L[ℝ] M),
    (H : Set A) = Weak ∧ (H : Set A) = closure Smooth ∧ IsClosed (H : Set A) ∧
    (∀ u v : H, (u.val 0 : F) = v.val 0 → u = v) ∧
    (∀ u : H, avg u = (∫ x : E4, (u.val 0 : F) x ∂μ) / V) ∧
    (∀ (t : ℝ), avg (constant t) = t ∧
      (((constant t).val 0 : F) : E4 → ℝ) =ᵐ[μ] (fun _ => t) ∧
      ((trace (constant t) : M) : S → ℝ) =ᵐ[σ] (fun _ => t) ∧
      (∀ i : Fin 4, (constant t).val i.succ = 0)) ∧
    (∀ u : H, ‖trace u‖ ^ 2 ≤ 32 * ‖u‖ ^ 2) ∧
    (∀ u : H, avg u = 0 → ‖u‖ ^ 2 ≤ 65 * ∑ i : Fin 4, ‖u.val i.succ‖ ^ 2) ∧
    (∀ (v : H) (f : E4 → ℝ), ContDiff ℝ ∞ f →
      ((v.val 0 : F) : E4 → ℝ) =ᵐ[μ] f →
      (∀ i : Fin 4, ((v.val i.succ : F) : E4 → ℝ) =ᵐ[μ] d f i) →
      ((trace v : M) : S → ℝ) =ᵐ[σ] (fun θ : S => f (θ : E4))) ∧
    let test := fun (d : G) (u v : H) =>
      (∑ i : Fin 4, ∫ x : E4, (u.val i.succ : F) x * (v.val i.succ : F) x ∂μ) =
        (∫ θ : S, ((WithLp.ofLp d).2 : M) θ * (trace v : M) θ ∂σ) -
          (∫ x : E4, ((WithLp.ofLp d).1 : F) x * (v.val 0 : F) x ∂μ);
    ∃ P : Submodule ℝ G,
      (P : Set G) = {d | (∫ x : E4, ((WithLp.ofLp d).1 : F) x ∂μ) =
                        (∫ θ : S, ((WithLp.ofLp d).2 : M) θ ∂σ)} ∧
      IsClosed (P : Set G) ∧
      ∃ inverse : P →L[ℝ] LinearMap.ker avg.toLinearMap,
        (∀ d : P,
          let u : H := (inverse d).val;
          avg u = 0 ∧
          ‖u‖ ≤ (65 * (1 + Real.sqrt 32)) * ‖d‖ ∧
          (∀ v : H, test d.val u v) ∧
          (∀ u' : H, avg u' = 0 → (∀ v : H, test d.val u' v) → u' = u)) ∧
        (∀ (u : E4 → ℝ) (a : H), ContDiff ℝ ∞ u → avg a = 0 →
          ((a.val 0 : F) : E4 → ℝ) =ᵐ[μ] u →
          (∀ i : Fin 4, ((a.val i.succ : F) : E4 → ℝ) =ᵐ[μ] d u i) →
          ∃ d₀ : P,
            (((WithLp.ofLp d₀.val).1 : F) : E4 → ℝ) =ᵐ[μ] lap u ∧
            (((WithLp.ofLp d₀.val).2 : M) : S → ℝ) =ᵐ[σ] normal u ∧
            (inverse d₀).val = a) ∧
        ∀ p : ℝ, 2 < p →
          let ep := ENNReal.ofReal p;
          let N := fun f : E4 → ℝ => (eLpNorm f ep μ).toReal;
          let W₂ := fun f : E4 → ℝ => N f + (∑ i : Fin 4, N (dc f i)) +
            ∑ i : Fin 4, ∑ j : Fin 4, N (dc (dc f i) j);
          ∃ Aₚ > (0 : ℝ),
            ∀ (d₀ : P) (fSmooth hSmooth : E4 → ℝ),
              ContDiff ℝ ∞ fSmooth → ContDiff ℝ ∞ hSmooth →
              (((WithLp.ofLp d₀.val).1 : F) : E4 → ℝ) =ᵐ[μ] fSmooth →
              (((WithLp.ofLp d₀.val).2 : M) : S → ℝ) =ᵐ[σ]
                (fun θ : S => hSmooth (θ : E4)) →
              let u : H := (inverse d₀).val;
              ∃ (uSmooth : E4 → ℝ) (approximants : ℕ → E4 → ℝ),
                ContDiffOn ℝ ∞ uSmooth C ∧
                ((u.val 0 : F) : E4 → ℝ) =ᵐ[μ] uSmooth ∧
                (∀ i : Fin 4, ((u.val i.succ : F) : E4 → ℝ) =ᵐ[μ] dc uSmooth i) ∧
                EqOn (lapC uSmooth) fSmooth C ∧
                (∀ θ : S, normalC uSmooth θ = hSmooth (θ : E4)) ∧
                ((trace u : M) : S → ℝ) =ᵐ[σ] (fun θ : S => uSmooth (θ : E4)) ∧
                (∫ x : E4, uSmooth x ∂μ) = 0 ∧
                (∀ n, ContDiff ℝ ∞ (approximants n) ∧ HasCompactSupport (approximants n)) ∧
                TendstoUniformlyOn approximants uSmooth atTop C ∧
                (∀ i : Fin 4, TendstoUniformlyOn (fun n => d (approximants n) i) (dc uSmooth i) atTop C) ∧
                TendstoUniformlyOn (fun n => lap (approximants n)) (lapC uSmooth) atTop C ∧
                MemLp uSmooth ep μ ∧ (∀ i : Fin 4, MemLp (dc uSmooth i) ep μ) ∧
                (∀ i j : Fin 4, MemLp (dc (dc uSmooth i) j) ep μ) ∧
                ∀ lift : E4 → ℝ, ContDiff ℝ ∞ lift →
                  (∀ θ : S, normal lift θ = hSmooth (θ : E4)) →
                  W₂ uSmooth ≤ Aₚ * (N fSmooth + W₂ lift)
:= by
  dsimp only
  classical
  let := finite_ball_measure
  have hOriginal :=
    OriginalUnitBallNeumannInverseHasTheActualSmoothPoissonAndFlux.same_original_neumann_inverse_has_smooth_value_and_pointwise_poisson_and_flux
  dsimp only at hOriginal
  obtain ⟨hV, H, avg, constant, trace, hHWeak, hHClosure, hHClosed, hInject, hAvg,
    hConstant, hTraceBound, hPoincare, hTrace, P, hP, hPClosed, inverse,
    hSolve, hRecover, χ, _, _, hLift⟩ := hOriginal
  refine ⟨hV, H, avg, constant, trace, hHWeak, hHClosure, hHClosed, hInject, hAvg,
    hConstant, hTraceBound, hPoincare, hTrace, P, hP, hPClosed, inverse,
    hSolve, hRecover, ?_⟩
  intro p hp
  have hOriginalBound :=
    OriginalHomogeneousNeumannHasItsActualGlobalW2pEstimate.the_same_original_homogeneous_neumann_value_satisfies_the_global_W2p_bound
  dsimp only at hOriginalBound
  obtain ⟨K, hK, hHom⟩ := hOriginalBound p hp
  let ep := ENNReal.ofReal p
  have hV' : 0 < volumeR := hV
  have htwo : (2 : ℝ≥0∞) ≤ ep := by
    have htwoReal := ENNReal.ofReal_le_ofReal hp.le
    simpa [ep] using htwoReal
  have hone : (1 : ℝ≥0∞) ≤ ep := (by norm_num : (1 : ℝ≥0∞) ≤ 2).trans htwo
  let L := compareFactor 2 p
  have hL : 0 ≤ L := ENNReal.toReal_nonneg
  have hInv : 0 ≤ inverseBound := by positivity
  let Cmean := (2 : ℝ)
  have hCmean : 1 ≤ Cmean := by norm_num [Cmean]
  let Ktotal := K * (1 + inverseBound * L) + Cmean
  have hTotal : 0 < Ktotal := by dsimp only [Ktotal]; positivity
  refine ⟨Ktotal, hTotal, ?_⟩
  intro d₀ fSmooth hSmooth hf hh hBody hFlux
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_, hSmoothOutput⟩ := hLift d₀ hSmooth hh hFlux
  let u : H := (inverse d₀).val
  obtain ⟨uSmooth,approx,hu,huValue,huGrad,huLap,huNormal,huTrace,huMean,
      hApprox,hLimit,hLimitGrad,hLimitLap⟩ := hSmoothOutput fSmooth hf hBody
  have hu' : ContDiffOn ℝ ∞ uSmooth closed := hu
  have hAllLp := derivative_jet_memLp hu' ep
  refine ⟨uSmooth,approx,hu,huValue,huGrad,huLap,huNormal,huTrace,huMean,
    hApprox,hLimit,hLimitGrad,hLimitLap,hAllLp.1,hAllLp.2.1,hAllLp.2.2,?_⟩
  intro lift hl hLiftNormal
  let m := (∫ x : E, lift x ∂volB) / volumeR
  let w : E → ℝ := fun x => lift x - m
  have hw : ContDiff ℝ ∞ w := hl.sub contDiff_const
  have hw0 : MemLp w 2 volB := memLp_on_closed w hw.continuous.continuousOn _
  have hw1 (i : Fin 4) : MemLp (ordinaryDiff w i) 2 volB :=
    memLp_on_closed _ (partial_smooth hw i).continuous.continuousOn _
  let slots : PiLp 2 (fun _ : Fin 5 => Body) :=
    WithLp.toLp 2 (Fin.cases (hw0.toLp w) fun i => (hw1 i).toLp (ordinaryDiff w i))
  have hSlots0 : ((slots 0 : Body) : E → ℝ) =ᵐ[volB] w := hw0.coeFn_toLp
  have hSlots1 (i : Fin 4) : ((slots i.succ : Body) : E → ℝ) =ᵐ[volB] ordinaryDiff w i :=
    (hw1 i).coeFn_toLp
  let wH : H := ⟨slots, by
    change slots ∈ (H : Set (PiLp 2 fun _ : Fin 5 => Body))
    rw [hHClosure]
    exact subset_closure ⟨w,hw,hSlots0,hSlots1⟩⟩
  have hMean : avg wH = 0 := by
    rw [hAvg,integral_congr_ae hSlots0]
    have hInt : Integrable lift volB :=
      (memLp_one_iff_integrable).mp (memLp_on_closed lift hl.continuous.continuousOn 1)
    have hIntw : (∫ x : E, w x ∂volB) = 0 := by
      change (∫ x : E, lift x - m ∂volB) = 0
      rw [integral_sub hInt (integrable_const m), integral_const]
      change (∫ x : E, lift x ∂volB) - volumeR * m = 0
      dsimp only [m]
      field_simp [hV'.ne']
      ring
    rw [hIntw, zero_div]
  obtain ⟨dLift, hLiftBody, hLiftFlux, hLiftInverse⟩ :=
    hRecover w wH hw hMean hSlots0 hSlots1
  let e : P := d₀ - dLift
  let fE : Body := (WithLp.ofLp e.val).1
  let hE : Flux := (WithLp.ofLp e.val).2
  have hNormalEq (θ : Sphere) :
      fderiv ℝ w (θ : E) (θ : E) = hSmooth (θ : E) := by
    change fderiv ℝ (fun x => lift x - m) (θ : E) (θ : E) = _
    rw [fderiv_sub_const]
    exact hLiftNormal θ
  have hEFlux : hE = 0 := by
    change ((WithLp.ofLp d₀.val).2 : Flux) - (WithLp.ofLp dLift.val).2 = 0
    apply sub_eq_zero.mpr
    apply Lp.ext
    exact hFlux.trans (hLiftFlux.trans (Eventually.of_forall hNormalEq)).symm
  have hBodyE : (fE : E → ℝ) =ᵐ[volB] fSmooth - lap w := by
    let f₀ : Body := (WithLp.ofLp d₀.val).1
    let f₁ : Body := (WithLp.ofLp dLift.val).1
    change ⇑(f₀-f₁) =ᵐ[volB] _
    exact (Lp.coeFn_sub f₀ f₁).trans (hBody.sub hLiftBody)
  have hInverseE : (inverse e).val = u - wH := by
    change (inverse (d₀ - dLift)).val = _
    rw [map_sub]
    change u - (inverse dLift).val = _
    rw [hLiftInverse]
  let v : E → ℝ := uSmooth - w
  have hv : ContDiffOn ℝ ∞ v closed := hu'.sub hw.contDiffOn
  have hvNormal (θ : Sphere) : fderivWithin ℝ v closed (θ : E) (θ : E) = 0 := by
    have hθ := sphere_in_closed θ
    have huD := hu'.differentiableOn (by simp) _ hθ
    have hwD := hw.differentiable (by simp) (θ : E)
    change fderivWithin ℝ (uSmooth-w) closed (θ : E) (θ : E) = 0
    rw [(huD.hasFDerivWithinAt.sub hwD.hasFDerivAt.hasFDerivWithinAt).fderivWithin
      (closed_unique _ hθ)]
    change fderivWithin ℝ uSmooth closed (θ : E) (θ : E) - fderiv ℝ w (θ : E) (θ : E) = 0
    rw [huNormal, hNormalEq, sub_self]
  have hvLap : EqOn (lapWithin v) (fSmooth - lap w) closed := by
    intro x hx
    change (∑ i : Fin 4, diff (diff (uSmooth-w) i) i x) = fSmooth x - lap w x
    calc
      _ = (∑ i : Fin 4, diff (diff uSmooth i) i x) - ∑ i : Fin 4, diff (diff w i) i x := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun i _ => hess_sub hu' hw.contDiffOn i i hx
      _ = _ := by
        have hRead : (∑ i : Fin 4, diff (diff w i) i x) = lap w x :=
          Finset.sum_congr rfl fun i _ => hess_global hw i i hx
        rw [hRead]
        exact congrArg (fun s : ℝ => s - lap w x) (huLap hx)
  have hValueE : ((((inverse e).val.val 0 : Body)) : E → ℝ) =ᵐ[volB] v := by
    rw [hInverseE]
    change ⇑((u.val 0 : Body) - (slots 0 : Body)) =ᵐ[volB] v
    exact (Lp.coeFn_sub _ _).trans (huValue.sub hSlots0)
  have hNormValue : N₂ v = ‖((inverse e).val.val 0 : Body)‖ := by
    rw [Lp.norm_def, eLpNorm_congr_ae hValueE]
  have hNormBody : N₂ (fSmooth - lap w) = ‖fE‖ := by
    rw [Lp.norm_def, eLpNorm_congr_ae hBodyE]
  have hNormE : ‖e‖ = ‖fE‖ := by
    change ‖e.val‖ = _
    rw [WithLp.prod_norm_eq_of_L2]
    change Real.sqrt (‖fE‖ ^ 2 + ‖hE‖ ^ 2) = ‖fE‖
    rw [hEFlux, norm_zero, zero_pow (by decide), add_zero, Real.sqrt_sq_eq_abs, abs_of_nonneg (norm_nonneg _)]
  have hEstimate₂ : N₂ v ≤ inverseBound * N₂ (fSmooth - lap w) := by
    rw [hNormValue,hNormBody,← hNormE]
    exact (PiLp.norm_apply_le _ _).trans (hSolve e).2.1
  obtain ⟨_,_,_,hLapP,_,hEstimate⟩ := hHom v hv hvNormal
  have hLapP' : MemLp (fSmooth - lap w) ep volB := hLapP.ae_eq (ae_closed.mono hvLap)
  have hEstimateP : W₂ p v ≤ K * (1 + inverseBound * L) * N p (fSmooth - lap w) := by
    have hh₁ : W₂ p v ≤ K * (N p (fSmooth - lap w) + N₂ v) := by
      rw [← norm_eq_on_closed hvLap]
      exact hEstimate
    have hComp : N₂ (fSmooth - lap w) ≤ L * N p (fSmooth - lap w) :=
      volume_compare hV' htwo hLapP'
    have hh₂ := hEstimate₂.trans (mul_le_mul_of_nonneg_left hComp hInv)
    have hh₃ : K * (N p (fSmooth - lap w) + N₂ v) ≤
        K * (N p (fSmooth - lap w) + inverseBound * (L * N p (fSmooth - lap w))) :=
      mul_le_mul_of_nonneg_left (add_le_add_right hh₂ _) hK.le
    calc
      _ ≤ _ := hh₁.trans hh₃
      _ = _ := by ring
  have hLapW : EqOn (lap w) (lapWithin lift) closed := by
    intro x hx
    apply Finset.sum_congr rfl
    intro i _
    exact (hess_global hw i i hx).symm.trans (centered_hess hl m i i hx)
  have hForce : N p (fSmooth - lap w) ≤ N p fSmooth + W₂ p lift := by
    have hfp := memLp_on_closed fSmooth hf.continuous.continuousOn ep
    have hlw : ContDiff ℝ ∞ (lap w) := by
      unfold lap
      exact ContDiff.sum fun i _ => partial_smooth (partial_smooth hw i) i
    have hwp : MemLp (lap w) ep volB :=
      memLp_on_closed (lap w) hlw.continuous.continuousOn ep
    have hsum := size_add p hone hfp hwp.neg
    have hEq : N p (-(lap w)) = N p (lap w) := by simp only [N, eLpNorm_neg]
    rw [hEq, norm_eq_on_closed hLapW] at hsum
    exact hsum.trans (add_le_add_right (lapWithin_le_W₂ hone hl.contDiffOn) _)
  have hW : W₂ p w ≤ Cmean * W₂ p lift := by
    simpa only [Cmean, meanFactor_eq_two hone hV'] using centered_W₂ hone hV' hl
  have hvw : v + w = uSmooth := sub_add_cancel uSmooth w
  have hTri := physical_triangle hone hv hw.contDiffOn
  rw [hvw] at hTri
  have hNnonneg := size_nonneg p fSmooth
  have hPref : 0 ≤ K * (1 + inverseBound * L) := by positivity
  calc
    W₂ p uSmooth ≤ W₂ p v + W₂ p w := hTri
    _ ≤ K * (1 + inverseBound * L) * (N p fSmooth + W₂ p lift) +
        Cmean * (N p fSmooth + W₂ p lift) :=
      add_le_add (hEstimateP.trans (mul_le_mul_of_nonneg_left hForce hPref))
        (hW.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hNnonneg) (zero_le_one.trans hCmean)))
    _ = Ktotal * (N p fSmooth + W₂ p lift) := by dsimp only [Ktotal]; ring


#eval IO.eprintln "B1048:SOURCE_EOF:NOT_PASS"

end KnotHolonomy.ProofExecution20261113.OriginalSmoothNeumannInverseIsBoundedByItsActualNormalLift
