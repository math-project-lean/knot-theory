import KnotHolonomy.ProofExecution20261113.OriginalASDActualNativeReferenceGradientAndCodifferential
import KnotHolonomy.ProofExecution20261113.OriginalASDHighNativeDomainHasItsPhysicalChartAndAffineConfiguration
import KnotHolonomy.ProofExecution20261113.OriginalASDNativeGaugeFirstJetAndOrbit
import KnotHolonomy.ProofExecution20261113.OriginalASDCompactLocalWeakJetsHaveOneSmoothPhysicalCore
import KnotHolonomy.ProofExecution20261113.OriginalASDNestedChartWindowsHaveTheirActualPhysicalMeasures

noncomputable section
open Set Function MeasureTheory Filter ContinuousLinearMap KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofExecution20261113
open scoped _root_.Topology ContDiff MeasureTheory ENNReal InnerProductSpace BigOperators Matrix.Norms.Elementwise Pointwise
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option linter.unusedVariables false
set_option linter.style.haveILetI false
set_option maxHeartbeats 600000

open KnotHolonomy.FullContracts20261013.ASDSectors

open Bundle Manifold KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open scoped Manifold

namespace KnotHolonomy.ProofExecution20261113.OriginalASDCompactRegularWeakAdjointJetsHaveTheirActualOrbifoldCore
universe u

/-! ## Section A: Pure Euclidean ordered weak jets and AGY54 covariant core approximation -/

private abbrev Coord := EuclideanSpace ℝ (Fin 4)
private abbrev Color (N : ℕ) := EuclideanSpace ℝ (Fin N)
private abbrev ColorOp (N : ℕ) := Color N →L[ℝ] Color N
private abbrev Dir := Fin 4
private abbrev Slots (k : ℕ) := Fin k → Dir
private abbrev Family (N : ℕ) := ∀ k : ℕ, Slots k → Coord → Color N
private abbrev L2Family (N : ℕ) (M : Measure Coord) := ∀ k : ℕ, Slots k → Lp (Color N) 2 M
private abbrev dir (i : Dir) : Coord := EuclideanSpace.single i (1 : ℝ)

private abbrev delta {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (i : Dir) (v : Coord → F) (x : Coord) : F :=
  fderiv ℝ v x (dir i)

private abbrev deltaWord {N : ℕ} (w : List Dir) (v : Coord → Color N) : Coord → Color N :=
  w.foldr (fun i f => fun x => delta i f x) v

private abbrev TestOn {N : ℕ} (S : Set Coord) (v : Coord → Color N) : Prop :=
  ContDiff ℝ ∞ v ∧ HasCompactSupport v ∧ tsupport v ⊆ S

private abbrev pair {N : ℕ} (M : Measure Coord) (f g : Coord → Color N) : ℝ :=
  ∫ x, inner ℝ (f x) (g x) ∂M

private theorem basisFun_eq_dir (i : Dir) :
    EuclideanSpace.basisFun (Fin 4) ℝ i = dir i := by
  ext j
  simp [EuclideanSpace.basisFun_apply, dir]

private theorem piLp_sum_ofLp {N : ℕ} {ι : Type*} (s : Finset ι) (f : ι → Color N) (k : Fin N) :
    (∑ u ∈ s, f u).ofLp k = ∑ u ∈ s, (f u).ofLp k := by
  exact map_sum (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin N => ℝ) k) f s

private theorem fn_congr_len {α : Type*} (X : ∀ k : ℕ, Slots k → α)
    {k₁ k₂ : ℕ} (hk : k₁ = k₂) {w₁ : Slots k₁} {w₂ : Slots k₂}
    (hw : ∀ i : Fin k₁, w₁ i = w₂ (Fin.cast hk i)) :
    X k₁ w₁ = X k₂ w₂ := by
  subst hk
  congr 1
  funext i
  exact hw i

private theorem cons_get (i : Dir) (w : List Dir) : (i :: w).get = Fin.cons i w.get := by
  funext j
  refine Fin.cases ?_ (fun a => ?_) j <;> rfl

private theorem closedBall_in_openBox {radius : ℝ} (hr : radius < Real.pi) :
    Metric.closedBall (0 : Coord) radius ⊆
      {x : Coord | ∀ i : Fin 4, x.ofLp i ∈ Set.Ioo (-Real.pi) Real.pi} := by
  intro x hx i
  have hnorm : ‖x‖ ≤ radius := by simpa [Metric.mem_closedBall, dist_zero_right] using hx
  have hi : |x.ofLp i| < Real.pi := by
    rw [← Real.norm_eq_abs]
    exact ((PiLp.norm_apply_le x i).trans hnorm).trans_lt hr
  exact abs_lt.mp hi

private theorem deriv_smooth {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U : Set Coord} (hU : IsOpen U) {f : Coord → F}
    (hf : ContDiffOn ℝ ∞ f U) (i : Dir) : ContDiffOn ℝ ∞ (delta i f) U :=
  (hf.fderiv_of_isOpen hU (show (∞ : ℕ∞ω) + 1 ≤ (∞ : ℕ∞ω) by simp)).clm_apply contDiffOn_const

private theorem deltaWord_smooth {N : ℕ} (v : Coord → Color N) (hv : ContDiff ℝ ∞ v)
    (w : List Dir) : ContDiff ℝ ∞ (deltaWord w v) := by
  induction w with
  | nil => exact hv
  | cons i w ih =>
      exact (ih.fderiv_right (show (∞ : ℕ∞ω) + 1 ≤ (∞ : ℕ∞ω) by simp)).clm_apply contDiff_const

private theorem local_supported_test {N : ℕ} {U S : Set Coord} (hU : IsOpen U) (hSU : S ⊆ U)
    {f v : Coord → Color N} (hf : ContDiffOn ℝ ∞ f U) (hv : TestOn S v)
    (hs : tsupport f ⊆ tsupport v) : TestOn S f := by
  refine ⟨?_, hv.2.1.of_isClosed_subset (isClosed_tsupport _) hs, hs.trans hv.2.2⟩
  apply contDiff_iff_contDiffAt.mpr
  intro x
  by_cases hx : x ∈ U
  · exact (hf x hx).contDiffAt (hU.mem_nhds hx)
  · apply (contDiffAt_const (c := (0 : Color N))).congr_of_eventuallyEq
    filter_upwards [(isClosed_tsupport f).isOpen_compl.mem_nhds
      (fun h => hx (hSU (hv.2.2 (hs h))))] with y hy
    exact image_eq_zero_of_notMem_tsupport hy

private theorem test_delta {N : ℕ} {S : Set Coord} {v : Coord → Color N}
    (hv : TestOn S v) (i : Dir) : TestOn S (delta i v) := by
  have hts : tsupport (delta i v) ⊆ tsupport v := tsupport_fderiv_apply_subset ℝ (dir i)
  exact ⟨(hv.1.fderiv_right (by simp)).clm_apply contDiff_const,
    hv.2.1.of_isClosed_subset (isClosed_tsupport _) hts, hts.trans hv.2.2⟩

private theorem test_operator {N : ℕ} {U S : Set Coord} (hU : IsOpen U) (hSU : S ⊆ U)
    {a : Coord → ColorOp N} (ha : ContDiffOn ℝ ∞ a U) {v : Coord → Color N}
    (hv : TestOn S v) : TestOn S (fun x => a x (v x)) := by
  apply local_supported_test hU hSU (ha.clm_apply hv.1.contDiffOn) hv
  apply closure_minimal ?_ (isClosed_tsupport v)
  intro x hx
  by_contra hy
  exact hx (by change a x (v x) = 0; rw [image_eq_zero_of_notMem_tsupport hy, map_zero])

private theorem pair_integrable {N : ℕ} {M : Measure Coord} {f g : Coord → Color N}
    (hf : MemLp f 2 M) (hg : MemLp g 2 M) :
    Integrable (fun x => inner ℝ (f x) (g x)) M := by
  refine (L2.integrable_inner (𝕜 := ℝ) (hf.toLp f) (hg.toLp g)).congr ?_
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x hx hy
  change inner ℝ ((hf.toLp f) x) ((hg.toLp g) x) = _
  rw [hx, hy]

private theorem pair_left {N : ℕ} {M : Measure Coord} {f f' g : Coord → Color N}
    (h : f =ᵐ[M] f') : pair M f g = pair M f' g :=
  integral_congr_ae (h.mono fun x hx => congrArg (fun a => inner ℝ a (g x)) hx)

private theorem pair_right {N : ℕ} {M : Measure Coord} {f g g' : Coord → Color N}
    (h : g =ᵐ[M] g') : pair M f g = pair M f g' :=
  integral_congr_ae (h.mono fun x hx => congrArg (inner ℝ (f x)) hx)

private theorem pair_add_left {N : ℕ} {M : Measure Coord} {f g v : Coord → Color N}
    (hf : MemLp f 2 M) (hg : MemLp g 2 M) (hv : MemLp v 2 M) :
    pair M (fun x => f x + g x) v = pair M f v + pair M g v := by
  simp only [pair, inner_add_left]
  exact integral_add (pair_integrable hf hv) (pair_integrable hg hv)

private theorem pair_add_right {N : ℕ} {M : Measure Coord} {f v w : Coord → Color N}
    (hf : MemLp f 2 M) (hv : MemLp v 2 M) (hw : MemLp w 2 M) :
    pair M f (fun x => v x + w x) = pair M f v + pair M f w := by
  simp only [pair, inner_add_right]
  exact integral_add (pair_integrable hf hv) (pair_integrable hf hw)

private theorem pair_sum {N : ℕ} {M : Measure Coord} {n : ℕ}
    {f : Fin n → Coord → Color N} {v : Coord → Color N}
    (hf : ∀ j, MemLp (f j) 2 M) (hv : MemLp v 2 M) :
    pair M (fun x => ∑ j, f j x) v = ∑ j, pair M (f j) v := by
  simp only [pair, sum_inner]
  exact integral_finsetSum _ (fun j _ => pair_integrable (hf j) hv)

private theorem operator_mem_ball {N : ℕ} {radius : ℝ} {U : Set Coord}
    (hClosed : Metric.closedBall (0 : Coord) radius ⊆ U)
    {a : Coord → ColorOp N} (ha : ContinuousOn a U)
    {f : Coord → Color N} (hf : MemLp f 2 ((volume : Measure Coord).restrict (Metric.ball 0 radius))) :
    MemLp (fun x => a x (f x)) 2 ((volume : Measure Coord).restrict (Metric.ball 0 radius)) := by
  let B := Metric.ball (0 : Coord) radius
  let μB := (volume : Measure Coord).restrict B
  obtain ⟨K, hK⟩ := (isCompact_closedBall (0 : Coord) radius).exists_bound_of_continuousOn
    (ha.mono hClosed)
  have hBU : B ⊆ U := Metric.ball_subset_closedBall.trans hClosed
  have ham : AEStronglyMeasurable a μB :=
    (ha.mono hBU).aestronglyMeasurable Metric.isOpen_ball.measurableSet
  have he : Continuous (fun p : ColorOp N × Color N => p.1 p.2) :=
    continuous_fst.clm_apply continuous_snd
  apply hf.of_le_mul (c := K) (he.comp_aestronglyMeasurable (ham.prodMk hf.aestronglyMeasurable))
  filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with x hx
  exact ((a x).le_opNorm (f x)).trans
    (mul_le_mul_of_nonneg_right (hK x (Metric.ball_subset_closedBall hx)) (norm_nonneg _))

private def realAdjoint (N : ℕ) : ColorOp N →L[ℝ] ColorOp N := by
  let e := ContinuousLinearMap.adjoint (𝕜 := ℝ) (E := Color N) (F := Color N)
  refine { toFun := fun a => e a, map_add' := e.map_add, map_smul' := ?_, cont := e.continuous }
  intro c a
  simp

private theorem adjoint_pair {N : ℕ} (M : Measure Coord) (a : Coord → ColorOp N)
    (f v : Coord → Color N) :
    pair M f (fun x => realAdjoint N (a x) (v x)) = pair M (fun x => a x (f x)) v :=
  integral_congr_ae (Eventually.of_forall fun x => (a x).adjoint_inner_right (f x) (v x))

private structure WeakPair (N : ℕ) (radius : ℝ) (i : Dir) (f g : Coord → Color N) : Prop where
  mem_val : MemLp f 2 ((volume : Measure Coord).restrict (Metric.ball 0 radius))
  mem_deriv : MemLp g 2 ((volume : Measure Coord).restrict (Metric.ball 0 radius))
  eqn : ∀ v, TestOn (Metric.ball (0 : Coord) radius) v →
    pair ((volume : Measure Coord).restrict (Metric.ball 0 radius)) g v =
      -pair ((volume : Measure Coord).restrict (Metric.ball 0 radius)) f (delta i v)

private theorem ball_isFiniteMeasure (radius : ℝ) :
    IsFiniteMeasure ((volume : Measure Coord).restrict (Metric.ball (0 : Coord) radius)) :=
  isFiniteMeasure_restrict.mpr
    ((measure_mono Metric.ball_subset_closedBall).trans_lt
      (isCompact_closedBall (0 : Coord) radius).measure_lt_top).ne

private theorem WeakPair.add {N : ℕ} {radius : ℝ} {i : Dir} {f g df dg : Coord → Color N}
    (h : WeakPair N radius i f df) (h' : WeakPair N radius i g dg) :
    WeakPair N radius i (fun x => f x + g x) (fun x => df x + dg x) := by
  haveI := ball_isFiniteMeasure radius
  refine ⟨h.mem_val.add h'.mem_val, h.mem_deriv.add h'.mem_deriv, fun v hv => ?_⟩
  have ht := test_delta hv i
  rw [pair_add_left h.mem_deriv h'.mem_deriv (hv.1.continuous.memLp_of_hasCompactSupport hv.2.1),
    pair_add_left h.mem_val h'.mem_val (ht.1.continuous.memLp_of_hasCompactSupport ht.2.1),
    h.eqn v hv, h'.eqn v hv, neg_add]

private theorem WeakPair.sum {N : ℕ} {radius : ℝ} {i : Dir} {n : ℕ}
    {f g : Fin n → Coord → Color N} (h : ∀ j, WeakPair N radius i (f j) (g j)) :
    WeakPair N radius i (fun x => ∑ j, f j x) (fun x => ∑ j, g j x) := by
  haveI := ball_isFiniteMeasure radius
  refine ⟨memLp_finsetSum _ (fun j _ => (h j).mem_val),
    memLp_finsetSum _ (fun j _ => (h j).mem_deriv), fun v hv => ?_⟩
  have ht := test_delta hv i
  rw [pair_sum (fun j => (h j).mem_deriv) (hv.1.continuous.memLp_of_hasCompactSupport hv.2.1),
    pair_sum (fun j => (h j).mem_val) (ht.1.continuous.memLp_of_hasCompactSupport ht.2.1),
    ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl (fun j _ => (h j).eqn v hv)

private theorem WeakPair.apply_coeff {N : ℕ} {radius : ℝ} {U : Set Coord}
    (hU : IsOpen U) (hClosed : Metric.closedBall (0 : Coord) radius ⊆ U)
    {i : Dir} {f df : Coord → Color N} (h : WeakPair N radius i f df)
    {a : Coord → ColorOp N} (ha : ContDiffOn ℝ ∞ a U) :
    WeakPair N radius i (fun x => a x (f x)) (fun x => a x (df x) + delta i a x (f x)) := by
  haveI := ball_isFiniteMeasure radius
  let B := Metric.ball (0 : Coord) radius
  let μB := (volume : Measure Coord).restrict B
  have hBU : B ⊆ U := Metric.ball_subset_closedBall.trans hClosed
  have hd := deriv_smooth hU ha i
  have hfa := operator_mem_ball hClosed ha.continuousOn h.mem_val
  have hdfa := operator_mem_ball hClosed ha.continuousOn h.mem_deriv
  have hfda := operator_mem_ball hClosed hd.continuousOn h.mem_val
  refine ⟨hfa, hdfa.add hfda, fun v hv => ?_⟩
  have haA : ContDiffOn ℝ ∞ (fun x => realAdjoint N (a x)) U :=
    (realAdjoint N).contDiff.comp_contDiffOn ha
  have hdA : ContDiffOn ℝ ∞ (fun x => realAdjoint N (delta i a x)) U :=
    (realAdjoint N).contDiff.comp_contDiffOn hd
  have hTest := test_operator hU hBU haA hv
  have hTestD := test_delta hv i
  have hV : MemLp v 2 μB := hv.1.continuous.memLp_of_hasCompactSupport hv.2.1
  have hL : MemLp (fun x => realAdjoint N (a x) (delta i v x)) 2 μB :=
    operator_mem_ball hClosed haA.continuousOn
      (hTestD.1.continuous.memLp_of_hasCompactSupport hTestD.2.1)
  have hR : MemLp (fun x => realAdjoint N (delta i a x) (v x)) 2 μB :=
    operator_mem_ball hClosed hdA.continuousOn hV
  have hEq : delta i (fun x => realAdjoint N (a x) (v x)) =ᵐ[μB]
      fun x => realAdjoint N (a x) (delta i v x) + realAdjoint N (delta i a x) (v x) := by
    filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with x hx
    have hxu := hBU hx
    have haD : DifferentiableAt ℝ a x :=
      ((ha x hxu).contDiffAt (hU.mem_nhds hxu)).differentiableAt (by simp)
    have hvD : DifferentiableAt ℝ v x := hv.1.differentiable (by simp) x
    have hD := (((realAdjoint N).hasFDerivAt.comp x haD.hasFDerivAt).clm_apply hvD.hasFDerivAt).fderiv
    exact DFunLike.congr_fun hD (dir i)
  have hWeak := h.eqn _ hTest
  rw [pair_right hEq, pair_add_right h.mem_val hL hR, adjoint_pair μB a df v,
    adjoint_pair μB a f (delta i v), adjoint_pair μB (delta i a) f v] at hWeak
  rw [pair_add_left hdfa hfda hV]
  linarith

private inductive Formula (N : ℕ) where
  | slot (k : ℕ) (w : Slots k)
  | add (p q : Formula N)
  | apply (a : Coord → ColorOp N) (p : Formula N)
  | sum (n : ℕ) (p : Fin n → Formula N)

private def Formula.eval {N : ℕ} : Formula N → Family N → Coord → Color N
  | .slot k w, T => T k w
  | .add p q, T => fun x => p.eval T x + q.eval T x
  | .apply a p, T => fun x => a x (p.eval T x)
  | .sum n p, T => fun x => ∑ j : Fin n, (p j).eval T x

private inductive Legal {N : ℕ} (U : Set Coord) (n : ℕ) : Formula N → Prop where
  | slot (k : ℕ) (w : Slots k) (hk : k ≤ n) : Legal U n (.slot k w)
  | add {p q} : Legal U n p → Legal U n q → Legal U n (.add p q)
  | apply {a p} : ContDiffOn ℝ ∞ a U → Legal U n p → Legal U n (.apply a p)
  | sum {s : ℕ} {p : Fin s → Formula N} : (∀ j, Legal U n (p j)) → Legal U n (.sum s p)

private def Formula.deriv {N : ℕ} (step : Dir → (k : ℕ) → Slots k → Formula N) (i : Dir) :
    Formula N → Formula N
  | .slot k w => step i k w
  | .add p q => .add (p.deriv step i) (q.deriv step i)
  | .apply a p => .add (.apply a (p.deriv step i)) (.apply (delta i a) p)
  | .sum n p => .sum n (fun j => (p j).deriv step i)

private theorem Legal.raise {N : ℕ} {U : Set Coord} {n m : ℕ} {p : Formula N}
    (hp : Legal U n p) (hnm : n ≤ m) : Legal U m p := by
  induction hp with
  | slot k w hk => exact .slot k w (hk.trans hnm)
  | add _ _ ih ih' => exact .add ih ih'
  | apply ha _ ih => exact .apply ha ih
  | sum _ ih => exact .sum ih

private theorem Legal.derive {N : ℕ} {U : Set Coord} {n : ℕ} {p : Formula N} (hp : Legal U n p)
    (hU : IsOpen U) {step : Dir → (k : ℕ) → Slots k → Formula N} {i : Dir}
    (hs : ∀ k, k ≤ n → ∀ w, Legal U (n + 1) (step i k w)) :
    Legal U (n + 1) (p.deriv step i) := by
  induction hp with
  | slot k w hk => exact hs k hk w
  | add _ _ ih ih' => exact .add ih ih'
  | apply ha hp ih =>
      exact .add (.apply ha ih) (.apply (deriv_smooth hU ha i) (hp.raise (Nat.le_succ n)))
  | sum _ ih => exact .sum ih

private theorem eval_mem {N : ℕ} {radius : ℝ} {U : Set Coord}
    (hClosed : Metric.closedBall (0 : Coord) radius ⊆ U)
    {n : ℕ} {p : Formula N} (hp : Legal U n p)
    (T : L2Family N ((volume : Measure Coord).restrict (Metric.ball 0 radius))) :
    MemLp (p.eval (fun k w x => T k w x)) 2
      ((volume : Measure Coord).restrict (Metric.ball 0 radius)) := by
  induction hp with
  | slot k w _ => exact Lp.memLp (T k w)
  | add _ _ ih ih' => exact ih.add ih'
  | apply ha _ ih => exact operator_mem_ball hClosed ha.continuousOn ih
  | sum _ ih => exact memLp_finsetSum _ (fun j _ => ih j)

private def value {N : ℕ} {radius : ℝ} {U : Set Coord}
    (hClosed : Metric.closedBall (0 : Coord) radius ⊆ U)
    {n : ℕ} {p : Formula N} (hp : Legal U n p)
    (T : L2Family N ((volume : Measure Coord).restrict (Metric.ball 0 radius))) :
    Lp (Color N) 2 ((volume : Measure Coord).restrict (Metric.ball 0 radius)) :=
  (eval_mem hClosed hp T).toLp (p.eval (fun k w x => T k w x))

private theorem value_ae {N : ℕ} {radius : ℝ} {U : Set Coord}
    (hClosed : Metric.closedBall (0 : Coord) radius ⊆ U)
    {n : ℕ} {p : Formula N} (hp : Legal U n p)
    (T : L2Family N ((volume : Measure Coord).restrict (Metric.ball 0 radius))) :
    (fun x => value hClosed hp T x) =ᵐ[(volume : Measure Coord).restrict (Metric.ball 0 radius)]
      p.eval (fun k w x => T k w x) :=
  (eval_mem hClosed hp T).coeFn_toLp

private theorem eval_agrees {N : ℕ} {M : Measure Coord} {U : Set Coord} {n : ℕ} {p : Formula N}
    (hp : Legal U n p) {T S : Family N} (hTS : ∀ k, k ≤ n → ∀ w, T k w =ᵐ[M] S k w) :
    p.eval T =ᵐ[M] p.eval S := by
  induction hp with
  | slot k w hk => exact hTS k hk w
  | add _ _ ih ih' =>
      filter_upwards [ih, ih'] with x hx hy
      simp only [Formula.eval, hx, hy]
  | apply _ _ ih =>
      filter_upwards [ih] with x hx
      simp only [Formula.eval, hx]
  | sum _ ih =>
      filter_upwards [ae_all_iff.2 ih] with x hx
      exact Finset.sum_congr rfl (fun j _ => hx j)

private theorem eval_zero_outside {N : ℕ} {M : Measure Coord} {U Q : Set Coord}
    {n : ℕ} {p : Formula N} (hp : Legal U n p) {T : Family N}
    (hZ : ∀ k, k ≤ n → ∀ w, ∀ᵐ x ∂M, x ∉ Q → T k w x = 0) :
    ∀ᵐ x ∂M, x ∉ Q → p.eval T x = 0 := by
  induction hp with
  | slot k w hk => exact hZ k hk w
  | add _ _ ih ih' =>
      filter_upwards [ih, ih'] with x hx hy hQ
      simp only [Formula.eval, hx hQ, hy hQ, add_zero]
  | apply _ _ ih =>
      filter_upwards [ih] with x hx hQ
      simp only [Formula.eval, hx hQ, map_zero]
  | sum _ ih =>
      filter_upwards [ae_all_iff.2 ih] with x hx hQ
      change ∑ j, _ = 0
      exact Finset.sum_eq_zero fun j _ => hx j hQ

private theorem eval_weak {N : ℕ} {radius : ℝ} {U : Set Coord}
    (hU : IsOpen U) (hClosed : Metric.closedBall (0 : Coord) radius ⊆ U)
    {n : ℕ} {p : Formula N} (hp : Legal U n p) {T : Family N} {i : Dir}
    {step : Dir → (k : ℕ) → Slots k → Formula N}
    (h : ∀ k, k ≤ n → ∀ w, WeakPair N radius i (T k w) ((step i k w).eval T)) :
    WeakPair N radius i (p.eval T) ((p.deriv step i).eval T) := by
  induction hp with
  | slot k w hk => exact h k hk w
  | add _ _ ih ih' => exact ih.add ih'
  | apply ha _ ih => exact ih.apply_coeff hU hClosed ha
  | sum _ ih => exact WeakPair.sum ih

private theorem eval_smooth {N : ℕ} {U : Set Coord} {n : ℕ} {p : Formula N} (hp : Legal U n p)
    {T : Family N} (ht : ∀ k, k ≤ n → ∀ w, ContDiffOn ℝ ∞ (T k w) U) :
    ContDiffOn ℝ ∞ (p.eval T) U := by
  induction hp with
  | slot k w hk => exact ht k hk w
  | add _ _ ih ih' => exact ih.add ih'
  | apply ha _ ih => exact ha.clm_apply ih
  | sum _ ih => exact ContDiffOn.sum (fun j _ => ih j)

private theorem eval_deriv {N : ℕ} {U : Set Coord} {n : ℕ} {p : Formula N} (hp : Legal U n p)
    (hU : IsOpen U) {T : Family N} (ht : ∀ k, k ≤ n → ∀ w, ContDiffOn ℝ ∞ (T k w) U)
    {i : Dir} {step : Dir → (k : ℕ) → Slots k → Formula N}
    (hs : ∀ k, k ≤ n → ∀ w x, x ∈ U → delta i (T k w) x = (step i k w).eval T x)
    {x : Coord} (hx : x ∈ U) :
    delta i (p.eval T) x = (p.deriv step i).eval T x := by
  have diffAt {f : Coord → Color N} (hf : ContDiffOn ℝ ∞ f U) : DifferentiableAt ℝ f x :=
    ((hf x hx).contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)
  induction hp with
  | slot k w hk => exact hs k hk w x hx
  | @add p q hp hq ih ih' =>
      change fderiv ℝ (fun y => p.eval T y + q.eval T y) x (dir i) = _
      rw [fderiv_fun_add (diffAt (eval_smooth hp ht)) (diffAt (eval_smooth hq ht)), add_apply]
      change delta i (p.eval T) x + delta i (q.eval T) x = _
      rw [ih, ih']
      rfl
  | @apply a p ha hp ih =>
      have hAd : DifferentiableAt ℝ a x :=
        ((ha x hx).contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)
      change fderiv ℝ (fun y => a y (p.eval T y)) x (dir i) = _
      rw [fderiv_clm_apply hAd (diffAt (eval_smooth hp ht)), add_apply]
      change a x (delta i (p.eval T) x) + delta i a x (p.eval T x) = _
      rw [ih]
      rfl
  | @sum s p hp ih =>
      change fderiv ℝ (fun y => ∑ j : Fin s, (p j).eval T y) x (dir i) = _
      rw [fderiv_fun_sum (fun j _ => diffAt (eval_smooth (hp j) ht)), sum_apply]
      exact Finset.sum_congr rfl (fun j _ => ih j)

private def coeffLp {N : ℕ} {radius : ℝ} {U : Set Coord}
    (hClosed : Metric.closedBall (0 : Coord) radius ⊆ U)
    {a : Coord → ColorOp N} (ha : ContinuousOn a U)
    (f : Lp (Color N) 2 ((volume : Measure Coord).restrict (Metric.ball 0 radius))) :
    Lp (Color N) 2 ((volume : Measure Coord).restrict (Metric.ball 0 radius)) :=
  (operator_mem_ball hClosed ha (Lp.memLp f)).toLp (fun x => a x (f x))

private theorem coeffLp_ae {N : ℕ} {radius : ℝ} {U : Set Coord}
    (hClosed : Metric.closedBall (0 : Coord) radius ⊆ U)
    {a : Coord → ColorOp N} (ha : ContinuousOn a U)
    (f : Lp (Color N) 2 ((volume : Measure Coord).restrict (Metric.ball 0 radius))) :
    (fun x => coeffLp hClosed ha f x) =ᵐ[(volume : Measure Coord).restrict (Metric.ball 0 radius)]
      fun x => a x (f x) :=
  (operator_mem_ball hClosed ha (Lp.memLp f)).coeFn_toLp

private theorem coeffLp_continuous {N : ℕ} {radius : ℝ} {U : Set Coord}
    (hClosed : Metric.closedBall (0 : Coord) radius ⊆ U)
    {a : Coord → ColorOp N} (ha : ContinuousOn a U) :
    Continuous (coeffLp hClosed ha) := by
  let μB := (volume : Measure Coord).restrict (Metric.ball (0 : Coord) radius)
  obtain ⟨K, hK⟩ := (isCompact_closedBall (0 : Coord) radius).exists_bound_of_continuousOn
    (ha.mono hClosed)
  let R : NNReal := ⟨max K 0, le_max_right _ _⟩
  have hBound : ∀ᵐ x ∂μB, ‖a x‖ ≤ (R : ℝ) :=
    (ae_restrict_mem Metric.isOpen_ball.measurableSet).mono fun x hx =>
      (hK x (Metric.ball_subset_closedBall hx)).trans (le_max_left _ _)
  apply (show LipschitzWith R (coeffLp hClosed ha) from ?_).continuous
  apply LipschitzWith.of_dist_le_mul
  intro f g
  let y := coeffLp hClosed ha f - coeffLp hClosed ha g
  let z := f - g
  have hyz : ∀ᵐ x ∂μB, ‖y x‖ ≤ (R : ℝ) * ‖z x‖ := by
    filter_upwards [hBound, Lp.coeFn_sub (coeffLp hClosed ha f) (coeffLp hClosed ha g),
      Lp.coeFn_sub f g, coeffLp_ae hClosed ha f, coeffLp_ae hClosed ha g] with x hb hy hz hf hg
    change ‖(coeffLp hClosed ha f - coeffLp hClosed ha g) x‖ ≤ (R : ℝ) * ‖(f - g) x‖
    rw [hy, hz, Pi.sub_apply, Pi.sub_apply, hf, hg, ← map_sub]
    exact ((a x).le_opNorm (f x - g x)).trans (mul_le_mul_of_nonneg_right hb (norm_nonneg _))
  have hE := eLpNorm_le_mul_eLpNorm_of_ae_le_mul (Lp.aestronglyMeasurable y) hyz 2
  have hFinite : ENNReal.ofReal (R : ℝ) * eLpNorm z 2 μB ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.memLp z).eLpNorm_ne_top
  rw [dist_eq_norm, dist_eq_norm]
  change ‖y‖ ≤ (R : ℝ) * ‖z‖
  rw [Lp.norm_def, Lp.norm_def]
  calc
    _ ≤ (ENNReal.ofReal (R : ℝ) * eLpNorm z 2 μB).toReal := ENNReal.toReal_mono hFinite hE
    _ = _ := by rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (show (0 : ℝ) ≤ (R : ℝ) from R.property)]

private theorem value_tendsto {N : ℕ} {radius : ℝ} {U : Set Coord}
    (hClosed : Metric.closedBall (0 : Coord) radius ⊆ U)
    {n : ℕ} {p : Formula N} (hp : Legal U n p)
    {T : ℕ → L2Family N ((volume : Measure Coord).restrict (Metric.ball 0 radius))}
    {L : L2Family N ((volume : Measure Coord).restrict (Metric.ball 0 radius))}
    (h : ∀ k, k ≤ n → ∀ w, Tendsto (fun j => T j k w) atTop (𝓝 (L k w))) :
    Tendsto (fun j => value hClosed hp (T j)) atTop (𝓝 (value hClosed hp L)) := by
  induction hp with
  | slot k w hk =>
      have hv (S : L2Family N _) : value hClosed (.slot k w hk) S = S k w :=
        Lp.ext (value_ae hClosed (.slot k w hk) S)
      simpa only [hv] using h k hk w
  | @add p q hp hq ih ih' =>
      have hv (S : L2Family N _) :
          value hClosed (.add hp hq) S = value hClosed hp S + value hClosed hq S := by
        apply Lp.ext
        filter_upwards [value_ae hClosed (.add hp hq) S, value_ae hClosed hp S,
          value_ae hClosed hq S, Lp.coeFn_add (value hClosed hp S) (value hClosed hq S)] with x hx hy hz hSum
        simpa only [Pi.add_apply, hy, hz, Formula.eval, hSum] using hx
      simpa only [hv] using ih.add ih'
  | @apply a p ha hp ih =>
      have hv (S : L2Family N _) :
          value hClosed (.apply ha hp) S = coeffLp hClosed ha.continuousOn (value hClosed hp S) := by
        apply Lp.ext
        filter_upwards [value_ae hClosed (.apply ha hp) S, value_ae hClosed hp S,
          coeffLp_ae hClosed ha.continuousOn (value hClosed hp S)] with x hx hy hz
        simpa only [Formula.eval, hz, hy] using hx
      rw [show (fun j => value hClosed (.apply ha hp) (T j)) =
        (fun j => coeffLp hClosed ha.continuousOn (value hClosed hp (T j))) from funext (fun j => hv (T j)),
        hv L]
      exact ((coeffLp_continuous hClosed ha.continuousOn).tendsto _).comp ih
  | @sum s p hp ih =>
      have hv (S : L2Family N _) : value hClosed (.sum hp) S = ∑ j, value hClosed (hp j) S := by
        apply Lp.ext
        filter_upwards [value_ae hClosed (.sum hp) S, ae_all_iff.2 (fun j => value_ae hClosed (hp j) S),
          Lp.coeFn_finsetSum Finset.univ (fun j => value hClosed (hp j) S)] with x hx hy hz
        rw [hx, hz, Finset.sum_apply]
        exact Finset.sum_congr rfl (fun j _ => (hy j).symm)
      simpa only [hv] using tendsto_finsetSum Finset.univ (fun j _ => ih j)

private abbrev minusId (N : ℕ) : ColorOp N := -(ContinuousLinearMap.id ℝ (Color N))

private abbrev corr {N : ℕ} (M : Dir → Coord → ColorOp N)
    (Γ : Coord → Dir → Dir → Dir → ℝ) (k : ℕ) (i : Dir)
    (w : Slots k) (T : Slots k → Color N) (x : Coord) : Color N :=
  M i x (T w) - ∑ s : Fin k, ∑ j : Dir, Γ x j i (w s) • T (Function.update w s j)

private def corrFormula {N : ℕ} (M : Dir → Coord → ColorOp N)
    (Γ : Coord → Dir → Dir → Dir → ℝ) (k : ℕ) (i : Dir)
    (w : Slots k) (base : Slots k → Formula N) : Formula N :=
  .add (.apply (M i) (base w))
    (.apply (fun _ => minusId N) (.sum k (fun s => .sum 4 (fun j =>
      .apply (fun x => Γ x j i (w s) • ContinuousLinearMap.id ℝ (Color N))
        (base (Function.update w s j))))))

private theorem corr_eval {N : ℕ} (M : Dir → Coord → ColorOp N)
    (Γ : Coord → Dir → Dir → Dir → ℝ) (k : ℕ) (i : Dir)
    (w : Slots k) (base : Slots k → Formula N) (T : Family N) (x : Coord) :
    (corrFormula M Γ k i w base).eval T x =
      corr M Γ k i w (fun a => (base a).eval T x) x := by
  simp only [corrFormula, Formula.eval, minusId, neg_apply, id_apply, smul_apply, sub_eq_add_neg]

private theorem corr_legal {N : ℕ} {U : Set Coord} {n : ℕ} {M : Dir → Coord → ColorOp N}
    {Γ : Coord → Dir → Dir → Dir → ℝ}
    (hM : ∀ i, ContDiffOn ℝ ∞ (M i) U)
    (hΓ : ∀ l i j, ContDiffOn ℝ ∞ (fun x => Γ x l i j) U)
    (k : ℕ) (i : Dir) (w : Slots k) {base : Slots k → Formula N}
    (hb : ∀ a, Legal U n (base a)) : Legal U n (corrFormula M Γ k i w base) :=
  .add (.apply (hM i) (hb w)) (.apply contDiffOn_const (.sum fun s =>
    .sum fun j => .apply ((hΓ j i (w s)).smul contDiffOn_const) (hb (Function.update w s j))))

private def covStep {N : ℕ} (M : Dir → Coord → ColorOp N)
    (Γ : Coord → Dir → Dir → Dir → ℝ) (i : Dir) (k : ℕ) (w : Slots k) : Formula N :=
  .add (.slot (k + 1) (Fin.cons i w))
    (.apply (fun _ => minusId N) (corrFormula M Γ k i w (Formula.slot k)))

private abbrev plainStep {N : ℕ} (i : Dir) (k : ℕ) (w : Slots k) : Formula N :=
  .slot (k + 1) (Fin.cons i w)

private theorem covStep_legal {N : ℕ} {U : Set Coord} {n : ℕ}
    {M : Dir → Coord → ColorOp N} {Γ : Coord → Dir → Dir → Dir → ℝ}
    (hM : ∀ i, ContDiffOn ℝ ∞ (M i) U)
    (hΓ : ∀ l i j, ContDiffOn ℝ ∞ (fun x => Γ x l i j) U)
    (i : Dir) (k : ℕ) (hk : k ≤ n) (w : Slots k) :
    Legal U (n + 1) (covStep M Γ i k w) :=
  .add (.slot (k + 1) (Fin.cons i w) (Nat.succ_le_succ hk))
    (.apply contDiffOn_const (corr_legal hM hΓ k i w
      (fun a => .slot k a (hk.trans (Nat.le_succ n)))))

private abbrev CovWeak {N : ℕ} (radius : ℝ) (M : Dir → Coord → ColorOp N)
    (Γ : Coord → Dir → Dir → Dir → ℝ) (m : ℕ) (T : Family N) : Prop :=
  let μB := (volume : Measure Coord).restrict (Metric.ball (0 : Coord) radius)
  ∀ k, k < m → ∀ (i : Dir) (w : Slots k) (v : Coord → Color N),
    TestOn (Metric.ball (0 : Coord) radius) v →
      pair μB (T (k + 1) (Fin.cons i w)) v =
        -pair μB (T k w) (delta i v) +
          pair μB (fun x => corr M Γ k i w (fun a => T k a x) x) v

private theorem covStep_weak {N : ℕ} {radius : ℝ} {U : Set Coord}
    (hClosed : Metric.closedBall (0 : Coord) radius ⊆ U)
    {M : Dir → Coord → ColorOp N} {Γ : Coord → Dir → Dir → Dir → ℝ}
    (hM : ∀ i, ContDiffOn ℝ ∞ (M i) U)
    (hΓ : ∀ l i j, ContDiffOn ℝ ∞ (fun x => Γ x l i j) U)
    {m : ℕ} (T : L2Family N ((volume : Measure Coord).restrict (Metric.ball 0 radius)))
    (hT : CovWeak radius M Γ m (fun k w x => T k w x))
    (k : ℕ) (hk : k < m) (i : Dir) (w : Slots k) :
    WeakPair N radius i (T k w) ((covStep M Γ i k w).eval (fun k w x => T k w x)) := by
  haveI := ball_isFiniteMeasure radius
  let μB := (volume : Measure Coord).restrict (Metric.ball (0 : Coord) radius)
  let f : Family N := fun k w x => T k w x
  let p := corrFormula M Γ k i w (Formula.slot k)
  have hCorr : MemLp (p.eval f) 2 μB :=
    eval_mem hClosed (corr_legal hM hΓ k i w (fun a => .slot k a le_rfl)) T
  refine ⟨Lp.memLp _, eval_mem hClosed (covStep_legal hM hΓ i k le_rfl w) T, fun v hv => ?_⟩
  have hTest : MemLp v 2 μB := hv.1.continuous.memLp_of_hasCompactSupport hv.2.1
  have hNeg : MemLp (fun x => -(p.eval f x)) 2 μB := hCorr.neg
  change pair μB (fun x => T (k + 1) (Fin.cons i w) x + -(p.eval f x)) v = _
  rw [pair_add_left (Lp.memLp _) hNeg hTest]
  have hMinus : pair μB (fun x => -(p.eval f x)) v = -pair μB (p.eval f) v := by
    simp only [pair, inner_neg_left]
    exact integral_neg _
  have hOld := hT k hk i w v hv
  rw [hMinus, hOld]
  have hCorrEq : pair μB (p.eval f) v =
      pair μB (fun x => corr M Γ k i w (fun a => T k a x) x) v :=
    pair_left (Eventually.of_forall (corr_eval M Γ k i w _ f))
  rw [hCorrEq, add_neg_cancel_right]

private def forward {N : ℕ} (M : Dir → Coord → ColorOp N)
    (Γ : Coord → Dir → Dir → Dir → ℝ) : (k : ℕ) → Slots k → Formula N
  | 0, w => .slot 0 w
  | k + 1, w => (forward M Γ k (Fin.tail w)).deriv (covStep M Γ) (w 0)

private def reverse {N : ℕ} (M : Dir → Coord → ColorOp N)
    (Γ : Coord → Dir → Dir → Dir → ℝ) : (k : ℕ) → Slots k → Formula N
  | 0, w => .slot 0 w
  | k + 1, w => .add ((reverse M Γ k (Fin.tail w)).deriv plainStep (w 0))
      (corrFormula M Γ k (w 0) (Fin.tail w) (reverse M Γ k))

private theorem forward_legal {N : ℕ} {U : Set Coord} (hU : IsOpen U)
    {M : Dir → Coord → ColorOp N} {Γ : Coord → Dir → Dir → Dir → ℝ}
    (hM : ∀ i, ContDiffOn ℝ ∞ (M i) U)
    (hΓ : ∀ l i j, ContDiffOn ℝ ∞ (fun x => Γ x l i j) U) :
    ∀ (k : ℕ) (w : Slots k), Legal U k (forward M Γ k w) := by
  intro k
  induction k with
  | zero => intro w; exact .slot 0 w le_rfl
  | succ k ih =>
      intro w
      exact (ih (Fin.tail w)).derive hU (fun s hs a => covStep_legal hM hΓ (w 0) s hs a)

private theorem reverse_legal {N : ℕ} {U : Set Coord} (hU : IsOpen U)
    {M : Dir → Coord → ColorOp N} {Γ : Coord → Dir → Dir → Dir → ℝ}
    (hM : ∀ i, ContDiffOn ℝ ∞ (M i) U)
    (hΓ : ∀ l i j, ContDiffOn ℝ ∞ (fun x => Γ x l i j) U) :
    ∀ (k : ℕ) (w : Slots k), Legal U k (reverse M Γ k w) := by
  intro k
  induction k with
  | zero => intro w; exact .slot 0 w le_rfl
  | succ k ih =>
      intro w
      exact .add ((ih (Fin.tail w)).derive hU (fun s hs a =>
        .slot (s + 1) (Fin.cons (w 0) a) (Nat.succ_le_succ hs)))
        ((corr_legal hM hΓ k (w 0) (Fin.tail w) ih).raise (Nat.le_succ k))

private def covJet {N : ℕ} (M : Dir → Coord → ColorOp N)
    (Γ : Coord → Dir → Dir → Dir → ℝ) :
    (k : ℕ) → (Coord → Color N) → Slots k → Coord → Color N
  | 0, v, _ => v
  | k + 1, v, w => fun x =>
      delta (w 0) (covJet M Γ k v (Fin.tail w)) x +
        corr M Γ k (w 0) (Fin.tail w) (fun a => covJet M Γ k v a x) x

private theorem covJet_contDiffOn {N : ℕ} {U : Set Coord} (hU : IsOpen U)
    {M : Dir → Coord → ColorOp N} {Γ : Coord → Dir → Dir → Dir → ℝ}
    (hM : ∀ i, ContDiffOn ℝ ∞ (M i) U)
    (hΓ : ∀ l i j, ContDiffOn ℝ ∞ (fun x => Γ x l i j) U)
    {v : Coord → Color N} (hv : ContDiff ℝ ∞ v) :
    ∀ (k : ℕ) (w : Slots k), ContDiffOn ℝ ∞ (covJet M Γ k v w) U := by
  intro k
  induction k with
  | zero => intro _; exact hv.contDiffOn
  | succ k ih =>
      intro w
      have hd := deriv_smooth hU (ih (Fin.tail w)) (w 0)
      have hm := (hM (w 0)).clm_apply (ih (Fin.tail w))
      have hs : ContDiffOn ℝ ∞ (fun x => ∑ s : Fin k, ∑ j : Dir,
          Γ x j (w 0) (Fin.tail w s) • covJet M Γ k v (Function.update (Fin.tail w) s j) x) U :=
        ContDiffOn.sum fun s _ => ContDiffOn.sum fun j _ =>
          (hΓ j (w 0) (Fin.tail w s)).smul (ih (Function.update (Fin.tail w) s j))
      exact hd.add (hm.sub hs)

private theorem reverse_smooth_value {N : ℕ} {U : Set Coord} (hU : IsOpen U)
    {M : Dir → Coord → ColorOp N} {Γ : Coord → Dir → Dir → Dir → ℝ}
    (hM : ∀ i, ContDiffOn ℝ ∞ (M i) U)
    (hΓ : ∀ l i j, ContDiffOn ℝ ∞ (fun x => Γ x l i j) U)
    (v : Coord → Color N) (hv : ContDiff ℝ ∞ v) :
    ∀ (k : ℕ) (w : Slots k) x, x ∈ U →
      (reverse M Γ k w).eval (fun _ a => deltaWord (List.ofFn a) v) x = covJet M Γ k v w x := by
  let F : Family N := fun _ a => deltaWord (List.ofFn a) v
  have hSmooth (k : ℕ) (w : Slots k) : ContDiffOn ℝ ∞ (F k w) U :=
    (deltaWord_smooth v hv (List.ofFn w)).contDiffOn
  have hPlain (i : Dir) (k : ℕ) (w : Slots k) (x : Coord) :
      delta i (F k w) x = (plainStep i k w).eval F x := by
    simp [F, Formula.eval]
  intro k
  induction k with
  | zero =>
      intro w x _
      change deltaWord (List.ofFn w) v x = v x
      simp
  | succ k ih =>
      intro w x hx
      let p := reverse M Γ k (Fin.tail w)
      have hDiff := eval_deriv (reverse_legal hU hM hΓ k (Fin.tail w)) hU
        (T := F) (fun s _ a => hSmooth s a) (step := plainStep) (i := w 0)
        (fun s _ a y _ => hPlain (w 0) s a y) hx
      have hg : p.eval F =ᶠ[𝓝 x] covJet M Γ k v (Fin.tail w) := by
        filter_upwards [hU.mem_nhds hx] with y hy
        exact ih (Fin.tail w) y hy
      have hD : delta (w 0) (p.eval F) x = delta (w 0) (covJet M Γ k v (Fin.tail w)) x :=
        congrArg (fun L : Coord →L[ℝ] Color N => L (dir (w 0))) (hg.fderiv_eq (𝕜 := ℝ))
      have hA : (fun a => (reverse M Γ k a).eval F x) =
          (fun a => covJet M Γ k v a x) := funext (fun a => ih a x hx)
      change (p.deriv plainStep (w 0)).eval F x +
        (corrFormula M Γ k (w 0) (Fin.tail w) (reverse M Γ k)).eval F x = _
      rw [← hDiff, hD, corr_eval, hA]
      rfl

private theorem separate_ball_by_agy54 {N : ℕ} {radius : ℝ} (hrad : 0 < radius)
    (hπ : radius < Real.pi) {f : Coord → Color N}
    (hf : MemLp f 2 ((volume : Measure Coord).restrict (Metric.ball 0 radius)))
    (hZero : ∀ v, TestOn (Metric.ball (0 : Coord) radius) v →
      pair ((volume : Measure Coord).restrict (Metric.ball 0 radius)) f v = 0) :
    ∀ᵐ x ∂((volume : Measure Coord).restrict (Metric.ball 0 radius)), f x = 0 := by
  let B := Metric.ball (0 : Coord) radius
  let μB := (volume : Measure Coord).restrict B
  have hQzero (n : ℕ) :
      ∀ᵐ x ∂((volume : Measure Coord).restrict (Metric.closedBall (0 : Coord) (radius * ((n : ℝ) + 1) / ((n : ℝ) + 2)))),
        f x = 0 := by
    let t : ℝ := radius * ((n : ℝ) + 1) / ((n : ℝ) + 2)
    have hlt : t < radius := by
      have hpos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
      rw [div_lt_iff₀ hpos]
      nlinarith
    let Q := Metric.closedBall (0 : Coord) t
    have hQB : Q ⊆ B := Metric.closedBall_subset_ball hlt
    obtain ⟨χ, η, hχS, hχK, hχB, hηS, hηK, hηB, _, _, hM⟩ :=
      OriginalASDCompactLocalWeakJetsHaveOneSmoothPhysicalCore.the_same_cutoff_local_weak_jets_have_one_compact_smooth_physical_core
        N 0 radius hrad (closedBall_in_openBox hπ) Q (isCompact_closedBall 0 t) hQB
    obtain ⟨_, _, hAll⟩ := hM 0
    obtain ⟨localJets, v, approx, hv, hWord, _⟩ := hAll (fun _ => hf.toLp f) (fun _ _ h => (Nat.not_lt_zero _ h).elim)
    obtain ⟨hSplit, _, hOnQ, hApproxEq, hTendsto⟩ := hWord [] le_rfl
    have hInnerZero (k : ℕ) : inner ℝ (localJets []) (approx [] k) = 0 := by
      rw [L2.inner_def]
      have hTest : TestOn B (fun x => χ x • v k x) := by
        have hts : tsupport (fun x => χ x • v k x) ⊆ tsupport χ := tsupport_smul_subset_left χ (v k)
        exact ⟨hχS.smul (hv k).1, hχK.of_isClosed_subset (isClosed_tsupport _) hts, hts.trans hχB⟩
      have hIntEq : (∫ x, inner ℝ (localJets [] x) (approx [] k x) ∂μB) =
          pair μB f (fun x => χ x • v k x) := by
        apply integral_congr_ae
        filter_upwards [hSplit, hApproxEq k, hf.coeFn_toLp] with x hS hA hF
        have hS' : localJets [] x = χ x • (hf.toLp f) x := by simpa using hS
        rw [hS', hA, hF]
        change inner ℝ (χ x • f x) (v k x) = inner ℝ (f x) (χ x • v k x)
        rw [real_inner_smul_left, real_inner_smul_right]
      rw [hIntEq, hZero _ hTest]
    have hLim : Tendsto (fun k => inner ℝ (localJets []) (approx [] k)) atTop
        (𝓝 (inner ℝ (localJets []) (localJets []))) :=
      (continuous_const.inner continuous_id).tendsto _ |>.comp hTendsto
    have hLim0 : Tendsto (fun k => inner ℝ (localJets []) (approx [] k)) atTop (𝓝 (0 : ℝ)) := by
      simp_rw [hInnerZero]
      exact tendsto_const_nhds
    have hSelf : inner ℝ (localJets []) (localJets []) = 0 := tendsto_nhds_unique hLim hLim0
    have hLJ0 : localJets [] = 0 := inner_self_eq_zero.mp hSelf
    have hμQ : μB.restrict Q = (volume : Measure Coord).restrict Q := Measure.restrict_restrict_of_subset hQB
    have hFae : (fun x => (hf.toLp f) x) =ᵐ[(volume : Measure Coord).restrict Q] f := by
      rw [← hμQ]
      exact ae_restrict_of_ae hf.coeFn_toLp
    have hL0 : (fun x => localJets [] x) =ᵐ[(volume : Measure Coord).restrict Q] fun _ => 0 := by
      rw [hLJ0, ← hμQ]
      exact ae_restrict_of_ae (Lp.coeFn_zero (Color N) 2 μB)
    filter_upwards [hOnQ, hFae, hL0] with x h1 h2 h3
    exact h2.symm.trans (h1.symm.trans h3)
  have hUnion : B = ⋃ n : ℕ, Metric.closedBall (0 : Coord) (radius * ((n : ℝ) + 1) / ((n : ℝ) + 2)) := by
    ext x
    simp only [B, Metric.mem_ball, mem_iUnion, Metric.mem_closedBall]
    constructor
    · intro hx
      obtain ⟨n, hn⟩ := exists_nat_gt (radius / (radius - dist x 0))
      refine ⟨n, ?_⟩
      have hpos : 0 < radius - dist x 0 := sub_pos.mpr hx
      have hden : (0 : ℝ) < (n : ℝ) + 2 := by positivity
      rw [le_div_iff₀ hden]
      have h1 : radius < (n : ℝ) * (radius - dist x 0) := (div_lt_iff₀ hpos).mp hn
      nlinarith
    · rintro ⟨n, hn⟩
      have hden : (0 : ℝ) < (n : ℝ) + 2 := by positivity
      have hlt : radius * ((n : ℝ) + 1) / ((n : ℝ) + 2) < radius := by
        rw [div_lt_iff₀ hden]
        nlinarith
      exact hn.trans_lt hlt
  rw [ae_restrict_iff' Metric.isOpen_ball.measurableSet]
  have hAll : ∀ᵐ x ∂(volume : Measure Coord), ∀ n : ℕ,
      x ∈ Metric.closedBall (0 : Coord) (radius * ((n : ℝ) + 1) / ((n : ℝ) + 2)) → f x = 0 :=
    ae_all_iff.mpr fun n => (ae_restrict_iff' Metric.isClosed_closedBall.measurableSet).mp (hQzero n)
  filter_upwards [hAll] with x hx hxB
  change x ∈ B at hxB
  rw [hUnion, mem_iUnion] at hxB
  obtain ⟨n, hn⟩ := hxB
  exact hx n hn

private theorem same_of_pairs_ball {N : ℕ} {radius : ℝ} (hrad : 0 < radius) (hπ : radius < Real.pi)
    {f g : Coord → Color N}
    (hf : MemLp f 2 ((volume : Measure Coord).restrict (Metric.ball 0 radius)))
    (hg : MemLp g 2 ((volume : Measure Coord).restrict (Metric.ball 0 radius)))
    (h : ∀ v, TestOn (Metric.ball (0 : Coord) radius) v →
      pair ((volume : Measure Coord).restrict (Metric.ball 0 radius)) f v =
        pair ((volume : Measure Coord).restrict (Metric.ball 0 radius)) g v) :
    f =ᵐ[(volume : Measure Coord).restrict (Metric.ball 0 radius)] g := by
  haveI := ball_isFiniteMeasure radius
  let μB := (volume : Measure Coord).restrict (Metric.ball (0 : Coord) radius)
  have he := separate_ball_by_agy54 hrad hπ (hf.sub hg) (by
    intro v hv
    have hvLp : MemLp v 2 μB := hv.1.continuous.memLp_of_hasCompactSupport hv.2.1
    have hSub : (fun x => inner ℝ ((f - g) x) (v x)) =
        fun x => inner ℝ (f x) (v x) - inner ℝ (g x) (v x) :=
      funext fun x => inner_sub_left (f x) (g x) (v x)
    rw [pair, hSub, integral_sub (pair_integrable hf hvLp) (pair_integrable hg hvLp)]
    change pair μB f v - pair μB g v = 0
    rw [h v hv, sub_self])
  exact he.mono fun x hx => sub_eq_zero.mp hx

private theorem reverse_recovers {N : ℕ} {radius : ℝ} (hrad : 0 < radius) (hπ : radius < Real.pi)
    {U : Set Coord} (hU : IsOpen U) (hClosed : Metric.closedBall (0 : Coord) radius ⊆ U)
    {M : Dir → Coord → ColorOp N} {Γ : Coord → Dir → Dir → Dir → ℝ}
    (hM : ∀ i, ContDiffOn ℝ ∞ (M i) U)
    (hΓ : ∀ l i j, ContDiffOn ℝ ∞ (fun x => Γ x l i j) U)
    {m : ℕ}
    (X T : L2Family N ((volume : Measure Coord).restrict (Metric.ball 0 radius)))
    (hZero : ∀ w, (fun x => X 0 w x) =ᵐ[(volume : Measure Coord).restrict (Metric.ball 0 radius)] fun x => T 0 w x)
    (hPlain : ∀ k, k < m → ∀ i w, WeakPair N radius i (X k w) (X (k + 1) (Fin.cons i w)))
    (hCov : CovWeak radius M Γ m (fun k w x => T k w x)) :
    ∀ k, k ≤ m → ∀ w,
      (reverse M Γ k w).eval (fun k w x => X k w x) =ᵐ[(volume : Measure Coord).restrict (Metric.ball 0 radius)]
        fun x => T k w x := by
  haveI := ball_isFiniteMeasure radius
  let μB := (volume : Measure Coord).restrict (Metric.ball (0 : Coord) radius)
  let F : Family N := fun k w x => X k w x
  intro k
  induction k with
  | zero => intro _ w; exact hZero w
  | succ k ih =>
      intro hk w
      let i := w 0
      let a := Fin.tail w
      have hw : Fin.cons i a = w := Fin.cons_self_tail w
      have hkm : k < m := Nat.lt_of_succ_le hk
      let p := reverse M Γ k a
      let c := corrFormula M Γ k i a (reverse M Γ k)
      have hP := eval_weak hU hClosed (reverse_legal hU hM hΓ k a)
        (step := plainStep) (i := i) (T := F)
        (fun s hs z => hPlain s (hs.trans_lt hkm) i z)
      have hCmem : MemLp (c.eval F) 2 μB :=
        eval_mem hClosed (corr_legal hM hΓ k i a (reverse_legal hU hM hΓ k)) X
      have hCeq : c.eval F =ᵐ[μB] fun x => corr M Γ k i a (fun z => T k z x) x := by
        have ha : ∀ z : Slots k, (reverse M Γ k z).eval F =ᵐ[μB] fun x => T k z x := ih hkm.le
        filter_upwards [ae_all_iff.2 ha] with x hx
        change (corrFormula M Γ k i a (reverse M Γ k)).eval F x = _
        rw [corr_eval, show (fun z => (reverse M Γ k z).eval F x) = (fun z => T k z x) from funext hx]
      apply same_of_pairs_ball hrad hπ (eval_mem hClosed (reverse_legal hU hM hΓ _ w) X) (Lp.memLp (T (k + 1) w))
      intro v hv
      have hvLp : MemLp v 2 μB := hv.1.continuous.memLp_of_hasCompactSupport hv.2.1
      change pair μB (fun x => (p.deriv plainStep i).eval F x + c.eval F x) v = pair μB (T (k + 1) w) v
      rw [pair_add_left hP.mem_deriv hCmem hvLp, hP.eqn v hv,
        pair_left (ih hkm.le a), pair_left hCeq, ← hw]
      exact (hCov k hkm i a v hv).symm

private theorem euclidean_compact_covariant_core_approx
    (N : ℕ) {radius r : ℝ} (hr : 0 < r) (hrlt : r < radius) (hπ : radius < Real.pi)
    {U : Set Coord} (hU : IsOpen U) (hClosed : Metric.closedBall (0 : Coord) radius ⊆ U)
    {M : Dir → Coord → ColorOp N} {Γ : Coord → Dir → Dir → Dir → ℝ}
    (hM : ∀ i, ContDiffOn ℝ ∞ (M i) U)
    (hΓ : ∀ l i j, ContDiffOn ℝ ∞ (fun x => Γ x l i j) U)
    (order : ℕ)
    (T : L2Family N ((volume : Measure Coord).restrict (Metric.ball 0 radius)))
    (hCov : CovWeak radius M Γ order (fun k w x => T k w x))
    (hZeroOut : ∀ k, k ≤ order → ∀ w,
      ∀ᵐ x ∂((volume : Measure Coord).restrict (Metric.ball 0 radius)),
        x ∉ Metric.closedBall (0 : Coord) r → T k w x = 0) :
    ∃ (K_η : Set Coord) (v : ℕ → Coord → Color N),
      IsCompact K_η ∧ K_η ⊆ Metric.ball (0 : Coord) radius ∧
      (∀ n, ContDiff ℝ ∞ (v n) ∧ HasCompactSupport (v n) ∧ tsupport (v n) ⊆ K_η) ∧
      ∀ k, k ≤ order → ∀ w : Slots k,
        Tendsto (fun n => eLpNorm (fun z => covJet M Γ k (v n) w z - T k w z) 2
          ((volume : Measure Coord).restrict (Metric.ball 0 radius))) atTop (𝓝 0) := by
  let B := Metric.ball (0 : Coord) radius
  let Q := Metric.closedBall (0 : Coord) r
  let μB := (volume : Measure Coord).restrict B
  have hrad : 0 < radius := hr.trans hrlt
  have hQB : Q ⊆ B := Metric.closedBall_subset_ball hrlt
  let X : L2Family N μB := fun k w => value hClosed (forward_legal hU hM hΓ k w) T
  have hXae (k : ℕ) (w : Slots k) :
      (fun x => X k w x) =ᵐ[μB] (forward M Γ k w).eval (fun k w x => T k w x) :=
    value_ae hClosed (forward_legal hU hM hΓ k w) T
  have hXzero (w : Slots 0) : (fun x => X 0 w x) =ᵐ[μB] fun x => T 0 w x := hXae 0 w
  have hXweak (k : ℕ) (hk : k < order) (i : Dir) (w : Slots k) :
      WeakPair N radius i (X k w) (X (k + 1) (Fin.cons i w)) := by
    have hFw := eval_weak hU hClosed (forward_legal hU hM hΓ k w)
      (step := covStep M Γ) (i := i)
      (fun s hs a => covStep_weak hClosed hM hΓ T hCov s (hs.trans_lt hk) i a)
    have hFw' : WeakPair N radius i ((forward M Γ k w).eval (fun k w x => T k w x))
        ((forward M Γ (k + 1) (Fin.cons i w)).eval (fun k w x => T k w x)) := by
      simpa only [forward, Fin.cons_zero, Fin.tail_cons] using hFw
    refine ⟨Lp.memLp _, Lp.memLp _, fun v hv => ?_⟩
    rw [pair_left (hXae (k + 1) (Fin.cons i w)), pair_left (hXae k w)]
    exact hFw'.eqn v hv
  have hXout (k : ℕ) (hk : k ≤ order) (w : Slots k) : ∀ᵐ x ∂μB, x ∉ Q → X k w x = 0 := by
    have hEv := eval_zero_outside (Q := Q) (forward_legal hU hM hΓ k w)
      (fun s hs a => hZeroOut s (hs.trans hk) a)
    filter_upwards [hXae k w, hEv] with x hx hev hQ
    exact hx.trans (hev hQ)
  let jets : List Dir → Lp (Color N) 2 μB := fun word => X word.length word.get
  have hJetsWeak (word : List Dir) (i : Dir) (hw : word.length < order) (v : Coord → Color N)
      (hv : TestOn B v) :
      (∫ x, inner ℝ (jets (i :: word) x) (v x) ∂μB) =
        -(∫ x, inner ℝ (jets word x) (delta i v x) ∂μB) := by
    have h1 : jets (i :: word) = X (word.length + 1) (Fin.cons i word.get) := by
      change X (word.length + 1) (i :: word).get = _
      rw [cons_get]
    rw [h1]
    exact (hXweak word.length hw i word.get).eqn v hv
  obtain ⟨χ, η, hχS, hχK, hχB, hηS, hηK, hηB, _, _, hM54⟩ :=
    OriginalASDCompactLocalWeakJetsHaveOneSmoothPhysicalCore.the_same_cutoff_local_weak_jets_have_one_compact_smooth_physical_core
      N 0 radius hrad (closedBall_in_openBox hπ) Q (isCompact_closedBall 0 r) hQB
  obtain ⟨_, _, hAll54⟩ := hM54 order
  obtain ⟨localJets, v, approx, hv, hWord, _⟩ := hAll54 jets hJetsWeak
  have hLocalEq (word : List Dir) (hw : word.length ≤ order) : localJets word = jets word := by
    obtain ⟨hSplit, _, hOnQ, _, _⟩ := hWord word hw
    have hμQ : μB.restrict Q = (volume : Measure Coord).restrict Q := Measure.restrict_restrict_of_subset hQB
    have hOnQ' : ∀ᵐ x ∂μB, x ∈ Q → localJets word x = jets word x := by
      rw [← ae_restrict_iff' Metric.isClosed_closedBall.measurableSet, hμQ]
      exact hOnQ
    have hAllOut : ∀ᵐ x ∂μB, ∀ p ∈
        word.foldr (fun i (s : List (List Dir × List Dir)) =>
          (s.map fun p => (i :: p.1, p.2)) ++ (s.map fun p => (p.1, i :: p.2))) [([], [])],
        x ∉ Q → jets p.2 x = 0 := by
      have hLen : ∀ (w : List Dir) (p : List Dir × List Dir),
          p ∈ w.foldr (fun i (s : List (List Dir × List Dir)) =>
            (s.map fun p => (i :: p.1, p.2)) ++ (s.map fun p => (p.1, i :: p.2))) [([], [])] →
          p.2.length ≤ w.length := by
        intro w
        induction w with
        | nil => intro p hp; simp at hp; subst hp; exact le_rfl
        | cons i w ih =>
            intro p hp
            simp only [List.foldr_cons, List.mem_append, List.mem_map] at hp
            rcases hp with ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩
            · exact Nat.le_succ_of_le (ih q hq)
            · exact Nat.succ_le_succ (ih q hq)
      have hList (s : List (List Dir × List Dir))
          (hs : ∀ p ∈ s, ∀ᵐ x ∂μB, x ∉ Q → jets p.2 x = 0) :
          ∀ᵐ x ∂μB, ∀ p ∈ s, x ∉ Q → jets p.2 x = 0 := by
        induction s with
        | nil => exact Eventually.of_forall fun _ _ h => by cases h
        | cons a s ih =>
            filter_upwards [hs a List.mem_cons_self, ih fun b hb => hs b (List.mem_cons_of_mem _ hb)]
              with x ha hb p hp hQ
            rcases List.mem_cons.mp hp with rfl | hp'
            · exact ha hQ
            · exact hb p hp' hQ
      exact hList _ fun p hp => hXout p.2.length ((hLen word p hp).trans hw) p.2.get
    apply Lp.ext
    filter_upwards [hSplit, hOnQ', hAllOut, hXout word.length hw word.get] with x hS hQ hOut hWout
    by_cases hxQ : x ∈ Q
    · exact hQ hxQ
    · rw [hS, hWout hxQ]
      have hSum0 : ∀ (l : List (Color N)), (∀ y ∈ l, y = 0) → l.sum = 0 := by
        intro l hl
        induction l with
        | nil => rfl
        | cons a l ih =>
            simp only [List.sum_cons, hl a List.mem_cons_self, zero_add]
            exact ih fun b hb => hl b (List.mem_cons_of_mem _ hb)
      apply hSum0
      intro y hy
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hy
      rw [hOut p hp hxQ, smul_zero]
  refine ⟨tsupport η, v, hηK, hηB, hv, ?_⟩
  intro k hk w
  let A_lp (n : ℕ) : L2Family N μB := fun j a => approx (List.ofFn a) n
  have hLimA (j : ℕ) (hj : j ≤ k) (a : Slots j) : Tendsto (fun n => A_lp n j a) atTop (𝓝 (X j a)) := by
    have hjw : (List.ofFn a).length ≤ order := by simpa only [List.length_ofFn] using hj.trans hk
    have hJetsA : jets (List.ofFn a) = X j a :=
      fn_congr_len X List.length_ofFn (fun i => by simp only [List.get_eq_getElem, List.getElem_ofFn]; rfl)
    have hLim := (hWord (List.ofFn a) hjw).2.2.2.2
    rw [hLocalEq (List.ofFn a) hjw, hJetsA] at hLim
    exact hLim
  have hRevLim := value_tendsto hClosed (reverse_legal hU hM hΓ k w) hLimA
  have hRevTarget : value hClosed (reverse_legal hU hM hΓ k w) X = T k w := by
    apply Lp.ext
    exact (value_ae hClosed (reverse_legal hU hM hΓ k w) X).trans
      (reverse_recovers hrad hπ hU hClosed hM hΓ X T hXzero hXweak hCov k hk w)
  have hRevApprox (n : ℕ) :
      (fun z => value hClosed (reverse_legal hU hM hΓ k w) (A_lp n) z) =ᵐ[μB] covJet M Γ k (v n) w := by
    have hAg := eval_agrees (M := μB) (reverse_legal hU hM hΓ k w)
      (T := fun j a z => A_lp n j a z) (S := fun _ a => deltaWord (List.ofFn a) (v n))
      (fun j hj a => (hWord (List.ofFn a) (by simpa only [List.length_ofFn] using hj.trans hk)).2.2.2.1 n)
    have hSm : (reverse M Γ k w).eval (fun _ a => deltaWord (List.ofFn a) (v n)) =ᵐ[μB]
        covJet M Γ k (v n) w := by
      filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with z hz
      exact reverse_smooth_value hU hM hΓ (v n) (hv n).1 k w z
        (hClosed (Metric.ball_subset_closedBall hz))
    exact (value_ae hClosed (reverse_legal hU hM hΓ k w) (A_lp n)).trans (hAg.trans hSm)
  rw [hRevTarget] at hRevLim
  have hNormLim : Tendsto (fun n => ‖value hClosed (reverse_legal hU hM hΓ k w) (A_lp n) - T k w‖)
      atTop (𝓝 (0 : ℝ)) := by
    simpa only [sub_self, norm_zero] using (hRevLim.sub (tendsto_const_nhds (x := T k w))).norm
  have hEnnLim : Tendsto (fun n => ENNReal.ofReal ‖value hClosed (reverse_legal hU hM hΓ k w) (A_lp n) - T k w‖)
      atTop (𝓝 (0 : ℝ≥0∞)) := by
    simpa only [Function.comp_def, ENNReal.ofReal_zero] using
      (ENNReal.continuous_ofReal.tendsto 0).comp hNormLim
  refine hEnnLim.congr fun n => ?_
  have hSubAe : (fun z => (value hClosed (reverse_legal hU hM hΓ k w) (A_lp n) - T k w) z) =ᵐ[μB]
      fun z => covJet M Γ k (v n) w z - T k w z := by
    filter_upwards [Lp.coeFn_sub (value hClosed (reverse_legal hU hM hΓ k w) (A_lp n)) (T k w),
      hRevApprox n] with z hsub hap
    rw [hsub, Pi.sub_apply, hap]
  rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.memLp _).eLpNorm_ne_top]
  exact eLpNorm_congr_ae hSubAe

/-! ## Section B: Split index algebra and Adjoint chart covariant derivative recursion -/

private def splitIndex (degree : ℕ) : (k : ℕ) → Slots k → (Fin degree → Dir) →
    (Fin (CovariantSobolev.tensorRank degree k) → Dir)
  | 0, _, β => β
  | k + 1, w, β => Fin.cases (w 0) (splitIndex degree k (Fin.tail w) β)

private def splitEquiv (degree : ℕ) : (k : ℕ) →
    Fin k ⊕ Fin degree ≃ Fin (CovariantSobolev.tensorRank degree k)
  | 0 =>
      { toFun := fun s => Sum.elim Fin.elim0 id s
        invFun := Sum.inr
        left_inv := fun s => by cases s with | inl i => exact Fin.elim0 i | inr t => rfl
        right_inv := fun _ => rfl }
  | k + 1 =>
      let e := splitEquiv degree k
      { toFun := fun s => match s with
          | Sum.inl i => Fin.cases (0 : Fin (CovariantSobolev.tensorRank degree k + 1))
              (fun j => (e (Sum.inl j)).succ) i
          | Sum.inr t => (e (Sum.inr t)).succ
        invFun := fun i => Fin.cases (Sum.inl (0 : Fin (k + 1)))
          (fun j => match e.symm j with
            | Sum.inl s => Sum.inl s.succ
            | Sum.inr t => Sum.inr t) i
        left_inv := fun s => by
          cases s with
          | inl i =>
              refine Fin.cases ?_ (fun j => ?_) i
              · rfl
              · simp [e]
          | inr t => simp [e]
        right_inv := fun i => by
          refine Fin.cases ?_ (fun j => ?_) i
          · rfl
          · cases hj : e.symm j with
            | inl s =>
                have h1 : e (Sum.inl s) = j := by rw [← hj, e.apply_symm_apply]
                simp only [Fin.cases_succ, hj, h1]
            | inr t =>
                have h1 : e (Sum.inr t) = j := by rw [← hj, e.apply_symm_apply]
                simp only [Fin.cases_succ, hj, h1] }

private theorem splitIndex_inl (degree : ℕ) :
    ∀ (k : ℕ) (w : Slots k) (β : Fin degree → Dir) (s : Fin k),
      splitIndex degree k w β (splitEquiv degree k (Sum.inl s)) = w s
  | 0, _, _, s => Fin.elim0 s
  | k + 1, w, β, s => by
      refine Fin.cases ?_ (fun j => ?_) s
      · rfl
      · simpa [splitIndex, splitEquiv, Fin.tail] using splitIndex_inl degree k (Fin.tail w) β j

private theorem splitIndex_inr (degree : ℕ) :
    ∀ (k : ℕ) (w : Slots k) (β : Fin degree → Dir) (t : Fin degree),
      splitIndex degree k w β (splitEquiv degree k (Sum.inr t)) = β t
  | 0, _, _, _ => rfl
  | k + 1, w, β, t => by
      simpa [splitIndex, splitEquiv] using splitIndex_inr degree k (Fin.tail w) β t

private theorem splitIndex_update_inl (degree : ℕ) :
    ∀ (k : ℕ) (w : Slots k) (β : Fin degree → Dir) (s : Fin k) (j : Dir),
      Function.update (splitIndex degree k w β) (splitEquiv degree k (Sum.inl s)) j =
        splitIndex degree k (Function.update w s j) β := by
  intro k w β s j
  funext u
  obtain ⟨x, rfl⟩ := (splitEquiv degree k).surjective u
  cases x with
  | inl s' =>
      by_cases h : s' = s
      · subst h
        simp [splitIndex_inl]
      · have hne : splitEquiv degree k (Sum.inl s') ≠ splitEquiv degree k (Sum.inl s) :=
          fun hEq => h (Sum.inl.inj ((splitEquiv degree k).injective hEq))
        rw [Function.update_of_ne hne, splitIndex_inl, splitIndex_inl, Function.update_of_ne h]
  | inr t =>
      have hne : splitEquiv degree k (Sum.inr t) ≠ splitEquiv degree k (Sum.inl s) := by
        intro hEq
        have := (splitEquiv degree k).injective hEq
        cases this
      rw [Function.update_of_ne hne, splitIndex_inr, splitIndex_inr]

private theorem splitIndex_update_inr (degree : ℕ) :
    ∀ (k : ℕ) (w : Slots k) (β : Fin degree → Dir) (t : Fin degree) (j : Dir),
      Function.update (splitIndex degree k w β) (splitEquiv degree k (Sum.inr t)) j =
        splitIndex degree k w (Function.update β t j) := by
  intro k w β t j
  funext u
  obtain ⟨x, rfl⟩ := (splitEquiv degree k).surjective u
  cases x with
  | inl s =>
      have hne : splitEquiv degree k (Sum.inl s) ≠ splitEquiv degree k (Sum.inr t) := by
        intro hEq
        have := (splitEquiv degree k).injective hEq
        cases this
      rw [Function.update_of_ne hne, splitIndex_inl, splitIndex_inl]
  | inr t' =>
      by_cases h : t' = t
      · subst h
        simp [splitIndex_inr]
      · have hne : splitEquiv degree k (Sum.inr t') ≠ splitEquiv degree k (Sum.inr t) :=
          fun hEq => h (Sum.inr.inj ((splitEquiv degree k).injective hEq))
        rw [Function.update_of_ne hne, splitIndex_inr, splitIndex_inr, Function.update_of_ne h]

private theorem splitIndex_cons (degree k : ℕ) (i : Dir) (w : Slots k) (β : Fin degree → Dir) :
    splitIndex degree (k + 1) (Fin.cons i w) β = Fin.cases i (splitIndex degree k w β) := by
  simp [splitIndex]

private theorem splitIndex_reconstruct (degree k : ℕ)
    (α : Fin (CovariantSobolev.tensorRank degree k) → Dir) :
    splitIndex degree k (fun s => α (splitEquiv degree k (Sum.inl s)))
      (fun t => α (splitEquiv degree k (Sum.inr t))) = α := by
  funext u
  obtain ⟨x, rfl⟩ := (splitEquiv degree k).surjective u
  cases x with
  | inl s => exact splitIndex_inl degree k _ _ s
  | inr t => exact splitIndex_inr degree k _ _ t

private theorem fin_cons_eq_cases {α : Type*} {p : ℕ} (a : α) (f : Fin p → α) :
    Fin.cons a f = Fin.cases (motive := fun _ => α) a f := by
  funext j
  refine Fin.cases rfl (fun _ => rfl) j

/-! ## Section B2: Adjoint chart connection, smoothJetTensor coordinate recursion, and open-set support -/

section AdjointChartCalculus
variable {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
variable (E : FramedSU2Bundle.{u} disk G) (J : ASDAdjoint.Geometry E)

private theorem adjoint_chartDomain_isOpen :
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
    ∀ a : ASDGeometry.Complement G,
      IsOpen (CovariantWeakSobolev.chartDomain (n := 4) ASDAdjoint.AdjointModel
        (V := ASDAdjoint.Fiber E) a) := by
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
  intro a
  exact (continuousOn_extChartAt_symm (I := 𝓡 4) a).isOpen_inter_preimage
    (isOpen_extChartAt_target (I := 𝓡 4) a)
    (trivializationAt ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E) a).open_baseSet

private theorem adjoint_frameSection_eq_localFrame :
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
    ∀ {r : ℕ} (q : ASDGeometry.Complement G)
      (b : Module.Basis (Fin r) ℝ ASDAdjoint.AdjointModel) (l : Fin r)
      (x : ASDGeometry.Complement G),
      x ∈ (trivializationAt ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E) q).baseSet →
      CovariantWeakSobolev.frameSection ASDAdjoint.AdjointModel b q l x =
        (trivializationAt ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E) q).localFrame b l x := by
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
  intro r q b l x hx
  simp only [CovariantWeakSobolev.frameSection,
    Trivialization.localFrame_apply_of_mem_baseSet _ _ hx,
    Trivialization.basisAt, Module.Basis.map_apply, Trivialization.linearEquivAt_symm_apply]

private theorem adjoint_frameSection_contMDiffOn :
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
    ∀ {r : ℕ} (q : ASDGeometry.Complement G)
      (b : Module.Basis (Fin r) ℝ ASDAdjoint.AdjointModel) (l : Fin r),
      ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDAdjoint.AdjointModel)) ∞
        (fun x => (⟨x, CovariantWeakSobolev.frameSection ASDAdjoint.AdjointModel b q l x⟩ :
          TotalSpace ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E)))
        (trivializationAt ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E) q).baseSet := by
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
  intro r q b l
  apply ((trivializationAt ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E) q).contMDiffOn_localFrame_baseSet ∞ b l).congr
  intro x hx
  rw [adjoint_frameSection_eq_localFrame E J q b l x hx]

private theorem adjoint_nativeConnection_localFrame_formula :
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
    ∀ (A : E.NativeConnection) (D : ASDAdjoint.NativeAdjointConnection E J A)
      {r : ℕ} (a x : ASDGeometry.Complement G)
      (b : Module.Basis (Fin r) ℝ ASDAdjoint.AdjointModel),
      x ∈ (trivializationAt ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E) a).baseSet →
      ∀ (σ : ASDAdjoint.Section E),
      MDifferentiableAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDAdjoint.AdjointModel))
        (fun x => (⟨x, σ x⟩ : TotalSpace ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E))) x →
      ∀ (v : TangentSpace (𝓡 4) x) (i : Fin r),
      (trivializationAt ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E) a).localFrameCoeff
          (𝓡 4) b i x (D.val σ x v) =
        mvfderiv (𝓡 4) (fun y => (trivializationAt ASDAdjoint.AdjointModel
          (ASDAdjoint.Fiber E) a).localFrameCoeff (𝓡 4) b i y (σ y)) x v +
        ∑ j : Fin r,
          (trivializationAt ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E) a).localFrameCoeff
            (𝓡 4) b i x (D.val ((trivializationAt ASDAdjoint.AdjointModel
              (ASDAdjoint.Fiber E) a).localFrame b j) x v) *
          (trivializationAt ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E) a).localFrameCoeff
            (𝓡 4) b j x (σ x) := by
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
  intro A D r a x b hx σ hσ v i
  classical
  let e := trivializationAt ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E) a
  let f : Fin r → ASDGeometry.Complement G → ℝ := fun j y => e.localFrameCoeff (𝓡 4) b j y (σ y)
  let s : Fin r → ASDAdjoint.Section E := e.localFrame b
  have hf (j : Fin r) : MDifferentiableAt (𝓡 4) 𝓘(ℝ) (f j) x :=
    mdifferentiableAt_localFrameCoeff b hx hσ j
  have hs (j : Fin r) : MDifferentiableAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDAdjoint.AdjointModel))
      (fun y => (⟨y, s j y⟩ : TotalSpace ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E))) x :=
    ((e.contMDiffOn_localFrame_baseSet ∞ b j).contMDiffAt (e.open_baseSet.mem_nhds hx)).mdifferentiableAt (by simp)
  have hterm (j : Fin r) : MDifferentiableAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDAdjoint.AdjointModel))
      (fun y => (⟨y, (f j • s j) y⟩ : TotalSpace ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E))) x :=
    (hf j).smul_section (hs j)
  have hsum (t : Finset (Fin r)) :
      D.val (∑ j ∈ t, f j • s j) x = ∑ j ∈ t, D.val (f j • s j) x := by
    induction t using Finset.induction_on with
    | empty => simp [D.val.isCovariantDerivativeOnUniv.zero]
    | @insert j t hj ih =>
      have ht : MDifferentiableAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDAdjoint.AdjointModel))
          (fun y => (⟨y, (∑ k ∈ t, f k • s k) y⟩ : TotalSpace ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E))) x := by
        simpa only [Finset.sum_apply] using (MDifferentiableAt.sum_section (s := t) (fun k _ => hterm k))
      rw [Finset.sum_insert hj, Finset.sum_insert hj,
        D.val.isCovariantDerivativeOnUniv.add (hterm j) ht, ih]
  have hsumdiff : MDifferentiableAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDAdjoint.AdjointModel))
      (fun y => (⟨y, (∑ j : Fin r, f j • s j) y⟩ : TotalSpace ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E))) x := by
    simpa only [Finset.sum_apply] using (MDifferentiableAt.sum_section (s := Finset.univ) (fun j _ => hterm j))
  have heq : D.val σ x = D.val (∑ j : Fin r, f j • s j) x := by
    apply D.val.isCovariantDerivativeOnUniv.congr_of_eventuallyEq hσ hsumdiff Filter.univ_mem
    simpa [e, f, s] using (e.eventually_eq_localFrame_sum_coeff_smul (I := 𝓡 4) b (s := σ) hx)
  have hdelta (j : Fin r) : e.localFrameCoeff (𝓡 4) b i x (s j x) = if i = j then 1 else 0 := by
    rw [e.localFrameCoeff_apply_of_mem_baseSet b hx (s j) i]
    simp [s, e, hx, Finsupp.single_apply, eq_comm]
  have hDsum := hsum Finset.univ
  have hleib (j : Fin r) := D.val.isCovariantDerivativeOnUniv.leibniz (hs j) (hf j)
  change e.localFrameCoeff (𝓡 4) b i x (D.val σ x v) =
    mvfderiv (𝓡 4) (f i) x v + ∑ j : Fin r,
      e.localFrameCoeff (𝓡 4) b i x (D.val (s j) x v) * f j x
  calc
    _ = ∑ j : Fin r, (f j x * e.localFrameCoeff (𝓡 4) b i x (D.val (s j) x v) +
        mvfderiv (𝓡 4) (f j) x v * (if i = j then 1 else 0)) := by
      rw [heq, hDsum]
      simp only [sum_apply, map_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [hleib j]
      simp only [add_apply, smul_apply,
        ContinuousLinearMap.smulRight_apply, map_add, map_smul, smul_eq_mul]
      change f j x * e.localFrameCoeff (𝓡 4) b i x (D.val (s j) x v) +
        mvfderiv (𝓡 4) (f j) x v * e.localFrameCoeff (𝓡 4) b i x (s j x) = _
      rw [hdelta j]
    _ = _ := by
      have hd : (∑ j : Fin r, mvfderiv (𝓡 4) (f j) x v * (if i = j then 1 else 0)) =
          mvfderiv (𝓡 4) (f i) x v := by
        rw [Finset.sum_eq_single i]
        · simp only [ite_true, mul_one]
        · intro j _ hji; simp only [Ne.symm hji, ite_false, mul_zero]
        · intro hi; exact (hi (Finset.mem_univ i)).elim
      rw [Finset.sum_add_distrib, hd, add_comm]
      congr 1
      apply Finset.sum_congr rfl
      intro j _
      exact mul_comm _ _

private theorem adjoint_nativeConnection_chartCoefficient_contDiffOn :
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
    ∀ (A : E.NativeConnection) (D : ASDAdjoint.NativeAdjointConnection E J A)
      {r : ℕ} (q : ASDGeometry.Complement G)
      (b : Module.Basis (Fin r) ℝ ASDAdjoint.AdjointModel) (i : Dir) (out input : Fin r),
      ContDiffOn ℝ ∞ (CovariantWeakSobolev.connectionCoefficient
        ASDAdjoint.AdjointModel D.val b q i out input)
        (CovariantWeakSobolev.chartDomain (n := 4) ASDAdjoint.AdjointModel
          (V := ASDAdjoint.Fiber E) q) := by
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
  intro A D r q b i out input
  let e := extChartAt (𝓡 4) q
  let t := trivializationAt ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E) q
  let U : Set (ASDGeometry.Complement G) := e.source ∩ t.baseSet
  let X := KnotHolonomy.Dots.Development.GaugeGeometry.nativeChartCoordinateField (𝓡 4) q
    (EuclideanSpace.basisFun (Fin 4) ℝ i)
  have hU : IsOpen U := (isOpen_extChartAt_source (I := 𝓡 4) q).inter t.open_baseSet
  have hX : ContMDiffOn (𝓡 4) (𝓡 4).tangent ∞
      (fun x => (⟨x, X x⟩ : TangentBundle (𝓡 4) (ASDGeometry.Complement G))) U := fun x hx =>
    (LeviCivitaSmooth.coordinateField_smoothAt q _ hx.1).contMDiffWithinAt
  have hframe := (adjoint_frameSection_contMDiffOn E J q b input).mono (fun _ (hx : _ ∈ U) => hx.2)
  have hD := AdjointConnectionLocalRegularity.nativeAdjointConnection_contMDiffOn E J A D U hU
  have hcov := hD.contMDiff (σ := CovariantWeakSobolev.frameSection
    ASDAdjoint.AdjointModel b q input) (by simpa using hframe)
  have hc := contMDiffOn_localFrameCoeff b hU (fun _ hx => hx.2) (hcov.clm_bundle_apply hX) out
  have hinv : ContMDiffOn 𝓘(ℝ, Model 4) (𝓡 4) ∞ e.symm
      (CovariantWeakSobolev.chartDomain (n := 4) ASDAdjoint.AdjointModel (V := ASDAdjoint.Fiber E) q) :=
    (contMDiffOn_extChartAt_symm (I := 𝓡 4) (n := ∞) q).mono (fun _ hz => hz.1)
  have hchart := (hc.comp hinv (fun _ hz => ⟨e.map_target hz.1, hz.2⟩)).contDiffOn
  apply hchart.congr
  intro z hz
  have hfield : X (e.symm z) = chartFrame q z i :=
    KnotHolonomy.Dots.Development.GaugeGeometry.nativeChartCoordinateField_inverseChart (𝓡 4) q _ hz.1
  let σ : ASDAdjoint.Section E :=
    fun x => D.val (CovariantWeakSobolev.frameSection ASDAdjoint.AdjointModel b q input) x (X x)
  have hcoeff := t.localFrameCoeff_eq_coeff (I := 𝓡 4) (b := b) (s := σ) hz.2 (i := out)
  change _ = t.localFrameCoeff (𝓡 4) b out (e.symm z) (σ (e.symm z))
  simpa only [CovariantWeakSobolev.connectionCoefficient, σ, hfield, e, t] using hcoeff.symm

private def adjointCoordSection :
    letI := G.ambientCharts; letI := G.ambientManifold
    ∀ {p : ℕ} (T : CovariantSobolev.Tensor (n := 4) (V := ASDAdjoint.Fiber E) p)
      (a : ASDGeometry.Complement G) (β : Fin p → Dir), ASDAdjoint.Section E := by
  letI := G.ambientCharts; letI := G.ambientManifold
  intro p T a β x
  exact T x (fun j => KnotHolonomy.Dots.Development.GaugeGeometry.nativeChartCoordinateField (𝓡 4) a
    (EuclideanSpace.basisFun (Fin 4) ℝ (β j)) x)

private theorem adjoint_firstTensor_coefficient :
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
    ∀ (g : ASDGeometry.Metric G) (A : E.NativeConnection)
      (D : ASDAdjoint.NativeAdjointConnection E J A)
      {r p : ℕ} (b : Module.Basis (Fin r) ℝ ASDAdjoint.AdjointModel)
      (T : CovariantSobolev.Tensor (n := 4) (V := ASDAdjoint.Fiber E) p)
      (hT : CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T)
      (a : ASDGeometry.Complement G) (z : Model 4),
      z ∈ CovariantWeakSobolev.chartDomain (n := 4) ASDAdjoint.AdjointModel
        (V := ASDAdjoint.Fiber E) a → ∀ (i : Dir) (β : Fin p → Dir) (l : Fin r),
      CovariantWeakSobolev.tensorCoefficient ASDAdjoint.AdjointModel b
        (AdjointFirstCovariantTensor.firstTensor E J g D.val T hT) a (Fin.cons i β) l z =
        fderiv ℝ (CovariantWeakSobolev.tensorCoefficient ASDAdjoint.AdjointModel b T a β l) z
          (EuclideanSpace.basisFun (Fin 4) ℝ i) +
        (∑ c : Fin r, CovariantWeakSobolev.connectionCoefficient ASDAdjoint.AdjointModel
          D.val b a i l c z * CovariantWeakSobolev.tensorCoefficient ASDAdjoint.AdjointModel b T a β c z) -
        ∑ t : Fin p, ∑ j : Dir,
          CovariantSobolev.christoffel g a z j i (β t) *
            CovariantWeakSobolev.tensorCoefficient ASDAdjoint.AdjointModel b T a (Function.update β t j) l z := by
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
  intro g A D r p b T hT a z hz i β l
  classical
  let e := extChartAt (𝓡 4) a
  let t := trivializationAt ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E) a
  let q := e.symm z
  let Y : Fin 4 → CovariantSobolev.VectorField (n := 4) (M := ASDGeometry.Complement G) :=
    fun j => KnotHolonomy.Dots.Development.GaugeGeometry.nativeChartCoordinateField (𝓡 4) a
      (EuclideanSpace.basisFun (Fin 4) ℝ j)
  have hq : q ∈ e.source := e.map_target hz.1
  have hYsmooth (k : Fin 4) : ContMDiffOn (𝓡 4) (𝓡 4).tangent ∞
      (fun x => (⟨x, Y k x⟩ : TangentBundle (𝓡 4) (ASDGeometry.Complement G))) e.source :=
    fun x hx => (LeviCivitaSmooth.coordinateField_smoothAt a _ hx).contMDiffWithinAt
  have hYdiff (k : Fin 4) : MDifferentiableAt (𝓡 4) (𝓡 4).tangent
      (fun x => (⟨x, Y k x⟩ : TangentBundle (𝓡 4) (ASDGeometry.Complement G))) q :=
    ((hYsmooth k q hq).contMDiffAt ((isOpen_extChartAt_source (I := 𝓡 4) a).mem_nhds hq)).mdifferentiableAt (by simp)
  have hCoordLocal {m : ℕ} (S : CovariantSobolev.Tensor (n := 4) (V := ASDAdjoint.Fiber E) m)
      (γ : Fin m → Dir) (c : Fin r) (y : Model 4)
      (hy : y ∈ CovariantWeakSobolev.chartDomain (n := 4) ASDAdjoint.AdjointModel (V := ASDAdjoint.Fiber E) a) :
      t.localFrameCoeff (𝓡 4) b c (e.symm y) (adjointCoordSection E S a γ (e.symm y)) =
        CovariantWeakSobolev.tensorCoefficient ASDAdjoint.AdjointModel b S a γ c y := by
    have h := t.localFrameCoeff_eq_coeff (I := 𝓡 4) (b := b)
      (s := adjointCoordSection E S a γ) hy.2 (i := c)
    simpa only [adjointCoordSection, CovariantWeakSobolev.tensorCoefficient, e, t,
      KnotHolonomy.Dots.Development.GaugeGeometry.nativeChartCoordinateField_inverseChart (𝓡 4) a _ hy.1,
      chartFrame] using h
  have hSecSmooth : ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDAdjoint.AdjointModel)) ∞
      (fun x => (⟨x, adjointCoordSection E T a β x⟩ :
        TotalSpace ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E))) e.source :=
    AdjointTensorEvaluation.tensorEvaluation_contMDiffOn E J T hT e.source
      (isOpen_extChartAt_source (I := 𝓡 4) a) (fun j => Y (β j)) (fun j => hYsmooth (β j))
  have hSecDiff : MDifferentiableAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDAdjoint.AdjointModel))
      (fun x => (⟨x, adjointCoordSection E T a β x⟩ :
        TotalSpace ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E))) q :=
    ((hSecSmooth q hq).contMDiffAt ((isOpen_extChartAt_source (I := 𝓡 4) a).mem_nhds hq)).mdifferentiableAt (by simp)
  have hFirstFrame :
      AdjointFirstCovariantTensor.firstTensor E J g D.val T hT q
        (Fin.cons (chartFrame a z i) (fun j => chartFrame a z (β j))) =
      D.val (adjointCoordSection E T a β) q (chartFrame a z i) -
        ∑ j : Fin p, ∑ k : Dir, CovariantSobolev.christoffel g a z k i (β j) •
          adjointCoordSection E T a (Function.update β j k) q := by
    let X : Fin (p + 1) → CovariantSobolev.VectorField (n := 4) (M := ASDGeometry.Complement G) :=
      Fin.cons (Y i) (fun j => Y (β j))
    have hX (k : Fin (p + 1)) : MDifferentiableAt (𝓡 4) (𝓡 4).tangent
        (fun x => (⟨x, X k x⟩ : TangentBundle (𝓡 4) (ASDGeometry.Complement G))) q := by
      refine Fin.cases ?_ (fun j => ?_) k
      · exact hYdiff i
      · exact hYdiff (β j)
    have hs := AdjointFirstCovariantTensor.covariantStep_eq_firstTensor E J g D.val T hT q X hX
    have hc (j : Fin p) :
        T q (fun k => Function.update (fun u => Y (β u)) j
          (CovariantSobolev.leviCivitaFormula g (Y (β j)) (Y i)) k q) =
        ∑ k : Dir, CovariantSobolev.christoffel g a z k i (β j) •
          adjointCoordSection E T a (Function.update β j k) q := by
      let v := fun k => Y (β k) q
      let w := CovariantSobolev.leviCivitaFormula g (Y (β j)) (Y i) q
      have hu : (fun k => Function.update (fun u => Y (β u)) j
          (CovariantSobolev.leviCivitaFormula g (Y (β j)) (Y i)) k q) = Function.update v j w := by
        funext k; by_cases hk : k = j <;> simp [hk, v, w]
      have hw : w = ∑ k : Dir, CovariantSobolev.christoffel g a z k i (β j) • Y k q := by
        rw [show w = _ from EndTensorChartWeakGreen.chartCoordinate_leviCivita g a z hz.1 i (β j)]
        apply Finset.sum_congr rfl
        intro k _
        rw [show Y k q = chartFrame a z k from
          KnotHolonomy.Dots.Development.GaugeGeometry.nativeChartCoordinateField_inverseChart (𝓡 4) a _ hz.1]
      rw [hu, hw]
      change (T q).toMultilinearMap (Function.update v j _) = _
      rw [MultilinearMap.map_update_sum]
      apply Finset.sum_congr rfl
      intro k _
      rw [MultilinearMap.map_update_smul]
      congr 1
      apply congrArg (T q)
      funext u
      by_cases hk : u = j <;> simp [hk, v, Y]
    have htuple : (fun k => X k q) = Fin.cons (chartFrame a z i) (fun j => chartFrame a z (β j)) := by
      funext k
      refine Fin.cases ?_ (fun j => ?_) k <;>
        exact KnotHolonomy.Dots.Development.GaugeGeometry.nativeChartCoordinateField_inverseChart (𝓡 4) a _ hz.1
    rw [htuple] at hs
    simp only [CovariantSobolev.covariantStep, X, Fin.cons_zero, Fin.cons_succ] at hs
    simp_rw [hc] at hs
    have hYi : Y i q = chartFrame a z i :=
      KnotHolonomy.Dots.Development.GaugeGeometry.nativeChartCoordinateField_inverseChart (𝓡 4) a _ hz.1
    rw [hYi] at hs
    exact hs.symm
  have hcoe := hCoordLocal (AdjointFirstCovariantTensor.firstTensor E J g D.val T hT) (Fin.cons i β) l z hz
  have htuple : (fun j : Fin (p + 1) => Y ((Fin.cons i β : Fin (p + 1) → Dir) j) q) =
      Fin.cons (chartFrame a z i) (fun j => chartFrame a z (β j)) := by
    funext j
    refine Fin.cases ?_ (fun k => ?_) j <;>
      exact KnotHolonomy.Dots.Development.GaugeGeometry.nativeChartCoordinateField_inverseChart (𝓡 4) a _ hz.1
  have hLHS : CovariantWeakSobolev.tensorCoefficient ASDAdjoint.AdjointModel b
      (AdjointFirstCovariantTensor.firstTensor E J g D.val T hT) a (Fin.cons i β) l z =
      t.localFrameCoeff (𝓡 4) b l q (AdjointFirstCovariantTensor.firstTensor E J g D.val T hT q
        (Fin.cons (chartFrame a z i) (fun j => chartFrame a z (β j)))) := by
    rw [← hcoe, ← htuple]; rfl
  rw [hLHS, hFirstFrame]
  simp only [map_sub, map_sum, map_smul, smul_eq_mul]
  have hConn : t.localFrameCoeff (𝓡 4) b l q (D.val (adjointCoordSection E T a β) q (chartFrame a z i)) =
      fderiv ℝ (CovariantWeakSobolev.tensorCoefficient ASDAdjoint.AdjointModel b T a β l) z
        (EuclideanSpace.basisFun (Fin 4) ℝ i) +
      ∑ c : Fin r, CovariantWeakSobolev.connectionCoefficient ASDAdjoint.AdjointModel D.val b a i l c z *
        CovariantWeakSobolev.tensorCoefficient ASDAdjoint.AdjointModel b T a β c z := by
    have hYi : Y i q = chartFrame a z i :=
      KnotHolonomy.Dots.Development.GaugeGeometry.nativeChartCoordinateField_inverseChart (𝓡 4) a _ hz.1
    rw [← hYi, adjoint_nativeConnection_localFrame_formula E J A D a q b hz.2 _ hSecDiff (Y i q) l]
    have hDeriv : mvfderiv (𝓡 4) (fun x => t.localFrameCoeff (𝓡 4) b l x (adjointCoordSection E T a β x)) q (Y i q) =
        fderiv ℝ (CovariantWeakSobolev.tensorCoefficient ASDAdjoint.AdjointModel b T a β l) z
          (EuclideanSpace.basisFun (Fin 4) ℝ i) := by
      have hf : MDifferentiableAt (𝓡 4) 𝓘(ℝ)
          (fun x => t.localFrameCoeff (𝓡 4) b l x (adjointCoordSection E T a β x)) q :=
        mdifferentiableAt_localFrameCoeff b hz.2 hSecDiff l
      have hc := EndTensorChartWeakGreen.scalarCoordinate_chain a
        (fun x => t.localFrameCoeff (𝓡 4) b l x (adjointCoordSection E T a β x)) z hz.1 hf
        (EuclideanSpace.basisFun (Fin 4) ℝ i)
      have hev : ((fun x => t.localFrameCoeff (𝓡 4) b l x (adjointCoordSection E T a β x)) ∘ e.symm) =ᶠ[nhds z]
          CovariantWeakSobolev.tensorCoefficient ASDAdjoint.AdjointModel b T a β l := by
        filter_upwards [(adjoint_chartDomain_isOpen E J a).mem_nhds hz] with y hy
        exact hCoordLocal T β l y hy
      rw [hev.fderiv_eq] at hc
      exact hc
    rw [hDeriv]
    congr 1
    apply Finset.sum_congr rfl
    intro c _
    have hEqFrame : D.val (t.localFrame b c) q =
        D.val (CovariantWeakSobolev.frameSection ASDAdjoint.AdjointModel b a c) q := by
      have hs1 : MDifferentiableAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDAdjoint.AdjointModel))
          (fun y => (⟨y, t.localFrame b c y⟩ : TotalSpace ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E))) q :=
        ((t.contMDiffOn_localFrame_baseSet ∞ b c).contMDiffAt (t.open_baseSet.mem_nhds hz.2)).mdifferentiableAt (by simp)
      have hs2 : MDifferentiableAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDAdjoint.AdjointModel))
          (fun y => (⟨y, CovariantWeakSobolev.frameSection ASDAdjoint.AdjointModel b a c y⟩ :
            TotalSpace ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E))) q :=
        ((adjoint_frameSection_contMDiffOn E J a b c).contMDiffAt (t.open_baseSet.mem_nhds hz.2)).mdifferentiableAt (by simp)
      apply D.val.isCovariantDerivativeOnUniv.congr_of_eventuallyEq hs1 hs2 Filter.univ_mem
      filter_upwards [t.open_baseSet.mem_nhds hz.2] with y hy
      exact (adjoint_frameSection_eq_localFrame E J a b c y hy).symm
    have hc1 : t.localFrameCoeff (𝓡 4) b l q (D.val (t.localFrame b c) q (Y i q)) =
        CovariantWeakSobolev.connectionCoefficient ASDAdjoint.AdjointModel D.val b a i l c z := by
      rw [hEqFrame]
      have hcf := t.localFrameCoeff_eq_coeff (I := 𝓡 4) (b := b)
        (s := fun y => D.val (CovariantWeakSobolev.frameSection ASDAdjoint.AdjointModel b a c) y (Y i y))
        hz.2 (i := l)
      simpa only [CovariantWeakSobolev.connectionCoefficient, chartFrame, q, e, t, hYi] using hcf
    rw [hc1, hCoordLocal T β c z hz]
  rw [hConn]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  rw [hCoordLocal T (Function.update β j k) l z hz]

private theorem smoothJetTensor_eq_zero_on_open :
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
    ∀ (g : ASDGeometry.Metric G) (A : E.NativeConnection)
      (D : ASDAdjoint.NativeAdjointConnection E J A)
      {p : ℕ} (T : CovariantSobolev.Tensor (n := 4) (V := ASDAdjoint.Fiber E) p)
      (hT : CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T)
      {O : Set (ASDGeometry.Complement G)}, IsOpen O →
      (∀ x ∈ O, T x = 0) →
      ∀ (k : ℕ) (x : ASDGeometry.Complement G), x ∈ O →
        AdjointHigherCovariantJets.smoothJetTensor E J g A D T hT k x = 0 := by
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
  intro g A D p T hT O hO hZero k
  induction k with
  | zero => exact hZero
  | succ k ih =>
      intro x hx
      let S := AdjointHigherCovariantJets.smoothJetTensor E J g A D T hT k
      have hS := AdjointHigherCovariantJets.smoothJetTensor_smooth E J g A D T hT k
      rw [AdjointHigherCovariantJets.smoothJetTensor_succ]
      ext v
      let X : Fin (CovariantSobolev.tensorRank p k + 1) →
          CovariantSobolev.VectorField (n := 4) (M := ASDGeometry.Complement G) :=
        fun i => FiberBundle.extend (Model 4) (v i)
      have hX (i : Fin (CovariantSobolev.tensorRank p k + 1)) :
          MDifferentiableAt (𝓡 4) (𝓡 4).tangent
            (fun y => (⟨y, X i y⟩ : TangentBundle (𝓡 4) (ASDGeometry.Complement G))) x :=
        FiberBundle.mdifferentiableAt_extend ..
      have hStep := AdjointFirstCovariantTensor.covariantStep_eq_firstTensor E J g D.val S hS x X hX
      have hXv : (fun i => X i x) = v := funext fun i => FiberBundle.extend_apply_self ..
      rw [hXv] at hStep
      rw [← hStep]
      simp only [CovariantSobolev.covariantStep, zero_apply]
      have hSec0 : D.val (fun y => S y (fun j => X j.succ y)) x (X 0 x) = 0 := by
        have hMD1 := AdjointTensorEvaluation.tensorEvaluation_mdiffAt E J S hS x
          (fun j => X j.succ) (fun j => hX j.succ)
        have hMD0 : MDifferentiableAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDAdjoint.AdjointModel))
            (fun y => (⟨y, (0 : ASDAdjoint.Fiber E y)⟩ :
              TotalSpace ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E))) x :=
          (Bundle.contMDiffAt_zeroSection (IB := 𝓡 4) (F := ASDAdjoint.AdjointModel)
            (E := ASDAdjoint.Fiber E) (n := ∞) ℝ).mdifferentiableAt (by simp)
        have hEq := D.val.isCovariantDerivativeOnUniv.congr_of_eventuallyEq hMD1 hMD0 Filter.univ_mem
          (by
            filter_upwards [hO.mem_nhds hx] with y hy
            dsimp only [S]
            rw [ih y hy]
            rfl)
        rw [hEq]
        change D.val (0 : ASDAdjoint.Section E) x (X 0 x) = 0
        rw [D.val.isCovariantDerivativeOnUniv.zero]
        rfl
      have hSum0 : (∑ j : Fin (CovariantSobolev.tensorRank p k),
          S x (fun u => Function.update (fun j => X j.succ) j
            (CovariantSobolev.leviCivitaFormula g (X j.succ) (X 0)) u x)) = 0 := by
        apply Finset.sum_eq_zero
        intro j _
        dsimp only [S]
        rw [ih x hx]
        rfl
      rw [hSec0, hSum0, sub_self]

end AdjointChartCalculus

/-! ## Section C: Compact regular chart tensor reconstruction, SmoothTensor, and OrbifoldSmoothTensor -/

section ReconstructRegularTensor
variable {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}

private def chartCoordMap (a x : ASDGeometry.Complement G) :
    letI := G.ambientCharts; letI := G.ambientManifold
    TangentSpace (𝓡 4) x →L[ℝ] Coord := by
  letI := G.ambientCharts; letI := G.ambientManifold
  exact (NormedSpace.fromTangentSpace (𝕜 := ℝ) (extChartAt (𝓡 4) a x)).toContinuousLinearMap.comp
    (mfderiv (𝓡 4) 𝓘(ℝ, Coord) (extChartAt (𝓡 4) a) x)

private theorem chartCoordMap_chartFrame :
    letI := G.ambientCharts; letI := G.ambientManifold
    ∀ (a : ASDGeometry.Complement G) (y : Coord),
      y ∈ (extChartAt (𝓡 4) a).target → ∀ i : Dir,
      chartCoordMap a ((extChartAt (𝓡 4) a).symm y) (chartFrame a y i) =
        EuclideanSpace.basisFun (Fin 4) ℝ i := by
  letI := G.ambientCharts; letI := G.ambientManifold
  intro a y hy i
  have hc := DFunLike.congr_fun
    (mfderiv_extChartAt_comp_mfderivWithin_extChartAt_symm (I := 𝓡 4) (x := a) hy)
    ((NormedSpace.fromTangentSpace (𝕜 := ℝ) y).symm (EuclideanSpace.basisFun (Fin 4) ℝ i))
  rw [ModelWithCorners.range_eq_univ, mfderivWithin_univ] at hc
  simp only [ContinuousLinearMap.comp_apply] at hc
  change (NormedSpace.fromTangentSpace (𝕜 := ℝ) (extChartAt (𝓡 4) a ((extChartAt (𝓡 4) a).symm y)))
    ((mfderiv (𝓡 4) 𝓘(ℝ, Coord) (extChartAt (𝓡 4) a) ((extChartAt (𝓡 4) a).symm y))
      (mfderiv 𝓘(ℝ, Coord) (𝓡 4) (extChartAt (𝓡 4) a).symm y
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) y).symm (EuclideanSpace.basisFun (Fin 4) ℝ i)))) = _
  rw [hc]
  rfl

private def reconstructTensor (E : FramedSU2Bundle.{u} disk G) (J : ASDAdjoint.Geometry E) :
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
    ∀ (a : ASDGeometry.Complement G) (degree : ℕ)
      (eIdx : ((Fin degree → Dir) × Fin ASDDomains.coefficientDimension) ≃
        Fin (Fintype.card ((Fin degree → Dir) × Fin ASDDomains.coefficientDimension)))
      (v : Coord → Color (Fintype.card ((Fin degree → Dir) × Fin ASDDomains.coefficientDimension))),
      CovariantSobolev.Tensor (n := 4) (V := ASDAdjoint.Fiber E) degree := by
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
  intro a degree eIdx v x
  classical
  let F := ASDAdjoint.AdjointModel
  let W := ASDAdjoint.Fiber E
  let b := ASDDomains.coefficientBasis
  exact if x ∈ (extChartAt (𝓡 4) a).source ∩ (trivializationAt F W a).baseSet then
    ∑ β : Fin degree → Dir,
      ((ContinuousMultilinearMap.mkPiAlgebra ℝ (Fin degree) ℝ).compContinuousLinearMap
        (fun j => (EuclideanSpace.proj (𝕜 := ℝ) (β j)).comp (chartCoordMap a x))).smulRight
        (∑ l : Fin ASDDomains.coefficientDimension,
          (v (extChartAt (𝓡 4) a x - extChartAt (𝓡 4) a a)).ofLp (eIdx (β, l)) •
            CovariantWeakSobolev.frameSection F b a l x)
  else 0

private theorem reconstructTensor_eq_zero_of_notMem (E : FramedSU2Bundle.{u} disk G)
    (J : ASDAdjoint.Geometry E) :
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
    ∀ (a : ASDGeometry.Complement G) (degree : ℕ)
      (eIdx : ((Fin degree → Dir) × Fin ASDDomains.coefficientDimension) ≃
        Fin (Fintype.card ((Fin degree → Dir) × Fin ASDDomains.coefficientDimension)))
      {K_η : Set Coord} {v : Coord → Color (Fintype.card ((Fin degree → Dir) × Fin ASDDomains.coefficientDimension))},
      tsupport v ⊆ K_η →
      ∀ x : ASDGeometry.Complement G,
        x ∉ (fun z : Coord => (extChartAt (𝓡 4) a).symm (extChartAt (𝓡 4) a a + z)) '' K_η →
        reconstructTensor E J a degree eIdx v x = 0 := by
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
  intro a degree eIdx K_η v hvSupp x hx
  classical
  dsimp only [reconstructTensor]
  split_ifs with hMem
  · let z : Coord := extChartAt (𝓡 4) a x - extChartAt (𝓡 4) a a
    have hzNot : z ∉ tsupport v := by
      intro hz
      apply hx
      refine ⟨z, hvSupp hz, ?_⟩
      change (extChartAt (𝓡 4) a).symm (extChartAt (𝓡 4) a a + (extChartAt (𝓡 4) a x - extChartAt (𝓡 4) a a)) = x
      rw [add_sub_cancel, (extChartAt (𝓡 4) a).left_inv hMem.1]
    have hv0 : v z = 0 := image_eq_zero_of_notMem_tsupport hzNot
    apply Finset.sum_eq_zero
    intro β _
    have hs0 : (∑ l : Fin ASDDomains.coefficientDimension,
        (v z).ofLp (eIdx (β, l)) •
          CovariantWeakSobolev.frameSection ASDAdjoint.AdjointModel (V := ASDAdjoint.Fiber E)
            ASDDomains.coefficientBasis a l x) = 0 := by
      apply Finset.sum_eq_zero
      intro l _
      rw [hv0]
      simp
    have hs0' : (∑ l : Fin ASDDomains.coefficientDimension,
        (v (extChartAt (𝓡 4) a x - extChartAt (𝓡 4) a a)).ofLp (eIdx (β,l)) •
          CovariantWeakSobolev.frameSection ASDAdjoint.AdjointModel (V := ASDAdjoint.Fiber E)
            ASDDomains.coefficientBasis a l x) = 0 := hs0
    rw [hs0']
    apply ContinuousMultilinearMap.ext
    intro u
    simp only [ContinuousMultilinearMap.smulRight_apply, smul_zero, zero_apply]
  · rfl

private theorem reconstructTensor_tensorCoefficient (E : FramedSU2Bundle.{u} disk G)
    (J : ASDAdjoint.Geometry E) :
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
    ∀ (a : ASDGeometry.Complement G) (degree : ℕ)
      (eIdx : ((Fin degree → Dir) × Fin ASDDomains.coefficientDimension) ≃
        Fin (Fintype.card ((Fin degree → Dir) × Fin ASDDomains.coefficientDimension)))
      (v : Coord → Color (Fintype.card ((Fin degree → Dir) × Fin ASDDomains.coefficientDimension)))
      (z : Coord),
      extChartAt (𝓡 4) a a + z ∈
        CovariantWeakSobolev.chartDomain (n := 4) ASDAdjoint.AdjointModel (V := ASDAdjoint.Fiber E) a →
      ∀ (γ : Fin degree → Dir) (l : Fin ASDDomains.coefficientDimension),
        CovariantWeakSobolev.tensorCoefficient ASDAdjoint.AdjointModel ASDDomains.coefficientBasis
          (reconstructTensor E J a degree eIdx v) a γ l (extChartAt (𝓡 4) a a + z) =
          (v z).ofLp (eIdx (γ, l)) := by
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
  intro a degree eIdx v z hz γ l
  classical
  let F := ASDAdjoint.AdjointModel
  let W := ASDAdjoint.Fiber E
  let b := ASDDomains.coefficientBasis
  let y := extChartAt (𝓡 4) a a + z
  let q := (extChartAt (𝓡 4) a).symm y
  have hqMem : q ∈ (extChartAt (𝓡 4) a).source ∩ (trivializationAt F W a).baseSet :=
    ⟨(extChartAt (𝓡 4) a).map_target hz.1, hz.2⟩
  have hcy : extChartAt (𝓡 4) a q = y := (extChartAt (𝓡 4) a).right_inv hz.1
  have hcz : extChartAt (𝓡 4) a q - extChartAt (𝓡 4) a a = z := by
    rw [hcy]; exact add_sub_cancel_left _ _
  have hEval : reconstructTensor E J a degree eIdx v q (fun j => chartFrame a y (γ j)) =
      ∑ l' : Fin ASDDomains.coefficientDimension,
        (v z).ofLp (eIdx (γ, l')) • CovariantWeakSobolev.frameSection F b a l' q := by
    dsimp only [reconstructTensor]
    rw [ite_eq_left hqMem]
    simp only [sum_apply, ContinuousMultilinearMap.smulRight_apply,
      ContinuousMultilinearMap.compContinuousLinearMap_apply,
      ContinuousMultilinearMap.mkPiAlgebra_apply, ContinuousLinearMap.comp_apply,
      q, chartCoordMap_chartFrame a y hz.1, hcz]
    rw [Finset.sum_eq_single γ]
    · have hProd : (∏ j : Fin degree,
          (EuclideanSpace.proj (𝕜 := ℝ) (γ j)) (EuclideanSpace.basisFun (Fin 4) ℝ (γ j))) = 1 := by
        apply Finset.prod_eq_one
        intro j _
        simp [EuclideanSpace.basisFun_apply]
      rw [hProd, one_smul]
    · intro β _ hne
      have hex : ∃ j : Fin degree, β j ≠ γ j := by
        by_contra hall; push Not at hall; exact hne (funext hall)
      obtain ⟨j, hj⟩ := hex
      have hProd : (∏ t : Fin degree,
          (EuclideanSpace.proj (𝕜 := ℝ) (β t)) (EuclideanSpace.basisFun (Fin 4) ℝ (γ t))) = 0 := by
        apply Finset.prod_eq_zero (Finset.mem_univ j)
        simp [EuclideanSpace.basisFun_apply, hj]
      rw [hProd, zero_smul]
    · intro h; exact (h (Finset.mem_univ γ)).elim
  change b.repr ((trivializationAt F W a ⟨q, reconstructTensor E J a degree eIdx v q
    (fun j => chartFrame a y (γ j))⟩).2) l = _
  rw [hEval]
  have hTriv : (trivializationAt F W a ⟨q, ∑ l' : Fin ASDDomains.coefficientDimension,
      (v z).ofLp (eIdx (γ, l')) • CovariantWeakSobolev.frameSection F b a l' q⟩).2 =
      ∑ l' : Fin ASDDomains.coefficientDimension, (v z).ofLp (eIdx (γ, l')) • b l' := by
    rw [← (trivializationAt F W a).continuousLinearMapAt_apply_of_mem ℝ hz.2]
    simp only [map_sum, map_smul]
    apply Finset.sum_congr rfl
    intro l' _
    congr 1
    rw [(trivializationAt F W a).continuousLinearMapAt_apply_of_mem ℝ hz.2]
    exact congrArg Prod.snd ((trivializationAt F W a).apply_mk_symm hz.2 (b l'))
  rw [hTriv]
  change (b.repr.toLinearMap (∑ l' : Fin ASDDomains.coefficientDimension,
    (v z).ofLp (eIdx (γ, l')) • b l')) l = _
  rw [map_sum]
  simp only [LinearEquiv.coe_coe, map_smul, Finsupp.coe_finsetSum, Finsupp.coe_smul, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul, Module.Basis.repr_self, Finsupp.single_apply]
  rw [Finset.sum_eq_single l]
  · simp
  · intro l' _ hne; simp [hne]
  · intro h; exact (h (Finset.mem_univ l)).elim

private theorem reconstructTensor_smooth (E : FramedSU2Bundle.{u} disk G)
    (J : ASDAdjoint.Geometry E) :
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
    ∀ (a : ASDGeometry.Complement G) (degree : ℕ)
      (eIdx : ((Fin degree → Dir) × Fin ASDDomains.coefficientDimension) ≃
        Fin (Fintype.card ((Fin degree → Dir) × Fin ASDDomains.coefficientDimension)))
      {K_η : Set Coord} (hK : IsCompact K_η)
      (hKD : K_η ⊆ (fun z : Coord => extChartAt (𝓡 4) a a + z) ⁻¹'
        CovariantWeakSobolev.chartDomain (n := 4) ASDAdjoint.AdjointModel (V := ASDAdjoint.Fiber E) a)
      {v : Coord → Color (Fintype.card ((Fin degree → Dir) × Fin ASDDomains.coefficientDimension))},
      ContDiff ℝ ∞ v → tsupport v ⊆ K_η →
      CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel (reconstructTensor E J a degree eIdx v) := by
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.ambientT2
  letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
  intro a degree eIdx K_η hK hKD v hvSmooth hvSupp
  classical
  let F := ASDAdjoint.AdjointModel
  let W := ASDAdjoint.Fiber E
  let b := ASDDomains.coefficientBasis
  let c := extChartAt (𝓡 4) a
  let coord : Coord → Coord := fun z => c a + z
  let q : Coord → ASDGeometry.Complement G := fun z => c.symm (coord z)
  let K_M : Set (ASDGeometry.Complement G) := q '' K_η
  have hqCont : ContinuousOn q K_η :=
    (continuousOn_extChartAt_symm (I := 𝓡 4) a).comp (continuous_const.add continuous_id).continuousOn
      (fun z hz => (hKD hz).1)
  have hKM_compact : IsCompact K_M := hK.image_of_continuousOn hqCont
  have hKM_closed : IsClosed K_M := hKM_compact.isClosed
  let U_a : Set (ASDGeometry.Complement G) := c.source ∩ (trivializationAt F W a).baseSet
  have hUa_open : IsOpen U_a :=
    (isOpen_extChartAt_source (I := 𝓡 4) a).inter (trivializationAt F W a).open_baseSet
  have hKM_sub : K_M ⊆ U_a := by
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨c.map_target (hKD hz).1, (hKD hz).2⟩
  apply (AdjointTensorEvaluation.originalSmoothTensor_iff_local_evaluations E J _).2
  intro O hO Y hY x₀ hx₀
  by_cases hxK : x₀ ∈ K_M
  · have hxUa : x₀ ∈ U_a := hKM_sub hxK
    have hOU : O ∩ U_a ∈ 𝓝 x₀ := (hO.inter hUa_open).mem_nhds ⟨hx₀, hxUa⟩
    have hcAt : ContMDiffAt (𝓡 4) 𝓘(ℝ, Coord) ∞ c x₀ :=
      contMDiffAt_extChartAt' (n := ∞) (by simpa only [c, extChartAt_source] using hxUa.1)
    have hcv (β : Fin degree → Dir) (l : Fin ASDDomains.coefficientDimension) :
        ContMDiffAt (𝓡 4) 𝓘(ℝ) ∞
          (fun x => (v (c x - c a)).ofLp (eIdx (β, l))) x₀ := by
      have h1 : ContDiff ℝ ∞ (fun y : Coord => (v (y - c a)).ofLp (eIdx (β, l))) :=
        (EuclideanSpace.proj (𝕜 := ℝ) (eIdx (β, l))).contDiff.comp (hvSmooth.comp (contDiff_id.sub contDiff_const))
      exact h1.contMDiff.contMDiffAt.comp x₀ hcAt
    have hYcoord (j : Fin degree) (d : Dir) :
        ContMDiffAt (𝓡 4) 𝓘(ℝ) ∞ (fun x => (CovariantSobolev.chartVector a (Y j) (c x)).ofLp d) x₀ := by
      have hcz : c x₀ ∈ c.target := c.map_source hxUa.1
      have hzu : c.symm (c x₀) ∈ O := by simpa only [c.left_inv hxUa.1] using hx₀
      have hcv := LeviCivitaSmooth.chartVector_smoothAt a (Y j) O hO (hY j) hcz hzu
      exact ((EuclideanSpace.proj (𝕜 := ℝ) d).contDiff.contDiffAt.comp _ hcv).contMDiffAt.comp x₀ hcAt
    have hFrame (l : Fin ASDDomains.coefficientDimension) :
        ContMDiffAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, F)) ∞
          (fun x => (⟨x, CovariantWeakSobolev.frameSection F b a l x⟩ : TotalSpace F W)) x₀ :=
      (adjoint_frameSection_contMDiffOn E J a b l).contMDiffAt
        ((trivializationAt F W a).open_baseSet.mem_nhds hxUa.2)
    have hSum : ContMDiffAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, F)) ∞
        (fun x => (⟨x, ∑ β : Fin degree → Dir, ∑ l : Fin ASDDomains.coefficientDimension,
          ((∏ j : Fin degree, (CovariantSobolev.chartVector a (Y j) (c x)).ofLp (β j)) *
            (v (c x - c a)).ofLp (eIdx (β, l))) •
            CovariantWeakSobolev.frameSection F b a l x⟩ : TotalSpace F W)) x₀ := by
      apply ContMDiffAt.sum_section
      intro β _
      apply ContMDiffAt.sum_section
      intro l _
      have hProd : ContMDiffAt (𝓡 4) 𝓘(ℝ) ∞
          (fun x => ∏ j : Fin degree, (CovariantSobolev.chartVector a (Y j) (c x)).ofLp (β j)) x₀ :=
        ContMDiffAt.prod fun j _ => hYcoord j (β j)
      exact (hProd.mul (hcv β l)).smul_section (hFrame l)
    apply ContMDiffAt.contMDiffWithinAt
    apply hSum.congr_of_eventuallyEq
    filter_upwards [hOU] with x hx
    congr 1
    dsimp only [reconstructTensor]
    rw [ite_eq_left hx.2]
    simp only [sum_apply, ContinuousMultilinearMap.smulRight_apply,
      ContinuousMultilinearMap.compContinuousLinearMap_apply,
      ContinuousMultilinearMap.mkPiAlgebra_apply, ContinuousLinearMap.comp_apply,
      Finset.smul_sum, smul_smul]
    apply Finset.sum_congr rfl
    intro β _
    apply Finset.sum_congr rfl
    intro l _
    congr 2
    apply Finset.prod_congr rfl
    intro j _
    change (chartCoordMap a x (Y j x)).ofLp (β j) = (CovariantSobolev.chartVector a (Y j) (c x)).ofLp (β j)
    unfold CovariantSobolev.chartVector chartCoordMap
    have hinv : (extChartAt (𝓡 4) a).symm (c x) = x := c.left_inv hx.2.1
    rw [hinv]
    rfl
  · apply ContMDiffAt.contMDiffWithinAt
    apply (Bundle.contMDiffAt_zeroSection (IB := 𝓡 4) (F := F) (E := W) (n := ∞) ℝ).congr_of_eventuallyEq
    filter_upwards [hKM_closed.isOpen_compl.mem_nhds hxK] with x hx
    change (⟨x, reconstructTensor E J a degree eIdx v x (fun j => Y j x)⟩ : TotalSpace F W) = ⟨x, (0 : W x)⟩
    rw [reconstructTensor_eq_zero_of_notMem E J a degree eIdx hvSupp x hx]
    rfl

private theorem adjointRealEnd_injective :
    Function.Injective (ASDAdjoint.AdjointFiber.realEndInclusion SU2Model) := by
  intro x y h
  apply Subtype.ext
  apply ContinuousLinearMap.ext
  intro v
  exact congrArg (fun f : SU2Model →L[ℝ] SU2Model => f v) h

private theorem adjoint_fiberIsometry_smooth
    (E : FramedSU2Bundle.{u} disk G) (J : ASDAdjoint.Geometry E) :
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
    ∀ {ν : ℕ} {omega : ℝ} (C : ASDAdjoint.OrbifoldChart E ν omega)
      (T : ASDAdjoint.Section E), ASDAdjoint.SmoothSection E J T →
      let U : TopologicalSpace.Opens Coord := ⟨ASDAdjoint.OffAxisSource (G := G) ν C.chart, C.offAxis_open⟩
      ContMDiff 𝓘(ℝ, Coord) 𝓘(ℝ, ASDAdjoint.AdjointModel) ∞
        (fun z : U => C.fiberIsometry z (T (ASDAdjoint.coverPoint ν C.chart z))) := by
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := E.bundle.normedFiber
  letI := E.bundle.totalTopology
  letI := E.bundle.fiberBundle
  letI := E.bundle.realVectorBundle
  letI := E.bundle.smoothVectorBundle
  letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
  let inc : ContMDiffMap (𝓡 4) (𝓡 4) (ASDGeometry.Complement G) (Completion.Ambient disk) ∞ :=
    ⟨Subtype.val, contMDiff_subtype_val (I := 𝓡 4) (U := G.complementOpen)⟩
  letI : ContMDiffVectorBundle ∞ SU2Model E.Fiber (𝓡 4) :=
    ContMDiffVectorBundle.pullback SU2Model E.AmbientFiber (𝓡 4) inc
  intro ν omega C T hT
  let U : TopologicalSpace.Opens Coord := ⟨ASDAdjoint.OffAxisSource (G := G) ν C.chart, C.offAxis_open⟩
  change ContMDiff 𝓘(ℝ, Coord) 𝓘(ℝ, ASDAdjoint.AdjointModel) ∞
    (fun z : U => C.fiberIsometry z (T (ASDAdjoint.coverPoint ν C.chart z)))
  intro z0
  let q0 := ASDAdjoint.coverPoint ν C.chart z0
  let ι := Fin (Module.finrank ℝ SU2Model)
  let b := Module.finBasis ℝ SU2Model
  have hex (i : ι) :=
    OriginalASDDataToCoulombQuotient.original_global_smooth_rank_two_section_with_value E q0
      ((C.unitaryFrame z0).symm (b i))
  choose s hs hval using hex
  let L : ∀ q : ASDGeometry.Complement G, SU2Model →L[ℝ] E.Fiber q := fun q =>
    (b.constr ℝ (fun i => s i q)).toContinuousLinearMap
  have hLval (q : ASDGeometry.Complement G) (v : SU2Model) :
      L q v = ∑ i : ι, b.equivFun v i • s i q := b.constr_apply_fintype ℝ (fun i => s i q) v
  have hLs (v : SU2Model) : ASDAdjoint.SmoothOriginalSection E (fun q => L q v) := by
    have hsum : ASDAdjoint.SmoothOriginalSection E (fun q => ∑ i : ι, b.equivFun v i • s i q) :=
      ContMDiff.sum_section (fun i _ => contMDiff_const.smul_section (hs i))
    convert hsum using 1
    funext q
    exact hLval q v
  let R : ∀ z : U, E.Fiber (ASDAdjoint.coverPoint ν C.chart z) →L[ℝ] SU2Model := fun z =>
    (C.unitaryFrame z).toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars ℝ
  let Ri : ∀ z : U, SU2Model →L[ℝ] E.Fiber (ASDAdjoint.coverPoint ν C.chart z) := fun z =>
    (C.unitaryFrame z).symm.toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars ℝ
  let A : U → SU2Model →L[ℝ] SU2Model := fun z =>
    (R z).comp (((ASDAdjoint.AdjointFiber.toEnd _ (T (ASDAdjoint.coverPoint ν C.chart z))).restrictScalars ℝ).comp (Ri z))
  let W : U → SU2Model →L[ℝ] SU2Model := fun z => (R z).comp (L (ASDAdjoint.coverPoint ν C.chart z))
  let Bop : U → SU2Model →L[ℝ] SU2Model := fun z =>
    (R z).comp (((ASDAdjoint.AdjointFiber.toEnd _ (T (ASDAdjoint.coverPoint ν C.chart z))).restrictScalars ℝ).comp
      (L (ASDAdjoint.coverPoint ν C.chart z)))
  have hW : ContMDiffAt 𝓘(ℝ, Coord) 𝓘(ℝ, SU2Model →L[ℝ] SU2Model) ∞ W z0 := by
    apply KnotHolonomy.Dots.Development.GaugeGeometry.contMDiffAt_clm_apply_iff.mpr
    intro v
    exact (C.frame_evaluation_smooth (fun q => L q v) (hLs v)).contMDiffAt
  have hZ : ContMDiffAt 𝓘(ℝ, Coord) 𝓘(ℝ, SU2Model →L[ℝ] SU2Model) ∞ Bop z0 := by
    apply KnotHolonomy.Dots.Development.GaugeGeometry.contMDiffAt_clm_apply_iff.mpr
    intro v
    have hTv : ASDAdjoint.SmoothOriginalSection E
        (fun q => ASDAdjoint.AdjointFiber.toEnd _ (T q) (L q v)) :=
      (J.inclusion_smooth.comp hT).clm_bundle_apply (hLs v)
    exact (C.frame_evaluation_smooth _ hTv).contMDiffAt
  have hL0 : (L q0).toLinearMap = (Ri z0).toLinearMap := by
    apply b.ext
    intro i
    change (b.constr ℝ (fun i => s i q0)) (b i) = (C.unitaryFrame z0).symm (b i)
    simpa only [Module.Basis.constr_basis] using hval i
  have hW0 : W z0 = ContinuousLinearMap.id ℝ SU2Model := by
    apply ContinuousLinearMap.ext
    intro v
    change (C.unitaryFrame z0) (L q0 v) = v
    have hLv : L q0 v = Ri z0 v := congrArg (fun f : SU2Model →ₗ[ℝ] E.Fiber q0 => f v) hL0
    rw [hLv]
    exact (C.unitaryFrame z0).apply_symm_apply v
  have hi0 : (W z0).IsInvertible := by
    rw [hW0]
    exact ⟨ContinuousLinearEquiv.refl ℝ SU2Model, rfl⟩
  have hInv := hi0.contDiffAt_map_inverse.comp_contMDiffAt hW
  have hNear : ∀ᶠ z in 𝓝 z0, (W z).IsInvertible :=
    hW.continuousAt.tendsto.eventually hi0.eventually_nhds
  have hA : ContMDiffAt 𝓘(ℝ, Coord) 𝓘(ℝ, SU2Model →L[ℝ] SU2Model) ∞ A z0 := by
    apply (hZ.clm_comp hInv).congr_of_eventuallyEq
    filter_upwards [hNear] with z hz
    apply ContinuousLinearMap.ext
    intro v
    have hv : W z ((W z).inverse v) = v := (hz.inverse_apply_eq.mp rfl).symm
    have hAW (w : SU2Model) : A z (W z w) = Bop z w := by
      change (C.unitaryFrame z) (ASDAdjoint.AdjointFiber.toEnd _ (T _)
        ((C.unitaryFrame z).symm ((C.unitaryFrame z) (L _ w)))) = _
      rw [(C.unitaryFrame z).symm_apply_apply]
      rfl
    change A z v = Bop z ((W z).inverse v)
    exact (congrArg (A z) hv.symm).trans (hAW ((W z).inverse v))
  obtain ⟨Ret, hRet⟩ := LinearMap.exists_leftInverse_of_injective
    (f := (ASDAdjoint.AdjointFiber.realEndInclusion SU2Model).toLinearMap)
    (LinearMap.ker_eq_bot.mpr adjointRealEnd_injective)
  let RR : (SU2Model →L[ℝ] SU2Model) →L[ℝ] ASDAdjoint.AdjointModel := Ret.toContinuousLinearMap
  apply (RR.contDiff.contMDiff.contMDiffAt.comp z0 hA).congr_of_eventuallyEq
  apply Eventually.of_forall
  intro z
  have hReal : ASDAdjoint.AdjointFiber.realEndInclusion SU2Model
      (C.fiberIsometry z (T (ASDAdjoint.coverPoint ν C.chart z))) = A z := by
    apply ContinuousLinearMap.ext
    intro v
    exact congrArg (fun f : SU2Model →L[ℂ] SU2Model => f v)
      (C.frame_conjugation z (T (ASDAdjoint.coverPoint ν C.chart z)))
  change C.fiberIsometry z (T (ASDAdjoint.coverPoint ν C.chart z)) = RR (A z)
  rw [← hReal]
  exact (congrArg (fun f : ASDAdjoint.AdjointModel →ₗ[ℝ] ASDAdjoint.AdjointModel => f _) hRet).symm

set_option synthInstance.maxHeartbeats 120000 in
private theorem reconstructTensor_orbifoldSmooth
    {ν : ℕ} {omega : ℝ} (S : ASDSetup.Raw.{u} disk ν omega) :
    let G := S.completion
    let E := S.bundle
    let J := S.adjoint
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
    ∀ (a : ASDGeometry.Complement G) (degree : ℕ)
      (eIdx : ((Fin degree → Dir) × Fin ASDDomains.coefficientDimension) ≃
        Fin (Fintype.card ((Fin degree → Dir) × Fin ASDDomains.coefficientDimension)))
      {K_η : Set Coord} (hK : IsCompact K_η)
      (hKD : K_η ⊆ (fun z : Coord => extChartAt (𝓡 4) a a + z) ⁻¹'
        CovariantWeakSobolev.chartDomain (n := 4) ASDAdjoint.AdjointModel (V := ASDAdjoint.Fiber E) a)
      {v : Coord → Color (Fintype.card ((Fin degree → Dir) × Fin ASDDomains.coefficientDimension))},
      ContDiff ℝ ∞ v → tsupport v ⊆ K_η →
      ASDAdjoint.OrbifoldSmoothTensor E S.atlas degree (reconstructTensor E J a degree eIdx v) := by
  intro G E J
  let M := ASDGeometry.Complement G
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.ambientT2
  letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
  intro a degree eIdx K_η hK hKD v hvSmooth hvSupp s
  classical
  let F := ASDAdjoint.AdjointModel
  let W := ASDAdjoint.Fiber E
  let b := ASDDomains.coefficientBasis
  let c := extChartAt (𝓡 4) a
  let coord : Coord → Coord := fun z => c a + z
  let q : Coord → M := fun z => c.symm (coord z)
  let K_M : Set M := q '' K_η
  let K_amb : Set (Completion.Ambient disk) := Subtype.val '' K_M
  let U_a : Set M := c.source ∩ (trivializationAt F W a).baseSet
  have hUa_open : IsOpen U_a :=
    (isOpen_extChartAt_source (I := 𝓡 4) a).inter (trivializationAt F W a).open_baseSet
  have hKM_compact : IsCompact K_M :=
    hK.image_of_continuousOn
      ((continuousOn_extChartAt_symm (I := 𝓡 4) a).comp (continuous_const.add continuous_id).continuousOn
        (fun z hz => (hKD hz).1))
  have hKamb_closed : IsClosed K_amb := (hKM_compact.image continuous_subtype_val).isClosed
  have hKM_sub : K_M ⊆ U_a := by
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨c.map_target (hKD hz).1, (hKD hz).2⟩
  let C := S.atlas.charts s
  let U := ASDGeometry.uniformizingSource G ν C.chart
  let U₀ := ASDAdjoint.OffAxisSource (G := G) ν C.chart
  let Φ := ASDGeometry.uniformizingMap G ν C.chart
  let T := reconstructTensor E J a degree eIdx v
  let f : Coord → ContinuousMultilinearMap ℝ (fun _ : Fin degree => Coord) F := fun z =>
    if hz : z ∈ U₀ then
      (C.fiberIsometry ⟨z, hz⟩).toContinuousLinearEquiv.toContinuousLinearMap.compContinuousMultilinearMap
        ((T (ASDAdjoint.coverPoint ν C.chart ⟨z, hz⟩)).compContinuousLinearMap
          (fun _ => ASDAdjoint.coverTangent ν C.chart ⟨z, hz⟩))
    else 0
  let P : Coord → M := fun z => if hz : z ∈ U₀ then ASDAdjoint.coverPoint ν C.chart ⟨z, hz⟩ else a
  have hP (z : U₀) : P z.val = ASDAdjoint.coverPoint ν C.chart z := dite_eq_left z.property
  have hPdiff : ContMDiffOn 𝓘(ℝ, Coord) (𝓡 4) ∞ P U₀ := by
    intro z hz
    obtain ⟨e, hze, he, hd, _⟩ :=
      OriginalASDDataToCoulombQuotient.original_complement_uniformizing_map_smooth_local_inverse
        G C.positive_order.ne' C.chart ⟨z, hz⟩
    apply ContMDiffAt.contMDiffWithinAt
    apply hd.congr_of_eventuallyEq
    filter_upwards [C.offAxis_open.mem_nhds hz, e.open_source.mem_nhds hze] with y hy hye
    exact (hP ⟨y, hy⟩).trans (he ⟨y, hy⟩ hye).symm
  have hTangent (z : U₀) (u : Coord) :
      mfderiv 𝓘(ℝ, Coord) (𝓡 4) P z.val ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z.val).symm u) =
        ASDAdjoint.coverTangent ν C.chart z u := by
    apply OriginalASDDataToCoulombQuotient.original_complement_cover_mfderiv_eq_native_coverTangent
      G ν C.chart z P ((hPdiff z.val z.property).contMDiffAt (C.offAxis_open.mem_nhds z.property))
    filter_upwards [C.offAxis_open.mem_nhds z.property] with y hy
    change (P y).val = _
    rw [hP ⟨y, hy⟩]
    rfl
  refine ⟨f, ?_, ?_, ?_⟩
  · intro z₀ hz₀
    by_cases hIn : Φ z₀ ∈ K_amb
    · obtain ⟨x₀, hx₀K, hx₀val⟩ := hIn
      have hz₀U₀ : z₀ ∈ U₀ := ⟨hz₀, fun hSurf => x₀.property (hx₀val ▸ hSurf)⟩
      have hx₀eq : ASDAdjoint.coverPoint ν C.chart ⟨z₀, hz₀U₀⟩ = x₀ := Subtype.ext hx₀val.symm
      have hx₀Ua : x₀ ∈ U_a := hKM_sub hx₀K
      have hPat0 : ContMDiffAt 𝓘(ℝ, Coord) (𝓡 4) ∞ P z₀ :=
        (hPdiff z₀ hz₀U₀).contMDiffAt (C.offAxis_open.mem_nhds hz₀U₀)
      have hPz₀ : P z₀ = x₀ := (hP ⟨z₀, hz₀U₀⟩).trans hx₀eq
      have hNearU : ∀ᶠ y in 𝓝 z₀, y ∈ U₀ ∧ P y ∈ U_a := by
        have hOpenPre : P ⁻¹' U_a ∈ 𝓝 z₀ := hPat0.continuousAt (hUa_open.mem_nhds (hPz₀.symm ▸ hx₀Ua))
        exact Filter.inter_mem (C.offAxis_open.mem_nhds hz₀U₀) hOpenPre
      have hLocalSec (l : Fin ASDDomains.coefficientDimension) :
          ∃ τ : ASDAdjoint.Section E, ASDAdjoint.SmoothSection E J τ ∧
            ∀ᶠ x in 𝓝 x₀, τ x = CovariantWeakSobolev.frameSection F b a l x :=
        OriginalASDDataToCoulombQuotient.original_local_smooth_section_has_global_germ
          (F := F) (V := W) (trivializationAt F W a).baseSet (trivializationAt F W a).open_baseSet
          x₀ hx₀Ua.2 (CovariantWeakSobolev.frameSection F b a l)
          (adjoint_frameSection_contMDiffOn E J a b l)
      choose τ hτSmooth hτAgree using hLocalSec
      have hNearAgree : ∀ᶠ y in 𝓝 z₀, ∀ l : Fin ASDDomains.coefficientDimension,
          τ l (P y) = CovariantWeakSobolev.frameSection F b a l (P y) := by
        have hAll : ∀ᶠ x in 𝓝 x₀, ∀ l, τ l x = CovariantWeakSobolev.frameSection F b a l x :=
          Filter.eventually_all.mpr hτAgree
        exact hPat0.continuousAt.tendsto.eventually (hPz₀.symm ▸ hAll)
      have hcgAt : ContDiffAt ℝ ∞ (fun y => c (P y)) z₀ := by
        have hcAt : ContMDiffAt (𝓡 4) 𝓘(ℝ, Coord) ∞ c (P z₀) :=
          contMDiffAt_extChartAt' (n := ∞) (by simpa only [c, extChartAt_source, hPz₀] using hx₀Ua.1)
        exact (hcAt.comp z₀ hPat0).contDiffAt
      have hFibAt (l : Fin ASDDomains.coefficientDimension) :
          ContDiffAt ℝ ∞ (fun y => if hy : y ∈ U₀ then
            C.fiberIsometry ⟨y, hy⟩ (τ l (ASDAdjoint.coverPoint ν C.chart ⟨y, hy⟩)) else 0) z₀ := by
        let Uo : TopologicalSpace.Opens Coord := ⟨U₀, C.offAxis_open⟩
        let y0 : Uo := ⟨z₀, hz₀U₀⟩
        let gFib : Coord → F := fun y => if hy : y ∈ U₀ then
          C.fiberIsometry ⟨y, hy⟩ (τ l (ASDAdjoint.coverPoint ν C.chart ⟨y, hy⟩)) else 0
        have hs : ContMDiffAt 𝓘(ℝ, Coord) 𝓘(ℝ, F) ∞ (fun w : Uo => gFib w.val) y0 := by
          have hEq : (fun w : Uo => gFib w.val) =
              (fun z : Uo => C.fiberIsometry z (τ l (ASDAdjoint.coverPoint ν C.chart z))) :=
            funext fun w => dite_eq_left w.property
          rw [hEq]
          exact adjoint_fiberIsometry_smooth E J C (τ l) (hτSmooth l) y0
        exact ((contMDiffAt_subtype_iff (x := y0)).mp hs).contDiffAt
      let basisMult (α : Fin degree → Dir) :
          F →L[ℝ] ContinuousMultilinearMap ℝ (fun _ : Fin degree => Coord) F :=
        LinearMap.toContinuousLinearMap
          { toFun := fun w => ((ContinuousMultilinearMap.mkPiAlgebra ℝ (Fin degree) ℝ).compContinuousLinearMap
              (fun j => EuclideanSpace.proj (𝕜 := ℝ) (α j))).smulRight w
            map_add' := fun w₁ w₂ => by ext u; simp only [ContinuousMultilinearMap.smulRight_apply, add_apply, smul_add]
            map_smul' := fun r w => by
              apply ContinuousMultilinearMap.ext
              intro u
              simp only [ContinuousMultilinearMap.smulRight_apply, RingHom.id_apply, smul_apply]
              exact smul_comm (_ : ℝ) r w }
      have hExprAt : ContDiffAt ℝ ∞
          (fun y => ∑ β : Fin degree → Dir, ∑ l : Fin ASDDomains.coefficientDimension,
            ∑ α : Fin degree → Dir,
              ((v (c (P y) - c a)).ofLp (eIdx (β, l)) *
                ∏ j : Fin degree, (fderiv ℝ (fun y' => c (P y')) y (dir (α j))).ofLp (β j)) •
              basisMult α (if hy : y ∈ U₀ then
                C.fiberIsometry ⟨y, hy⟩ (τ l (ASDAdjoint.coverPoint ν C.chart ⟨y, hy⟩)) else 0)) z₀ := by
        apply ContDiffAt.sum
        intro β _
        apply ContDiffAt.sum
        intro l _
        apply ContDiffAt.sum
        intro α _
        have hv1 : ContDiffAt ℝ ∞ (fun y => (v (c (P y) - c a)).ofLp (eIdx (β, l))) z₀ :=
          ((EuclideanSpace.proj (𝕜 := ℝ) (eIdx (β, l))).contDiff.contDiffAt.comp _
            (hvSmooth.contDiffAt.comp _ (hcgAt.sub contDiffAt_const)))
        have hdf : ContDiffAt ℝ ∞ (fderiv ℝ (fun y' => c (P y'))) z₀ :=
          hcgAt.fderiv_right (by simp)
        have hProd : ContDiffAt ℝ ∞
            (fun y => ∏ j : Fin degree, (fderiv ℝ (fun y' => c (P y')) y (dir (α j))).ofLp (β j)) z₀ := by
          have hind : ∀ s : Finset (Fin degree), ContDiffAt ℝ ∞
              (fun y => ∏ j ∈ s, (fderiv ℝ (fun y' => c (P y')) y (dir (α j))).ofLp (β j)) z₀ := by
            intro s
            induction s using Finset.induction_on with
            | empty => simpa using contDiffAt_const
            | @insert j s hj ih =>
                simp_rw [Finset.prod_insert hj]
                exact ((EuclideanSpace.proj (𝕜 := ℝ) (β j)).contDiff.contDiffAt.comp _
                  (hdf.clm_apply contDiffAt_const)).mul ih
          exact hind Finset.univ
        have hScalar : ContDiffAt ℝ ∞
            (fun y => ((v (c (P y) - c a)).ofLp (eIdx (β, l)) : ℝ) *
              ∏ j : Fin degree, (fderiv ℝ (fun y' => c (P y')) y (dir (α j))).ofLp (β j)) z₀ :=
          hv1.mul hProd
        let CT := ContinuousMultilinearMap ℝ (fun _ : Fin degree => Coord) F
        have hBasis : ContDiff ℝ ∞ (basisMult α : F → CT) :=
          ContinuousLinearMap.contDiff (𝕜 := ℝ) (E := F) (F := CT) (basisMult α)
        have hTensor : ContDiffAt ℝ ∞
            ((basisMult α : F → CT) ∘ fun y => if hy : y ∈ U₀ then
              C.fiberIsometry ⟨y, hy⟩ (τ l (ASDAdjoint.coverPoint ν C.chart ⟨y, hy⟩)) else 0) z₀ :=
          hBasis.contDiffAt.comp z₀ (hFibAt l)
        exact ContDiffAt.smul (𝕜' := ℝ) hScalar hTensor
      apply ContDiffAt.contDiffWithinAt
      apply hExprAt.congr_of_eventuallyEq
      filter_upwards [hNearU, hNearAgree] with y hy hAg
      apply ContinuousMultilinearMap.ext
      intro u
      have hyU₀ : y ∈ U₀ := hy.1
      have hyUa : P y ∈ U_a := hy.2
      have hcgChain (w : Coord) :
          chartCoordMap a (P y) (ASDAdjoint.coverTangent ν C.chart ⟨y, hyU₀⟩ w) =
            fderiv ℝ (fun y' => c (P y')) y w := by
        rw [← hTangent ⟨y, hyU₀⟩ w]
        have hcMD : MDifferentiableAt (𝓡 4) 𝓘(ℝ, Coord) c (P y) :=
          (contMDiffAt_extChartAt' (n := ∞) (by simpa only [c, extChartAt_source] using hyUa.1)).mdifferentiableAt (by simp)
        have hPMD : MDifferentiableAt 𝓘(ℝ, Coord) (𝓡 4) P y :=
          ((hPdiff y hyU₀).contMDiffAt (C.offAxis_open.mem_nhds hyU₀)).mdifferentiableAt (by simp)
        have hComp := mfderiv_comp y hcMD hPMD
        change (NormedSpace.fromTangentSpace (𝕜 := ℝ) (c (P y)))
          ((mfderiv (𝓡 4) 𝓘(ℝ, Coord) c (P y)) ((mfderiv 𝓘(ℝ, Coord) (𝓡 4) P y)
            ((NormedSpace.fromTangentSpace (𝕜 := ℝ) y).symm w))) = _
        have h1 : (mfderiv (𝓡 4) 𝓘(ℝ, Coord) c (P y)) ((mfderiv 𝓘(ℝ, Coord) (𝓡 4) P y)
            ((NormedSpace.fromTangentSpace (𝕜 := ℝ) y).symm w)) =
            (mfderiv 𝓘(ℝ, Coord) 𝓘(ℝ, Coord) (c ∘ P) y) ((NormedSpace.fromTangentSpace (𝕜 := ℝ) y).symm w) :=
          (DFunLike.congr_fun hComp ((NormedSpace.fromTangentSpace (𝕜 := ℝ) y).symm w)).symm
        rw [h1, mfderiv_eq_fderiv]
        rfl
      have hExpand (j : Fin degree) (β : Fin degree → Dir) :
          (chartCoordMap a (P y) (ASDAdjoint.coverTangent ν C.chart ⟨y, hyU₀⟩ (u j))).ofLp (β j) =
            ∑ d : Dir, (u j).ofLp d * (fderiv ℝ (fun y' => c (P y')) y (dir d)).ofLp (β j) := by
        rw [hcgChain (u j)]
        have hu : u j = ∑ d : Dir, (u j).ofLp d • dir d := by
          simpa only [EuclideanSpace.basisFun_repr, basisFun_eq_dir] using
            ((EuclideanSpace.basisFun (Fin 4) ℝ).sum_repr (u j)).symm
        conv_lhs => rw [hu]
        rw [map_sum, piLp_sum_ofLp]
        apply Finset.sum_congr rfl
        intro d _
        simp only [map_smul, PiLp.smul_apply, smul_eq_mul]
      let w₀ : U₀ := ⟨y,hyU₀⟩
      let x := ASDAdjoint.coverPoint ν C.chart w₀
      let L := (C.fiberIsometry w₀).toContinuousLinearEquiv.toContinuousLinearMap
      have hPx : P y = x := hP w₀
      have hx : x ∈ (extChartAt (𝓡 4) a).source ∩ (trivializationAt F W a).baseSet :=
        hPx ▸ hyUa
      have hfValue : f y u = L (T x (fun j => ASDAdjoint.coverTangent ν C.chart w₀ (u j))) := by
        simp only [f, dite_eq_left hyU₀]
        rfl
      have hTValue : T x = ∑ β : Fin degree → Dir,
          ((ContinuousMultilinearMap.mkPiAlgebra ℝ (Fin degree) ℝ).compContinuousLinearMap
            (fun j => (EuclideanSpace.proj (𝕜 := ℝ) (β j)).comp (chartCoordMap a x))).smulRight
            (∑ l : Fin ASDDomains.coefficientDimension,
              (v (c x - c a)).ofLp (eIdx (β, l)) •
                CovariantWeakSobolev.frameSection F b a l x) := by
        change reconstructTensor E J a degree eIdx v x = _
        unfold reconstructTensor
        rw [ite_eq_left hx]
      have hFrame (l : Fin ASDDomains.coefficientDimension) :
          τ l x = CovariantWeakSobolev.frameSection F b a l x := by
        have h := hAg l
        rw [hPx] at h
        exact h
      change f y u = _
      rw [hfValue, hTValue]
      simp only [dite_eq_left hyU₀, hPx, _root_.sum_apply,
        ContinuousMultilinearMap.smulRight_apply, ContinuousMultilinearMap.compContinuousLinearMap_apply,
        ContinuousMultilinearMap.mkPiAlgebra_apply, ContinuousLinearMap.comp_apply,
        map_sum, map_smul, Finset.smul_sum, smul_smul, basisMult,
        LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk]
      apply Finset.sum_congr rfl
      intro β _
      apply Finset.sum_congr rfl
      intro l _
      have hExpand' (j : Fin degree) :
          (chartCoordMap a x (ASDAdjoint.coverTangent ν C.chart w₀ (u j))).ofLp (β j) =
            ∑ d : Dir, (u j).ofLp d * (fderiv ℝ (fun y' => c (P y')) y (dir d)).ofLp (β j) := by
        rw [← hPx]
        exact hExpand j β
      have hProdExp :
          (∏ j : Fin degree, (chartCoordMap a x
            (ASDAdjoint.coverTangent ν C.chart w₀ (u j))).ofLp (β j)) =
          ∑ α : Fin degree → Dir,
            (∏ j : Fin degree, (fderiv ℝ (fun y' => c (P y')) y (dir (α j))).ofLp (β j)) *
            (∏ j : Fin degree, (u j).ofLp (α j)) := by
        simp_rw [hExpand']
        rw [Fintype.prod_sum]
        apply Finset.sum_congr rfl
        intro α _
        rw [← Finset.prod_mul_distrib]
        apply Finset.prod_congr rfl
        intro j _
        ring
      let coef : ℝ := (v (c x - c a)).ofLp (eIdx (β, l))
      let Jα (α : Fin degree → Dir) : ℝ :=
        ∏ j, (fderiv ℝ (fun y' => c (P y')) y (dir (α j))).ofLp (β j)
      let Uα (α : Fin degree → Dir) : ℝ := ∏ j, (u j).ofLp (α j)
      let fiberValue := L (CovariantWeakSobolev.frameSection F b a l x)
      have hfiber : C.fiberIsometry w₀ (τ l x) = fiberValue :=
        congrArg L (hFrame l)
      change
        ((∏ j, (chartCoordMap a x (ASDAdjoint.coverTangent ν C.chart w₀ (u j))).ofLp (β j)) *
          coef) • fiberValue =
        ∑ α : Fin degree → Dir, (coef * Jα α) • (Uα α • (C.fiberIsometry w₀ (τ l x)))
      rw [hProdExp, hfiber, Finset.sum_mul, Finset.sum_smul]
      apply Finset.sum_congr rfl
      intro α _
      simp only [smul_smul, Jα, Uα]
      congr 1
      ring
    · have hUniformizer :=
        OriginalASDNormalUniformizerIsTheSameOpenDeckQuotient.the_actual_radius_preserving_normal_uniformizer_is_the_same_open_integer_deck_quotient
          ν C.positive_order
      have hContPhi : ContinuousOn Φ U :=
        C.chart.chart.continuousOn.comp hUniformizer.1.continuousOn (fun _ hz => hz)
      have hOpenOut : IsOpen (U ∩ Φ ⁻¹' K_ambᶜ) :=
        hContPhi.isOpen_inter_preimage C.uniformizing_open hKamb_closed.isOpen_compl
      apply ContDiffAt.contDiffWithinAt
      apply (contDiffAt_const (c := (0 : ContinuousMultilinearMap ℝ (fun _ : Fin degree => Coord) F))).congr_of_eventuallyEq
      filter_upwards [hOpenOut.mem_nhds ⟨hz₀, hIn⟩] with y hy
      change f y = 0
      dsimp only [f]
      split_ifs with hyU₀
      · have hNotKM : ASDAdjoint.coverPoint ν C.chart ⟨y, hyU₀⟩ ∉ K_M := by
          intro hMem
          exact hy.2 ⟨ASDAdjoint.coverPoint ν C.chart ⟨y, hyU₀⟩, hMem, rfl⟩
        have hT0 : T (ASDAdjoint.coverPoint ν C.chart ⟨y, hyU₀⟩) = 0 :=
          reconstructTensor_eq_zero_of_notMem E J a degree eIdx hvSupp _ hNotKM
        apply ContinuousMultilinearMap.ext
        intro u
        change C.fiberIsometry ⟨y,hyU₀⟩
          (T (ASDAdjoint.coverPoint ν C.chart ⟨y,hyU₀⟩)
            (fun j => ASDAdjoint.coverTangent ν C.chart ⟨y,hyU₀⟩ (u j))) = _
        rw [hT0, zero_apply, map_zero, zero_apply]
      · rfl
  · intro z u
    change (f z.val) u = _
    have hz : z.val ∈ U₀ := z.property
    simp only [f, dite_eq_left hz]
    rfl
  · intro k z hz u
    have hDeckInfo :=
      OriginalASDAtlasChartHasItsActualFiniteDeckAndAxisCenter.same_original_axis_chart_has_its_actual_finite_free_punctured_deck
        S s
    obtain ⟨Γ, _, _, hj, _, _⟩ := hDeckInfo.2.2.2
    obtain ⟨γ, hγ, _⟩ := hj k
    have hDeckSmooth : ContDiff ℝ ∞ (ASDAdjoint.deckCoordinates ν k) := by
      have hEq : ASDAdjoint.deckCoordinates ν k = γ.val.1.toContinuousLinearEquiv.toContinuousLinearMap :=
        funext fun y => (hγ y).symm
      rw [hEq]
      exact γ.val.1.toContinuousLinearEquiv.toContinuousLinearMap.contDiff
    have hDeckBase : ASDGeometry.uniformizingMap G ν C.chart (ASDAdjoint.deckCoordinates ν k z) =
        ASDGeometry.uniformizingMap G ν C.chart z := C.deck_base k z hz
    by_cases hzU₀ : z ∈ U₀
    · have hwU₀ : ASDAdjoint.deckCoordinates ν k z ∈ U₀ := by
        refine ⟨C.deck_source k z hz, ?_⟩
        rw [hDeckBase]
        exact hzU₀.2
      let z' : U₀ := ⟨z, hzU₀⟩
      let w' : U₀ := ⟨ASDAdjoint.deckCoordinates ν k z, hwU₀⟩
      have hbase : ASDAdjoint.coverPoint ν C.chart w' = ASDAdjoint.coverPoint ν C.chart z' :=
        Subtype.ext hDeckBase
      have hPdeck : (P ∘ ASDAdjoint.deckCoordinates ν k) =ᶠ[𝓝 z] P := by
        have hNear1 : ∀ᶠ y in 𝓝 z, y ∈ U₀ := C.offAxis_open.mem_nhds hzU₀
        have hNear2 : ∀ᶠ y in 𝓝 z, ASDAdjoint.deckCoordinates ν k y ∈ U₀ :=
          hDeckSmooth.continuous.continuousAt (C.offAxis_open.mem_nhds hwU₀)
        filter_upwards [hNear1, hNear2] with y hy1 hy2
        change P (ASDAdjoint.deckCoordinates ν k y) = P y
        rw [hP ⟨ASDAdjoint.deckCoordinates ν k y, hy2⟩, hP ⟨y, hy1⟩]
        exact Subtype.ext (C.deck_base k y hy1.1)
      have hChain : ∀ i : Fin degree,
          ASDAdjoint.coverTangent ν C.chart w' (fderiv ℝ (ASDAdjoint.deckCoordinates ν k) z (u i)) =
            (Eq.mp (congrArg (fun p : M => TangentSpace (𝓡 4) p) hbase.symm)
              (ASDAdjoint.coverTangent ν C.chart z' (u i))) := by
        intro i
        have hEq1 : (mfderiv 𝓘(ℝ, Coord) (𝓡 4) (P ∘ ASDAdjoint.deckCoordinates ν k) z)
            ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm (u i)) =
            (mfderiv 𝓘(ℝ, Coord) (𝓡 4) P w'.val)
              ((NormedSpace.fromTangentSpace (𝕜 := ℝ) w'.val).symm
                (fderiv ℝ (ASDAdjoint.deckCoordinates ν k) z (u i))) := by
          have hPmd : MDifferentiableAt 𝓘(ℝ, Coord) (𝓡 4) P w'.val :=
            ((hPdiff w'.val w'.property).contMDiffAt (C.offAxis_open.mem_nhds w'.property)).mdifferentiableAt (by simp)
          have hDmd : MDifferentiableAt 𝓘(ℝ, Coord) 𝓘(ℝ, Coord) (ASDAdjoint.deckCoordinates ν k) z :=
            hDeckSmooth.contMDiff.contMDiffAt.mdifferentiableAt (by simp)
          have hc := DFunLike.congr_fun (mfderiv_comp z hPmd hDmd)
            ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm (u i))
          exact hc.trans (by
            change (mfderiv 𝓘(ℝ, Coord) (𝓡 4) P w'.val)
              ((mfderiv 𝓘(ℝ, Coord) 𝓘(ℝ, Coord) (ASDAdjoint.deckCoordinates ν k) z)
                ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm (u i))) = _
            rw [mfderiv_eq_fderiv]
            rfl)
        have hEq2 : (mfderiv 𝓘(ℝ, Coord) (𝓡 4) (P ∘ ASDAdjoint.deckCoordinates ν k) z)
            ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm (u i)) =
            Eq.mp (congrArg (fun p : M => TangentSpace (𝓡 4) p)
              (show P z = P w'.val from (hP z').trans (hbase.symm.trans (hP w').symm)))
              ((mfderiv 𝓘(ℝ, Coord) (𝓡 4) P z) ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm (u i))) := by
          have hfg := hPdeck.mfderiv_eq (I := 𝓘(ℝ, Coord)) (I' := 𝓡 4)
          exact congrArg (fun L => L ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm (u i))) hfg
        rw [hTangent w'] at hEq1
        rw [hTangent z'] at hEq2
        have hEq3 := hEq1.symm.trans hEq2
        convert hEq3 using 1
      have hTeq : T (ASDAdjoint.coverPoint ν C.chart w')
          (fun i => ASDAdjoint.coverTangent ν C.chart w' (fderiv ℝ (ASDAdjoint.deckCoordinates ν k) z (u i))) =
          hbase.symm ▸ T (ASDAdjoint.coverPoint ν C.chart z')
            (fun i => ASDAdjoint.coverTangent ν C.chart z' (u i)) := by
        have hArg : (fun i => ASDAdjoint.coverTangent ν C.chart w'
            (fderiv ℝ (ASDAdjoint.deckCoordinates ν k) z (u i))) =
            (fun i => Eq.mp (congrArg (fun p : M => TangentSpace (𝓡 4) p) hbase.symm)
              (ASDAdjoint.coverTangent ν C.chart z' (u i))) := funext hChain
        rw [hArg]
        have hGen : ∀ (p₁ p₂ : M) (h : p₁ = p₂) (v_t : Fin degree → TangentSpace (𝓡 4) p₂),
            T p₁ (fun i => Eq.mp (congrArg (fun p : M => TangentSpace (𝓡 4) p) h.symm) (v_t i)) =
              h.symm ▸ T p₂ v_t := by
          rintro p _ rfl v_t; rfl
        exact hGen _ _ hbase _
      simp only [f, dite_eq_left hwU₀, dite_eq_left hzU₀,
        ContinuousLinearMap.compContinuousMultilinearMap_coe, Function.comp_apply,
        ContinuousLinearEquiv.coe_coe]
      change C.fiberIsometry w' (T (ASDAdjoint.coverPoint ν C.chart w')
          (fun i => ASDAdjoint.coverTangent ν C.chart w' (fderiv ℝ (ASDAdjoint.deckCoordinates ν k) z (u i)))) =
        C.isotropy k (C.fiberIsometry z' (T (ASDAdjoint.coverPoint ν C.chart z')
          (fun i => ASDAdjoint.coverTangent ν C.chart z' (u i))))
      rw [hTeq]
      exact C.deck_fibers k z' w' rfl hbase _
    · have hwNot : ASDAdjoint.deckCoordinates ν k z ∉ U₀ := by
        intro hw
        exact hzU₀ ⟨hz, hDeckBase ▸ hw.2⟩
      simp [f, dite_eq_right hwNot, dite_eq_right hzU₀]

end ReconstructRegularTensor

/-! ## Section D: Measure pushforward, compact MemLp, and localReadout L² comparison -/

private theorem piLp_two_norm_le_sum {ι : Type*} [Fintype ι] {α : ι → Type*}
    [∀ i, NormedAddCommGroup (α i)] (x : PiLp 2 α) :
    ‖x‖ ≤ ∑ i : ι, ‖x.ofLp i‖ := by
  classical
  have hnn : 0 ≤ ∑ i : ι, ‖x.ofLp i‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hsq : ∀ (s : Finset ι), ∑ i ∈ s, ‖x.ofLp i‖ ^ 2 ≤ (∑ i ∈ s, ‖x.ofLp i‖) ^ 2 := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, add_sq]
        have h1 : 0 ≤ 2 * ‖x.ofLp a‖ * ∑ i ∈ s, ‖x.ofLp i‖ :=
          mul_nonneg (mul_nonneg (by norm_num) (norm_nonneg _))
            (Finset.sum_nonneg fun _ _ => norm_nonneg _)
        linarith
  nlinarith [PiLp.norm_sq_eq_of_L2 α x, hsq Finset.univ, norm_nonneg x, hnn]

private theorem ae_pullback_of_map_le {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} {f : α → β} {P : β → Prop}
    (hMap : Measure.map f μ ≤ ν) (hMeas : AEMeasurable f μ) (hP : ∀ᵐ y ∂ν, P y) :
    ∀ᵐ x ∂μ, P (f x) := by
  obtain ⟨N, hSub, hNmeas, hNzero⟩ := exists_measurable_superset_of_null hP
  have hPre : μ (f ⁻¹' N) = 0 := by
    have h1 : (Measure.map f μ) N ≤ ν N := hMap N
    rw [Measure.map_apply_of_aemeasurable hMeas hNmeas, hNzero, nonpos_iff_eq_zero] at h1
    exact h1
  exact measure_mono_null (fun x hx => hSub hx) hPre

private theorem localReadout_le_sum_tensorCoeff
    {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
    (E : FramedSU2Bundle.{u} disk G) (J : ASDAdjoint.Geometry E) :
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
    ∀ (g : ASDGeometry.Metric G) (a : ASDGeometry.Complement G)
      (bF : OrthonormalBasis (Fin ASDDomains.coefficientDimension) ℝ ASDAdjoint.AdjointModel)
      (degree j : ℕ) {radius : ℝ},
      Metric.closedBall (0 : Coord) radius ⊆ (fun z : Coord => extChartAt (𝓡 4) a a + z) ⁻¹'
        CovariantWeakSobolev.chartDomain (n := 4) ASDAdjoint.AdjointModel (V := ASDAdjoint.Fiber E) a →
      ∃ L : ℝ, 0 < L ∧
        ∀ (Δ : CovariantSobolev.Tensor (n := 4) (V := ASDAdjoint.Fiber E)
            (CovariantSobolev.tensorRank degree j))
          (z : Coord), z ∈ Metric.ball (0 : Coord) radius →
          let eIdx := Fintype.equivFin ((Fin degree → Dir) × Fin ASDDomains.coefficientDimension)
          ‖AdjointTensorChartReadout.localReadout E J g a bF Δ (extChartAt (𝓡 4) a a + z)‖ ≤
            L * ∑ w : Slots j,
              ‖(WithLp.toLp 2 (fun idx : Fin (Fintype.card ((Fin degree → Dir) × Fin ASDDomains.coefficientDimension)) =>
                CovariantWeakSobolev.tensorCoefficient ASDAdjoint.AdjointModel ASDDomains.coefficientBasis
                  Δ a (splitIndex degree j w (eIdx.symm idx).1) (eIdx.symm idx).2
                  (extChartAt (𝓡 4) a a + z)) :
                Color (Fintype.card ((Fin degree → Dir) × Fin ASDDomains.coefficientDimension)))‖ := by
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
  intro g a bF degree j radius hClosed
  classical
  let F := ASDAdjoint.AdjointModel
  let W := ASDAdjoint.Fiber E
  let b := ASDDomains.coefficientBasis
  let r_adj := ASDDomains.coefficientDimension
  let p := CovariantSobolev.tensorRank degree j
  let coord : Coord → Coord := fun z => extChartAt (𝓡 4) a a + z
  let Q := Metric.closedBall (0 : Coord) radius
  have hQcomp : IsCompact Q := isCompact_closedBall 0 radius
  have hFcBnd (u v : Dir) : ∃ M : ℝ, ∀ z ∈ Q, ‖ChartSmoothMetricFrame.frameCoeff g a (coord z) u v‖ ≤ M := by
    have hCont : ContinuousOn (fun z : Coord => ChartSmoothMetricFrame.frameCoeff g a (coord z) u v) Q :=
      ((ChartSmoothMetricFrame.frameCoeff_entry_smooth g a u v).comp
        (contDiff_const.add contDiff_id).contDiffOn (fun z hz => (hClosed hz).1)).continuousOn
    exact hQcomp.exists_bound_of_continuousOn hCont
  choose Mfc hMfc using hFcBnd
  let M1 : ℝ := max 1 (∑ u : Dir, ∑ v : Dir, max 0 (Mfc u v))
  have hM1pos : 0 < M1 := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hFcLe (u v : Dir) (z : Coord) (hz : z ∈ Q) :
      |ChartSmoothMetricFrame.frameCoeff g a (coord z) u v| ≤ M1 := by
    have h1' : |ChartSmoothMetricFrame.frameCoeff g a (coord z) u v| ≤ Mfc u v := by
      simpa only [Real.norm_eq_abs] using hMfc u v z hz
    have h1 : |ChartSmoothMetricFrame.frameCoeff g a (coord z) u v| ≤ max 0 (Mfc u v) :=
      h1'.trans (le_max_right _ _)
    have h2 : max 0 (Mfc u v) ≤ ∑ v' : Dir, max 0 (Mfc u v') :=
      Finset.single_le_sum (f := fun v' => max 0 (Mfc u v')) (fun _ _ => le_max_left _ _) (Finset.mem_univ v)
    have h3 : (∑ v' : Dir, max 0 (Mfc u v')) ≤ ∑ u' : Dir, ∑ v' : Dir, max 0 (Mfc u' v') :=
      Finset.single_le_sum (f := fun u' => ∑ v' : Dir, max 0 (Mfc u' v'))
        (fun _ _ => Finset.sum_nonneg fun _ _ => le_max_left _ _) (Finset.mem_univ u)
    exact (h1.trans (h2.trans h3)).trans (le_max_right _ _)
  let M2 : ℝ := max 1 (∑ l : Fin r_adj, ∑ o : Fin r_adj, |inner ℝ (b l) (bF o)|)
  have hM2pos : 0 < M2 := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hInnLe (l o : Fin r_adj) : |inner ℝ (b l) (bF o)| ≤ M2 := by
    have h1 : |inner ℝ (b l) (bF o)| ≤ ∑ o' : Fin r_adj, |inner ℝ (b l) (bF o')| :=
      Finset.single_le_sum (f := fun o' => |inner ℝ (b l) (bF o')|) (fun _ _ => abs_nonneg _) (Finset.mem_univ o)
    have h2 : (∑ o' : Fin r_adj, |inner ℝ (b l) (bF o')|) ≤
        ∑ l' : Fin r_adj, ∑ o' : Fin r_adj, |inner ℝ (b l') (bF o')| :=
      Finset.single_le_sum (f := fun l' => ∑ o' : Fin r_adj, |inner ℝ (b l') (bF o')|)
        (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ l)
    exact (h1.trans h2).trans (le_max_right _ _)
  let cardOut : ℝ := (Fintype.card (TensorHSReadout.Index 4 r_adj p) : ℝ) + 1
  let cardIn : ℝ := (Fintype.card ((Fin degree → Dir) × Fin r_adj) : ℝ) + 1
  let L : ℝ := cardOut * cardIn * M1 ^ p * M2
  have hLpos : 0 < L := by positivity
  refine ⟨L, hLpos, ?_⟩
  intro Δ z hz eIdx
  have hzQ : z ∈ Q := Metric.ball_subset_closedBall hz
  have hzDom := hClosed hzQ
  let vec (w : Slots j) : Color (Fintype.card ((Fin degree → Dir) × Fin r_adj)) :=
    WithLp.toLp 2 fun idx => CovariantWeakSobolev.tensorCoefficient F b Δ a
      (splitIndex degree j w (eIdx.symm idx).1) (eIdx.symm idx).2 (coord z)
  have hEntry (γ : TensorHSReadout.Index 4 r_adj p) :
      |(AdjointTensorChartReadout.localReadout E J g a bF Δ (coord z)).ofLp γ| ≤
        cardIn * M1 ^ p * M2 * ∑ w : Slots j, ‖vec w‖ := by
    have hExp : (AdjointTensorChartReadout.localReadout E J g a bF Δ (coord z)).ofLp γ =
        ∑ α : Fin p → Dir, ∑ l : Fin r_adj,
          (∏ t : Fin p, ChartSmoothMetricFrame.frameCoeff g a (coord z) (γ.1 t) (α t)) *
            inner ℝ (b l) (bF γ.2) *
            CovariantWeakSobolev.tensorCoefficient F b Δ a α l (coord z) := by
      rw [AdjointTensorChartReadout.localReadout_full_value]
      change inner ℝ ((trivializationAt F W a).continuousLinearMapAt ℝ ((extChartAt (𝓡 4) a).symm (coord z))
        (Δ ((extChartAt (𝓡 4) a).symm (coord z))
          (fun t => ∑ m : Dir, ChartSmoothMetricFrame.frameCoeff g a (coord z) (γ.1 t) m •
            chartFrame a (coord z) m))) (bF γ.2) = _
      change inner ℝ ((trivializationAt F W a).continuousLinearMapAt ℝ _
        ((Δ _).toMultilinearMap (fun t => ∑ m : Dir, _))) (bF γ.2) = _
      rw [MultilinearMap.map_sum]
      simp only [MultilinearMap.map_smul_univ, map_sum, map_smul, sum_inner, real_inner_smul_left]
      apply Finset.sum_congr rfl
      intro α _
      let v0 : F := (trivializationAt F W a).continuousLinearMapAt ℝ
        ((extChartAt (𝓡 4) a).symm (coord z))
        (Δ ((extChartAt (𝓡 4) a).symm (coord z)) (fun t => chartFrame a (coord z) (α t)))
      have hv0 : v0 = ∑ l : Fin r_adj,
          CovariantWeakSobolev.tensorCoefficient F b Δ a α l (coord z) • b l := by
        have hr := (b.sum_repr v0).symm
        convert hr using 2 with l
        congr 1
        rw [CovariantWeakSobolev.tensorCoefficient]
        dsimp only [v0]
        rw [(trivializationAt F W a).continuousLinearMapAt_apply_of_mem ℝ hzDom.2]
      change (∏ t : Fin p, ChartSmoothMetricFrame.frameCoeff g a (coord z) (γ.1 t) (α t)) *
        inner ℝ v0 (bF γ.2) = _
      rw [show inner ℝ v0 (bF γ.2) =
          ∑ l : Fin r_adj, CovariantWeakSobolev.tensorCoefficient F b Δ a α l (coord z) *
            inner ℝ (b l) (bF γ.2) by
        rw [hv0, sum_inner]
        apply Finset.sum_congr rfl
        intro l _
        rw [real_inner_smul_left]]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro l _
      ring
    rw [hExp]
    have hAbsLe :
        |∑ α : Fin p → Dir, ∑ l : Fin r_adj,
          (∏ t : Fin p, ChartSmoothMetricFrame.frameCoeff g a (coord z) (γ.1 t) (α t)) *
            inner ℝ (b l) (bF γ.2) *
            CovariantWeakSobolev.tensorCoefficient F b Δ a α l (coord z)| ≤
        ∑ α : Fin p → Dir, ∑ l : Fin r_adj,
          M1 ^ p * M2 * |CovariantWeakSobolev.tensorCoefficient F b Δ a α l (coord z)| := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun α _ =>
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ => ?_))
      rw [abs_mul, abs_mul, Finset.abs_prod]
      have hP : (∏ t : Fin p, |ChartSmoothMetricFrame.frameCoeff g a (coord z) (γ.1 t) (α t)|) ≤ M1 ^ p := by
        have hind : ∀ s : Finset (Fin p),
            (∏ t ∈ s, |ChartSmoothMetricFrame.frameCoeff g a (coord z) (γ.1 t) (α t)|) ≤ M1 ^ s.card := by
          intro s
          induction s using Finset.induction_on with
          | empty => simp
          | @insert t s ht ih =>
              rw [Finset.prod_insert ht, Finset.card_insert_of_notMem ht, pow_succ']
              exact mul_le_mul (hFcLe (γ.1 t) (α t) z hzQ) ih
                (Finset.prod_nonneg fun _ _ => abs_nonneg _) hM1pos.le
        simpa using hind Finset.univ
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul hP (hInnLe l γ.2) (abs_nonneg _) (pow_nonneg hM1pos.le p)) (abs_nonneg _)
    let splitMap : Slots j × (Fin degree → Dir) ≃ (Fin p → Dir) :=
      { toFun := fun q => splitIndex degree j q.1 q.2
        invFun := fun α => (fun s => α (splitEquiv degree j (Sum.inl s)),
          fun t => α (splitEquiv degree j (Sum.inr t)))
        left_inv := fun ⟨w, β⟩ => Prod.ext (funext fun s => splitIndex_inl degree j w β s)
          (funext fun t => splitIndex_inr degree j w β t)
        right_inv := fun α => splitIndex_reconstruct degree j α }
    have hReidx :
        (∑ α : Fin p → Dir, ∑ l : Fin r_adj,
          M1 ^ p * M2 * |CovariantWeakSobolev.tensorCoefficient F b Δ a α l (coord z)|) =
        M1 ^ p * M2 * ∑ w : Slots j, ∑ idx : (Fin degree → Dir) × Fin r_adj,
          |CovariantWeakSobolev.tensorCoefficient F b Δ a (splitIndex degree j w idx.1) idx.2 (coord z)| := by
      rw [← Fintype.sum_equiv splitMap _ _ (fun _ => rfl), Fintype.sum_prod_type]
      simp_rw [← Finset.mul_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro w _
      exact (Fintype.sum_prod_type (fun idx : (Fin degree → Dir) × Fin r_adj =>
        |CovariantWeakSobolev.tensorCoefficient F b Δ a (splitIndex degree j w idx.1) idx.2 (coord z)|)).symm
    refine hAbsLe.trans (hReidx.le.trans ?_)
    have hIn (w : Slots j) :
        (∑ idx : (Fin degree → Dir) × Fin r_adj,
          |CovariantWeakSobolev.tensorCoefficient F b Δ a (splitIndex degree j w idx.1) idx.2 (coord z)|) ≤
        cardIn * ‖vec w‖ := by
      calc
        _ ≤ ∑ _idx : (Fin degree → Dir) × Fin r_adj, ‖vec w‖ := by
          apply Finset.sum_le_sum
          intro idx _
          have hNorm := PiLp.norm_apply_le (vec w) (eIdx idx)
          simpa only [vec, Equiv.symm_apply_apply, Real.norm_eq_abs] using hNorm
        _ = (Fintype.card ((Fin degree → Dir) × Fin r_adj) : ℝ) * ‖vec w‖ := by simp
        _ ≤ cardIn * ‖vec w‖ := mul_le_mul_of_nonneg_right (by dsimp [cardIn]; linarith) (norm_nonneg _)
    calc
      M1 ^ p * M2 * ∑ w : Slots j, ∑ idx : (Fin degree → Dir) × Fin r_adj,
          |CovariantWeakSobolev.tensorCoefficient F b Δ a (splitIndex degree j w idx.1) idx.2 (coord z)|
        ≤ M1 ^ p * M2 * ∑ w : Slots j, cardIn * ‖vec w‖ :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun w _ => hIn w) (by positivity)
      _ = cardIn * M1 ^ p * M2 * ∑ w : Slots j, ‖vec w‖ := by rw [← Finset.mul_sum]; ring
  calc
    ‖AdjointTensorChartReadout.localReadout E J g a bF Δ (coord z)‖
      ≤ ∑ γ : TensorHSReadout.Index 4 r_adj p,
          ‖(AdjointTensorChartReadout.localReadout E J g a bF Δ (coord z)).ofLp γ‖ :=
        piLp_two_norm_le_sum _
    _ ≤ ∑ _γ : TensorHSReadout.Index 4 r_adj p, cardIn * M1 ^ p * M2 * ∑ w : Slots j, ‖vec w‖ :=
        Finset.sum_le_sum fun γ _ => by simpa only [Real.norm_eq_abs] using hEntry γ
    _ = (Fintype.card (TensorHSReadout.Index 4 r_adj p) : ℝ) *
          (cardIn * M1 ^ p * M2 * ∑ w : Slots j, ‖vec w‖) := by simp
    _ ≤ cardOut * (cardIn * M1 ^ p * M2 * ∑ w : Slots j, ‖vec w‖) :=
        mul_le_mul_of_nonneg_right (by dsimp [cardOut]; linarith)
          (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => norm_nonneg _))
    _ = L * ∑ w : Slots j, ‖vec w‖ := by dsimp [L]; ring

private theorem eLpNorm_compare_of_map_and_pointwise
    {M Z E₁ E₂ ι : Type*} [MeasurableSpace M] [MeasurableSpace Z]
    [NormedAddCommGroup E₁] [NormedAddCommGroup E₂] [Fintype ι]
    (Ω : Set M) (phys : Measure Z) (μ : Measure M) (chartPoint : Z → M)
    (hMeas : AEMeasurable chartPoint phys)
    (hMap : Measure.map chartPoint phys = μ.restrict Ω)
    (L : ℝ) (hL : 0 < L)
    (f : M → E₁) (r : ι → Z → E₂)
    (hf : MemLp f 2 μ) (hr : ∀ w, MemLp (r w) 2 phys)
    (hPt : ∀ᵐ z ∂phys, ‖f (chartPoint z)‖ ≤ L * ∑ w : ι, ‖r w z‖) :
    eLpNorm f 2 (μ.restrict Ω) ≤ ENNReal.ofReal L * ∑ w : ι, eLpNorm (r w) 2 phys := by
  let gsum : Z → ℝ := ∑ w : ι, fun z => ‖r w z‖
  have hfMap : AEStronglyMeasurable f (Measure.map chartPoint phys) := by
    rw [hMap]
    exact hf.aestronglyMeasurable.mono_measure Measure.restrict_le_self
  calc
    eLpNorm f 2 (μ.restrict Ω)
      = eLpNorm f 2 (Measure.map chartPoint phys) := by rw [hMap]
    _ = eLpNorm (f ∘ chartPoint) 2 phys := eLpNorm_map_measure hfMap hMeas
    _ ≤ eLpNorm (L • gsum) 2 phys := by
        apply eLpNorm_mono_ae (hfMap.comp_aemeasurable hMeas)
        filter_upwards [hPt] with z hz
        have hnn : 0 ≤ gsum z := by
          simpa only [gsum, Finset.sum_apply] using Finset.sum_nonneg fun w _ => norm_nonneg (r w z)
        have hgn : ‖(L • gsum) z‖ = L * ∑ w : ι, ‖r w z‖ := by
          rw [Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hL.le hnn)]
          simp only [gsum, Finset.sum_apply]
        rw [hgn]
        exact hz
    _ = ‖L‖ₑ * eLpNorm gsum 2 phys := eLpNorm_const_smul L gsum 2 phys
    _ = ENNReal.ofReal L * eLpNorm gsum 2 phys := by
        rw [← ofReal_norm, Real.norm_of_nonneg hL.le]
    _ ≤ ENNReal.ofReal L * ∑ w : ι, eLpNorm (fun z => ‖r w z‖) 2 phys :=
        mul_le_mul_of_nonneg_left
          (eLpNorm_sum_le (f := fun w : ι => fun z => ‖r w z‖) (s := Finset.univ)
            (show (1 : ℝ≥0∞) ≤ 2 by norm_num))
          (show (0 : ℝ≥0∞) ≤ ENNReal.ofReal L from bot_le)
    _ = ENNReal.ofReal L * ∑ w : ι, eLpNorm (r w) 2 phys := by
        congr 1
        apply Finset.sum_congr rfl
        intro w _
        exact eLpNorm_norm (r w) (hr w).aestronglyMeasurable

/-! ## Section E: Final public theorem -/

set_option Elab.async false in
set_option maxHeartbeats 1800000 in
private def regularCompactWeakAdjointJetLimit
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) : Prop := by
  let G := S.completion
  let M := ASDGeometry.Complement G
  let E := S.bundle
  let J := S.adjoint
  let F := ASDAdjoint.AdjointModel
  let W := ASDAdjoint.Fiber E
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI : MeasurableSpace M := borel M
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  let g := S.metricData.metric
  let μ := S.measure
  let Aref := S.reference.val.val
  let D := S.nativeAdjoint
  let b := ASDDomains.coefficientBasis
  exact
    S.GeometryConditions →
    (∀ a : M,
      @Measurable M (F →L[ℝ] F) (borel M) (borel (F →L[ℝ] F))
        (fun q => ((trivializationAt F W q).continuousLinearMapAt ℝ q).comp
          ((trivializationAt F W a).symmL ℝ q))) →
    (∀ a : M,
      @Measurable M (Model 4 →L[ℝ] Model 4) (borel M) (borel (Model 4 →L[ℝ] Model 4))
        (fun q => ((trivializationAt (Model 4) (TangentSpace (𝓡 4) (M := M)) a).continuousLinearMapAt ℝ q).comp
          ((trivializationAt (Model 4) (TangentSpace (𝓡 4) (M := M)) q).symmL ℝ q))) →
    ∀ (a : M) (R r : ℝ),
      let c := extChartAt (𝓡 4) a;
      let coord := fun z : Model 4 => c a + z;
      let D₀ := coord ⁻¹' CovariantWeakSobolev.chartDomain (n := 4) F (V := W) a;
      let q := fun z : Model 4 => c.symm (coord z);
      let K := fun t : ℝ => q '' Metric.closedBall (0 : Model 4) t;
      0 < R → R < Real.pi → Metric.closedBall (0 : Model 4) R ⊆ D₀ →
      0 < r → r < R/5 →
      ∀ (degree order : ℕ),
        let Weak := CovariantWeakSobolev.WeakJetWitness (n := 4) (V := W)
          F g D.val b μ (fun _ => 1) degree order;
        let jet := CovariantWeakSobolev.weakJetLpMap (n := 4) (V := W)
          F g D.val b μ (fun _ => 1) degree order;
        ∀ T : Weak,
          (∀ j, ∀ᵐ x ∂μ, x ∉ K r → T.val j x = 0) →
          ∃ v : ℕ → ASDDomains.OrbifoldCore E J S.atlas g μ Aref D degree order,
            (∀ n x, x ∉ K (3*r) → (v n).val.val x = 0) ∧
            (∀ n j, ∀ᵐ x ∂μ, x ∉ K (3*r) →
              (ASDDomains.jetMap E J S.atlas g μ Aref D degree order (v n)).ofLp j x = 0) ∧
            Tendsto (fun n => ASDDomains.jetMap E J S.atlas g μ Aref D degree order (v n))
              atTop (𝓝 (jet T))

set_option Elab.async false in
set_option maxHeartbeats 1800000 in
private theorem regular_compact_weak_adjoint_jets_core_impl
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) : regularCompactWeakAdjointJetLimit S := by
  delta regularCompactWeakAdjointJetLimit
  classical
  intro G M E J F W
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.ambientT2
  letI : MeasurableSpace M := borel M
  letI : BorelSpace M := ⟨rfl⟩
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  intro g μ Aref D b hGeom hAdj hTan a R r c coord D₀ q Kc hR hRpi hKR hr hr5 degree order Weak jet T hSupp
  let r_adj := ASDDomains.coefficientDimension
  let Idx := (Fin degree → Dir) × Fin r_adj
  let N := Fintype.card Idx
  let eIdx : Idx ≃ Fin N := Fintype.equivFin Idx
  let D_nat : Set Coord := CovariantWeakSobolev.chartDomain (n := 4) F (V := W) a
  have hDnatOpen : IsOpen D_nat := adjoint_chartDomain_isOpen E J a
  have hCoordSmooth : ContDiff ℝ ∞ coord := contDiff_const.add contDiff_id
  have hD₀Open : IsOpen D₀ := hDnatOpen.preimage hCoordSmooth.continuous
  let rad : ℝ := 3 * r
  have hradPos : 0 < rad := by dsimp [rad]; linarith
  have hrLtRad : r < rad := by dsimp [rad]; linarith
  have hradLtR : rad < R := by dsimp [rad]; linarith
  have hradPi : rad < Real.pi := hradLtR.trans hRpi
  have hClosedD₀ : Metric.closedBall (0 : Coord) rad ⊆ D₀ :=
    (Metric.closedBall_subset_closedBall hradLtR.le).trans hKR
  let B : Set Coord := Metric.ball (0 : Coord) rad
  let μB : Measure Coord := (volume : Measure Coord).restrict B
  have hBD₀ : B ⊆ D₀ := Metric.ball_subset_closedBall.trans hClosedD₀
  -- Physical measure pushforward on Ω = q '' B and K(3r) = q '' closedBall 0 (3r)
  let C_rad : Set Coord := coord '' Metric.closedBall (0 : Coord) rad
  let U_rad : Set Coord := coord '' B
  let Ω : Set M := q '' B
  have hCradComp : IsCompact C_rad :=
    (isCompact_closedBall (0 : Coord) rad).image hCoordSmooth.continuous
  have hCradSubD : C_rad ⊆ D_nat := image_subset_iff.mpr hClosedD₀
  have hCradSubT : C_rad ⊆ c.target := hCradSubD.trans fun _ hz => hz.1
  have hUradOpen : IsOpen U_rad := (Homeomorph.addLeft (c a)).isOpenMap B Metric.isOpen_ball
  have hUradSubC : U_rad ⊆ C_rad := image_mono Metric.ball_subset_closedBall
  have hKradEq : Kc rad = c.source ∩ c ⁻¹' C_rad := by
    ext x
    constructor
    · rintro ⟨z, hz, rfl⟩
      have hy : coord z ∈ c.target := (hClosedD₀ hz).1
      exact ⟨c.map_target hy, ⟨z, hz, (c.right_inv hy).symm⟩⟩
    · rintro ⟨hx, ⟨z, hz, hcz⟩⟩
      refine ⟨z, hz, ?_⟩
      change c.symm (coord z) = x
      rw [hcz, c.left_inv hx]
  have hΩEq : Ω = c.source ∩ c ⁻¹' U_rad := by
    ext x
    constructor
    · rintro ⟨z, hz, rfl⟩
      have hy : coord z ∈ c.target := (hBD₀ hz).1
      exact ⟨c.map_target hy, ⟨z, hz, (c.right_inv hy).symm⟩⟩
    · rintro ⟨hx, ⟨z, hz, hcz⟩⟩
      refine ⟨z, hz, ?_⟩
      change c.symm (coord z) = x
      rw [hcz, c.left_inv hx]
  have hMapKrad : Measure.map c (μ.restrict (Kc rad)) = PhysicalChartL2Comparison.chartWeighted G g a C_rad := by
    rw [hKradEq]
    exact PhysicalChartL2Comparison.metricVolume_map_restrict_compact g a μ hGeom.volume C_rad hCradComp hCradSubT
  have hBounds := PhysicalChartL2Comparison.compact_measure_bounds g a C_rad hCradComp hCradSubT
  let lo : ℝ := Classical.choose hBounds
  let hi : ℝ := Classical.choose (Classical.choose_spec hBounds)
  have hb := Classical.choose_spec (Classical.choose_spec hBounds)
  have hlo : 0 < lo := hb.1
  have hhi : 0 < hi := hb.2.1
  have hDensBnd : ∀ y ∈ C_rad, lo ≤ PhysicalChartL2Comparison.chartDensity G g a y ∧
      PhysicalChartL2Comparison.chartDensity G g a y ≤ hi := hb.2.2.1
  have hHiLe : PhysicalChartL2Comparison.chartWeighted G g a C_rad ≤
      ENNReal.ofReal hi • PhysicalChartL2Comparison.chartLebesgue C_rad := hb.2.2.2.2
  have hKradFinite : μ (Kc rad) < ⊤ := by
    have h1 : μ (Kc rad) = (μ.restrict (Kc rad)) Set.univ := (Measure.restrict_apply_univ _).symm
    have h2 : (μ.restrict (Kc rad)) Set.univ = (Measure.map c (μ.restrict (Kc rad))) Set.univ := by
      have hcMeas : AEMeasurable c (μ.restrict (Kc rad)) := by
        rw [hKradEq]
        exact (MetricVolumeChartRestriction.chart_aemeasurable_restrict_source a μ).mono_measure
          (Measure.restrict_mono_set μ inter_subset_left)
      rw [Measure.map_apply_of_aemeasurable hcMeas MeasurableSet.univ, preimage_univ]
    rw [h1, h2, hMapKrad]
    refine (hHiLe Set.univ).trans_lt ?_
    rw [Measure.smul_apply, smul_eq_mul, PhysicalChartL2Comparison.chartLebesgue_full_value,
      Measure.restrict_apply_univ]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hCradComp.measure_lt_top
  let d0 : Coord → ℝ := fun z => PhysicalChartL2Comparison.chartDensity G g a (coord z)
  let phys : Measure Coord := μB.withDensity (fun z => ENNReal.ofReal (d0 z))
  have hPhysBounds : ENNReal.ofReal lo • μB ≤ phys ∧ phys ≤ ENNReal.ofReal hi • μB := by
    constructor
    · rw [← withDensity_const]
      exact withDensity_mono ((ae_restrict_mem Metric.isOpen_ball.measurableSet).mono fun z hz =>
        ENNReal.ofReal_le_ofReal (hDensBnd (coord z) ⟨z, Metric.ball_subset_closedBall hz, rfl⟩).1)
    · rw [← withDensity_const]
      exact withDensity_mono ((ae_restrict_mem Metric.isOpen_ball.measurableSet).mono fun z hz =>
        ENNReal.ofReal_le_ofReal (hDensBnd (coord z) ⟨z, Metric.ball_subset_closedBall hz, rfl⟩).2)
  have hqMeas : AEMeasurable q phys := by
    have hqCont : ContinuousOn q B :=
      (continuousOn_extChartAt_symm (I := 𝓡 4) a).comp hCoordSmooth.continuous.continuousOn
        (fun z hz => (hBD₀ hz).1)
    exact (hqCont.aemeasurable Metric.isOpen_ball.measurableSet).mono_ac
      (withDensity_absolutelyContinuous _ _)
  have hKradComp : IsCompact (Kc rad) :=
    (isCompact_closedBall (0 : Coord) rad).image_of_continuousOn
      ((continuousOn_extChartAt_symm (I := 𝓡 4) a).comp hCoordSmooth.continuous.continuousOn
        (fun z hz => (hClosedD₀ hz).1))
  have hKradMeas : MeasurableSet (Kc rad) := hKradComp.isClosed.measurableSet
  have hΩOpen : IsOpen Ω := by
    rw [hΩEq]
    exact (continuousOn_extChartAt (I := 𝓡 4) a).isOpen_inter_preimage
      (isOpen_extChartAt_source (I := 𝓡 4) a) hUradOpen
  have hΩMeas : MeasurableSet Ω := hΩOpen.measurableSet
  have hMapVol : Measure.map coord μB = (volume : Measure Coord).restrict U_rad := by
    ext s hs
    have hCoordInj : Function.Injective coord := add_right_injective (c a)
    have hPreEq : coord ⁻¹' s ∩ B = coord ⁻¹' (s ∩ U_rad) := by
      ext z
      simp only [mem_inter_iff, mem_preimage, U_rad, mem_image]
      constructor
      · rintro ⟨hzs, hzB⟩; exact ⟨hzs, z, hzB, rfl⟩
      · rintro ⟨hzs, z', hz'B, hEq⟩; exact ⟨hzs, hCoordInj hEq ▸ hz'B⟩
    rw [Measure.map_apply hCoordSmooth.continuous.measurable hs,
      Measure.restrict_apply (hCoordSmooth.continuous.measurable hs), hPreEq,
      Measure.restrict_apply hs]
    have hMP := measurePreserving_add_left (volume : Measure Coord) (c a)
    have hMapEq := congrArg (fun ν : Measure Coord => ν (s ∩ U_rad)) hMP.map_eq
    rw [Measure.map_apply hCoordSmooth.continuous.measurable (hs.inter hUradOpen.measurableSet)] at hMapEq
    exact hMapEq
  have hMapΩ : Measure.map q phys = μ.restrict Ω := by
    have hcMeasK : AEMeasurable c (μ.restrict (Kc rad)) := by
      rw [hKradEq]
      exact (MetricVolumeChartRestriction.chart_aemeasurable_restrict_source a μ).mono_measure
        (Measure.restrict_mono_set μ inter_subset_left)
    have hcMeasΩ : AEMeasurable c (μ.restrict Ω) := by
      rw [hΩEq]
      exact (MetricVolumeChartRestriction.chart_aemeasurable_restrict_source a μ).mono_measure
        (Measure.restrict_mono_set μ inter_subset_left)
    have hMapCΩ : Measure.map c (μ.restrict Ω) =
        ((volume : Measure Coord).restrict U_rad).withDensity
          (fun y => ENNReal.ofReal (PhysicalChartL2Comparison.chartDensity G g a y)) := by
      have hInter : c ⁻¹' U_rad ∩ Kc rad = Ω := by
        rw [hKradEq, hΩEq]
        ext x
        simp only [mem_inter_iff, mem_preimage]
        exact ⟨fun ⟨hU, hS, _⟩ => ⟨hS, hU⟩, fun ⟨hS, hU⟩ => ⟨hU, hS, hUradSubC hU⟩⟩
      have hRest := Measure.restrict_map_of_aemeasurable hcMeasK hUradOpen.measurableSet
      rw [Measure.restrict_restrict' hKradMeas, hInter, hMapKrad] at hRest
      rw [← hRest, PhysicalChartL2Comparison.chartWeighted, PhysicalChartL2Comparison.chartLebesgue,
        MeasureTheory.restrict_withDensity hUradOpen.measurableSet,
        Measure.restrict_restrict_of_subset hUradSubC]
    have hMapCoord : Measure.map coord phys =
        ((volume : Measure Coord).restrict U_rad).withDensity
          (fun y => ENNReal.ofReal (PhysicalChartL2Comparison.chartDensity G g a y)) := by
      let eAdd : Coord ≃ᵐ Coord := MeasurableEquiv.addLeft (c a)
      have heFun : (eAdd : Coord → Coord) = coord := rfl
      ext s hs
      rw [Measure.map_apply hCoordSmooth.continuous.measurable hs,
        withDensity_apply _ (hCoordSmooth.continuous.measurable hs),
        withDensity_apply _ hs]
      have hInd : ∫⁻ z in coord ⁻¹' s, ENNReal.ofReal (d0 z) ∂μB =
          ∫⁻ z, (s.indicator (fun y => ENNReal.ofReal (PhysicalChartL2Comparison.chartDensity G g a y)))
            (eAdd z) ∂μB := by
        rw [← lintegral_indicator (hCoordSmooth.continuous.measurable hs)]
        apply congrArg (fun f : Coord → ℝ≥0∞ => ∫⁻ z, f z ∂μB)
        funext z
        have hzValue : eAdd z = coord z := congrFun heFun z
        by_cases hz : coord z ∈ s <;> simp [Set.indicator, hzValue, hz, d0]
      rw [hInd, ← lintegral_map_equiv _ eAdd, heFun, hMapVol, lintegral_indicator hs]
    have hSymmMeas : AEMeasurable c.symm
        (((volume : Measure Coord).restrict U_rad).withDensity
          (fun y => ENNReal.ofReal (PhysicalChartL2Comparison.chartDensity G g a y))) :=
      (((continuousOn_extChartAt_symm (I := 𝓡 4) a).mono (hUradSubC.trans hCradSubT)).aemeasurable
        hUradOpen.measurableSet).mono_ac (withDensity_absolutelyContinuous _ _)
    have hMapSymmCoord : AEMeasurable c.symm (Measure.map coord phys) := by
      rw [hMapCoord]
      exact hSymmMeas
    have hMapSymmChart : AEMeasurable c.symm (Measure.map c (μ.restrict Ω)) := by
      rw [hMapCΩ]
      exact hSymmMeas
    have h1 : Measure.map c.symm (Measure.map coord phys) = Measure.map q phys :=
      AEMeasurable.map_map_of_aemeasurable hMapSymmCoord
        hCoordSmooth.continuous.measurable.aemeasurable
    have h2 : Measure.map c.symm (Measure.map c (μ.restrict Ω)) = μ.restrict Ω := by
      rw [AEMeasurable.map_map_of_aemeasurable hMapSymmChart hcMeasΩ]
      have hId : (c.symm ∘ c) =ᵐ[μ.restrict Ω] id := by
        filter_upwards [ae_restrict_mem hΩMeas] with x hx
        rw [hΩEq] at hx
        exact c.left_inv hx.1
      rw [Measure.map_congr hId, Measure.map_id]
    rw [← h1, hMapCoord, ← hMapCΩ, h2]
  have hPhysAcB : phys ≪ μB := withDensity_absolutelyContinuous _ _
  have hBAcPhys : μB ≪ phys := by
    refine Measure.AbsolutelyContinuous.mk fun s _ hs => ?_
    have h1 : (ENNReal.ofReal lo • μB) s ≤ phys s := hPhysBounds.1 s
    rw [hs, Measure.smul_apply, smul_eq_mul, nonpos_iff_eq_zero, mul_eq_zero] at h1
    exact h1.resolve_left (ENNReal.ofReal_pos.mpr hlo).ne'
  -- Assemble Euclidean covariant coefficients M_op and Γ_fn on D₀
  let elemOp (idxOut idxIn : Fin N) : ColorOp N :=
    (EuclideanSpace.proj (𝕜 := ℝ) idxIn).smulRight (EuclideanSpace.single idxOut (1 : ℝ))
  have hElemApply (idxOut idxIn k : Fin N) (x : Color N) :
      (elemOp idxOut idxIn x).ofLp k = if k = idxOut then x.ofLp idxIn else 0 := by
    change (x.ofLp idxIn • EuclideanSpace.single idxOut (1 : ℝ)).ofLp k = _
    simp only [PiLp.smul_apply, smul_eq_mul, EuclideanSpace.single]
    by_cases hk : k = idxOut
    · subst hk; simp
    · simp [hk]
  let M_op (i : Dir) (z : Coord) : ColorOp N :=
    (∑ β : Fin degree → Dir, ∑ out : Fin r_adj, ∑ input : Fin r_adj,
      CovariantWeakSobolev.connectionCoefficient F D.val b a i out input (coord z) •
        elemOp (eIdx (β, out)) (eIdx (β, input))) -
    (∑ β : Fin degree → Dir, ∑ out : Fin r_adj, ∑ t : Fin degree, ∑ j : Dir,
      CovariantSobolev.christoffel g a (coord z) j i (β t) •
        elemOp (eIdx (β, out)) (eIdx (Function.update β t j, out)))
  let Γ_fn (z : Coord) (l i j : Dir) : ℝ := CovariantSobolev.christoffel g a (coord z) l i j
  have hΓ_smooth (l i j : Dir) : ContDiffOn ℝ ∞ (fun z => Γ_fn z l i j) D₀ :=
    (ChartLeviCivita.christoffel_smooth g a l i j).comp hCoordSmooth.contDiffOn (fun _ hz => hz.1)
  have hM_smooth (i : Dir) : ContDiffOn ℝ ∞ (M_op i) D₀ := by
    apply ContDiffOn.sub
    · exact ContDiffOn.sum fun β _ => ContDiffOn.sum fun out _ => ContDiffOn.sum fun input _ =>
        ((adjoint_nativeConnection_chartCoefficient_contDiffOn E J Aref D a b i out input).comp
          hCoordSmooth.contDiffOn (fun _ hz => hz)).smul contDiffOn_const
    · exact ContDiffOn.sum fun β _ => ContDiffOn.sum fun out _ => ContDiffOn.sum fun t _ =>
        ContDiffOn.sum fun j _ => (hΓ_smooth j i (β t)).smul contDiffOn_const
  have hM_eval (i : Dir) (z : Coord) (x : Color N) (β : Fin degree → Dir) (out : Fin r_adj) :
      (M_op i z x).ofLp (eIdx (β, out)) =
        (∑ input : Fin r_adj,
          CovariantWeakSobolev.connectionCoefficient F D.val b a i out input (coord z) *
            x.ofLp (eIdx (β, input))) -
        (∑ t : Fin degree, ∑ j : Dir,
          CovariantSobolev.christoffel g a (coord z) j i (β t) *
            x.ofLp (eIdx (Function.update β t j, out))) := by
    simp only [M_op, sub_apply, PiLp.sub_apply, sum_apply, smul_apply]
    simp_rw [piLp_sum_ofLp, PiLp.smul_apply, smul_eq_mul, hElemApply]
    congr 1
    · rw [Finset.sum_eq_single β]
      · rw [Finset.sum_eq_single out]
        · apply Finset.sum_congr rfl; intro input _; simp
        · intro out' _ hne
          apply Finset.sum_eq_zero; intro input _
          have hne' : eIdx (β, out) ≠ eIdx (β, out') := fun h =>
            hne (Prod.mk.inj (eIdx.injective h)).2.symm
          simp [hne']
        · intro h; exact (h (Finset.mem_univ out)).elim
      · intro β' _ hne
        apply Finset.sum_eq_zero; intro out' _
        apply Finset.sum_eq_zero; intro input _
        have hne' : eIdx (β, out) ≠ eIdx (β', out') := fun h =>
          hne (Prod.mk.inj (eIdx.injective h)).1.symm
        simp [hne']
      · intro h; exact (h (Finset.mem_univ β)).elim
    · rw [Finset.sum_eq_single β]
      · rw [Finset.sum_eq_single out]
        · apply Finset.sum_congr rfl; intro t _
          apply Finset.sum_congr rfl; intro j _; simp
        · intro out' _ hne
          apply Finset.sum_eq_zero; intro t _
          apply Finset.sum_eq_zero; intro j _
          have hne' : eIdx (β, out) ≠ eIdx (β, out') := fun h =>
            hne (Prod.mk.inj (eIdx.injective h)).2.symm
          simp [hne']
        · intro h; exact (h (Finset.mem_univ out)).elim
      · intro β' _ hne
        apply Finset.sum_eq_zero; intro out' _
        apply Finset.sum_eq_zero; intro t _
        apply Finset.sum_eq_zero; intro j _
        have hne' : eIdx (β, out) ≠ eIdx (β', out') := fun h =>
          hne (Prod.mk.inj (eIdx.injective h)).1.symm
        simp [hne']
      · intro h; exact (h (Finset.mem_univ β)).elim
  -- Build L2Family on μB from chart tensorCoefficients of T
  haveI := ball_isFiniteMeasure rad
  let U_raw (k : ℕ) (w : Slots k) (z : Coord) : Color N :=
    if hk : k ≤ order then
      WithLp.toLp 2 fun idx : Fin N =>
        CovariantWeakSobolev.tensorCoefficient F b (T.val ⟨k, Nat.lt_succ_of_le hk⟩) a
          (splitIndex degree k w (eIdx.symm idx).1) (eIdx.symm idx).2 (coord z)
    else 0
  have hU_mem (k : ℕ) (w : Slots k) : MemLp (U_raw k w) 2 μB := by
    by_cases hk : k ≤ order
    · have hMP : MeasurePreserving coord μB ((volume : Measure Coord).restrict U_rad) :=
        ⟨hCoordSmooth.continuous.measurable, hMapVol⟩
      have hEntry (idx : Fin N) :
          MemLp (fun z => (U_raw k w z).ofLp idx) 2 μB := by
        let γ := splitIndex degree k w (eIdx.symm idx).1
        let l := (eIdx.symm idx).2
        have hLoc : CovariantWeakSobolev.LocallyL2 D_nat
            (CovariantWeakSobolev.tensorCoefficient F b (T.val ⟨k, Nat.lt_succ_of_le hk⟩) a γ l) := by
          cases k with
          | zero => exact T.property.1 a γ l
          | succ k' => exact (T.property.2.1 ⟨k', Nat.lt_of_succ_le hk⟩).2.1 a γ l
        have hMemU : MemLp (CovariantWeakSobolev.tensorCoefficient F b
            (T.val ⟨k, Nat.lt_succ_of_le hk⟩) a γ l) 2 ((volume : Measure Coord).restrict U_rad) :=
          (hLoc C_rad hCradComp hCradSubD).mono_measure (Measure.restrict_mono hUradSubC le_rfl)
        have hComp := hMemU.comp_measurePreserving hMP
        convert hComp using 1
        funext z
        simp only [U_raw, dite_eq_left hk, PiLp.toLp_apply, Function.comp_apply, γ, l]
      have hEq : U_raw k w = fun z => ∑ idx : Fin N, (U_raw k w z).ofLp idx • EuclideanSpace.single idx (1 : ℝ) := by
        funext z
        simpa only [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply] using
          ((EuclideanSpace.basisFun (Fin N) ℝ).sum_repr (U_raw k w z)).symm
      rw [hEq]
      exact memLp_finsetSum Finset.univ fun idx _ =>
        ((ContinuousLinearMap.id ℝ ℝ).smulRight (EuclideanSpace.single idx (1 : ℝ))).comp_memLp'
          (hEntry idx)
    · have hEq : U_raw k w = fun _ => (0 : Color N) := by funext z; simp [U_raw, hk]
      rw [hEq]
      exact memLp_const 0
  let U_lp : L2Family N μB := fun k w => (hU_mem k w).toLp (U_raw k w)
  have hU_ae (k : ℕ) (w : Slots k) : (fun z => U_lp k w z) =ᵐ[μB] U_raw k w := (hU_mem k w).coeFn_toLp
  have hCorrRaw (k : ℕ) (hk : k < order) (i : Dir) (w : Slots k) (z : Coord) (idx : Fin N) :
      CovariantWeakSobolev.weakPartialCoefficient F g D.val b
        (T.val ⟨k, Nat.lt_succ_of_le hk.le⟩) (T.val ⟨k + 1, Nat.succ_lt_succ hk⟩) a i
        (splitIndex degree k w (eIdx.symm idx).1) (eIdx.symm idx).2 (coord z) =
      (U_raw (k + 1) (Fin.cons i w) z).ofLp idx -
        (corr M_op Γ_fn k i w (fun a' => U_raw k a' z) z).ofLp idx := by
    let β := (eIdx.symm idx).1
    let out := (eIdx.symm idx).2
    have hidx : eIdx (β, out) = idx := eIdx.apply_symm_apply idx
    have hkLe : k ≤ order := hk.le
    have hk1Le : k + 1 ≤ order := hk
    have hCorrOfLp : (corr M_op Γ_fn k i w (fun a' => U_raw k a' z) z).ofLp idx =
        (M_op i z (U_raw k w z)).ofLp idx -
          ∑ s : Fin k, ∑ j : Dir, Γ_fn z j i (w s) * (U_raw k (Function.update w s j) z).ofLp idx := by
      simp only [corr, PiLp.sub_apply, piLp_sum_ofLp, PiLp.smul_apply, smul_eq_mul]
    rw [hCorrOfLp, ← hidx, hM_eval i z (U_raw k w z) β out]
    simp only [U_raw, dite_eq_left hkLe, dite_eq_left hk1Le, PiLp.toLp_apply, Equiv.symm_apply_apply, hidx,
      CovariantWeakSobolev.weakPartialCoefficient, splitIndex_cons, Γ_fn]
    have hSplitSum :
        (∑ slot : Fin (CovariantSobolev.tensorRank degree k), ∑ j : Dir,
          CovariantSobolev.christoffel g a (coord z) j i (splitIndex degree k w β slot) *
            CovariantWeakSobolev.tensorCoefficient F b (T.val ⟨k, Nat.lt_succ_of_le hkLe⟩) a
              (Function.update (splitIndex degree k w β) slot j) out (coord z)) =
        (∑ s : Fin k, ∑ j : Dir,
          CovariantSobolev.christoffel g a (coord z) j i (w s) *
            CovariantWeakSobolev.tensorCoefficient F b (T.val ⟨k, Nat.lt_succ_of_le hkLe⟩) a
              (splitIndex degree k (Function.update w s j) β) out (coord z)) +
        (∑ t : Fin degree, ∑ j : Dir,
          CovariantSobolev.christoffel g a (coord z) j i (β t) *
            CovariantWeakSobolev.tensorCoefficient F b (T.val ⟨k, Nat.lt_succ_of_le hkLe⟩) a
              (splitIndex degree k w (Function.update β t j)) out (coord z)) := by
      rw [← Fintype.sum_equiv (splitEquiv degree k) _ _ (fun _ => rfl), Fintype.sum_sum_type]
      congr 1
      · apply Finset.sum_congr rfl; intro s _
        apply Finset.sum_congr rfl; intro j _
        rw [splitIndex_inl, splitIndex_update_inl]
      · apply Finset.sum_congr rfl; intro t _
        apply Finset.sum_congr rfl; intro j _
        rw [splitIndex_inr, splitIndex_update_inr]
    rw [hSplitSum]
    ring
  have hCov : CovWeak rad M_op Γ_fn order (fun k w z => U_lp k w z) := by
    intro k hk i w v hv
    have hCorrAe : (fun z => corr M_op Γ_fn k i w (fun a' => U_lp k a' z) z) =ᵐ[μB]
        fun z => corr M_op Γ_fn k i w (fun a' => U_raw k a' z) z := by
      filter_upwards [ae_all_iff.mpr fun a' => hU_ae k a'] with z hz
      simp only [corr, hz]
    rw [pair_left (hU_ae (k + 1) (Fin.cons i w)), pair_left (hU_ae k w), pair_left hCorrAe]
    have hvLp : MemLp v 2 μB := hv.1.continuous.memLp_of_hasCompactSupport hv.2.1
    have hdv := test_delta hv i
    have hdvLp : MemLp (delta i v) 2 μB := hdv.1.continuous.memLp_of_hasCompactSupport hdv.2.1
    have hCorrLp : MemLp (fun z => corr M_op Γ_fn k i w (fun a' => U_raw k a' z) z) 2 μB := by
      have hLp := eval_mem hClosedD₀ (corr_legal hM_smooth hΓ_smooth k i w (fun a' => .slot k a' le_rfl)) U_lp
      refine hLp.ae_eq ?_
      filter_upwards [hCorrAe] with z hz
      rw [corr_eval]
      exact hz
    have hCoordIBP (idx : Fin N) :
        (∫ z, ((U_raw (k + 1) (Fin.cons i w) z).ofLp idx -
            (corr M_op Γ_fn k i w (fun a' => U_raw k a' z) z).ofLp idx) * (v z).ofLp idx ∂μB) =
          -(∫ z, (U_raw k w z).ofLp idx * (delta i v z).ofLp idx ∂μB) := by
      let β := (eIdx.symm idx).1
      let out := (eIdx.symm idx).2
      let test_idx : Coord → ℝ := fun y => (v (y - c a)).ofLp idx
      have hTestSmooth : ContDiff ℝ ∞ test_idx :=
        (EuclideanSpace.proj (𝕜 := ℝ) idx).contDiff.comp (hv.1.comp (contDiff_id.sub contDiff_const))
      have hTestSuppSub : tsupport test_idx ⊆ coord '' tsupport v := by
        intro y hy
        by_contra hNot
        have hySub : y - c a ∉ tsupport v := fun hMem =>
          hNot ⟨y - c a, hMem, add_sub_cancel _ _⟩
        have hOpenPre : IsOpen ((fun y' : Coord => y' - c a) ⁻¹' (tsupport v)ᶜ) :=
          (isClosed_tsupport v).isOpen_compl.preimage (continuous_id.sub continuous_const)
        have hEvZero : test_idx =ᶠ[𝓝 y] 0 := by
          filter_upwards [hOpenPre.mem_nhds hySub] with y' hy'
          have hv0 : v (y' - c a) = 0 := image_eq_zero_of_notMem_tsupport hy'
          simp [test_idx, hv0]
        exact (notMem_tsupport_iff_eventuallyEq.mpr hEvZero) hy
      have hTestComp : HasCompactSupport test_idx :=
        (hv.2.1.image hCoordSmooth.continuous).of_isClosed_subset (isClosed_tsupport _) hTestSuppSub
      have hTestDom : tsupport test_idx ⊆ D_nat :=
        hTestSuppSub.trans ((image_mono hv.2.2).trans (hUradSubC.trans hCradSubD))
      have hWeak := (T.property.2.1 ⟨k, hk⟩).2.2 a i (splitIndex degree k w β) out
        test_idx hTestSmooth hTestComp hTestDom
      have hDerivTest (z : Coord) :
          fderiv ℝ test_idx (coord z) (EuclideanSpace.basisFun (Fin 4) ℝ i) = (delta i v z).ofLp idx := by
        have h1 : HasFDerivAt (fun y : Coord => y - c a) (ContinuousLinearMap.id ℝ Coord) (coord z) :=
          (hasFDerivAt_id (coord z)).sub_const (c a)
        have h2 : HasFDerivAt v (fderiv ℝ v z) (coord z - c a) := by
          rw [show coord z - c a = z by simp [coord]]
          exact (hv.1.differentiable (by simp) z).hasFDerivAt
        have h3 : HasFDerivAt (EuclideanSpace.proj (𝕜 := ℝ) idx)
            (EuclideanSpace.proj (𝕜 := ℝ) idx) (v (coord z - c a)) :=
          (EuclideanSpace.proj (𝕜 := ℝ) idx).hasFDerivAt
        have hComp := (h3.comp (coord z) (h2.comp (coord z) h1)).fderiv
        change fderiv ℝ ((EuclideanSpace.proj (𝕜 := ℝ) idx : Color N → ℝ) ∘
          v ∘ fun y : Coord => y - c a) (coord z) (EuclideanSpace.basisFun (Fin 4) ℝ i) = _
        rw [hComp, basisFun_eq_dir]
        rfl
      have hLHS :
          (∫ y, CovariantWeakSobolev.weakPartialCoefficient F g D.val b
            (T.val ⟨k, Nat.lt_succ_of_le hk.le⟩) (T.val ⟨k + 1, Nat.succ_lt_succ hk⟩) a i
            (splitIndex degree k w β) out y * test_idx y) =
          ∫ z, ((U_raw (k + 1) (Fin.cons i w) z).ofLp idx -
            (corr M_op Γ_fn k i w (fun a' => U_raw k a' z) z).ofLp idx) * (v z).ofLp idx ∂μB := by
        rw [← integral_add_left_eq_self _ (c a)]
        rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := B)]
        · apply setIntegral_congr_fun Metric.isOpen_ball.measurableSet
          intro z _
          have ht : test_idx (coord z) = (v z).ofLp idx := by simp [test_idx, coord]
          change CovariantWeakSobolev.weakPartialCoefficient F g D.val b
            (T.val ⟨k, Nat.lt_succ_of_le hk.le⟩) (T.val ⟨k+1, Nat.succ_lt_succ hk⟩)
            a i (splitIndex degree k w β) out (coord z) * test_idx (coord z) = _
          rw [ht, hCorrRaw k hk i w z idx]
        · intro z hz
          have hv0 : v z = 0 := image_eq_zero_of_notMem_tsupport (fun h => hz (hv.2.2 h))
          simp [test_idx, hv0]
      have hRHS :
          (∫ y, CovariantWeakSobolev.tensorCoefficient F b (T.val ⟨k, Nat.lt_succ_of_le hk.le⟩) a
            (splitIndex degree k w β) out y *
              fderiv ℝ test_idx y (EuclideanSpace.basisFun (Fin 4) ℝ i)) =
          ∫ z, (U_raw k w z).ofLp idx * (delta i v z).ofLp idx ∂μB := by
        rw [← integral_add_left_eq_self _ (c a)]
        rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := B)]
        · apply setIntegral_congr_fun Metric.isOpen_ball.measurableSet
          intro z _
          change CovariantWeakSobolev.tensorCoefficient F b
            (T.val ⟨k, Nat.lt_succ_of_le hk.le⟩) a (splitIndex degree k w β) out (coord z) *
              fderiv ℝ test_idx (coord z) (EuclideanSpace.basisFun (Fin 4) ℝ i) =
            (U_raw k w z).ofLp idx * (delta i v z).ofLp idx
          rw [hDerivTest z]
          simp only [U_raw, dite_eq_left hk.le, PiLp.toLp_apply, β, out]
        · intro z hz
          have hdv0 : delta i v z = 0 := image_eq_zero_of_notMem_tsupport (fun h => hz (hdv.2.2 h))
          change _ * fderiv ℝ test_idx (coord z) (EuclideanSpace.basisFun (Fin 4) ℝ i) = 0
          rw [hDerivTest z, hdv0]
          simp
      rw [← hLHS, ← hRHS]
      exact hWeak
    have hPairExpand (f g_fn : Coord → Color N) (hf : MemLp f 2 μB) (hg : MemLp g_fn 2 μB) :
        pair μB f g_fn = ∑ idx : Fin N, ∫ z, (f z).ofLp idx * (g_fn z).ofLp idx ∂μB := by
      have hInn (z : Coord) : inner ℝ (f z) (g_fn z) = ∑ idx : Fin N, (f z).ofLp idx * (g_fn z).ofLp idx := by
        rw [PiLp.inner_apply]
        apply Finset.sum_congr rfl; intro idx _
        simp [mul_comm]
      simp_rw [pair, hInn]
      rw [integral_finsetSum]
      intro idx _
      have hf1 : MemLp (fun z => (f z).ofLp idx) 2 μB :=
        (EuclideanSpace.proj (𝕜 := ℝ) idx).comp_memLp' hf
      have hg1 : MemLp (fun z => (g_fn z).ofLp idx) 2 μB :=
        (EuclideanSpace.proj (𝕜 := ℝ) idx).comp_memLp' hg
      exact hf1.integrable_mul hg1
    let Ccorr : Coord → Color N :=
      fun z => corr M_op Γ_fn k i w (fun a' => U_raw k a' z) z
    let diff : Coord → Color N := U_raw (k + 1) (Fin.cons i w) - Ccorr
    have hDiffMem : MemLp diff 2 μB := (hU_mem (k + 1) (Fin.cons i w)).sub hCorrLp
    have hSumEq : pair μB diff v = -pair μB (U_raw k w) (delta i v) := by
      rw [hPairExpand diff v hDiffMem hvLp,
        hPairExpand (U_raw k w) (delta i v) (hU_mem k w) hdvLp, ← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro idx _
      exact hCoordIBP idx
    have hSubPair : pair μB diff v =
        pair μB (U_raw (k + 1) (Fin.cons i w)) v - pair μB Ccorr v := by
      have hNegMem : MemLp (fun z => -Ccorr z) 2 μB := hCorrLp.neg
      have hNeg := pair_add_left (hU_mem (k + 1) (Fin.cons i w)) hNegMem hvLp
      have hNegEq : pair μB (fun z => -Ccorr z) v = -pair μB Ccorr v := by
        simp only [pair, inner_neg_left, integral_neg]
      rw [hNegEq] at hNeg
      have hDiff : diff = fun z => U_raw (k + 1) (Fin.cons i w) z + -Ccorr z := by
        funext z
        exact sub_eq_add_neg _ _
      rw [hDiff, sub_eq_add_neg]
      exact hNeg
    change pair μB (U_raw (k + 1) (Fin.cons i w)) v =
      -pair μB (U_raw k w) (delta i v) + pair μB Ccorr v
    linarith
  have hZeroOut : ∀ k, k ≤ order → ∀ w : Slots k,
      ∀ᵐ z ∂μB, z ∉ Metric.closedBall (0 : Coord) r → U_lp k w z = 0 := by
    intro k hk w
    let j : Fin (order + 1) := ⟨k, Nat.lt_succ_of_le hk⟩
    have hPull : ∀ᵐ z ∂phys, q z ∉ Kc r → T.val j (q z) = 0 :=
      ae_pullback_of_map_le (hMapΩ.trans_le Measure.restrict_le_self) hqMeas (hSupp j)
    have hPullB : ∀ᵐ z ∂μB, q z ∉ Kc r → T.val j (q z) = 0 := hBAcPhys hPull
    filter_upwards [hU_ae k w, hPullB, ae_restrict_mem Metric.isOpen_ball.measurableSet] with z hzU hzT hzB hzNot
    rw [hzU]
    have hqNot : q z ∉ Kc r := by
      rintro ⟨z', hz', hEq⟩
      have hy1 : coord z' ∈ c.target := (hClosedD₀ (Metric.closedBall_subset_closedBall hrLtRad.le hz')).1
      have hy2 : coord z ∈ c.target := (hBD₀ hzB).1
      have hCoordEq : coord z' = coord z := by
        have := congrArg c hEq
        rwa [c.right_inv hy1, c.right_inv hy2] at this
      have hzEq : z' = z := add_right_injective (c a) hCoordEq
      exact hzNot (hzEq ▸ hz')
    have hT0 : T.val j (q z) = 0 := hzT hqNot
    ext idx
    simp only [U_raw, dite_eq_left hk, PiLp.toLp_apply, PiLp.zero_apply, CovariantWeakSobolev.tensorCoefficient]
    change b.repr ((trivializationAt F W a ⟨q z, T.val j (q z) _⟩).2) _ = 0
    rw [hT0, zero_apply]
    have hBase : q z ∈ (trivializationAt F W a).baseSet := (hBD₀ hzB).2
    rw [← (trivializationAt F W a).continuousLinearMapAt_apply_of_mem ℝ hBase, map_zero, map_zero]
    rfl
  -- Apply Section A Euclidean covariant approximation via AGY54
  have hApprox :=
    euclidean_compact_covariant_core_approx N hr hrLtRad hradPi hD₀Open hClosedD₀
      hM_smooth hΓ_smooth order U_lp hCov hZeroOut
  let K_η : Set Coord := Classical.choose hApprox
  let v_seq : ℕ → Coord → Color N := Classical.choose (Classical.choose_spec hApprox)
  have hApp := Classical.choose_spec (Classical.choose_spec hApprox)
  have hKηComp : IsCompact K_η := hApp.1
  have hKηB : K_η ⊆ B := hApp.2.1
  have hvSeq : ∀ n, ContDiff ℝ ∞ (v_seq n) ∧ HasCompactSupport (v_seq n) ∧
      tsupport (v_seq n) ⊆ K_η := hApp.2.2.1
  have hApproxLim := hApp.2.2.2
  -- Reconstruct compactly supported orbifold-smooth tensors V n
  let V : ℕ → CovariantSobolev.Tensor (n := 4) (V := W) degree :=
    fun n => reconstructTensor E J a degree eIdx (v_seq n)
  have hVSmooth (n : ℕ) : CovariantSobolev.SmoothTensor F (V n) :=
    reconstructTensor_smooth E J a degree eIdx hKηComp (hKηB.trans hBD₀) (hvSeq n).1 (hvSeq n).2.2
  have hVOrb (n : ℕ) : ASDAdjoint.OrbifoldSmoothTensor E S.atlas degree (V n) :=
    reconstructTensor_orbifoldSmooth S a degree eIdx hKηComp (hKηB.trans hBD₀) (hvSeq n).1 (hvSeq n).2.2
  let K_M : Set M := q '' K_η
  have hKM_subΩ : K_M ⊆ Ω := image_mono hKηB
  have hKM_subKrad : K_M ⊆ Kc rad := image_mono (hKηB.trans Metric.ball_subset_closedBall)
  have hKM_comp : IsCompact K_M :=
    hKηComp.image_of_continuousOn
      ((continuousOn_extChartAt_symm (I := 𝓡 4) a).comp hCoordSmooth.continuous.continuousOn
        (fun z hz => (hBD₀ (hKηB hz)).1))
  have hKM_closed : IsClosed K_M := hKM_comp.isClosed
  have hVZeroOut (n : ℕ) (x : M) (hx : x ∉ K_M) : V n x = 0 :=
    reconstructTensor_eq_zero_of_notMem E J a degree eIdx (hvSeq n).2.2 x hx
  have hJetZeroOut (n k : ℕ) (x : M) (hx : x ∉ K_M) :
      AdjointHigherCovariantJets.smoothJetTensor E J g Aref D (V n) (hVSmooth n) k x = 0 :=
    smoothJetTensor_eq_zero_on_open E J g Aref D (V n) (hVSmooth n) hKM_closed.isOpen_compl
      (hVZeroOut n) k x hx
  -- Exact chart coefficient identity: smoothJetTensor (V n) k ↔ covJet M_op Γ_fn k (v_seq n)
  have hJetCoeff (n : ℕ) : ∀ (k : ℕ) (w : Slots k) (z : Coord), z ∈ D₀ →
      ∀ (β : Fin degree → Dir) (l : Fin r_adj),
        CovariantWeakSobolev.tensorCoefficient F b
          (AdjointHigherCovariantJets.smoothJetTensor E J g Aref D (V n) (hVSmooth n) k) a
          (splitIndex degree k w β) l (coord z) =
          (covJet M_op Γ_fn k (v_seq n) w z).ofLp (eIdx (β, l)) := by
    intro k
    induction k with
    | zero =>
        intro w z hz β l
        rw [AdjointHigherCovariantJets.smoothJetTensor_zero]
        exact reconstructTensor_tensorCoefficient E J a degree eIdx (v_seq n) z hz β l
    | succ k ih =>
        intro w z hz β l
        let i := w 0
        let w' := Fin.tail w
        let S_k := AdjointHigherCovariantJets.smoothJetTensor E J g Aref D (V n) (hVSmooth n) k
        have hSkSmooth := AdjointHigherCovariantJets.smoothJetTensor_smooth E J g Aref D (V n) (hVSmooth n) k
        have hSplitCons : splitIndex degree (k + 1) w β = Fin.cons i (splitIndex degree k w' β) :=
          (fin_cons_eq_cases i (splitIndex degree k w' β)).symm
        rw [AdjointHigherCovariantJets.smoothJetTensor_succ, hSplitCons]
        rw [adjoint_firstTensor_coefficient E J g Aref D b S_k hSkSmooth a (coord z) hz i
          (splitIndex degree k w' β) l]
        have hDerivPart :
            fderiv ℝ (CovariantWeakSobolev.tensorCoefficient F b S_k a (splitIndex degree k w' β) l)
              (coord z) (EuclideanSpace.basisFun (Fin 4) ℝ i) =
            (delta i (covJet M_op Γ_fn k (v_seq n) w') z).ofLp (eIdx (β, l)) := by
          let f_loc : Coord → ℝ :=
            CovariantWeakSobolev.tensorCoefficient F b S_k a (splitIndex degree k w' β) l
          let H : Coord → Color N := covJet M_op Γ_fn k (v_seq n) w'
          have hHSmooth : ContDiffOn ℝ ∞ H D₀ :=
            covJet_contDiffOn hD₀Open hM_smooth hΓ_smooth (hvSeq n).1 k w'
          have hHDiff : DifferentiableAt ℝ H z :=
            ((hHSmooth z hz).contDiffAt (hD₀Open.mem_nhds hz)).differentiableAt (by simp)
          have hEvEq : f_loc =ᶠ[𝓝 (coord z)]
              fun y => (H (y - c a)).ofLp (eIdx (β, l)) := by
            filter_upwards [hDnatOpen.mem_nhds hz] with y hy
            have hyD₀ : y - c a ∈ D₀ := by
              change coord (y - c a) ∈ D_nat
              simpa only [coord, add_sub_cancel] using hy
            have h1 := ih w' (y - c a) hyD₀ β l
            simpa only [f_loc, H, coord, add_sub_cancel] using h1
          have h1 : HasFDerivAt (fun y : Coord => y - c a) (ContinuousLinearMap.id ℝ Coord) (coord z) :=
            (hasFDerivAt_id (coord z)).sub_const (c a)
          have h2 : HasFDerivAt H (fderiv ℝ H z) (coord z - c a) := by
            rw [show coord z - c a = z by simp [coord]]
            exact hHDiff.hasFDerivAt
          have h3 : HasFDerivAt (EuclideanSpace.proj (𝕜 := ℝ) (eIdx (β, l)))
              (EuclideanSpace.proj (𝕜 := ℝ) (eIdx (β, l))) (H (coord z - c a)) :=
            (EuclideanSpace.proj (𝕜 := ℝ) (eIdx (β, l))).hasFDerivAt
          have hFDeriv := hEvEq.fderiv_eq.trans (h3.comp (coord z) (h2.comp (coord z) h1)).fderiv
          change fderiv ℝ f_loc (coord z) (EuclideanSpace.basisFun (Fin 4) ℝ i) = _
          rw [hFDeriv, basisFun_eq_dir]
          rfl
        rw [hDerivPart]
        have hConnPart :
            (∑ c_idx : Fin r_adj,
              CovariantWeakSobolev.connectionCoefficient F D.val b a i l c_idx (coord z) *
                CovariantWeakSobolev.tensorCoefficient F b S_k a (splitIndex degree k w' β) c_idx (coord z)) =
            ∑ c_idx : Fin r_adj,
              CovariantWeakSobolev.connectionCoefficient F D.val b a i l c_idx (coord z) *
                (covJet M_op Γ_fn k (v_seq n) w' z).ofLp (eIdx (β, c_idx)) :=
          Finset.sum_congr rfl fun c_idx _ => by rw [ih w' z hz β c_idx]
        have hChristPart :
            (∑ t : Fin (CovariantSobolev.tensorRank degree k), ∑ j : Dir,
              CovariantSobolev.christoffel g a (coord z) j i (splitIndex degree k w' β t) *
                CovariantWeakSobolev.tensorCoefficient F b S_k a
                  (Function.update (splitIndex degree k w' β) t j) l (coord z)) =
            (∑ s : Fin k, ∑ j : Dir,
              Γ_fn z j i (w' s) *
                (covJet M_op Γ_fn k (v_seq n) (Function.update w' s j) z).ofLp (eIdx (β, l))) +
            (∑ t : Fin degree, ∑ j : Dir,
              CovariantSobolev.christoffel g a (coord z) j i (β t) *
                (covJet M_op Γ_fn k (v_seq n) w' z).ofLp (eIdx (Function.update β t j, l))) := by
          rw [← Fintype.sum_equiv (splitEquiv degree k) _ _ (fun _ => rfl), Fintype.sum_sum_type]
          congr 1
          · apply Finset.sum_congr rfl; intro s _
            apply Finset.sum_congr rfl; intro j _
            rw [splitIndex_inl, splitIndex_update_inl, ih (Function.update w' s j) z hz β l]
          · apply Finset.sum_congr rfl; intro t _
            apply Finset.sum_congr rfl; intro j _
            rw [splitIndex_inr, splitIndex_update_inr, ih w' z hz (Function.update β t j) l]
        rw [hConnPart, hChristPart]
        simp only [covJet, corr, PiLp.add_apply, PiLp.sub_apply, piLp_sum_ofLp, PiLp.smul_apply,
          smul_eq_mul, hM_eval]
        dsimp only [i, w']
        ring
  -- Pointwise identities for weightedJet and weightedTensor via originalTensorReadout
  have hWJetEq (n k : ℕ) (x : M) :
      CovariantSobolev.weightedJet F g D.val b (fun _ => 1) (V n) k x =
        CFCMetricReadout.originalTensorReadout (V := W) F g x b
          (AdjointHigherCovariantJets.smoothJetTensor E J g Aref D (V n) (hVSmooth n) k x) := by
    have h := LiteralJetReadout.weightedJet_eq_smul_originalTensorReadout F g D.val b (fun _ => 1)
      (V n) k x (AdjointHigherCovariantJets.smoothJetTensor E J g Aref D (V n) (hVSmooth n) k x)
      (AdjointHigherCovariantJets.smoothJetTensor_full_value E J g Aref D (V n) (hVSmooth n) k x).symm
    simpa only [one_smul] using h
  have hWTensEq (j : Fin (order + 1)) (x : M) :
      CovariantWeakSobolev.weightedTensor F g b (fun _ => 1) (T.val j) x =
        CFCMetricReadout.originalTensorReadout (V := W) F g x b (T.val j x) := by
    ext idx
    simp [CovariantWeakSobolev.weightedTensor, CFCMetricReadout.originalTensorReadout_full_value]
  have hWJetZeroOut (n k : ℕ) (x : M) (hx : x ∉ K_M) :
      CovariantSobolev.weightedJet F g D.val b (fun _ => 1) (V n) k x = 0 := by
    rw [hWJetEq n k x, hJetZeroOut n k x hx, map_zero]
  -- Prove MemLp for weightedJet (V n) using Borel measurability + compact norm bound
  let bF : OrthonormalBasis (Fin r_adj) ℝ F := stdOrthonormalBasis ℝ F
  have hVMemLp (n : ℕ) (j : Fin (order + 1)) :
      MemLp (CovariantSobolev.weightedJet F g D.val b (fun _ => 1) (V n) j.val) 2 μ := by
    have hAEMeas : AEStronglyMeasurable
        (CovariantSobolev.weightedJet F g D.val b (fun _ => 1) (V n) j.val) μ := by
      letI : MeasurableSpace (CovariantSobolev.JetValue (n := 4) (r := r_adj) degree j.val) := borel _
      letI : BorelSpace (CovariantSobolev.JetValue (n := 4) (r := r_adj) degree j.val) := ⟨rfl⟩
      have hM := OriginalASDNativeSmoothTensorAllPhysicalCFCJetsAreBorel.the_same_smooth_native_tensor_has_borel_original_weighted_CFC_jets
        S hAdj hTan
        degree (V n) (hVSmooth n) (fun _ => 1) measurable_const j.val
      exact hM.aestronglyMeasurable
    let S_j := AdjointHigherCovariantJets.smoothJetTensor E J g Aref D (V n) (hVSmooth n) j.val
    have hReadCont : ContinuousOn (AdjointTensorChartReadout.localReadout E J g a bF S_j) C_rad :=
      (AdjointTensorChartReadout.localReadout_smooth E J g a bF S_j
        (AdjointHigherCovariantJets.smoothJetTensor_smooth E J g Aref D (V n) (hVSmooth n) j.val)).continuousOn.mono hCradSubD
    obtain ⟨C_bnd, hCbnd⟩ := hCradComp.exists_bound_of_continuousOn hReadCont
    let M_bnd : ℝ := max 0 C_bnd
    have hIndMem : MemLp ((Kc rad).indicator (fun _ : M => M_bnd)) 2 μ :=
      memLp_indicator_const 2 hKradMeas M_bnd (Or.inr hKradFinite.ne)
    refine hIndMem.mono' hAEMeas (Eventually.of_forall fun x => ?_)
    by_cases hx : x ∈ Kc rad
    · obtain ⟨z, hz, rfl⟩ := hx
      have hyC : coord z ∈ C_rad := ⟨z, hz, rfl⟩
      have hqK : q z ∈ Kc rad := ⟨z, hz, rfl⟩
      rw [indicator_of_mem hqK, hWJetEq n j.val (q z)]
      have hNorm := AdjointTensorChartReadout.localReadout_norm_oldCFC E J g a bF b S_j
        (coord z) (hCradSubD hyC)
      rw [← hNorm]
      exact (hCbnd (coord z) hyC).trans (le_max_right _ _)
    · rw [indicator_of_notMem hx, hWJetZeroOut n j.val x (fun h => hx (hKM_subKrad h)), norm_zero]
  let vCore : ℕ → ASDDomains.OrbifoldCore E J S.atlas g μ Aref D degree order :=
    fun n => ⟨⟨V n, hVSmooth n, hVMemLp n⟩, hVOrb n⟩
  have hCoreSupport : ∀ (n : ℕ) (x : M), x ∉ Kc (3*r) → (vCore n).val.val x = 0 := by
    intro n x hx
    exact hVZeroOut n x (fun h => hx (hKM_subKrad h))
  have hCoreJetSupport : ∀ (n : ℕ) (j : Fin (order+1)), ∀ᵐ x ∂μ, x ∉ Kc (3*r) →
      (ASDDomains.jetMap E J S.atlas g μ Aref D degree order (vCore n)).ofLp j x = 0 := by
    intro n j
    filter_upwards [(hVMemLp n j).coeFn_toLp] with x hx hOut
    change ((hVMemLp n j).toLp _ : M → _) x = 0
    rw [hx]
    exact hWJetZeroOut n j.val x (fun h => hOut (hKM_subKrad h))
  have hCoreConverges : Tendsto
      (fun n => ASDDomains.jetMap E J S.atlas g μ Aref D degree order (vCore n))
        atTop (𝓝 (jet T)) := by
    have hSlotLim (j : Fin (order + 1)) :
        Tendsto (fun n => ‖(ASDDomains.jetMap E J S.atlas g μ Aref D degree order (vCore n)).ofLp j -
          (jet T).ofLp j‖) atTop (𝓝 (0 : ℝ)) := by
      obtain ⟨L, hLpos, hLocalBnd⟩ := localReadout_le_sum_tensorCoeff E J g a bF degree j.val hClosedD₀
      let diff (n : ℕ) (x : M) :=
        CovariantSobolev.weightedJet F g D.val b (fun _ => 1) (V n) j.val x -
          CovariantWeakSobolev.weightedTensor F g b (fun _ => 1) (T.val j) x
      let rem (n : ℕ) (w : Slots j.val) (z : Coord) : Color N :=
        covJet M_op Γ_fn j.val (v_seq n) w z - U_lp j.val w z
      have hDiffMem (n : ℕ) : MemLp (diff n) 2 μ := (hVMemLp n j).sub (T.property.2.2 j)
      have hRemMemB (n : ℕ) (w : Slots j.val) : MemLp (rem n w) 2 μB := by
        have hCont : ContinuousOn (covJet M_op Γ_fn j.val (v_seq n) w) (Metric.closedBall (0 : Coord) rad) :=
          (covJet_contDiffOn hD₀Open hM_smooth hΓ_smooth (hvSeq n).1 j.val w).continuousOn.mono hClosedD₀
        obtain ⟨C_j, hCj⟩ := (isCompact_closedBall (0 : Coord) rad).exists_bound_of_continuousOn hCont
        have hCovMem : MemLp (covJet M_op Γ_fn j.val (v_seq n) w) 2 μB :=
          MemLp.of_bound
            ((hCont.mono Metric.ball_subset_closedBall).aestronglyMeasurable Metric.isOpen_ball.measurableSet)
            C_j ((ae_restrict_mem Metric.isOpen_ball.measurableSet).mono fun z hz =>
              hCj z (Metric.ball_subset_closedBall hz))
        exact hCovMem.sub (Lp.memLp (U_lp j.val w))
      have hPhysLpBnd {f_c : Coord → Color N} (hf : MemLp f_c 2 μB) :
          eLpNorm f_c 2 phys ≤ (ENNReal.ofReal hi) ^ (1 / (2 : ℝ)) * eLpNorm f_c 2 μB := by
        calc
          eLpNorm f_c 2 phys ≤ eLpNorm f_c 2 (ENNReal.ofReal hi • μB) :=
            eLpNorm_mono_measure f_c hPhysBounds.2
          _ = (ENNReal.ofReal hi) ^ (1 / (2 : ℝ)) * eLpNorm f_c 2 μB := by
            simpa [one_div, ENNReal.toReal_inv, smul_eq_mul] using
              eLpNorm_smul_measure_of_ne_zero_of_ne_top (μ := μB) (p := 2)
                (by norm_num) (by norm_num) (f := f_c) (ENNReal.ofReal hi)
      have hRemMemPhys (n : ℕ) (w : Slots j.val) : MemLp (rem n w) 2 phys :=
        MemLp.mono_measure hPhysBounds.2
          ((hRemMemB n w).smul_measure (c := ENNReal.ofReal hi) ENNReal.ofReal_ne_top)
      have hElpLe (n : ℕ) :
          eLpNorm (diff n) 2 μ ≤
            (ENNReal.ofReal L * (ENNReal.ofReal hi) ^ (1 / (2 : ℝ))) *
              ∑ w : Slots j.val, eLpNorm (rem n w) 2 μB := by
        have hOutZero : ∀ᵐ x ∂μ, x ∉ Ω → diff n x = 0 := by
          filter_upwards [hSupp j] with x hxT hxΩ
          have h1 : CovariantSobolev.weightedJet F g D.val b (fun _ => 1) (V n) j.val x = 0 :=
            hWJetZeroOut n j.val x (fun h => hxΩ (hKM_subΩ h))
          have hNotKr : x ∉ Kc r := fun h =>
            hxΩ (image_mono (Metric.closedBall_subset_ball hrLtRad) h)
          have h2 : CovariantWeakSobolev.weightedTensor F g b (fun _ => 1) (T.val j) x = 0 := by
            rw [hWTensEq j x, hxT hNotKr, map_zero]
          simp [diff, h1, h2]
        have hEqRest : eLpNorm (diff n) 2 μ = eLpNorm (diff n) 2 (μ.restrict Ω) := by
          have hInd : diff n =ᵐ[μ] Ω.indicator (diff n) := by
            filter_upwards [hOutZero] with x hx
            by_cases hxΩ : x ∈ Ω
            · simp [indicator_of_mem hxΩ]
            · simp [indicator_of_notMem hxΩ, hx hxΩ]
          rw [eLpNorm_congr_ae hInd, eLpNorm_indicator_eq_eLpNorm_restrict hΩMeas]
        have hPt : ∀ᵐ z ∂phys, ‖diff n (q z)‖ ≤ L * ∑ w : Slots j.val, ‖rem n w z‖ := by
          have hAeB : ∀ᵐ z ∂μB, z ∈ B ∧ ∀ w : Slots j.val, U_lp j.val w z = U_raw j.val w z :=
            (ae_restrict_mem Metric.isOpen_ball.measurableSet).and
              (ae_all_iff.mpr fun w => hU_ae j.val w)
          filter_upwards [hPhysAcB hAeB] with z ⟨hzB, hzU⟩
          let Δ : CovariantSobolev.Tensor (n := 4) (V := W) (CovariantSobolev.tensorRank degree j.val) :=
            fun x => AdjointHigherCovariantJets.smoothJetTensor E J g Aref D (V n) (hVSmooth n) j.val x -
              T.val j x
          have hDiffVal : diff n (q z) =
              CFCMetricReadout.originalTensorReadout (V := W) F g (q z) b (Δ (q z)) := by
            simp only [diff, hWJetEq n j.val (q z), hWTensEq j (q z), Δ, map_sub]
          have hNormEq : ‖diff n (q z)‖ =
              ‖AdjointTensorChartReadout.localReadout E J g a bF Δ (coord z)‖ := by
            rw [hDiffVal]
            exact (AdjointTensorChartReadout.localReadout_norm_oldCFC E J g a bF b Δ (coord z) (hBD₀ hzB)).symm
          rw [hNormEq]
          have hBnd := hLocalBnd Δ z hzB
          convert hBnd using 2
          apply Finset.sum_congr rfl
          intro w _
          congr 1
          ext idx
          let β := (eIdx.symm idx).1
          let l := (eIdx.symm idx).2
          have hidx : eIdx (β, l) = idx := eIdx.apply_symm_apply idx
          have hLin : CovariantWeakSobolev.tensorCoefficient F b Δ a (splitIndex degree j.val w β) l (coord z) =
              CovariantWeakSobolev.tensorCoefficient F b
                (AdjointHigherCovariantJets.smoothJetTensor E J g Aref D (V n) (hVSmooth n) j.val) a
                (splitIndex degree j.val w β) l (coord z) -
              CovariantWeakSobolev.tensorCoefficient F b (T.val j) a
                (splitIndex degree j.val w β) l (coord z) := by
            have hBase : q z ∈ (trivializationAt F W a).baseSet := (hBD₀ hzB).2
            simp only [CovariantWeakSobolev.tensorCoefficient, Δ, sub_apply]
            change b.repr ((trivializationAt F W a ⟨q z, _ - _⟩).2) l =
              b.repr ((trivializationAt F W a ⟨q z, _⟩).2) l - b.repr ((trivializationAt F W a ⟨q z, _⟩).2) l
            rw [← (trivializationAt F W a).continuousLinearMapAt_apply_of_mem ℝ hBase,
              ← (trivializationAt F W a).continuousLinearMapAt_apply_of_mem ℝ hBase,
              ← (trivializationAt F W a).continuousLinearMapAt_apply_of_mem ℝ hBase]
            let frame : W (q z) →L[ℝ] F :=
              (trivializationAt F W a).continuousLinearMapAt ℝ (q z)
            let repr : F →ₗ[ℝ] (Fin r_adj →₀ ℝ) := b.repr.toLinearMap
            change repr (frame (_ - _)) l = repr (frame _) l - repr (frame _) l
            rw [frame.map_sub, repr.map_sub, Finsupp.coe_sub, Pi.sub_apply]
          have hLeft := hJetCoeff n j.val w z (hBD₀ hzB) β l
          have hRight : CovariantWeakSobolev.tensorCoefficient F b (T.val j) a
              (splitIndex degree j.val w β) l (coord z) = (U_lp j.val w z).ofLp idx := by
            rw [hzU w]
            simp only [U_raw, dite_eq_left (Nat.lt_succ_iff.mp j.isLt), PiLp.toLp_apply, β, l]
          simpa only [rem, PiLp.sub_apply, PiLp.toLp_apply, hidx, hLeft, hRight] using hLin.symm
        calc
          eLpNorm (diff n) 2 μ = eLpNorm (diff n) 2 (μ.restrict Ω) := hEqRest
          _ ≤ ENNReal.ofReal L * ∑ w : Slots j.val, eLpNorm (rem n w) 2 phys :=
            eLpNorm_compare_of_map_and_pointwise Ω phys μ q hqMeas hMapΩ L hLpos (diff n) (rem n)
              (hDiffMem n) (hRemMemPhys n) hPt
          _ ≤ ENNReal.ofReal L * ∑ w : Slots j.val,
                (ENNReal.ofReal hi) ^ (1 / (2 : ℝ)) * eLpNorm (rem n w) 2 μB :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun w _ => hPhysLpBnd (hRemMemB n w))
              (show (0 : ℝ≥0∞) ≤ ENNReal.ofReal L from bot_le)
          _ = (ENNReal.ofReal L * (ENNReal.ofReal hi) ^ (1 / (2 : ℝ))) *
                ∑ w : Slots j.val, eLpNorm (rem n w) 2 μB := by
            rw [← Finset.mul_sum, mul_assoc]
      have hSumLim : Tendsto (fun n => ∑ w : Slots j.val, eLpNorm (rem n w) 2 μB) atTop (𝓝 (0 : ℝ≥0∞)) := by
        simpa only [Finset.sum_const_zero] using tendsto_finsetSum Finset.univ
          (fun w _ => hApproxLim j.val (Nat.lt_succ_iff.mp j.isLt) w)
      have hRHSLim : Tendsto (fun n =>
          (ENNReal.ofReal L * (ENNReal.ofReal hi) ^ (1 / (2 : ℝ))) *
            ∑ w : Slots j.val, eLpNorm (rem n w) 2 μB) atTop (𝓝 (0 : ℝ≥0∞)) := by
        have hConstNeTop : ENNReal.ofReal L * (ENNReal.ofReal hi) ^ (1 / (2 : ℝ)) ≠ ⊤ :=
          ENNReal.mul_ne_top ENNReal.ofReal_ne_top
            (ENNReal.rpow_lt_top_of_nonneg (by positivity) ENNReal.ofReal_ne_top).ne
        simpa only [mul_zero] using ENNReal.Tendsto.const_mul hSumLim (Or.inr hConstNeTop)
      have hElpLim : Tendsto (fun n => eLpNorm (diff n) 2 μ) atTop (𝓝 (0 : ℝ≥0∞)) :=
        tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hRHSLim (fun _ => bot_le) hElpLe
      have hRealLim : Tendsto (fun n => (eLpNorm (diff n) 2 μ).toReal) atTop (𝓝 (0 : ℝ)) := by
        change Tendsto (ENNReal.toReal ∘ fun n => eLpNorm (diff n) 2 μ) atTop (𝓝 (0 : ℝ))
        simpa only [ENNReal.toReal_zero] using
          (ENNReal.continuousAt_toReal (by simp : (0 : ℝ≥0∞) ≠ ⊤)).tendsto.comp hElpLim
      refine hRealLim.congr fun n => ?_
      rw [Lp.norm_def]
      congr 1
      have hSubAe :
          (fun x => ((ASDDomains.jetMap E J S.atlas g μ Aref D degree order (vCore n)).ofLp j -
            (jet T).ofLp j) x) =ᵐ[μ] diff n := by
        filter_upwards [Lp.coeFn_sub
            ((ASDDomains.jetMap E J S.atlas g μ Aref D degree order (vCore n)).ofLp j) ((jet T).ofLp j),
          (hVMemLp n j).coeFn_toLp, (T.property.2.2 j).coeFn_toLp] with x hSub hV hT
        change _ = diff n x
        rw [hSub, Pi.sub_apply]
        exact congrArg₂ (· - ·) hV hT
      exact (eLpNorm_congr_ae hSubAe).symm
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hSumLim : Tendsto (fun n => ∑ j : Fin (order + 1),
        ‖(ASDDomains.jetMap E J S.atlas g μ Aref D degree order (vCore n)).ofLp j - (jet T).ofLp j‖)
        atTop (𝓝 (0 : ℝ)) := by
      simpa only [Finset.sum_const_zero] using tendsto_finsetSum Finset.univ fun j _ => hSlotLim j
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hSumLim
      (fun _ => norm_nonneg _) (fun n => ?_)
    exact piLp_two_norm_le_sum _
  have hSupply : ∃ v : ℕ → ASDDomains.OrbifoldCore E J S.atlas g μ Aref D degree order,
      (∀ n x, x ∉ Kc (3*r) → (v n).val.val x = 0) ∧
      (∀ n j, ∀ᵐ x ∂μ, x ∉ Kc (3*r) →
        (ASDDomains.jetMap E J S.atlas g μ Aref D degree order (v n)).ofLp j x = 0) ∧
      Tendsto (fun n => ASDDomains.jetMap E J S.atlas g μ Aref D degree order (v n))
        atTop (𝓝 (jet T)) := ⟨vCore,hCoreSupport,hCoreJetSupport,hCoreConverges⟩
  exact hSupply

theorem the_same_regular_compact_weak_adjoint_jets_are_limits_of_the_actual_orbifold_core :
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
  let G := S.completion;
  let M := ASDGeometry.Complement G;
  let E := S.bundle;
  let H := S.endGeometry;
  let V := SU2Model;
  let X := ASDWeightedGauge.EndModel;
  let Y := ASDWeightedGauge.EndFiber E;
  letI := G.ambientCharts;
  letI := G.ambientManifold;
  letI := H.fiberBundle;
  letI := H.vectorBundle;
  letI := H.smoothBundle;
  letI : ∀ q : M, NormedAddCommGroup (E.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber E q;
  letI : ∀ q : M, InnerProductSpace ℂ (E.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber E q;
  letI : ∀ q : M, NormedSpace ℝ (E.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber E q;
  letI : ∀ q : M, IsScalarTower ℝ ℂ (E.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower E q;
  letI : ∀ q : M, FiniteDimensional ℂ (E.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional E q;
  letI : ∀ q : M, CompleteSpace (E.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace E q;
  letI : MeasurableSpace M := borel M;
  let J := S.adjoint;
  let F := ASDAdjoint.AdjointModel;
  let W := ASDAdjoint.Fiber E;
  letI := J.fiberBundle;
  letI := J.vectorBundle;
  letI := J.smoothBundle;
  let g := S.metricData.metric;
  let μ := S.measure;
  let Aref := S.reference.val.val;
  let D := S.nativeAdjoint;
  let b := ASDDomains.coefficientBasis;
  S.GeometryConditions →
  let FrameZ := Model 4;
  let FrameTan := TangentSpace (𝓡 4) (M := M);
  let FiberMap := F →L[ℝ] F;
  let TangentMap := FrameZ →L[ℝ] FrameZ;
  (∀ a : M,
    @Measurable M FiberMap (borel M) (borel FiberMap)
      (fun q => ((trivializationAt F W q).continuousLinearMapAt ℝ q).comp
        ((trivializationAt F W a).symmL ℝ q)) ∧
    @Measurable M FiberMap (borel M) (borel FiberMap)
      (fun q => ((trivializationAt F W a).continuousLinearMapAt ℝ q).comp
        ((trivializationAt F W q).symmL ℝ q)) ∧
    @Measurable M TangentMap (borel M) (borel TangentMap)
      (fun q => ((trivializationAt FrameZ FrameTan q).continuousLinearMapAt ℝ q).comp
        ((trivializationAt FrameZ FrameTan a).symmL ℝ q)) ∧
    @Measurable M TangentMap (borel M) (borel TangentMap)
      (fun q => ((trivializationAt FrameZ FrameTan a).continuousLinearMapAt ℝ q).comp
        ((trivializationAt FrameZ FrameTan q).symmL ℝ q))) →
  ∀ (a : M) (R r : ℝ),
    let Z := Model 4;
    let c := extChartAt (𝓡 4) a;
    let coord := fun z : Z => c a + z;
    let D₀ := coord ⁻¹' CovariantWeakSobolev.chartDomain (n := 4) F (V := W) a;
    let q := fun z : Z => c.symm (coord z);
    let K := fun t : ℝ => q '' Metric.closedBall (0 : Z) t;
    0 < R → R < Real.pi → Metric.closedBall (0 : Z) R ⊆ D₀ →
    0 < r → r < R/5 →
    ∀ (degree order : ℕ),
      let Weak := CovariantWeakSobolev.WeakJetWitness (n := 4) (V := W)
        F g D.val b μ (fun _ => 1) degree order;
      let jet := CovariantWeakSobolev.weakJetLpMap (n := 4) (V := W)
        F g D.val b μ (fun _ => 1) degree order;
      ∀ T : Weak,
        (∀ j, ∀ᵐ x ∂μ, x ∉ K r → T.val j x = 0) →
        ∃ v : ℕ → ASDDomains.OrbifoldCore E J S.atlas g μ Aref D degree order,
          (∀ n x, x ∉ K (3*r) → (v n).val.val x = 0) ∧
          (∀ n j, ∀ᵐ x ∂μ, x ∉ K (3*r) →
            (ASDDomains.jetMap E J S.atlas g μ Aref D degree order (v n)).ofLp j x = 0) ∧
          Tendsto (fun n => ASDDomains.jetMap E J S.atlas g μ Aref D degree order (v n))
            atTop (𝓝 (jet T)) := by
  intro Krep disk ν omega S G M E H V X Y J F W g μ Aref D b
    hGeom FrameZ FrameTan FiberMap TangentMap hBorel
    a R r Z c coord D₀ q Kc hR hRpi hKR hr hr5 degree order Weak jet T hSupp
  exact regular_compact_weak_adjoint_jets_core_impl S hGeom
    (fun x => (hBorel x).1) (fun x => (hBorel x).2.2.2)
    a R r hR hRpi hKR hr hr5 degree order T hSupp

end KnotHolonomy.ProofExecution20261113.OriginalASDCompactRegularWeakAdjointJetsHaveTheirActualOrbifoldCore
