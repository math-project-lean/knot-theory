import KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalEndGaugeJetsExtendAcrossAxisAndHaveEquivariantSmoothCores
import KnotHolonomy.ProofExecution20261113.OriginalASDSelectedEndGeometryPreservesItsPhysicalNativeConnection
import KnotHolonomy.ProofExecution20261113.OriginalASDSmoothMatrixCoefficientsMultiplyTheSameOrderedWeakJets

noncomputable section
open Set Function MeasureTheory Filter ContinuousLinearMap KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofExecution20261113
open scoped _root_.Topology ContDiff MeasureTheory ENNReal InnerProductSpace BigOperators Matrix.Norms.Elementwise Pointwise
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option linter.unusedVariables false
set_option maxHeartbeats 800000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDNativeEndWeakJetsHaveOneActualCovariantAxisApproximation

private abbrev Coord := EuclideanSpace ℝ (Fin 4)
private abbrev Coeff := EuclideanSpace ℝ (Fin ASDWeightedGauge.endCoefficientDimension)
private abbrev EndCoeff := Coeff →L[ℝ] Coeff
private abbrev Dir := Fin 4
private abbrev Slots (k : ℕ) := Fin k → Dir
private abbrev Family := ∀ k : ℕ, Slots k → Coord → Coeff
private abbrev L2Family (M : Measure Coord) := ∀ k : ℕ, Slots k → Lp Coeff 2 M
private abbrev Connection := Dir → Coord → EndCoeff
private abbrev Tangent := Coord → Dir → Dir → Dir → ℝ
private abbrev dir (i : Dir) : Coord := EuclideanSpace.single i 1
private abbrev delta {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (i : Dir) (v : Coord → F) (x : Coord) := fderiv ℝ v x (dir i)
private abbrev deltaWord (w : List Dir) (v : Coord → Coeff) := w.foldr delta v
private abbrev TestOn (S : Set Coord) (v : Coord → Coeff) :=
  ContDiff ℝ ∞ v ∧ HasCompactSupport v ∧ tsupport v ⊆ S
private abbrev weightedDelta (ρ : Coord → ℝ) (i : Dir) (v : Coord → Coeff) (x : Coord) :=
  delta i v x + (delta i ρ x / ρ x) • v x
private abbrev pair (M : Measure Coord) (f g : Coord → Coeff) :=
  ∫ x, inner ℝ (f x) (g x) ∂M

private structure Window (M : Measure Coord) (B U : Set Coord) (ρ : Coord → ℝ) : Prop where
  openBall : IsOpen B
  openDomain : IsOpen U
  ballSubset : B ⊆ U
  compactClosure : IsCompact (closure B)
  closureSubset : closure B ⊆ U
  onBall : ∀ᵐ x ∂M, x ∈ B
  densitySmooth : ContDiffOn ℝ ∞ ρ B
  densityPos : ∀ x ∈ B, 0 < ρ x

private theorem derivative_smooth {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U : Set Coord} (hU : IsOpen U) {f : Coord → F}
    (hf : ContDiffOn ℝ ∞ f U) (i : Dir) : ContDiffOn ℝ ∞ (delta i f) U :=
  (hf.fderiv_of_isOpen hU (show (∞ : ℕ∞ω) + 1 ≤ (∞ : ℕ∞ω) by simp)).clm_apply contDiffOn_const

private theorem local_supported_test {U S : Set Coord} (hU : IsOpen U) (hSU : S ⊆ U)
    {f v : Coord → Coeff} (hf : ContDiffOn ℝ ∞ f U) (hv : TestOn S v)
    (hs : tsupport f ⊆ tsupport v) : TestOn S f := by
  refine ⟨?_, hv.2.1.of_isClosed_subset (isClosed_tsupport _) hs, hs.trans hv.2.2⟩
  apply contDiff_iff_contDiffAt.mpr
  intro x
  by_cases hx : x ∈ U
  · exact (hf x hx).contDiffAt (hU.mem_nhds hx)
  · apply (contDiffAt_const (c := (0 : Coeff))).congr_of_eventuallyEq
    filter_upwards [(isClosed_tsupport f).isOpen_compl.mem_nhds
      (fun h => hx (hSU (hv.2.2 (hs h))))] with y hy
    exact image_eq_zero_of_notMem_tsupport hy

private theorem test_operator {U S : Set Coord} (hU : IsOpen U) (hSU : S ⊆ U)
    {a : Coord → EndCoeff} (ha : ContDiffOn ℝ ∞ a U) {v : Coord → Coeff}
    (hv : TestOn S v) : TestOn S (fun x => a x (v x)) := by
  apply local_supported_test hU hSU (ha.clm_apply hv.1.contDiffOn) hv
  apply closure_minimal ?_ (isClosed_tsupport v)
  intro x hx
  by_contra hy
  exact hx (by change a x (v x) = 0; rw [image_eq_zero_of_notMem_tsupport hy, map_zero])

private theorem weighted_test {M : Measure Coord} {B U S : Set Coord} {ρ : Coord → ℝ}
    (win : Window M B U ρ) (hSB : S ⊆ B) {v : Coord → Coeff}
    (hv : TestOn S v) (i : Dir) : TestOn S (weightedDelta ρ i v) := by
  have hSmooth : ContDiffOn ℝ ∞ (weightedDelta ρ i v) B :=
    (derivative_smooth win.openBall hv.1.contDiffOn i).add
      (((derivative_smooth win.openBall win.densitySmooth i).div win.densitySmooth
        (fun x hx => (win.densityPos x hx).ne')).smul hv.1.contDiffOn)
  apply local_supported_test win.openBall hSB hSmooth hv
  exact (tsupport_add _ _).trans (union_subset
    (tsupport_fderiv_apply_subset ℝ (dir i)) (tsupport_smul_subset_right _ v))

private theorem operator_mem {M : Measure Coord} {B U : Set Coord} {ρ : Coord → ℝ}
    (win : Window M B U ρ) {a : Coord → EndCoeff} (ha : ContinuousOn a U)
    {f : Coord → Coeff} (hf : MemLp f 2 M) : MemLp (fun x => a x (f x)) 2 M := by
  obtain ⟨K, hK⟩ := win.compactClosure.exists_bound_of_continuousOn (ha.mono win.closureSubset)
  have ham : AEStronglyMeasurable a M := by
    have hRest : M.restrict B = M := Measure.restrict_eq_self_of_ae_mem win.onBall
    rw [← hRest]
    exact (ha.mono win.ballSubset).aestronglyMeasurable win.openBall.measurableSet
  have he : Continuous (fun p : EndCoeff × Coeff => p.1 p.2) :=
    continuous_fst.clm_apply continuous_snd
  apply hf.of_le_mul (c := K) (he.comp_aestronglyMeasurable (ham.prodMk hf.aestronglyMeasurable))
  filter_upwards [win.onBall] with x hx
  exact ((a x).le_opNorm (f x)).trans
    (mul_le_mul_of_nonneg_right (hK x (subset_closure hx)) (norm_nonneg _))

private theorem pair_integrable {M : Measure Coord} {f g : Coord → Coeff}
    (hf : MemLp f 2 M) (hg : MemLp g 2 M) :
    Integrable (fun x => inner ℝ (f x) (g x)) M := by
  refine (L2.integrable_inner (𝕜 := ℝ) (hf.toLp f) (hg.toLp g)).congr ?_
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x hx hy
  change inner ℝ ((hf.toLp f) x) ((hg.toLp g) x) = _
  rw [hx, hy]

private theorem pair_left {M : Measure Coord} {f f' g : Coord → Coeff}
    (h : f =ᵐ[M] f') : pair M f g = pair M f' g :=
  integral_congr_ae (h.mono fun x hx => congrArg (fun a => inner ℝ a (g x)) hx)

private theorem pair_right {M : Measure Coord} {f g g' : Coord → Coeff}
    (h : g =ᵐ[M] g') : pair M f g = pair M f g' :=
  integral_congr_ae (h.mono fun x hx => congrArg (inner ℝ (f x)) hx)

private theorem pair_add_left {M : Measure Coord} {f g v : Coord → Coeff}
    (hf : MemLp f 2 M) (hg : MemLp g 2 M) (hv : MemLp v 2 M) :
    pair M (fun x => f x + g x) v = pair M f v + pair M g v := by
  simp only [pair, inner_add_left]
  exact integral_add (pair_integrable hf hv) (pair_integrable hg hv)

private theorem pair_add_right {M : Measure Coord} {f v w : Coord → Coeff}
    (hf : MemLp f 2 M) (hv : MemLp v 2 M) (hw : MemLp w 2 M) :
    pair M f (fun x => v x + w x) = pair M f v + pair M f w := by
  simp only [pair, inner_add_right]
  exact integral_add (pair_integrable hf hv) (pair_integrable hf hw)

private theorem pair_sum {M : Measure Coord} {n : ℕ}
    {f : Fin n → Coord → Coeff} {v : Coord → Coeff}
    (hf : ∀ j, MemLp (f j) 2 M) (hv : MemLp v 2 M) :
    pair M (fun x => ∑ j, f j x) v = ∑ j, pair M (f j) v := by
  simp only [pair, sum_inner]
  exact integral_finsetSum _ (fun j _ => pair_integrable (hf j) hv)

private structure WeakPair (M : Measure Coord) (ρ : Coord → ℝ)
    (S : Set Coord) (i : Dir) (f g : Coord → Coeff) : Prop where
  mem_val : MemLp f 2 M
  mem_deriv : MemLp g 2 M
  eqn : ∀ v, TestOn S v → pair M g v = -pair M f (weightedDelta ρ i v)

private theorem WeakPair.congr {M : Measure Coord} {ρ : Coord → ℝ} {S : Set Coord}
    {i : Dir} {f g f' g' : Coord → Coeff} (h : WeakPair M ρ S i f g)
    (hf : f =ᵐ[M] f') (hg : g =ᵐ[M] g') : WeakPair M ρ S i f' g' := by
  refine ⟨h.mem_val.ae_eq hf, h.mem_deriv.ae_eq hg, fun v hv => ?_⟩
  rw [← pair_left hf, ← pair_left hg]
  exact h.eqn v hv

private theorem WeakPair.add {M : Measure Coord} [IsFiniteMeasure M]
    {B U S : Set Coord} {ρ : Coord → ℝ} (win : Window M B U ρ) (hSB : S ⊆ B)
    {i : Dir} {f g df dg : Coord → Coeff}
    (h : WeakPair M ρ S i f df) (h' : WeakPair M ρ S i g dg) :
    WeakPair M ρ S i (fun x => f x + g x) (fun x => df x + dg x) := by
  refine ⟨h.mem_val.add h'.mem_val, h.mem_deriv.add h'.mem_deriv, fun v hv => ?_⟩
  have ht := weighted_test win hSB hv i
  rw [pair_add_left h.mem_deriv h'.mem_deriv (hv.1.continuous.memLp_of_hasCompactSupport hv.2.1),
    pair_add_left h.mem_val h'.mem_val (ht.1.continuous.memLp_of_hasCompactSupport ht.2.1),
    h.eqn v hv, h'.eqn v hv, neg_add]

private theorem WeakPair.sum {M : Measure Coord} [IsFiniteMeasure M]
    {B U S : Set Coord} {ρ : Coord → ℝ} (win : Window M B U ρ) (hSB : S ⊆ B)
    {i : Dir} {n : ℕ} {f g : Fin n → Coord → Coeff} (h : ∀ j, WeakPair M ρ S i (f j) (g j)) :
    WeakPair M ρ S i (fun x => ∑ j, f j x) (fun x => ∑ j, g j x) := by
  have hf (j : Fin n) := (h j).mem_val
  have hg (j : Fin n) := (h j).mem_deriv
  refine ⟨memLp_finsetSum _ (fun j _ => hf j), memLp_finsetSum _ (fun j _ => hg j), fun v hv => ?_⟩
  have ht := weighted_test win hSB hv i
  rw [pair_sum hg (hv.1.continuous.memLp_of_hasCompactSupport hv.2.1),
    pair_sum hf (ht.1.continuous.memLp_of_hasCompactSupport ht.2.1), ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl (fun j _ => (h j).eqn v hv)

private def realAdjoint : EndCoeff →L[ℝ] EndCoeff := by
  let e := ContinuousLinearMap.adjoint (𝕜 := ℝ) (E := Coeff) (F := Coeff)
  refine { toFun := fun a => e a, map_add' := e.map_add, map_smul' := ?_, cont := e.continuous }
  intro c a
  simp

private theorem adjoint_pair (M : Measure Coord) (a : Coord → EndCoeff)
    (f v : Coord → Coeff) :
    pair M f (fun x => realAdjoint (a x) (v x)) = pair M (fun x => a x (f x)) v :=
  integral_congr_ae (Eventually.of_forall fun x => (a x).adjoint_inner_right (f x) (v x))

private theorem weighted_adjoint_derivative {ρ : Coord → ℝ} {a : Coord → EndCoeff}
    {v : Coord → Coeff} {x : Coord} (ha : DifferentiableAt ℝ a x)
    (hv : DifferentiableAt ℝ v x) (i : Dir) :
    weightedDelta ρ i (fun y => realAdjoint (a y) (v y)) x =
      realAdjoint (a x) (weightedDelta ρ i v x) + realAdjoint (delta i a x) (v x) := by
  have hD := ((realAdjoint.hasFDerivAt.comp x ha.hasFDerivAt).clm_apply hv.hasFDerivAt).fderiv
  have hDir : delta i (fun y => realAdjoint (a y) (v y)) x =
      realAdjoint (a x) (delta i v x) + realAdjoint (delta i a x) (v x) :=
    DFunLike.congr_fun hD (dir i)
  simp only [weightedDelta, hDir, map_add, map_smul]
  abel

private theorem WeakPair.apply_coefficient {M : Measure Coord} [IsFiniteMeasure M]
    {B U S : Set Coord} {ρ : Coord → ℝ} (win : Window M B U ρ) (hSB : S ⊆ B)
    {i : Dir} {f df : Coord → Coeff} (h : WeakPair M ρ S i f df)
    {a : Coord → EndCoeff} (ha : ContDiffOn ℝ ∞ a U) :
    WeakPair M ρ S i (fun x => a x (f x))
      (fun x => a x (df x) + delta i a x (f x)) := by
  have hd := derivative_smooth win.openDomain ha i
  have hfa := operator_mem win ha.continuousOn h.mem_val
  have hdfa := operator_mem win ha.continuousOn h.mem_deriv
  have hfda := operator_mem win hd.continuousOn h.mem_val
  refine ⟨hfa, hdfa.add hfda, fun v hv => ?_⟩
  have hSU := hSB.trans win.ballSubset
  have haA : ContDiffOn ℝ ∞ (fun x => realAdjoint (a x)) U := realAdjoint.contDiff.comp_contDiffOn ha
  have hdA : ContDiffOn ℝ ∞ (fun x => realAdjoint (delta i a x)) U :=
    realAdjoint.contDiff.comp_contDiffOn hd
  have hTest := test_operator win.openDomain hSU haA hv
  have hTestD := weighted_test win hSB hv i
  have hV := hv.1.continuous.memLp_of_hasCompactSupport (μ := M) (p := 2) hv.2.1
  have hL := operator_mem win haA.continuousOn
    (hTestD.1.continuous.memLp_of_hasCompactSupport (μ := M) (p := 2) hTestD.2.1)
  have hR := operator_mem win hdA.continuousOn hV
  have hEq : weightedDelta ρ i (fun x => realAdjoint (a x) (v x)) =ᵐ[M]
      (fun x => realAdjoint (a x) (weightedDelta ρ i v x) + realAdjoint (delta i a x) (v x)) := by
    filter_upwards [win.onBall] with x hx
    have hxu := win.ballSubset hx
    exact weighted_adjoint_derivative
      (((ha x hxu).contDiffAt (win.openDomain.mem_nhds hxu)).differentiableAt (by simp))
      (hv.1.differentiable (by simp) x) i
  have hWeak := h.eqn _ hTest
  rw [pair_right hEq, pair_add_right h.mem_val hL hR, adjoint_pair M a df v,
    adjoint_pair M a f (weightedDelta ρ i v), adjoint_pair M (delta i a) f v] at hWeak
  rw [pair_add_left hdfa hfda hV]
  linarith

private theorem weighted_finite {radius : ℝ} {ρ : Coord → ℝ}
    (hρ : ContinuousOn ρ (Metric.closedBall (0 : Coord) radius)) :
    IsFiniteMeasure (((volume : Measure Coord).restrict (Metric.ball 0 radius)).withDensity
      (fun x => ENNReal.ofReal (ρ x))) := by
  let B := Metric.ball (0 : Coord) radius
  let μ := (volume : Measure Coord).restrict B
  have hμ : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr
    ((measure_mono (Metric.ball_subset_closedBall (x := (0 : Coord)) (ε := radius))).trans_lt
      ((isCompact_closedBall (0 : Coord) radius).measure_lt_top)).ne
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : Coord) radius).exists_bound_of_continuousOn hρ
  have hLe : μ.withDensity (fun x => ENNReal.ofReal (ρ x)) ≤ ENNReal.ofReal C • μ := by
    rw [← withDensity_const]
    exact withDensity_mono ((ae_restrict_mem Metric.isOpen_ball.measurableSet).mono fun x hx =>
      ENNReal.ofReal_le_ofReal ((le_abs_self (ρ x)).trans (hC x (Metric.ball_subset_closedBall hx))))
  refine ⟨?_⟩
  exact (hLe Set.univ).trans_lt (by
    rw [Measure.smul_apply, smul_eq_mul]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top μ Set.univ))



/-- A finite linear formula in the stored covariant or ordinary slots. -/
private inductive Formula where
  | slot (k : ℕ) (w : Slots k)
  | add (p q : Formula)
  | apply (a : Coord → EndCoeff) (p : Formula)
  | sum (n : ℕ) (p : Fin n → Formula)

private def Formula.eval : Formula → Family → Coord → Coeff
  | .slot k w, T => T k w
  | .add p q, T => fun x => p.eval T x + q.eval T x
  | .apply a p, T => fun x => a x (p.eval T x)
  | .sum n p, T => fun x => ∑ j : Fin n, (p j).eval T x

private inductive Legal (U : Set Coord) (n : ℕ) : Formula → Prop where
  | slot (k : ℕ) (w : Slots k) (hk : k ≤ n) : Legal U n (.slot k w)
  | add {p q} : Legal U n p → Legal U n q → Legal U n (.add p q)
  | apply {a p} : ContDiffOn ℝ ∞ a U → Legal U n p → Legal U n (.apply a p)
  | sum {s : ℕ} {p : Fin s → Formula} : (∀ j, Legal U n (p j)) → Legal U n (.sum s p)

private def Formula.deriv (step : Dir → (k : ℕ) → Slots k → Formula) (i : Dir) :
    Formula → Formula
  | .slot k w => step i k w
  | .add p q => .add (p.deriv step i) (q.deriv step i)
  | .apply a p => .add (.apply a (p.deriv step i)) (.apply (delta i a) p)
  | .sum n p => .sum n (fun j => (p j).deriv step i)

private theorem Legal.raise {U : Set Coord} {n m : ℕ} {p : Formula}
    (hp : Legal U n p) (hnm : n ≤ m) : Legal U m p := by
  induction hp with
  | slot k w hk => exact .slot k w (hk.trans hnm)
  | add _ _ ih ih' => exact .add ih ih'
  | apply ha _ ih => exact .apply ha ih
  | sum _ ih => exact .sum ih

private theorem Legal.derive {U : Set Coord} {n : ℕ} {p : Formula} (hp : Legal U n p)
    (hU : IsOpen U) {step : Dir → (k : ℕ) → Slots k → Formula} {i : Dir}
    (hs : ∀ k, k ≤ n → ∀ w, Legal U (n+1) (step i k w)) :
    Legal U (n+1) (p.deriv step i) := by
  induction hp with
  | slot k w hk => exact hs k hk w
  | add _ _ ih ih' => exact .add ih ih'
  | apply ha hp ih =>
      exact .add (.apply ha ih) (.apply (derivative_smooth hU ha i) (hp.raise (Nat.le_succ n)))
  | sum _ ih => exact .sum ih

private theorem eval_mem {M : Measure Coord} {B U : Set Coord} {ρ : Coord → ℝ}
    (win : Window M B U ρ) {n : ℕ} {p : Formula} (hp : Legal U n p)
    (T : L2Family M) : MemLp (p.eval (fun k w x => T k w x)) 2 M := by
  induction hp with
  | slot k w _ => exact Lp.memLp (T k w)
  | add _ _ ih ih' => exact ih.add ih'
  | apply ha _ ih => exact operator_mem win ha.continuousOn ih
  | sum _ ih => exact memLp_finsetSum _ (fun j _ => ih j)

private def value {M : Measure Coord} {B U : Set Coord} {ρ : Coord → ℝ}
    (win : Window M B U ρ) {n : ℕ} {p : Formula} (hp : Legal U n p)
    (T : L2Family M) : Lp Coeff 2 M :=
  (eval_mem win hp T).toLp (p.eval (fun k w x => T k w x))

private theorem value_ae {M : Measure Coord} {B U : Set Coord} {ρ : Coord → ℝ}
    (win : Window M B U ρ) {n : ℕ} {p : Formula} (hp : Legal U n p)
    (T : L2Family M) :
    (fun x => value win hp T x) =ᵐ[M] p.eval (fun k w x => T k w x) :=
  (eval_mem win hp T).coeFn_toLp

private theorem eval_agrees {M : Measure Coord} {U : Set Coord} {n : ℕ} {p : Formula}
    (hp : Legal U n p) {T S : Family} (hTS : ∀ k, k ≤ n → ∀ w, T k w =ᵐ[M] S k w) :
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

private theorem eval_weak {M : Measure Coord} [IsFiniteMeasure M] {B U S : Set Coord}
    {ρ : Coord → ℝ} (win : Window M B U ρ) (hSB : S ⊆ B)
    {n : ℕ} {p : Formula} (hp : Legal U n p) {T : Family} {i : Dir}
    {step : Dir → (k : ℕ) → Slots k → Formula}
    (h : ∀ k, k ≤ n → ∀ w, WeakPair M ρ S i (T k w) ((step i k w).eval T)) :
    WeakPair M ρ S i (p.eval T) ((p.deriv step i).eval T) := by
  induction hp with
  | slot k w hk => exact h k hk w
  | add _ _ ih ih' => exact ih.add win hSB ih'
  | apply ha _ ih => exact ih.apply_coefficient win hSB ha
  | sum _ ih => exact WeakPair.sum win hSB ih

private theorem eval_smooth {U : Set Coord} {n : ℕ} {p : Formula} (hp : Legal U n p)
    {T : Family} (ht : ∀ k, k ≤ n → ∀ w, ContDiffOn ℝ ∞ (T k w) U) :
    ContDiffOn ℝ ∞ (p.eval T) U := by
  induction hp with
  | slot k w hk => exact ht k hk w
  | add _ _ ih ih' => exact ih.add ih'
  | apply ha _ ih => exact ha.clm_apply ih
  | sum _ ih => exact ContDiffOn.sum (fun j _ => ih j)

private theorem eval_deriv {U : Set Coord} {n : ℕ} {p : Formula} (hp : Legal U n p)
    (hU : IsOpen U) {T : Family} (ht : ∀ k, k ≤ n → ∀ w, ContDiffOn ℝ ∞ (T k w) U)
    {i : Dir} {step : Dir → (k : ℕ) → Slots k → Formula}
    (hs : ∀ k, k ≤ n → ∀ w x, x ∈ U → delta i (T k w) x = (step i k w).eval T x)
    {x : Coord} (hx : x ∈ U) :
    delta i (p.eval T) x = (p.deriv step i).eval T x := by
  have diffAt {f : Coord → Coeff} (hf : ContDiffOn ℝ ∞ f U) : DifferentiableAt ℝ f x :=
    ((hf x hx).contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)
  induction hp with
  | slot k w hk => exact hs k hk w x hx
  | @add p q hp hq ih ih' =>
      change fderiv ℝ (fun y => p.eval T y + q.eval T y) x (dir i) = _
      rw [fderiv_fun_add (diffAt (eval_smooth hp ht)) (diffAt (eval_smooth hq ht)),
        add_apply]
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

private def coefficientLp {M : Measure Coord} {B U : Set Coord} {ρ : Coord → ℝ}
    (win : Window M B U ρ) {a : Coord → EndCoeff} (ha : ContinuousOn a U)
    (f : Lp Coeff 2 M) : Lp Coeff 2 M :=
  (operator_mem win ha (Lp.memLp f)).toLp (fun x => a x (f x))

private theorem coefficientLp_ae {M : Measure Coord} {B U : Set Coord} {ρ : Coord → ℝ}
    (win : Window M B U ρ) {a : Coord → EndCoeff} (ha : ContinuousOn a U)
    (f : Lp Coeff 2 M) : (fun x => coefficientLp win ha f x) =ᵐ[M] fun x => a x (f x) :=
  (operator_mem win ha (Lp.memLp f)).coeFn_toLp

private theorem coefficientLp_continuous {M : Measure Coord} {B U : Set Coord} {ρ : Coord → ℝ}
    (win : Window M B U ρ) {a : Coord → EndCoeff} (ha : ContinuousOn a U) :
    Continuous (coefficientLp win ha) := by
  obtain ⟨K, hK⟩ := win.compactClosure.exists_bound_of_continuousOn (ha.mono win.closureSubset)
  let R : NNReal := ⟨max K 0, le_max_right _ _⟩
  have hBound : ∀ᵐ x ∂M, ‖a x‖ ≤ (R : ℝ) :=
    win.onBall.mono fun x hx => (hK x (subset_closure hx)).trans (le_max_left _ _)
  apply (show LipschitzWith R (coefficientLp win ha) from ?_).continuous
  apply LipschitzWith.of_dist_le_mul
  intro f g
  let y := coefficientLp win ha f - coefficientLp win ha g
  let z := f - g
  have hyz : ∀ᵐ x ∂M, ‖y x‖ ≤ (R : ℝ) * ‖z x‖ := by
    filter_upwards [hBound, Lp.coeFn_sub (coefficientLp win ha f) (coefficientLp win ha g),
      Lp.coeFn_sub f g, coefficientLp_ae win ha f, coefficientLp_ae win ha g] with x hb hy hz hf hg
    change ‖(coefficientLp win ha f - coefficientLp win ha g) x‖ ≤ (R : ℝ) * ‖(f - g) x‖
    rw [hy, hz, Pi.sub_apply, Pi.sub_apply, hf, hg, ← map_sub]
    exact ((a x).le_opNorm (f x - g x)).trans (mul_le_mul_of_nonneg_right hb (norm_nonneg _))
  have hE := eLpNorm_le_mul_eLpNorm_of_ae_le_mul (Lp.aestronglyMeasurable y) hyz 2
  have hFinite : ENNReal.ofReal (R : ℝ) * eLpNorm z 2 M ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.memLp z).eLpNorm_ne_top
  rw [dist_eq_norm, dist_eq_norm]
  change ‖y‖ ≤ (R : ℝ) * ‖z‖
  rw [Lp.norm_def, Lp.norm_def]
  calc
    _ ≤ (ENNReal.ofReal (R : ℝ) * eLpNorm z 2 M).toReal := ENNReal.toReal_mono hFinite hE
    _ = _ := by rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (show (0 : ℝ) ≤ (R : ℝ) from R.property)]

private theorem value_tendsto {M : Measure Coord} {B U : Set Coord} {ρ : Coord → ℝ}
    (win : Window M B U ρ) {n : ℕ} {p : Formula} (hp : Legal U n p)
    {T : ℕ → L2Family M} {L : L2Family M}
    (h : ∀ k, k ≤ n → ∀ w, Tendsto (fun j => T j k w) atTop (𝓝 (L k w))) :
    Tendsto (fun j => value win hp (T j)) atTop (𝓝 (value win hp L)) := by
  induction hp with
  | slot k w hk =>
      have hv (S : L2Family M) : value win (.slot k w hk) S = S k w :=
        Lp.ext (value_ae win (.slot k w hk) S)
      simpa only [hv] using h k hk w
  | @add p q hp hq ih ih' =>
      have hv (S : L2Family M) :
          value win (.add hp hq) S = value win hp S + value win hq S := by
        apply Lp.ext
        filter_upwards [value_ae win (.add hp hq) S, value_ae win hp S, value_ae win hq S,
          Lp.coeFn_add (value win hp S) (value win hq S)] with x hx hy hz hSum
        simpa only [Pi.add_apply, hy, hz, Formula.eval, hSum] using hx
      simpa only [hv] using ih.add ih'
  | @apply a p ha hp ih =>
      have hv (S : L2Family M) :
          value win (.apply ha hp) S = coefficientLp win ha.continuousOn (value win hp S) := by
        apply Lp.ext
        filter_upwards [value_ae win (.apply ha hp) S, value_ae win hp S,
          coefficientLp_ae win ha.continuousOn (value win hp S)] with x hx hy hz
        simpa only [Formula.eval, hz, hy] using hx
      rw [show (fun j => value win (.apply ha hp) (T j)) =
        (fun j => coefficientLp win ha.continuousOn (value win hp (T j))) from funext (fun j => hv (T j)),
        hv L]
      exact ((coefficientLp_continuous win ha.continuousOn).tendsto _).comp ih
  | @sum s p hp ih =>
      have hv (S : L2Family M) : value win (.sum hp) S = ∑ j, value win (hp j) S := by
        apply Lp.ext
        filter_upwards [value_ae win (.sum hp) S, ae_all_iff.2 (fun j => value_ae win (hp j) S),
          Lp.coeFn_finsetSum Finset.univ (fun j => value win (hp j) S)] with x hx hy hz
        rw [hx, hz, Finset.sum_apply]
        exact Finset.sum_congr rfl (fun j _ => (hy j).symm)
      simpa only [hv] using tendsto_finsetSum Finset.univ (fun j _ => ih j)



private abbrev minusId : EndCoeff := -(ContinuousLinearMap.id ℝ Coeff)

private abbrev correction (C : Connection) (Γ : Tangent) (k : ℕ) (i : Dir)
    (w : Slots k) (T : Slots k → Coeff) (x : Coord) :=
  C i x (T w) -
    ∑ l : Fin k, ∑ j : Dir, Γ x i (w l) j • T (Function.update w l j)

private def correctionFormula (C : Connection) (Γ : Tangent) (k : ℕ) (i : Dir)
    (w : Slots k) (base : Slots k → Formula) : Formula :=
  .add (.apply (C i) (base w))
    (.apply (fun _ => minusId) (.sum k (fun l => .sum 4 (fun j =>
      .apply (fun x => Γ x i (w l) j • ContinuousLinearMap.id ℝ Coeff)
        (base (Function.update w l j))))))

private theorem correction_eval (C : Connection) (Γ : Tangent) (k : ℕ) (i : Dir)
    (w : Slots k) (base : Slots k → Formula) (T : Family) (x : Coord) :
    (correctionFormula C Γ k i w base).eval T x =
      correction C Γ k i w (fun a => (base a).eval T x) x := by
  simp only [correctionFormula, Formula.eval, minusId, neg_apply, id_apply, smul_apply,
    sub_eq_add_neg]

private theorem correction_legal {U : Set Coord} {n : ℕ} {C : Connection} {Γ : Tangent}
    (hC : ∀ i, ContDiffOn ℝ ∞ (C i) U) (hΓ : ContDiffOn ℝ ∞ Γ U)
    (k : ℕ) (i : Dir) (w : Slots k) {base : Slots k → Formula}
    (hb : ∀ a, Legal U n (base a)) : Legal U n (correctionFormula C Γ k i w base) := by
  refine .add (.apply (hC i) (hb w)) (.apply contDiffOn_const (.sum fun l =>
    .sum fun j => .apply ?_ (hb (Function.update w l j))))
  exact ((contDiffOn_pi.mp (contDiffOn_pi.mp (contDiffOn_pi.mp hΓ i) (w l)) j).smul
    contDiffOn_const)

private def covStep (C : Connection) (Γ : Tangent) (i : Dir) (k : ℕ) (w : Slots k) : Formula :=
  .add (.slot (k+1) (Fin.cons i w))
    (.apply (fun _ => minusId) (correctionFormula C Γ k i w (Formula.slot k)))

private abbrev plainStep (i : Dir) (k : ℕ) (w : Slots k) : Formula :=
  .slot (k+1) (Fin.cons i w)

private theorem covStep_legal {U : Set Coord} {n : ℕ} {C : Connection} {Γ : Tangent}
    (hC : ∀ i, ContDiffOn ℝ ∞ (C i) U) (hΓ : ContDiffOn ℝ ∞ Γ U)
    (i : Dir) (k : ℕ) (hk : k ≤ n) (w : Slots k) :
    Legal U (n+1) (covStep C Γ i k w) :=
  .add (.slot (k+1) (Fin.cons i w) (Nat.succ_le_succ hk))
    (.apply contDiffOn_const (correction_legal hC hΓ k i w
      (fun a => .slot k a (hk.trans (Nat.le_succ n)))))

private abbrev CovWeak (M : Measure Coord) (ρ : Coord → ℝ) (S : Set Coord)
    (C : Connection) (Γ : Tangent) (m : ℕ) (T : Family) :=
  ∀ k, k < m → ∀ (i : Dir) (w : Slots k) (v : Coord → Coeff), TestOn S v →
    pair M (T (k+1) (Fin.cons i w)) v =
      -pair M (T k w) (weightedDelta ρ i v) +
        pair M (fun x => correction C Γ k i w (fun a => T k a x) x) v

private theorem covStep_weak {M : Measure Coord} [IsFiniteMeasure M] {B U S : Set Coord}
    {ρ : Coord → ℝ} (win : Window M B U ρ) {C : Connection} {Γ : Tangent}
    (hC : ∀ i, ContDiffOn ℝ ∞ (C i) U) (hΓ : ContDiffOn ℝ ∞ Γ U)
    {m : ℕ} (T : L2Family M) (hT : CovWeak M ρ S C Γ m (fun k w x => T k w x))
    (k : ℕ) (hk : k < m) (i : Dir) (w : Slots k) :
    WeakPair M ρ S i (T k w) ((covStep C Γ i k w).eval (fun k w x => T k w x)) := by
  let f : Family := fun k w x => T k w x
  let p := correctionFormula C Γ k i w (Formula.slot k)
  have hCorr : MemLp (p.eval f) 2 M :=
    eval_mem win (correction_legal hC hΓ k i w (fun a => .slot k a le_rfl)) T
  refine ⟨Lp.memLp _, eval_mem win (covStep_legal hC hΓ i k le_rfl w) T, fun v hv => ?_⟩
  have hTest : MemLp v 2 M := hv.1.continuous.memLp_of_hasCompactSupport hv.2.1
  change pair M (fun x => T (k+1) (Fin.cons i w) x + -(p.eval f x)) v = _
  have hTop : MemLp (fun x => T (k+1) (Fin.cons i w) x) 2 M := Lp.memLp _
  have hNeg : MemLp (fun x => -(p.eval f x)) 2 M := hCorr.neg
  rw [pair_add_left hTop hNeg hTest]
  have hMinus : pair M (fun x => -(p.eval f x)) v = -pair M (p.eval f) v := by
    simp only [pair, inner_neg_left]
    exact integral_neg _
  have hOld := hT k hk i w v hv
  change pair M (T (k+1) (Fin.cons i w)) v =
    -pair M (T k w) (weightedDelta ρ i v) +
      pair M (fun x => correction C Γ k i w (fun a => T k a x) x) v at hOld
  rw [hMinus, hOld]
  have hCorrEq : pair M (p.eval f) v =
      pair M (fun x => correction C Γ k i w (fun a => T k a x) x) v :=
    pair_left (Eventually.of_forall (correction_eval C Γ k i w _ f))
  rw [hCorrEq, add_neg_cancel_right]

private def forward (C : Connection) (Γ : Tangent) : (k : ℕ) → Slots k → Formula
  | 0, w => .slot 0 w
  | k+1, w => (forward C Γ k (Fin.tail w)).deriv (covStep C Γ) (w 0)

private def reverse (C : Connection) (Γ : Tangent) : (k : ℕ) → Slots k → Formula
  | 0, w => .slot 0 w
  | k+1, w => .add ((reverse C Γ k (Fin.tail w)).deriv plainStep (w 0))
      (correctionFormula C Γ k (w 0) (Fin.tail w) (reverse C Γ k))

private theorem forward_legal {U : Set Coord} (hU : IsOpen U) {C : Connection} {Γ : Tangent}
    (hC : ∀ i, ContDiffOn ℝ ∞ (C i) U) (hΓ : ContDiffOn ℝ ∞ Γ U) :
    ∀ (k : ℕ) (w : Slots k), Legal U k (forward C Γ k w) := by
  intro k
  induction k with
  | zero => intro w; exact .slot 0 w le_rfl
  | succ k ih =>
      intro w
      exact (ih (Fin.tail w)).derive hU (fun s hs a => covStep_legal hC hΓ (w 0) s hs a)

private theorem reverse_legal {U : Set Coord} (hU : IsOpen U) {C : Connection} {Γ : Tangent}
    (hC : ∀ i, ContDiffOn ℝ ∞ (C i) U) (hΓ : ContDiffOn ℝ ∞ Γ U) :
    ∀ (k : ℕ) (w : Slots k), Legal U k (reverse C Γ k w) := by
  intro k
  induction k with
  | zero => intro w; exact .slot 0 w le_rfl
  | succ k ih =>
      intro w
      exact .add ((ih (Fin.tail w)).derive hU (fun s hs a =>
        .slot (s+1) (Fin.cons (w 0) a) (Nat.succ_le_succ hs)))
        ((correction_legal hC hΓ k (w 0) (Fin.tail w) ih).raise (Nat.le_succ k))

private theorem forward_weak {M : Measure Coord} [IsFiniteMeasure M] {B U S : Set Coord}
    {ρ : Coord → ℝ} (win : Window M B U ρ) (hSB : S ⊆ B) {C : Connection} {Γ : Tangent}
    (hC : ∀ i, ContDiffOn ℝ ∞ (C i) U) (hΓ : ContDiffOn ℝ ∞ Γ U)
    {m : ℕ} (T : L2Family M) (hT : CovWeak M ρ S C Γ m (fun k w x => T k w x))
    (k : ℕ) (hk : k < m) (i : Dir) (w : Slots k) :
    WeakPair M ρ S i
      ((forward C Γ k w).eval (fun k w x => T k w x))
      ((forward C Γ (k+1) (Fin.cons i w)).eval (fun k w x => T k w x)) := by
  have h := eval_weak win hSB (forward_legal win.openDomain hC hΓ k w)
    (step := covStep C Γ) (i := i) (fun s hs a => covStep_weak win hC hΓ T hT s (hs.trans_lt hk) i a)
  simpa only [forward, Fin.cons_zero, Fin.tail_cons] using h

private theorem cons_get (i : Dir) (w : List Dir) : (i :: w).get = Fin.cons i w.get := by
  funext j
  refine Fin.cases ?_ (fun a => ?_) j
  · rfl
  · rfl

private def covDerivative (C : Connection) (Γ : Tangent) :
    (k : ℕ) → (Coord → Coeff) → Slots k → Coord → Coeff
  | 0, v, _ => v
  | k+1, v, w => fun x =>
      delta (w 0) (covDerivative C Γ k v (Fin.tail w)) x +
        correction C Γ k (w 0) (Fin.tail w) (fun a => covDerivative C Γ k v a x) x

private theorem deltaWord_smooth (v : Coord → Coeff) (hv : ContDiff ℝ ∞ v)
    (w : List Dir) : ContDiff ℝ ∞ (deltaWord w v) := by
  induction w with
  | nil => exact hv
  | cons i w ih =>
      exact (ih.fderiv_right (show (∞ : ℕ∞ω) + 1 ≤ (∞ : ℕ∞ω) by simp)).clm_apply contDiff_const

private theorem reverse_smooth_value {U : Set Coord} (hU : IsOpen U)
    {C : Connection} {Γ : Tangent} (hC : ∀ i, ContDiffOn ℝ ∞ (C i) U)
    (hΓ : ContDiffOn ℝ ∞ Γ U) (v : Coord → Coeff) (hv : ContDiff ℝ ∞ v) :
    ∀ (k : ℕ) (w : Slots k) x, x ∈ U →
      (reverse C Γ k w).eval (fun _ a => deltaWord (List.ofFn a) v) x = covDerivative C Γ k v w x := by
  let F : Family := fun _ a => deltaWord (List.ofFn a) v
  have hSmooth (k : ℕ) (w : Slots k) : ContDiffOn ℝ ∞ (F k w) U :=
    (deltaWord_smooth v hv (List.ofFn w)).contDiffOn
  have hPlain (i : Dir) (k : ℕ) (w : Slots k) (x : Coord) :
      delta i (F k w) x = (plainStep i k w).eval F x := by
    simp [F, Formula.eval]
  intro k
  induction k with
  | zero =>
      intro w x hx
      change deltaWord (List.ofFn w) v x = v x
      simp
  | succ k ih =>
      intro w x hx
      let p := reverse C Γ k (Fin.tail w)
      have hDiff := eval_deriv (reverse_legal hU hC hΓ k (Fin.tail w)) hU
        (T := F) (fun s _ a => hSmooth s a) (step := plainStep) (i := w 0)
        (fun s _ a y _ => hPlain (w 0) s a y) hx
      have hg : p.eval F =ᶠ[𝓝 x] covDerivative C Γ k v (Fin.tail w) := by
        filter_upwards [hU.mem_nhds hx] with y hy
        exact ih (Fin.tail w) y hy
      have hD : delta (w 0) (p.eval F) x =
          delta (w 0) (covDerivative C Γ k v (Fin.tail w)) x :=
        congrArg (fun L : Coord →L[ℝ] Coeff => L (dir (w 0))) (hg.fderiv_eq (𝕜 := ℝ))
      have hA : (fun a => (reverse C Γ k a).eval F x) =
          (fun a => covDerivative C Γ k v a x) := funext (fun a => ih a x hx)
      change (p.deriv plainStep (w 0)).eval F x +
        (correctionFormula C Γ k (w 0) (Fin.tail w) (reverse C Γ k)).eval F x = _
      rw [← hDiff, hD, correction_eval, hA]
      rfl

private theorem same_of_pairs {M : Measure Coord} {S : Set Coord}
    (separate : ∀ f : Coord → Coeff, MemLp f 2 M →
      (∀ v, TestOn S v → pair M f v = 0) → ∀ᵐ x ∂M, f x = 0)
    [IsFiniteMeasure M] {f g : Coord → Coeff}
    (hf : MemLp f 2 M) (hg : MemLp g 2 M)
    (h : ∀ v, TestOn S v → pair M f v = pair M g v) : f =ᵐ[M] g := by
  have he := separate (fun x => f x - g x) (hf.sub hg) (by
    intro v hv
    have hvLp : MemLp v 2 M := hv.1.continuous.memLp_of_hasCompactSupport hv.2.1
    simp only [pair, inner_sub_left]
    rw [integral_sub (pair_integrable hf hvLp) (pair_integrable hg hvLp)]
    change pair M f v - pair M g v = 0
    rw [h v hv, sub_self])
  exact he.mono (fun x hx => sub_eq_zero.mp hx)

private theorem reverse_recovers {M : Measure Coord} [IsFiniteMeasure M] {B U S : Set Coord}
    {ρ : Coord → ℝ} (win : Window M B U ρ) (hSB : S ⊆ B)
    (separate : ∀ f : Coord → Coeff, MemLp f 2 M →
      (∀ v, TestOn S v → pair M f v = 0) → ∀ᵐ x ∂M, f x = 0)
    {C : Connection} {Γ : Tangent} (hC : ∀ i, ContDiffOn ℝ ∞ (C i) U)
    (hΓ : ContDiffOn ℝ ∞ Γ U) {m : ℕ} (X T : L2Family M)
    (hZero : ∀ w, (fun x => X 0 w x) =ᵐ[M] fun x => T 0 w x)
    (hPlain : ∀ k, k < m → ∀ i w, WeakPair M ρ S i (X k w) (X (k+1) (Fin.cons i w)))
    (hCov : CovWeak M ρ S C Γ m (fun k w x => T k w x)) :
    ∀ k, k ≤ m → ∀ w, (reverse C Γ k w).eval (fun k w x => X k w x) =ᵐ[M] fun x => T k w x := by
  let F : Family := fun k w x => X k w x
  intro k
  induction k with
  | zero => intro _ w; exact hZero w
  | succ k ih =>
      intro hk w
      let i := w 0
      let a := Fin.tail w
      have hw : Fin.cons i a = w := Fin.cons_self_tail w
      have hkm : k < m := Nat.lt_of_succ_le hk
      let p := reverse C Γ k a
      let c := correctionFormula C Γ k i a (reverse C Γ k)
      have hP := eval_weak win hSB (reverse_legal win.openDomain hC hΓ k a)
        (step := plainStep) (i := i) (T := F)
        (fun s hs z => hPlain s (hs.trans_lt hkm) i z)
      have hCmem : MemLp (c.eval F) 2 M :=
        eval_mem win (correction_legal hC hΓ k i a (reverse_legal win.openDomain hC hΓ k)) X
      have hCeq : c.eval F =ᵐ[M] fun x => correction C Γ k i a (fun z => T k z x) x := by
        have ha : ∀ z : Slots k, (reverse C Γ k z).eval F =ᵐ[M] fun x => T k z x :=
          ih hkm.le
        filter_upwards [ae_all_iff.2 ha] with x hx
        change (correctionFormula C Γ k i a (reverse C Γ k)).eval F x = _
        rw [correction_eval, show (fun z => (reverse C Γ k z).eval F x) = (fun z => T k z x)
          from funext hx]
      apply same_of_pairs separate (eval_mem win (reverse_legal win.openDomain hC hΓ _ w) X)
        (Lp.memLp (T (k+1) w))
      intro v hv
      have hvLp : MemLp v 2 M := hv.1.continuous.memLp_of_hasCompactSupport hv.2.1
      change pair M (fun x => (p.deriv plainStep i).eval F x + c.eval F x) v =
        pair M (T (k+1) w) v
      rw [pair_add_left hP.mem_deriv hCmem hvLp, hP.eqn v hv,
        pair_left (ih hkm.le a), pair_left hCeq, ← hw]
      exact (hCov k hkm i a v hv).symm



theorem the_same_native_end_gauge_jets_have_one_covariant_smooth_axis_approximation :
  let E := EuclideanSpace ℝ (Fin 4);
  let A := EuclideanSpace ℝ (Fin ASDWeightedGauge.endCoefficientDimension);
  let openBox : Set E := {x | ∀ i : Fin 4, x.ofLp i ∈ Set.Ioo (-Real.pi) Real.pi};
  let vol := (volume : Measure E);
  let d := fun i : Fin 4 => EuclideanSpace.single i (1 : ℝ);
  let δ := fun (v : E → A) (i : Fin 4) x => fderiv ℝ v x (d i);
  let Test := fun (O : Set E) (v : E → A) =>
    ContDiff ℝ ∞ v ∧ HasCompactSupport v ∧ tsupport v ⊆ O;
  let δword := fun (word : List (Fin 4)) (v : E → A) =>
    word.foldr (fun i v => fun x => δ v i x) v;
  ∀ (Gamma : Subgroup ((E ≃ₗᵢ[ℝ] E) × (A ≃ₗᵢ[ℝ] A))) [Fintype Gamma],
  let act := fun (h : Gamma) (f : E → A) (x : E) => h.val.2 (f (h.val.1.symm x));
  let mix := fun (h : Gamma) (k : ℕ) (i a : Fin k → Fin 4) =>
    ∏ j : Fin k, (h.val.1.symm (d (i j))).ofLp (a j);
  let avg := fun (f : E → A) (x : E) =>
    (Fintype.card Gamma : ℝ)⁻¹ • ∑ h : Gamma, act h f x;
  ∀ (radius : ℝ), 0 < radius → Metric.closedBall (0 : E) radius ⊆ openBox →
    let B := Metric.ball (0 : E) radius;
    let μ := vol.restrict B;
    ∀ (split : E ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin 2) × ℂ)),
    let axis := {x : E | (WithLp.ofLp (split x)).2 = 0};
    ∀ (Q : Set E), IsCompact Q → Q ⊆ B →
      (∀ h : Gamma, MapsTo (h.val.1 : E → E) Q Q) →
    ∀ (ρ : E → ℝ), Measurable ρ → ContDiffOn ℝ ∞ ρ B →
      ContinuousOn ρ (Metric.closedBall (0 : E) radius) →
      (∀ x ∈ Metric.closedBall (0 : E) radius, 0 < ρ x) →
      (∀ h : Gamma, ∀ x ∈ B, ρ (h.val.1 x) = ρ x) →
    let phys := μ.withDensity (fun x => ENNReal.ofReal (ρ x));
    let δphys := fun (v : E → A) (i : Fin 4) x =>
      δ v i x + ((fderiv ℝ ρ x (d i)) / ρ x) • v x;
    let Weak := fun (M : Measure E) (D : (E → A) → Fin 4 → E → A) (U : Set E)
        (m : ℕ) (jets : List (Fin 4) → Lp A 2 M) =>
      ∀ (word : List (Fin 4)) (i : Fin 4), word.length < m → ∀ v, Test U v →
        (∫ x : E, inner ℝ (jets (i :: word) x) (v x) ∂M) =
          -(∫ x : E, inner ℝ (jets word x) (D v i x) ∂M);
    let W := fun k : ℕ => Fin k → Fin 4;
    let w₀ : W 0 := fun i => Fin.elim0 i;
    ∀ (U : Set E), IsOpen U → Metric.closedBall (0 : E) radius ⊆ U →
    ∀ (C : Fin 4 → E → A →L[ℝ] A) (Γ : E → Fin 4 → Fin 4 → Fin 4 → ℝ),
      (∀ i, ContDiffOn ℝ ∞ (C i) U) → ContDiffOn ℝ ∞ Γ U →
      let correction := fun (k : ℕ) (i : Fin 4) (w : W k) (u : W k → A) (x : E) =>
        C i x (u w) - ∑ l : Fin k, ∑ j : Fin 4, Γ x i (w l) j • u (Function.update w l j);
      ∀ (m : ℕ) (T : ∀ k : ℕ, W k → Lp A 2 phys),
        (∀ h : Gamma, act h (fun x : E => T 0 w₀ x) =ᵐ[phys] fun x => T 0 w₀ x) →
        (∀ (k : ℕ), k < m → ∀ (i : Fin 4) (w : W k) (v : E → A), Test (B \ axis) v →
          (∫ x : E, inner ℝ (T (k+1) (Fin.cons i w) x) (v x) ∂phys) =
            -(∫ x : E, inner ℝ (T k w x) (δphys v i x) ∂phys) +
              (∫ x : E, inner ℝ (correction k i w (fun a => T k a x) x) (v x) ∂phys)) →
        ∃ (Dcov : ∀ k : ℕ, (E → A) → W k → E → A),
          (∀ v, Dcov 0 v w₀ = v) ∧
          (∀ (k : ℕ) (v : E → A) (i : Fin 4) (w : W k) (x : E),
            Dcov (k+1) v (Fin.cons i w) x = δ (Dcov k v w) i x +
              correction k i w (fun a => Dcov k v a x) x) ∧
          ∃ (Kc : Set E) (v : ℕ → E → A) (ordinary : List (Fin 4) → Lp A 2 phys)
            (approxOrd : List (Fin 4) → ℕ → Lp A 2 phys)
            (native : ∀ k : ℕ, W k → Lp A 2 phys)
            (approxNative : ∀ k : ℕ, W k → ℕ → Lp A 2 phys),
            IsCompact Kc ∧ Kc ⊆ B ∧
            (∀ n, ContDiff ℝ ∞ (v n) ∧ HasCompactSupport (v n) ∧ tsupport (v n) ⊆ Kc ∧
              ∀ h : Gamma, act h (v n) = v n) ∧
            ((fun x : E => ordinary [] x) =ᵐ[phys.restrict Q] fun x => T 0 w₀ x) ∧
            (∀ word, word.length ≤ m →
              (∀ n, (fun x : E => approxOrd word n x) =ᵐ[phys] δword word (v n)) ∧
              Tendsto (approxOrd word) atTop (𝓝 (ordinary word))) ∧
            ∀ (k : ℕ), k ≤ m → ∀ w : W k,
              ((fun x : E => native k w x) =ᵐ[phys.restrict Q] fun x => T k w x) ∧
              (∀ n, (fun x : E => approxNative k w n x) =ᵐ[phys] Dcov k (v n) w) ∧
              Tendsto (approxNative k w) atTop (𝓝 (native k w))

:= by
  classical
  intro E A openBox vol d δ Test δword Gamma _ act mix avg radius hrad hBox B μ
    split axis Q hQ hQB hQMap ρ hρ hρSmooth hρClosed hpos hρMap phys δphys Weak
    W w₀ U hU hClosed C Γ hC hΓ corr m T hInv hT
  let S : Set Coord := B \ axis
  have hB : IsOpen B := Metric.isOpen_ball
  have hSB : S ⊆ B := Set.sdiff_subset
  have hBU : B ⊆ U := Metric.ball_subset_closedBall.trans hClosed
  have hBC : closure B ⊆ Metric.closedBall (0 : Coord) radius :=
    closure_minimal Metric.ball_subset_closedBall Metric.isClosed_closedBall
  have hBallAE : ∀ᵐ x ∂phys, x ∈ B :=
    (withDensity_absolutelyContinuous μ _).ae_le (ae_restrict_mem hB.measurableSet)
  have win : Window phys B U ρ := ⟨hB, hU, hBU,
    (isCompact_closedBall (0 : Coord) radius).of_isClosed_subset isClosed_closure hBC,
    hBC.trans hClosed, hBallAE, hρSmooth, fun x hx => hpos x (Metric.ball_subset_closedBall hx)⟩
  let _ : IsFiniteMeasure phys := weighted_finite hρClosed
  have hCov : CovWeak phys ρ S C Γ m (fun k w x => T k w x) := hT
  let hf := forward_legal hU hC hΓ
  let ord (word : List Dir) : Lp A 2 phys :=
    value win (hf word.length word.get) T
  have hZero : ord [] = T 0 w₀ := by
    have he : ([] : List Dir).get = w₀ := by
      funext i
      exact Fin.elim0 i
    have hBase := value_ae win (hf ([] : List Dir).length ([] : List Dir).get) T
    change (fun x => ord [] x) =ᵐ[phys] (fun x => T 0 ([] : List Dir).get x) at hBase
    rw [he] at hBase
    exact Lp.ext hBase
  have hInvOrd (h : Gamma) : act h (fun x => ord [] x) =ᵐ[phys] fun x => ord [] x := by
    rw [hZero]
    exact hInv h
  have hOrd : Weak phys δphys S m ord := by
    intro word i hlen v hv
    have hp := forward_weak win hSB hC hΓ T hCov word.length hlen i word.get
    have h₁ := value_ae win (hf word.length word.get) T
    have h₂ := value_ae win (hf (i :: word).length (i :: word).get) T
    rw [cons_get] at h₂
    exact (hp.congr h₁.symm h₂.symm).eqn v hv
  have hExt :=
    OriginalASDPhysicalEndGaugeJetsExtendAcrossAxisAndHaveEquivariantSmoothCores.the_same_physical_end_gauge_jets_extend_across_the_axis_and_have_one_smooth_core
      Gamma radius hrad hBox split Q hQ hQB hQMap ρ hρ hρSmooth hρClosed hpos hρMap
      m ord hInvOrd hOrd
  have hAxisNull : phys axis = 0 := hExt.2.1
  let normal : Coord →L[ℝ] ℂ :=
    (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 2)) ℂ).comp
      (split.toContinuousLinearEquiv.trans
        (WithLp.prodContinuousLinearEquiv 2 ℝ (EuclideanSpace ℝ (Fin 2)) ℂ)).toContinuousLinearMap
  have hAxis : IsClosed axis := isClosed_eq normal.continuous continuous_const
  have hS : IsOpen S := hB.sdiff hAxis
  have hSae : ∀ᵐ x ∂phys, x ∈ S := by
    have hA : ∀ᵐ x ∂phys, x ∉ axis := by
      rw [ae_iff]
      have hSet : {x : Coord | ¬ x ∉ axis} = axis := by ext x; simp
      rw [hSet]
      exact hAxisNull
    filter_upwards [hBallAE, hA] with x hx hy
    exact ⟨hx, hy⟩
  have hMeasure : LocalWeightedMatrixIBP.localWeightedVolume S ρ = phys := by
    have hRest : phys.restrict S = phys := Measure.restrict_eq_self_of_ae_mem hSae
    rw [← hRest]
    change (vol.restrict S).withDensity (fun x => ENNReal.ofReal (ρ x)) =
      ((vol.restrict B).withDensity (fun x => ENNReal.ofReal (ρ x))).restrict S
    rw [restrict_withDensity hS.measurableSet, Measure.restrict_restrict_of_subset hSB]
  have hSeparate (f : Coord → Coeff) (hf : MemLp f 2 phys)
      (ht : ∀ v, TestOn S v → pair phys f v = 0) : ∀ᵐ x ∂phys, f x = 0 := by
    have hfS : MemLp f 2 (LocalWeightedMatrixIBP.localWeightedVolume S ρ) := hMeasure.symm ▸ hf
    have htS (v : Coord → Coeff) (hv : TestOn S v) :
        pair (LocalWeightedMatrixIBP.localWeightedVolume S ρ) f v = 0 := by
      rw [hMeasure]
      exact ht v hv
    have hF := LocalWeightedTestSeparation.ae_eq_zero_of_smooth_tests S ρ hS
      (hρSmooth.continuousOn.mono hSB) f hfS (fun v hs hc ht => htS v ⟨hs, hc, ht⟩)
    exact hMeasure ▸ hF
  let X : L2Family phys := fun _ w => ord (List.ofFn w)
  have hX0 (w : W 0) : (fun x => X 0 w x) =ᵐ[phys] fun x => T 0 w x := by
    have hw : w = w₀ := Subsingleton.elim _ _
    have he : X 0 w = T 0 w := by simpa only [X, List.ofFn_zero, hw] using hZero
    rw [he]
  have hXWeak (k : ℕ) (hk : k < m) (i : Dir) (w : Slots k) :
      WeakPair phys ρ S i (X k w) (X (k+1) (Fin.cons i w)) := by
    refine ⟨Lp.memLp _, Lp.memLp _, fun v hv => ?_⟩
    have hd := hOrd (List.ofFn w) i (by simpa only [List.length_ofFn] using hk) v hv
    simpa only [X, List.ofFn_cons] using hd
  have hRecover := reverse_recovers win hSB hSeparate hC hΓ X T hX0 hXWeak hCov
  obtain ⟨flatJets, _, _, Kc, w, v, localJets, approx, localPhys, approxPhys,
    hKc, hKcB, _, _, hv, hWords⟩ := hExt.2.2.2
  have hPhysWords (word : List Dir) (hlen : word.length ≤ m) :
      ((fun x => localPhys word x) =ᵐ[phys.restrict Q] fun x => ord word x) ∧
      (∀ n, (fun x => approxPhys word n x) =ᵐ[phys] deltaWord word (v n)) ∧
      Tendsto (approxPhys word) atTop (𝓝 (localPhys word)) :=
    (hWords word hlen).2.2.2.2.2
  let Y : L2Family phys := fun _ w => localPhys (List.ofFn w)
  let Z (n : ℕ) : L2Family phys := fun _ w => approxPhys (List.ofFn w) n
  let hr := reverse_legal hU hC hΓ
  let native : L2Family phys := fun k w => value win (hr k w) Y
  let approxNative : ∀ k, W k → ℕ → Lp A 2 phys := fun k w n =>
    value win (hr k w) (Z n)
  refine ⟨covDerivative C Γ, fun _ => rfl, ?_, Kc, v, localPhys, approxPhys, native,
    approxNative, hKc, hKcB, hv, ?_, ?_, ?_⟩
  · intro k v i w x
    simp only [covDerivative, Fin.cons_zero, Fin.tail_cons, corr]
    rfl
  · have he := (hPhysWords [] (Nat.zero_le m)).1
    simpa only [hZero] using he
  · intro word hlen
    exact (hPhysWords word hlen).2
  · intro k hk w
    have hYrX (s : ℕ) (hs : s ≤ k) (a : Slots s) :
        (fun x => Y s a x) =ᵐ[phys.restrict Q] fun x => X s a x :=
      (hPhysWords (List.ofFn a) (by simpa only [List.length_ofFn] using hs.trans hk)).1
    have hNativeQ : (fun x => native k w x) =ᵐ[phys.restrict Q] fun x => T k w x := by
      have hVal : (fun x => native k w x) =ᵐ[phys.restrict Q]
          (reverse C Γ k w).eval (fun s a x => Y s a x) :=
        ae_restrict_of_ae (value_ae win (hr k w) Y)
      have hLocal := eval_agrees (hr k w) hYrX
      have hTQ := ae_restrict_of_ae (s := Q) (hRecover k hk w)
      exact hVal.trans (hLocal.trans hTQ)
    refine ⟨hNativeQ, ?_, ?_⟩
    · intro n
      have hApprox (s : ℕ) (hs : s ≤ k) (a : Slots s) :
          (fun x => Z n s a x) =ᵐ[phys] deltaWord (List.ofFn a) (v n) :=
        (hPhysWords (List.ofFn a) (by simpa only [List.length_ofFn] using hs.trans hk)).2.1 n
      have hSound : (reverse C Γ k w).eval (fun _ a => deltaWord (List.ofFn a) (v n)) =ᵐ[phys]
          covDerivative C Γ k (v n) w := by
        filter_upwards [hBallAE] with x hx
        exact reverse_smooth_value hU hC hΓ (v n) (hv n).1 k w x (hBU hx)
      exact (value_ae win (hr k w) (Z n)).trans
        ((eval_agrees (hr k w) hApprox).trans hSound)
    · apply value_tendsto win (hr k w)
      intro s hs a
      exact (hPhysWords (List.ofFn a) (by simpa only [List.length_ofFn] using hs.trans hk)).2.2

end KnotHolonomy.ProofExecution20261113.OriginalASDNativeEndWeakJetsHaveOneActualCovariantAxisApproximation
