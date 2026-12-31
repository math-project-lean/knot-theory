import KnotHolonomy.ProofExecution20261113.OriginalUnitBallNeumannHasItsActualReflectedTangentTower
import KnotHolonomy.ProofExecution20261113.OriginalNeumannPositiveHalfHasSmoothNormalRecoveryCoefficients
import KnotHolonomy.ProofExecution20261113.OriginalPositiveHalfWeakDirectionalJetHasFiniteSmoothProductRule

noncomputable section
open Filter Set MeasureTheory
open scoped _root_.Topology MeasureTheory ContDiff BigOperators InnerProductSpace ENNReal Matrix Pointwise
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 12000000

namespace KnotHolonomy.ProofExecution20261113.OriginalPositiveHalfFiniteMixedNormalTangentialTower

open scoped BigOperators

private def recordBoundary (stage : String) : IO Unit := do
  let out ← IO.getStderr
  out.putStrLn s!"B997:{stage}:NOT_PASS"
  out.flush

run_cmd recordBoundary "ACTUAL_THREE_PUBLISHED_MIXED_JET_PARENTS"

private abbrev X := S4StereographicMetric.E4
private abbrev b := S4StereographicMetric.basis
private abbrev n : Fin 4 := 3
private abbrev Dir := {i : Fin 4 // i ≠ n}
private abbrev B (r : ℝ) := Metric.ball (0 : X) r
private abbrev K (r : ℝ) := Metric.closedBall (0 : X) r
private abbrev height (x : X) := inner ℝ x (b (3 : Fin 4))
private abbrev P (r : ℝ) := B r ∩ {x : X | 0 < height x}
private abbrev μ (r : ℝ) := (volume : Measure X).restrict (P r)
private abbrev d (f : X → ℝ) (i : Fin 4) (x : X) := fderiv ℝ f x (b i)

private def WD (r : ℝ) (v w : X → ℝ) (i : Fin 4) : Prop :=
  ∀ φ : X → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ P r →
    (∫ x, w x * φ x ∂(μ r)) = -(∫ x, v x * d φ i x ∂(μ r))

private theorem P_open (r : ℝ) : IsOpen (P r) := Metric.isOpen_ball.inter
  (isOpen_lt continuous_const (continuous_id.inner continuous_const))

private theorem P_sub_K (r : ℝ) : P r ⊆ K r :=
  inter_subset_left.trans Metric.ball_subset_closedBall

private theorem smooth_product_memLp {r : ℝ} {c u : X → ℝ}
    (hc : ContinuousOn c (K r)) (hu : MemLp u 2 (μ r)) :
    MemLp (fun x => c x * u x) 2 (μ r) := by
  have hP := (P_open r).measurableSet
  have hMeas : AEStronglyMeasurable c (μ r) :=
    (hc.mono (P_sub_K r)).aestronglyMeasurable (μ := (volume : Measure X)) hP
  obtain ⟨C,hC⟩ := (isCompact_closedBall (0 : X) r).exists_bound_of_continuousOn hc
  apply (hu.const_mul C).mono (hMeas.mul hu.aestronglyMeasurable)
  filter_upwards [ae_restrict_mem hP] with x hx
  change ‖c x * u x‖ ≤ ‖C * u x‖
  simp only [norm_mul, Real.norm_eq_abs C]
  exact mul_le_mul_of_nonneg_right ((hC x (P_sub_K r hx)).trans (le_abs_self C)) (norm_nonneg _)

private theorem test_memLp {r : ℝ} {φ : X → ℝ} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    MemLp φ 2 (μ r) := (hφ.continuous.memLp_of_hasCompactSupport hc).mono_measure Measure.restrict_le_self

private theorem test_deriv_memLp {r : ℝ} {φ : X → ℝ} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (i : Fin 4) : MemLp (d φ i) 2 (μ r) :=
  test_memLp ((ContinuousLinearMap.apply ℝ ℝ (b i)).contDiff.comp (hφ.fderiv_right (by simp)))
    (hc.fderiv_apply ℝ (b i))

private theorem extend_smooth_coefficient {r R : ℝ} (hr : 0 < r) (hR : r < R)
    (c : X → ℝ) (hc : ContDiffOn ℝ ∞ c (B R)) :
    ∃ c₀ : X → ℝ, ContDiff ℝ ∞ c₀ ∧ HasCompactSupport c₀ ∧ (∀ x ∈ B r, c₀ =ᶠ[𝓝 x] c) := by
  let η : ContDiffBump (0 : X) := ⟨(r+R)/2,(r+3*R)/4,by linarith,by linarith⟩
  have hη := η.tsupport_eq
  have hSupp : tsupport (η : X → ℝ) ⊆ B R := by
    rw [hη]
    exact Metric.closedBall_subset_ball (by dsimp only [η]; linarith)
  let c₀ := fun x => η x * c x
  refine ⟨c₀,?_,η.hasCompactSupport.mul_right,?_⟩
  · apply contDiff_iff_contDiffAt.mpr
    intro x
    by_cases hx : x ∈ B R
    · exact η.contDiff.contDiffAt.mul (hc.contDiffAt (Metric.isOpen_ball.mem_nhds hx))
    · apply contDiffAt_const.congr_of_eventuallyEq
      filter_upwards [(isClosed_tsupport (η : X → ℝ)).isOpen_compl.mem_nhds
        (show x ∉ tsupport (η : X → ℝ) from fun h => hx (hSupp h))] with y hy
      change η y * c y = 0
      rw [image_eq_zero_of_notMem_tsupport hy,zero_mul]
  · intro x hx
    have hx' : x ∈ B η.rIn := Metric.ball_subset_ball (by dsimp only [η]; linarith) hx
    filter_upwards [Metric.isOpen_ball.mem_nhds hx'] with y hy
    change η y * c y = c y
    rw [η.one_of_mem_closedBall (Metric.ball_subset_closedBall hy),one_mul]


private theorem derivative_smooth {φ : X → ℝ} (hφ : ContDiff ℝ ∞ φ) (i : Fin 4) :
    ContDiff ℝ ∞ (d φ i) :=
  (ContinuousLinearMap.apply ℝ ℝ (b i)).contDiff.comp (hφ.fderiv_right (by simp))

private theorem restrict_test {r : ℝ} (g : X → ℝ) {φ : X → ℝ} (hs : tsupport φ ⊆ P r) :
    (∫ x, g x * φ x ∂(μ r)) = ∫ x, g x * φ x ∂(volume : Measure X) := by
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro x hx
  have hφ : φ x = 0 := by
    by_contra h
    exact hx (hs (subset_closure h))
  rw [hφ, mul_zero]

private theorem smooth_weak {r : ℝ} {f : X → ℝ} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    ∀ i : Fin 4, WD r f (d f i) i := by
  intro j φ hφ hφc hs
  have hds : tsupport (d φ j) ⊆ P r := (tsupport_fderiv_apply_subset ℝ (b j)).trans hs
  rw [restrict_test _ hs, restrict_test _ hds]
  have hfLp : MemLp f 2 (volume : Measure X) := hf.continuous.memLp_of_hasCompactSupport hc
  have hφLp : MemLp φ 2 (volume : Measure X) := hφ.continuous.memLp_of_hasCompactSupport hφc
  have hfD : MemLp (d f j) 2 (volume : Measure X) :=
    (derivative_smooth hf j).continuous.memLp_of_hasCompactSupport (hc.fderiv_apply ℝ (b j))
  have hφD : MemLp (d φ j) 2 (volume : Measure X) :=
    (derivative_smooth hφ j).continuous.memLp_of_hasCompactSupport (hφc.fderiv_apply ℝ (b j))
  have hi : (∫ x, f x * d φ j x ∂(volume : Measure X)) = -(∫ x, d f j x * φ x ∂(volume : Measure X)) :=
    integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
      (hfD.integrable_mul hφLp) (hfLp.integrable_mul hφD) (hfLp.integrable_mul hφLp)
      (fun x _ => hf.differentiable (by simp) x) (fun x _ => hφ.differentiable (by simp) x)
  rw [hi, neg_neg]

private theorem mixed {φ : X → ℝ} (hφ : ContDiff ℝ ∞ φ) (i j : Fin 4) (x : X) :
    d (d φ i) j x = d (d φ j) i x := by
  have hD : ContDiff ℝ ∞ (fderiv ℝ φ) := hφ.fderiv_right (by simp)
  have hEval (v w : X) :
      fderiv ℝ (fun y : X => fderiv ℝ φ y v) x w = fderiv ℝ (fderiv ℝ φ) x w v := by
    let ev := ContinuousLinearMap.apply ℝ ℝ v
    have he := ev.hasFDerivAt.comp x (hD.differentiable (by simp) x).hasFDerivAt
    exact congrArg (fun L : X →L[ℝ] ℝ => L w) he.fderiv
  have hS : IsSymmSndFDerivAt ℝ φ x := hφ.contDiffAt.isSymmSndFDerivAt (by simp)
  change fderiv ℝ (fun y => fderiv ℝ φ y (b i)) x (b j) =
    fderiv ℝ (fun y => fderiv ℝ φ y (b j)) x (b i)
  rw [hEval, hEval]
  exact hS.eq (b j) (b i)

private theorem integrate_test_sum {r : ℝ} {N : ℕ} {f : Fin N → X → ℝ} {φ : X → ℝ}
    (hf : ∀ j, MemLp (f j) 2 (μ r)) (hφ : MemLp φ 2 (μ r)) :
    (∫ x, (∑ j : Fin N, f j x) * φ x ∂(μ r)) =
      ∑ j : Fin N, ∫ x, f j x * φ x ∂(μ r) := by
  simp only [Finset.sum_mul]
  exact integral_finsetSum _ (fun j _ => (hf j).integrable_mul hφ)


private theorem WD.congr {r : ℝ} {f g f' g' : X → ℝ} {i : Fin 4}
    (h : WD r f g i) (hf : f =ᵐ[μ r] f') (hg : g =ᵐ[μ r] g') : WD r f' g' i := by
  intro φ hφ hc hSupp
  have hl : (∫ x, g x * φ x ∂(μ r)) = ∫ x, g' x * φ x ∂(μ r) :=
    integral_congr_ae (hg.mul (EventuallyEq.rfl : φ =ᵐ[μ r] φ))
  have hr : (∫ x, f x * d φ i x ∂(μ r)) = ∫ x, f' x * d φ i x ∂(μ r) :=
    integral_congr_ae (hf.mul (EventuallyEq.rfl : d φ i =ᵐ[μ r] d φ i))
  rw [← hl, ← hr]
  exact h φ hφ hc hSupp

private theorem smooth_on_derivative {R : ℝ} {f : X → ℝ}
    (hf : ContDiffOn ℝ ∞ f (B R)) (i : Fin 4) : ContDiffOn ℝ ∞ (d f i) (B R) :=
  (hf.fderiv_of_isOpen Metric.isOpen_ball (by simp)).clm_apply contDiffOn_const

private theorem pure_jet {r R : ℝ} (hr : 0 < r) (hR : r < R) {f : X → ℝ}
    (hf : ContDiffOn ℝ ∞ f (B R)) (i : Fin 4) :
    MemLp f 2 (μ r) ∧ MemLp (d f i) 2 (μ r) ∧ WD r f (d f i) i := by
  obtain ⟨g,hg,hc,hLocal⟩ := extend_smooth_coefficient hr hR f hf
  have hP : ∀ᵐ x ∂(μ r), x ∈ P r := ae_restrict_mem (P_open r).measurableSet
  have hF : g =ᵐ[μ r] f := hP.mono fun x hx => (hLocal x hx.1).eq_of_nhds
  have hD : d g i =ᵐ[μ r] d f i := hP.mono fun x hx =>
    congrArg (fun D : X →L[ℝ] ℝ => D (b i)) ((hLocal x hx.1).fderiv_eq (𝕜 := ℝ))
  exact ⟨(test_memLp hg hc).ae_eq hF, (test_deriv_memLp hg hc i).ae_eq hD,
    (smooth_weak hg hc i).congr hF hD⟩

private theorem commute_wd {r : ℝ} {f g f' g' : X → ℝ} {i j : Fin 4}
    (hn : WD r f g i) (ht : WD r f f' j) (hgt : WD r g g' j) : WD r f' g' i := by
  intro φ hφ hc hs
  have hds (k : Fin 4) := (tsupport_fderiv_apply_subset ℝ (b k)).trans hs
  rw [hgt φ hφ hc hs,
    hn (d φ j) (derivative_smooth hφ j) (hc.fderiv_apply ℝ (b j)) (hds j),
    ht (d φ i) (derivative_smooth hφ i) (hc.fderiv_apply ℝ (b i)) (hds i), neg_neg, neg_neg]
  apply integral_congr_ae
  exact Eventually.of_forall fun x => congrArg (f x * ·) (mixed hφ j i x)

private theorem sum_jet {r : ℝ} {N : ℕ} {u v : Fin N → X → ℝ} {i : Fin 4}
    (h : ∀ j, MemLp (u j) 2 (μ r) ∧ MemLp (v j) 2 (μ r) ∧ WD r (u j) (v j) i) :
    MemLp (fun x => ∑ j, u j x) 2 (μ r) ∧ MemLp (fun x => ∑ j, v j x) 2 (μ r) ∧
    WD r (fun x => ∑ j, u j x) (fun x => ∑ j, v j x) i := by
  refine ⟨memLp_finsetSum Finset.univ (fun j _ => (h j).1),
    memLp_finsetSum Finset.univ (fun j _ => (h j).2.1), ?_⟩
  intro φ hφ hc hs
  rw [integrate_test_sum (fun j => (h j).2.1) (test_memLp hφ hc),
    integrate_test_sum (fun j => (h j).1) (test_deriv_memLp hφ hc i)]
  calc
    _ = ∑ j : Fin N, -(∫ x, u j x * d φ i x ∂(μ r)) :=
      Finset.sum_congr rfl (fun j _ => (h j).2.2 φ hφ hc hs)
    _ = _ := Finset.sum_neg_distrib _

run_cmd recordBoundary "SAME_HALF_SMOOTH_TEST_AND_FINITE_EXPRESSION"

private abbrev Table := ℕ → List Dir → X → ℝ

-- Each factor records a smooth coefficient and a derivative of an already constructed row.
private inductive Expr
  | smooth (f : X → ℝ)
  | factor (c : X → ℝ) (k : ℕ) (w : List Dir)
  | sum (N : ℕ) (family : Fin N → Expr)

private def Expr.eval (Z : Table) : Expr → X → ℝ
  | .smooth f => f
  | .factor c k w => fun x => c x * Z k w x
  | .sum _ terms => fun x => ∑ j, (terms j).eval Z x

private def Expr.derive (i : Fin 4) (next : ℕ → List Dir → ℕ × List Dir) : Expr → Expr
  | .smooth f => .smooth (d f i)
  | .factor c k w =>
    .sum 2 (Fin.cases (.factor c (next k w).1 (next k w).2) (fun _ => .factor (d c i) k w))
  | .sum N terms => .sum N (fun j => (terms j).derive i next)

private def Expr.Good (R : ℝ) (A : ℕ → List Dir → Prop) : Expr → Prop
  | .smooth f => ContDiffOn ℝ ∞ f (B R)
  | .factor c k w => ContDiffOn ℝ ∞ c (B R) ∧ A k w
  | .sum _ terms => ∀ j, (terms j).Good R A

private theorem Expr.derive_good {e : Expr} {R : ℝ} {A A' : ℕ → List Dir → Prop}
    (he : e.Good R A) (i : Fin 4) (next : ℕ → List Dir → ℕ × List Dir)
    (hKeep : ∀ k w, A k w → A' k w)
    (hNext : ∀ k w, A k w → A' (next k w).1 (next k w).2) :
    (e.derive i next).Good R A' := by
  induction e with
  | smooth f => exact smooth_on_derivative he i
  | factor c k w =>
    change ContDiffOn ℝ ∞ c (B R) ∧ A k w at he
    change ∀ j : Fin 2, (Fin.cases _ _ j : Expr).Good R A'
    intro j
    refine Fin.cases ?_ (fun j => ?_) j
    · exact ⟨he.1,hNext k w he.2⟩
    · exact ⟨smooth_on_derivative he.1 i,hKeep k w he.2⟩
  | sum N terms ih =>
    exact fun j => ih j (he j)

private theorem Expr.eval_congr {e : Expr} {R : ℝ} {A : ℕ → List Dir → Prop} {Z Z' : Table}
    (he : e.Good R A) (h : ∀ k w, A k w → Z k w = Z' k w) :
    e.eval Z = e.eval Z' := by
  induction e with
  | smooth f => rfl
  | factor c k w =>
    change (fun x => c x * Z k w x) = fun x => c x * Z' k w x
    rw [h k w he.2]
  | sum N terms ih =>
    funext x
    exact Finset.sum_congr rfl fun j _ => congrFun (ih j (he j)) x

private theorem Expr.eval_mem {e : Expr} {r R : ℝ} {A : ℕ → List Dir → Prop} {Z : Table}
    (hr : 0 < r) (hR : r < R) (he : e.Good R A)
    (h : ∀ k w, A k w → MemLp (Z k w) 2 (μ r)) :
    MemLp (e.eval Z) 2 (μ r) := by
  induction e with
  | smooth f => exact (pure_jet hr hR he n).1
  | factor c k w =>
    exact smooth_product_memLp (he.1.continuousOn.mono (Metric.closedBall_subset_ball hR))
      (h k w he.2)
  | sum N terms ih =>
    exact memLp_finsetSum Finset.univ (fun j _ => ih j (he j))

private theorem Expr.eval_derive {e : Expr} {r R : ℝ} {A : ℕ → List Dir → Prop} {Z : Table}
    (hr : 0 < r) (hR : r < R) (he : e.Good R A) (i : Fin 4)
    (next : ℕ → List Dir → ℕ × List Dir)
    (h : ∀ k w, A k w →
      MemLp (Z k w) 2 (μ r) ∧ MemLp (Z (next k w).1 (next k w).2) 2 (μ r) ∧
      WD r (Z k w) (Z (next k w).1 (next k w).2) i) :
    MemLp (e.eval Z) 2 (μ r) ∧ MemLp ((e.derive i next).eval Z) 2 (μ r) ∧
      WD r (e.eval Z) ((e.derive i next).eval Z) i := by
  induction e with
  | smooth f => exact pure_jet hr hR he i
  | factor c k w =>
    have hc : ContDiffOn ℝ ∞ c (B R) := he.1
    have hTag := h k w he.2
    have hProd :=
      OriginalPositiveHalfWeakDirectionalJetHasFiniteSmoothProductRule.same_positive_half_jets_obey_the_exact_finite_smooth_product_rule
        r R hr hR 1 (fun _ => c) (fun _ => Z k w)
        (fun _ => Z (next k w).1 (next k w).2) i (fun _ => hc) (fun _ => hTag)
    have hValue : (Expr.factor c k w).eval Z = fun x => c x * Z k w x := rfl
    have hDerivative : ((Expr.factor c k w).derive i next).eval Z =
        fun x => c x * Z (next k w).1 (next k w).2 x + d c i x * Z k w x := by
      funext x
      simp only [Expr.derive, Expr.eval, Fin.sum_univ_two]
      rfl
    rw [hValue, hDerivative]
    simpa only [Fin.sum_univ_one, WD] using hProd
  | sum N terms ih =>
    exact sum_jet (fun j => ih j (he j))

private def Expr.plus (e f : Expr) : Expr :=
  .sum 2 (Fin.cases e (fun _ => f))

private theorem Expr.plus_good {e f : Expr} {R : ℝ} {A : ℕ → List Dir → Prop}
    (he : e.Good R A) (hf : f.Good R A) : (e.plus f).Good R A := by
  intro j
  exact Fin.cases he (fun _ => hf) j

private theorem Expr.plus_eval (e f : Expr) (Z : Table) (x : X) :
    (e.plus f).eval Z x = e.eval Z x + f.eval Z x := by
  simp only [Expr.plus, Expr.eval, Fin.sum_univ_two]
  rfl

private noncomputable def Expr.sumDirs (f : Dir → Expr) : Expr :=
  .sum (Fintype.card Dir) (f ∘ (Fintype.equivFin Dir).symm)

private theorem Expr.sumDirs_good {f : Dir → Expr} {R : ℝ} {A : ℕ → List Dir → Prop}
    (hf : ∀ j, (f j).Good R A) : (Expr.sumDirs f).Good R A :=
  fun j => hf ((Fintype.equivFin Dir).symm j)

private theorem Expr.sumDirs_eval (f : Dir → Expr) (Z : Table) (x : X) :
    (Expr.sumDirs f).eval Z x = ∑ j : Dir, (f j).eval Z x :=
  (Fintype.equivFin Dir).symm.sum_comp fun j => (f j).eval Z x

private def allowed (row bound k : ℕ) (w : List Dir) : Prop :=
  k < row ∧ k + w.length ≤ bound

private def tangentExpr (e : Expr) (w : List Dir) : Expr :=
  w.foldl (fun f ℓ => f.derive ℓ.val (fun k v => (k,v ++ [ℓ]))) e

private theorem tangentExpr_append (e : Expr) (w : List Dir) (ℓ : Dir) :
    tangentExpr e (w ++ [ℓ]) =
      (tangentExpr e w).derive ℓ.val (fun k v => (k,v ++ [ℓ])) := by
  simp only [tangentExpr, List.foldl_append, List.foldl_cons, List.foldl_nil]

private theorem tangentExpr_good {R : ℝ} {j m : ℕ} {e : Expr}
    (he : e.Good R (allowed j m)) (w : List Dir) :
    (tangentExpr e w).Good R (allowed j (m+w.length)) := by
  induction w using List.reverseRecOn with
  | nil => simpa only [tangentExpr, List.foldl_nil, List.length_nil, Nat.add_zero] using he
  | append_singleton w ℓ ih =>
    rw [tangentExpr_append]
    refine Expr.derive_good ih ℓ.val (fun k v => (k,v ++ [ℓ])) ?_ ?_
    · intro k v hk
      exact ⟨hk.1, by simp only [List.length_append, List.length_singleton]; have := hk.2; omega⟩
    · intro k v hk
      exact ⟨hk.1, by simp only [List.length_append, List.length_singleton]; have := hk.2; omega⟩

private structure Stage (r R : ℝ) (L j : ℕ) (z₀ z₁ z₂ : List Dir → X → ℝ) where
  Z : Table
  expr : Expr
  base : ∀ w, Z 0 w = z₀ w ∧ Z 1 w = z₁ w ∧ Z 2 w = z₂ w
  row : ∀ k, k ≤ j → ∀ w, k+w.length ≤ L → MemLp (Z k w) 2 (μ r)
  normal : ∀ k, k < j → ∀ w, k+w.length < L → WD r (Z k w) (Z (k+1) w) n
  tangent : ∀ k, k ≤ j → ∀ w, k+w.length < L →
    ∀ ℓ : Dir, WD r (Z k w) (Z k (w ++ [ℓ])) ℓ.val
  good : expr.Good R (allowed j j)
  read : Z j [] =ᵐ[μ r] expr.eval Z

private def initialTable (z₀ z₁ z₂ : List Dir → X → ℝ) : Table
  | 0 => z₀
  | 1 => z₁
  | 2 => z₂
  | _ + 3 => 0

private noncomputable def initialExpr (F cN : X → ℝ) (cG cH : Dir → Dir → X → ℝ) : Expr :=
  ((Expr.smooth F).plus (.factor cN 1 [])).plus
    (Expr.sumDirs fun i =>
      Expr.sumDirs fun j => (Expr.factor (cG i j) 0 [j]).plus (.factor (cH i j) 0 [j,i]))

private theorem initialStage {r R : ℝ} {L : ℕ}
    (F cN : X → ℝ) (cG cH : Dir → Dir → X → ℝ)
    (hF : ContDiffOn ℝ ∞ F (B R)) (hN : ContDiffOn ℝ ∞ cN (B R))
    (hG : ∀ i j, ContDiffOn ℝ ∞ (cG i j) (B R))
    (hH : ∀ i j, ContDiffOn ℝ ∞ (cH i j) (B R))
    (z₀ z₁ z₂ : List Dir → X → ℝ)
    (hRows : ∀ w, w.length ≤ L →
      MemLp (z₀ w) 2 (μ r) ∧ MemLp (z₁ w) 2 (μ r) ∧ MemLp (z₂ w) 2 (μ r) ∧
      WD r (z₀ w) (z₁ w) n ∧ WD r (z₁ w) (z₂ w) n)
    (hWords : ∀ w, w.length < L → ∀ ℓ : Dir,
      WD r (z₀ w) (z₀ (w ++ [ℓ])) ℓ.val ∧ WD r (z₁ w) (z₁ (w ++ [ℓ])) ℓ.val ∧
      WD r (z₂ w) (z₂ (w ++ [ℓ])) ℓ.val)
    (hRead : z₂ [] =ᵐ[μ r] fun x => F x + cN x * z₁ [] x +
      ∑ i : Dir, ∑ j : Dir, (cG i j x * z₀ [j] x + cH i j x * z₀ [j,i] x)) :
    Nonempty (Stage r R L 2 z₀ z₁ z₂) := by
  refine ⟨⟨initialTable z₀ z₁ z₂, initialExpr F cN cG cH, fun _ => ⟨rfl,rfl,rfl⟩,
    ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro k hk w hw
    have h := hRows w (by omega)
    interval_cases k
    · exact h.1
    · exact h.2.1
    · exact h.2.2.1
  · intro k hk w hw
    have h := hRows w (by omega)
    interval_cases k
    · exact h.2.2.2.1
    · exact h.2.2.2.2
  · intro k hk w hw ℓ
    have h := hWords w (by omega) ℓ
    interval_cases k
    · exact h.1
    · exact h.2.1
    · exact h.2.2
  · unfold initialExpr
    apply Expr.plus_good
    · apply Expr.plus_good
      · exact hF
      · exact ⟨hN, by simp [allowed]⟩
    · apply Expr.sumDirs_good
      intro i
      apply Expr.sumDirs_good
      intro j
      apply Expr.plus_good
      · exact ⟨hG i j, by simp [allowed]⟩
      · exact ⟨hH i j, by simp [allowed]⟩
  · have hValues : (initialExpr F cN cG cH).eval (initialTable z₀ z₁ z₂) =
        fun x => F x + cN x * z₁ [] x +
          ∑ i : Dir, ∑ j : Dir, (cG i j x * z₀ [j] x + cH i j x * z₀ [j,i] x) := by
      funext x
      simp only [initialExpr, Expr.plus_eval, Expr.sumDirs_eval, Expr.eval, initialTable]
    rw [hValues]
    exact hRead

private theorem Stage.advance {r R : ℝ} {L j : ℕ} {z₀ z₁ z₂ : List Dir → X → ℝ}
    (S : Stage r R L j z₀ z₁ z₂) (hr : 0 < r) (hR : r < R) (hj : 2 ≤ j) (hL : j < L) :
    Nonempty (Stage r R L (j+1) z₀ z₁ z₂) := by
  -- Differentiate the top empty-word formula in the normal direction, then differentiate
  -- that expression along each tangential word using only the old rows.
  let expr := S.expr.derive n (fun k w => (k+1,w))
  let nextRow (w : List Dir) := (tangentExpr expr w).eval S.Z
  let Z' (k : ℕ) := if k = j+1 then nextRow else S.Z k
  have hExpr : expr.Good R (allowed (j+1) (j+1)) := by
    refine Expr.derive_good S.good n (fun k w => (k+1,w)) ?_ ?_
    · intro k w h
      exact ⟨by have := h.1; omega, by have := h.2; omega⟩
    · intro k w h
      change allowed (j+1) (j+1) (k+1) w
      exact ⟨by have := h.1; omega, by have := h.2; omega⟩
  have hMem (w : List Dir) (hw : j+1+w.length ≤ L) : MemLp (nextRow w) 2 (μ r) := by
    apply Expr.eval_mem hr hR (tangentExpr_good hExpr w)
    intro k v h
    exact S.row k (by have := h.1; omega) v (h.2.trans hw)
  have hTang (w : List Dir) (hw : j+1+w.length < L) (ℓ : Dir) :
      WD r (nextRow w) (nextRow (w ++ [ℓ])) ℓ.val := by
    change WD r ((tangentExpr expr w).eval S.Z) ((tangentExpr expr (w ++ [ℓ])).eval S.Z) ℓ.val
    rw [tangentExpr_append]
    apply (Expr.eval_derive hr hR (tangentExpr_good hExpr w) ℓ.val (fun k v => (k,v ++ [ℓ])) ?_).2.2
    intro k v h
    have hk : k ≤ j := by have := h.1; omega
    have hv : k+v.length < L := lt_of_le_of_lt h.2 hw
    exact ⟨S.row k hk v hv.le,
      S.row k hk (v ++ [ℓ]) (by simp only [List.length_append, List.length_singleton]; omega),
      S.tangent k hk v hv ℓ⟩
  have hNormalEmpty : WD r (S.Z j []) (nextRow []) n := by
    have hOldJet (k : ℕ) (v : List Dir) (h : allowed j j k v) :
        MemLp (S.Z k v) 2 (μ r) ∧ MemLp (S.Z (k+1) v) 2 (μ r) ∧
          WD r (S.Z k v) (S.Z (k+1) v) n := by
      have hk := h.1
      have hv := h.2
      exact ⟨S.row k hk.le v (by omega), S.row (k+1) (by omega) v (by omega),
        S.normal k hk v (by omega)⟩
    have hw : WD r (S.expr.eval S.Z) (nextRow []) n :=
      (Expr.eval_derive (Z := S.Z) hr hR S.good n (fun k w => (k+1,w)) hOldJet).2.2
    exact hw.congr S.read.symm EventuallyEq.rfl
  -- The other normal edges follow from the two tangential edges and the preceding normal edge.
  have hNormal (w : List Dir) (hw : j+w.length < L) :
      WD r (S.Z j w) (nextRow w) n := by
    revert hw
    induction w using List.reverseRecOn with
    | nil => exact fun _ => hNormalEmpty
    | append_singleton w ℓ ih =>
      intro hw
      simp only [List.length_append, List.length_singleton] at hw
      have hSmall : j+w.length < L := by omega
      exact commute_wd (ih hSmall) (S.tangent j le_rfl w hSmall ℓ)
        (hTang w (by omega) ℓ)
  have hOld (k : ℕ) (hk : k ≤ j) : Z' k = S.Z k := by
    simp only [Z', ite_eq_right (show k ≠ j+1 by omega)]
  have hNew : Z' (j+1) = nextRow := by simp only [Z', ite_eq_left rfl]
  refine ⟨⟨Z',expr,?_,?_,?_,?_,hExpr,?_⟩⟩
  · intro w
    rw [hOld 0 (by omega), hOld 1 (by omega), hOld 2 hj]
    exact S.base w
  · intro k hk w hw
    by_cases h : k = j+1
    · subst k
      rw [hNew]
      exact hMem w hw
    · have hk' : k ≤ j := by omega
      rw [hOld k hk']
      exact S.row k hk' w hw
  · intro k hk w hw
    by_cases h : k = j
    · subst k
      rw [hOld j le_rfl, hNew]
      exact hNormal w hw
    · have hk' : k < j := by omega
      rw [hOld k hk'.le, hOld (k+1) (by omega)]
      exact S.normal k hk' w hw
  · intro k hk w hw ℓ
    by_cases h : k = j+1
    · subst k
      rw [hNew]
      exact hTang w hw ℓ
    · have hk' : k ≤ j := by omega
      rw [hOld k hk']
      exact S.tangent k hk' w hw ℓ
  · rw [hNew, Expr.eval_congr (Z := Z') (Z' := S.Z) hExpr (fun k w h => congrFun (hOld k (by have := h.1; omega)) w)]
    exact EventuallyEq.rfl

private theorem finite_tower {r R : ℝ} (hr : 0 < r) (hR : r < R) (N : ℕ)
    (F cN : X → ℝ) (cG cH : Dir → Dir → X → ℝ)
    (hF : ContDiffOn ℝ ∞ F (B R)) (hN : ContDiffOn ℝ ∞ cN (B R))
    (hG : ∀ i j, ContDiffOn ℝ ∞ (cG i j) (B R))
    (hH : ∀ i j, ContDiffOn ℝ ∞ (cH i j) (B R))
    (z₀ z₁ z₂ : List Dir → X → ℝ)
    (hRows : ∀ w, w.length ≤ N+2 →
      MemLp (z₀ w) 2 (μ r) ∧ MemLp (z₁ w) 2 (μ r) ∧ MemLp (z₂ w) 2 (μ r) ∧
      WD r (z₀ w) (z₁ w) n ∧ WD r (z₁ w) (z₂ w) n)
    (hWords : ∀ w, w.length < N+2 → ∀ ℓ : Dir,
      WD r (z₀ w) (z₀ (w ++ [ℓ])) ℓ.val ∧ WD r (z₁ w) (z₁ (w ++ [ℓ])) ℓ.val ∧
      WD r (z₂ w) (z₂ (w ++ [ℓ])) ℓ.val)
    (hRead : z₂ [] =ᵐ[μ r] fun x => F x + cN x * z₁ [] x +
      ∑ i : Dir, ∑ j : Dir, (cG i j x * z₀ [j] x + cH i j x * z₀ [j,i] x)) :
    ∃ Z : Table, (∀ w, Z 0 w = z₀ w ∧ Z 1 w = z₁ w ∧ Z 2 w = z₂ w) ∧
      (∀ k w, k+w.length ≤ N → MemLp (Z k w) 2 (μ r)) ∧
      ∀ k w, k+w.length < N → WD r (Z k w) (Z (k+1) w) n ∧
        ∀ ℓ : Dir, WD r (Z k w) (Z k (w ++ [ℓ])) ℓ.val := by
  have hBuild (j : ℕ) (hj : j ≤ N) : Nonempty (Stage r R (N+2) (j+2) z₀ z₁ z₂) := by
    induction j with
    | zero => exact initialStage F cN cG cH hF hN hG hH z₀ z₁ z₂ hRows hWords hRead
    | succ j ih =>
      obtain ⟨S⟩ := ih (by omega)
      exact S.advance hr hR (by omega) (by omega)
  obtain ⟨S⟩ := hBuild N le_rfl
  exact ⟨S.Z, S.base, fun k w hw => S.row k (by omega) w (by omega),
    fun k w hw => ⟨S.normal k (by omega) w (by omega),
      S.tangent k (by omega) w (by omega)⟩⟩

theorem exists_exact_mixed_weak_jet_tower_on_the_same_positive_half :
let E4 := S4StereographicMetric.E4;
  let b := S4StereographicMetric.basis;
  let n : Fin 4 := 3;
  let Dir := {i : Fin 4 // i ≠ n};
  let t := fun x : E4 => inner ℝ x (b n);
  let D := fun (v : E4 → ℝ) (i : Fin 4) (x : E4) => fderiv ℝ v x (b i);
  ∀ (r R : ℝ), 0 < r → r < R →
    let ball := Metric.ball (0 : E4) R;
    let P := Metric.ball (0 : E4) r ∩ {x : E4 | 0 < t x};
    let μ := (volume : Measure E4).restrict P;
    let WD := fun (v w : E4 → ℝ) (i : Fin 4) =>
      ∀ φ : E4 → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ P →
        (∫ x : E4, w x * φ x ∂μ) = -(∫ x : E4, v x * D φ i x ∂μ);
    ∀ (N : ℕ) (F cN : E4 → ℝ) (cG cH : Dir → Dir → E4 → ℝ),
      ContDiffOn ℝ ∞ F ball → ContDiffOn ℝ ∞ cN ball →
      (∀ i j, ContDiffOn ℝ ∞ (cG i j) ball ∧ ContDiffOn ℝ ∞ (cH i j) ball) →
      ∀ (z₀ z₁ z₂ : List Dir → E4 → ℝ),
        (∀ w, w.length ≤ N+2 →
          MemLp (z₀ w) 2 μ ∧ MemLp (z₁ w) 2 μ ∧ MemLp (z₂ w) 2 μ ∧
          WD (z₀ w) (z₁ w) n ∧ WD (z₁ w) (z₂ w) n) →
        (∀ w, w.length < N+2 → ∀ ℓ : Dir,
          WD (z₀ w) (z₀ (w ++ [ℓ])) ℓ.val ∧ WD (z₁ w) (z₁ (w ++ [ℓ])) ℓ.val ∧
          WD (z₂ w) (z₂ (w ++ [ℓ])) ℓ.val) →
        z₂ [] =ᵐ[μ] (fun x => F x + cN x * z₁ [] x +
          ∑ i : Dir, ∑ j : Dir, (cG i j x * z₀ [j] x + cH i j x * z₀ [j,i] x)) →
        ∃ Z : ℕ → List Dir → E4 → ℝ,
          (∀ w, Z 0 w = z₀ w ∧ Z 1 w = z₁ w ∧ Z 2 w = z₂ w) ∧
          (∀ (j : ℕ) (w : List Dir), j+w.length ≤ N → MemLp (Z j w) 2 μ) ∧
          ∀ (j : ℕ) (w : List Dir), j+w.length < N →
            WD (Z j w) (Z (j+1) w) n ∧
            ∀ ℓ : Dir, WD (Z j w) (Z j (w ++ [ℓ])) ℓ.val := by
  intro E4 b₀ n₀ Dir₀ t D r R hr hR ball P₀ μ₀ WD₀ N F cN cG cH hF hN hCoeffs
    z₀ z₁ z₂ hRows hWords hRead
  exact finite_tower hr hR N F cN cG cH hF hN
    (fun i j => (hCoeffs i j).1) (fun i j => (hCoeffs i j).2)
    z₀ z₁ z₂ hRows hWords hRead

run_cmd recordBoundary "SAME_TRIANGULAR_MIXED_TOWER"

end KnotHolonomy.ProofExecution20261113.OriginalPositiveHalfFiniteMixedNormalTangentialTower
