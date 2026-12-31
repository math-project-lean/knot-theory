import KnotHolonomy.ProofExecution20261113.OriginalNeumannSolutionHasAllGlobalCartesianWeakJets
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving

noncomputable section
open Filter Set MeasureTheory
open scoped _root_.Topology MeasureTheory ContDiff BigOperators ENNReal NNReal InnerProductSpace Matrix
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 12000000

namespace KnotHolonomy.ProofExecution20261113.OriginalBallLocalWeakJetsHaveExactSmoothConvolutionApproximants

open scoped BigOperators

private def recordBoundary (stage : String) : IO Unit := do
  let out ← IO.getStderr
  out.putStrLn s!"B1018:{stage}:NOT_PASS"
  out.flush

run_cmd recordBoundary "ACTUAL_ORIGINAL_JET_AND_TWO_FIXED_MATHLIB_PARENTS"

open scoped Convolution

private abbrev X := S4StereographicMetric.E4
private abbrev b := S4StereographicMetric.basis
private abbrev m : Measure X := volume
private abbrev B := Metric.ball (0 : X) 1
private abbrev C := Metric.closedBall (0 : X) 1
private abbrev μ := m.restrict B
private abbrev O (R : ℝ) := Metric.ball (0 : X) R
private abbrev LocalLp (R : ℝ) := Lp ℝ 2 (m.restrict (O R))
private abbrev LpB := Lp ℝ 2 μ
private abbrev WholeLp := Lp ℝ 2 m
private abbrev Word := List (Fin 4)
private abbrev d (f : X → ℝ) (j : Fin 4) (x : X) := fderiv ℝ f x (b j)
private abbrev word (f : X → ℝ) (w : Word) := w.foldl d f

local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

private abbrev Weak (Q : Set X) (u : X → ℝ) (g : Fin 4 → X → ℝ) : Prop :=
  ∀ φ : X → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Q →
    ∀ j : Fin 4, (∫ x, g j x * φ x ∂(m.restrict Q)) = -(∫ x, u x * d φ j x ∂(m.restrict Q))

private abbrev extend (R : ℝ) (v : LocalLp R) : X → ℝ :=
  (O R).indicator (fun x => v x)

private theorem extend_mem (R : ℝ) (v : LocalLp R) : MemLp (extend R v) 2 m :=
  (memLp_indicator_iff_restrict Metric.isOpen_ball.measurableSet).2 (Lp.memLp v)

private theorem extend_compact (R : ℝ) (v : LocalLp R) : HasCompactSupport (extend R v) := by
  apply (isCompact_closedBall (0 : X) R).closure_of_subset
  intro x hx
  apply Metric.ball_subset_closedBall
  by_contra hn
  exact hx (Set.indicator_of_notMem hn _)

private abbrev bumpKernel (β : ContDiffBump (0 : X)) := β.normed m
private theorem bump_smooth (β : ContDiffBump (0 : X)) : ContDiff ℝ ∞ (bumpKernel β) :=
  β.contDiff_normed

private abbrev mult := ContinuousLinearMap.mul ℝ ℝ
private abbrev mollify (β : ContDiffBump (0 : X)) (v : X → ℝ) : X → ℝ :=
  v ⋆[mult,m] bumpKernel β

private theorem mollify_eq (β : ContDiffBump (0 : X)) (v : X → ℝ) (x : X) :
    mollify β v x = ∫ y, v y * bumpKernel β (x-y) ∂m := rfl

private theorem mollify_smooth (β : ContDiffBump (0 : X)) {v : X → ℝ} (hv : MemLp v 2 m) :
    ContDiff ℝ ∞ (mollify β v) :=
  β.hasCompactSupport_normed.contDiff_convolution_right mult
    (hv.locallyIntegrable (by norm_num)) β.contDiff_normed

private theorem mollify_compact (β : ContDiffBump (0 : X)) {v : X → ℝ} (hv : HasCompactSupport v) :
    HasCompactSupport (mollify β v) := hv.convolution mult β.hasCompactSupport_normed

private theorem mollify_deriv (β : ContDiffBump (0 : X)) {v : X → ℝ} (hv : MemLp v 2 m)
    (x : X) (j : Fin 4) : d (mollify β v) j x = ∫ y, v y * d (bumpKernel β) j (x-y) ∂m := by
  have hκ : ContDiff ℝ ∞ (bumpKernel β) := β.contDiff_normed
  have hComp : HasCompactSupport (bumpKernel β) := β.hasCompactSupport_normed
  have hLoc := hv.locallyIntegrable (by norm_num : 1 ≤ (2 : ℝ≥0∞))
  have hD := (hComp.hasFDerivAt_convolution_right mult hLoc (hκ.of_le (by simp)) x).fderiv
  let F (y : X) := mult.precompR X (v y) (fderiv ℝ (bumpKernel β) (x-y))
  have hInt : Integrable F m :=
    (hComp.fderiv ℝ).convolutionExists_right (mult.precompR X) hLoc (hκ.continuous_fderiv (by simp)) x
  change fderiv ℝ (mollify β v) x (b j) = _
  rw [hD,convolution_def]
  exact ((ContinuousLinearMap.apply ℝ ℝ (b j)).integral_comp_comm hInt).symm

private theorem test_compact (β : ContDiffBump (0 : X)) (x : X) :
    HasCompactSupport (fun y => bumpKernel β (x-y)) :=
  β.hasCompactSupport_normed.comp_homeomorph (Homeomorph.subLeft x)

private theorem test_support (β : ContDiffBump (0 : X)) {R : ℝ} {x : X}
    (hx : x ∈ O (R-β.rOut)) : tsupport (fun y => bumpKernel β (x-y)) ⊆ O R := by
  have hS : tsupport (fun y => bumpKernel β (x-y)) ⊆ Metric.closedBall x β.rOut := by
    apply closure_minimal _ Metric.isClosed_closedBall
    intro y hy
    have h := (β.tsupport_normed_eq (μ := m)).subset
      (subset_closure (show x-y ∈ Function.support (bumpKernel β) from hy))
    have hNorm : ‖x-y‖ ≤ β.rOut := by
      simpa only [Metric.mem_closedBall,dist_zero_right] using h
    exact Metric.mem_closedBall.mpr (by rwa [dist_eq_norm,norm_sub_rev])
  intro y hy
  have hdist := Metric.mem_closedBall.mp (hS hy)
  have hx' := Metric.mem_ball.mp hx
  exact Metric.mem_ball.mpr ((dist_triangle y x 0).trans_lt (by linarith))

private theorem test_smooth (β : ContDiffBump (0 : X)) (x : X) :
    ContDiff ℝ ∞ (fun y => bumpKernel β (x-y)) :=
  β.contDiff_normed.comp (contDiff_const.sub contDiff_id)

private theorem test_deriv (β : ContDiffBump (0 : X)) (x y : X) (j : Fin 4) :
    d (fun z => bumpKernel β (x-z)) j y = -d (bumpKernel β) j (x-y) := by
  have hSub : HasFDerivAt (fun z : X => x-z) (-(ContinuousLinearMap.id ℝ X)) y := by
    exact (hasFDerivAt_id y).const_sub x
  have hf : DifferentiableAt ℝ (bumpKernel β) (x-y) :=
    (bump_smooth β).differentiable (by simp) (x-y)
  have hDF : HasFDerivAt (fun z : X => bumpKernel β (x-z))
      ((fderiv ℝ (bumpKernel β) (x-y)).comp (-(ContinuousLinearMap.id ℝ X))) y :=
    hf.hasFDerivAt.comp y hSub
  change fderiv ℝ (fun z => bumpKernel β (x-z)) y (b j) = _
  rw [hDF.fderiv]
  simp only [ContinuousLinearMap.comp_apply,neg_apply,ContinuousLinearMap.id_apply,map_neg,d]

private theorem integral_extend (R : ℝ) (v : LocalLp R) (g : X → ℝ) :
    (∫ y, extend R v y * g y ∂m) = ∫ y, v y * g y ∂(m.restrict (O R)) := by
  rw [← integral_indicator Metric.isOpen_ball.measurableSet]
  apply integral_congr_ae
  exact Eventually.of_forall fun y => by
    by_cases h : y ∈ O R
    · simp [extend,h]
    · simp [extend,h]

private theorem mollify_weak_jet {R : ℝ} (β : ContDiffBump (0 : X)) (u : LocalLp R)
    (g : Fin 4 → LocalLp R) (hw : Weak (O R) u (fun i x => g i x))
    {x : X} (hx : x ∈ O (R-β.rOut)) (j : Fin 4) :
    d (mollify β (extend R u)) j x = mollify β (extend R (g j)) x := by
  let ψ : X → ℝ := fun y => bumpKernel β (x-y)
  have hW := hw ψ (test_smooth β x) (test_compact β x) (test_support β hx) j
  have hNeg : (∫ y, u y * d ψ j y ∂(m.restrict (O R))) =
      -(∫ y, u y * d (bumpKernel β) j (x-y) ∂(m.restrict (O R))) := by
    rw [← integral_neg]
    apply integral_congr_ae
    exact Eventually.of_forall fun y => by
      change u y * d (fun z => bumpKernel β (x-z)) j y = -(u y * d (bumpKernel β) j (x-y))
      rw [test_deriv,mul_neg]
  rw [hNeg,neg_neg] at hW
  rw [mollify_deriv β (extend_mem R u),mollify_eq]
  exact (integral_extend R u _).trans (hW.symm.trans (integral_extend R (g j) ψ).symm)

private theorem mollified_words {R : ℝ} {N : ℕ} (β : ContDiffBump (0 : X)) (Z : Word → LocalLp R)
    (hw : ∀ w, w.length ≤ N → Weak (O R) (Z w) (fun j x => Z (w ++ [j]) x)) :
    ∀ w, w.length ≤ N+1 →
      EqOn (word (mollify β (extend R (Z []))) w) (mollify β (extend R (Z w))) (O (R-β.rOut)) := by
  intro w
  induction w using List.reverseRecOn with
  | nil => exact fun _ _ _ => rfl
  | append_singleton w j ih =>
    intro hLen x hx
    have hOld : w.length ≤ N := by
      simp only [List.length_append,List.length_singleton] at hLen
      omega
    have hg : word (mollify β (extend R (Z []))) w =ᶠ[𝓝 x] mollify β (extend R (Z w)) := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hx] with y hy
      exact ih (by omega) hy
    have he := congrArg (fun F : X →L[ℝ] ℝ => F (b j)) (hg.fderiv_eq (𝕜 := ℝ))
    change List.foldl d (mollify β (extend R (Z []))) (w ++ [j]) x = _
    simp only [List.foldl_append,List.foldl_cons,List.foldl_nil]
    exact he.trans (mollify_weak_jet β (Z w) (fun i => Z (w ++ [i])) (hw w hOld) hx j)

run_cmd recordBoundary "SAME_LOCAL_WEAK_JETS_AND_EXACT_KERNEL_DERIVATIVES"

private theorem translation_preserves (z : X) :
    MeasurePreserving (fun x : X => x + -z) m m := measurePreserving_add_right m (-z)

private def translation (z : X) : WholeLp →ₗᵢ[ℝ] WholeLp :=
  Lp.compMeasurePreservingₗᵢ ℝ (fun x : X => x + -z) (translation_preserves z)

private def translationFamily : ContinuousMap X (ContinuousMap X X) :=
  (ContinuousMap.mk (fun zx : X × X => zx.2 + -zx.1) (continuous_snd.add continuous_fst.neg)).curry

private theorem translation_ae (z : X) (u : WholeLp) :
    (fun x => translation z u x) =ᵐ[m] fun x => u (x-z) := by
  change (fun x : X => (Lp.compMeasurePreserving (fun y : X => y + -z)
    (translation_preserves z) u) x) =ᵐ[m] fun x : X => u (x-z)
  simpa only [Function.comp_def,sub_eq_add_neg] using
    Lp.coeFn_compMeasurePreserving u (translation_preserves z)

private theorem translation_continuous (u : WholeLp) : Continuous (fun z : X => translation z u) :=
  continuous_const.compMeasurePreservingLp translationFamily.continuous
    translation_preserves (by norm_num)

private theorem translation_zero (u : WholeLp) : translation 0 u = u := by
  apply Lp.ext
  simpa only [sub_zero] using translation_ae 0 u

private theorem mollify_average (β : ContDiffBump (0 : X)) (u : X → ℝ) (x : X) :
    mollify β u x = ∫ z, bumpKernel β z • u (x-z) ∂m := by
  change (u ⋆[ContinuousLinearMap.mul ℝ ℝ,m] bumpKernel β) x = _
  rw [convolution_mul_swap]
  apply integral_congr_ae
  exact Eventually.of_forall fun z => mul_comm _ _


private theorem integrable_weighted_inner (k : X → ℝ) (hk : Continuous k)
    (hkInt : Integrable k m) (u : X → ℝ) (hu : MemLp u 2 m)
    (v : WholeLp) :
    Integrable (Function.uncurry
      (fun z x : X => k z • inner ℝ (v x) (u (x - z)))) (m.prod m) := by
  let F (z x : X) : ℝ := k z • inner ℝ (v x) (u (x - z))
  have translate (z : X) : MeasurePreserving (fun x : X => x - z) m m :=
    measurePreserving_sub_right m z
  have hShear : Measure.QuasiMeasurePreserving (fun p : X × X => p.2 - p.1) (m.prod m) m :=
    QuasiMeasurePreserving.prod_of_right (by fun_prop)
      (Eventually.of_forall fun z => (translate z).quasiMeasurePreserving)
  have hMeas : AEStronglyMeasurable (Function.uncurry F) (m.prod m) := by
    exact (hk.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst).smul
      (((Lp.aestronglyMeasurable v).comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd).inner
        (hu.aestronglyMeasurable.comp_quasiMeasurePreserving hShear))
  have hvSq : Integrable (fun x : X => ‖v x‖ ^ 2) m :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable v)).1 (Lp.memLp v)
  have huSq : Integrable (fun x : X => ‖u x‖ ^ 2) m :=
    (memLp_two_iff_integrable_sq_norm hu.aestronglyMeasurable).1 hu
  have hTranslatedSq (z : X) : Integrable (fun x : X => ‖u (x - z)‖ ^ 2) m :=
    (translate z).integrable_comp_of_integrable huSq
  let bound (z x : X) := ‖k z‖ * (‖v x‖ ^ 2 + ‖u (x - z)‖ ^ 2)
  have hBound (z : X) : Integrable (bound z) m :=
    (hvSq.add (hTranslatedSq z)).const_mul ‖k z‖
  have hLe (z x : X) : ‖F z x‖ ≤ bound z x := by
    change ‖k z • inner ℝ (v x) (u (x - z))‖ ≤
      ‖k z‖ * (‖v x‖ ^ 2 + ‖u (x - z)‖ ^ 2)
    rw [norm_smul]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    refine (norm_inner_le_norm _ _).trans ?_
    nlinarith [sq_nonneg (‖v x‖ - ‖u (x - z)‖),
      mul_nonneg (norm_nonneg (v x)) (norm_nonneg (u (x - z)))]
  have hSlice (z : X) : Integrable (F z) m := by
    apply (hBound z).mono' _ (Eventually.of_forall (hLe z))
    have hkz : AEStronglyMeasurable (fun _ : X => k z) m := aestronglyMeasurable_const
    have hShift : AEStronglyMeasurable (fun x : X => u (x - z)) m :=
      hu.aestronglyMeasurable.comp_quasiMeasurePreserving (translate z).quasiMeasurePreserving
    have hInner : AEStronglyMeasurable (fun x : X => inner ℝ (v x) (u (x - z))) m :=
      (Lp.aestronglyMeasurable v).inner hShift
    exact hkz.smul hInner
  let mass := (∫ x : X, ‖v x‖ ^ 2 ∂m) + (∫ x : X, ‖u x‖ ^ 2 ∂m)
  have hBoundIntegral (z : X) : ∫ x : X, bound z x ∂m = ‖k z‖ * mass := by
    simp only [bound, mass, integral_const_mul, integral_add hvSq (hTranslatedSq z)]
    rw [integral_sub_right_eq_self (fun x : X => ‖u x‖ ^ 2) z]
  apply (integrable_prod_iff hMeas).2
  refine ⟨Eventually.of_forall hSlice, ?_⟩
  apply (hkInt.norm.mul_const mass).mono' hMeas.norm.integral_prod_right'
  refine Eventually.of_forall fun z => ?_
  change ‖∫ x : X, ‖F z x‖ ∂m‖ ≤ ‖k z‖ * mass
  have hNonneg : 0 ≤ ∫ x : X, ‖F z x‖ ∂m := integral_nonneg fun x => norm_nonneg (F z x)
  rw [Real.norm_of_nonneg hNonneg, ← hBoundIntegral z]
  exact integral_mono (hSlice z).norm (hBound z) (hLe z)

private theorem average_representation (β : ContDiffBump (0 : X)) {u : X → ℝ} (hu : MemLp u 2 m)
    (hm : MemLp (mollify β u) 2 m) :
    hm.toLp (mollify β u) = ∫ z, bumpKernel β z • translation z (hu.toLp u) ∂m := by
  let w (z : X) := translation z (hu.toLp u)
  let avg (z : X) := bumpKernel β z • w z
  have hk : Continuous (bumpKernel β) := (bump_smooth β).continuous
  have hAvgCont : Continuous avg := hk.smul (translation_continuous (hu.toLp u))
  have hAvgSupp : HasCompactSupport avg := β.hasCompactSupport_normed.smul_right
  have hAvgInt : Integrable avg m := hAvgCont.integrable_of_hasCompactSupport hAvgSupp
  have hW (z : X) : (fun x => w z x) =ᵐ[m] fun x => u (x-z) :=
    (translation_ae z (hu.toLp u)).trans
      ((measurePreserving_sub_right m z).quasiMeasurePreserving.ae hu.coeFn_toLp)
  have hPoint (x : X) : Integrable (fun z => bumpKernel β z • u (x-z)) m :=
    β.hasCompactSupport_normed.convolutionExists_left (ContinuousLinearMap.lsmul ℝ ℝ)
      hk (hu.locallyIntegrable (by norm_num)) x
  apply ext_inner_left ℝ
  intro v
  let F (z x : X) : ℝ := bumpKernel β z • inner ℝ (v x) (u (x-z))
  have hF : Integrable (Function.uncurry F) (m.prod m) :=
    integrable_weighted_inner (bumpKernel β) hk β.integrable_normed u hu v
  change inner ℝ v (hm.toLp (mollify β u)) = inner ℝ v (∫ z, avg z ∂m)
  calc
    inner ℝ v (hm.toLp (mollify β u)) = ∫ x, inner ℝ (v x) (mollify β u x) ∂m := by
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [hm.coeFn_toLp] with x hx using congrArg (inner ℝ (v x)) hx
    _ = ∫ x, ∫ z, F z x ∂m ∂m := by
      apply integral_congr_ae
      refine Eventually.of_forall fun x => ?_
      simpa only [F,mollify_average,inner_smul_right_eq_smul] using
        (integral_inner (𝕜 := ℝ) (hPoint x) (v x)).symm
    _ = ∫ z, ∫ x, F z x ∂m ∂m := (integral_integral_swap hF).symm
    _ = ∫ z, inner ℝ v (avg z) ∂m := by
      apply integral_congr_ae
      refine Eventually.of_forall fun z => ?_
      change (∫ x, F z x ∂m) = inner ℝ v (avg z)
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [hW z,Lp.coeFn_smul (bumpKernel β z) (w z)] with x hx hsmul
      change F z x = inner ℝ (v x) ((bumpKernel β z • w z) x)
      rw [hsmul]
      change F z x = inner ℝ (v x) (bumpKernel β z • w z x)
      rw [hx,inner_smul_right_eq_smul]
    _ = inner ℝ v (∫ z, avg z ∂m) := integral_inner hAvgInt v

private theorem norm_average_sub (β : ContDiffBump (0 : X)) (u : WholeLp) (ε : ℝ)
    (hNear : ∀ z ∈ Metric.closedBall (0 : X) β.rOut, ‖translation z u - u‖ ≤ ε) :
    ‖(∫ z, bumpKernel β z • translation z u ∂m) - u‖ ≤ ε := by
  let map (z : X) := bumpKernel β z • translation z u
  let fixed (z : X) := bumpKernel β z • u
  let δ (z : X) := bumpKernel β z • (translation z u - u)
  have hk : Continuous (bumpKernel β) := (bump_smooth β).continuous
  have hMapInt : Integrable map m :=
    (hk.smul (translation_continuous u)).integrable_of_hasCompactSupport β.hasCompactSupport_normed.smul_right
  have hFixInt : Integrable fixed m :=
    (hk.smul continuous_const).integrable_of_hasCompactSupport β.hasCompactSupport_normed.smul_right
  have hδInt : Integrable δ m :=
    (hk.smul ((translation_continuous u).sub continuous_const)).integrable_of_hasCompactSupport
      β.hasCompactSupport_normed.smul_right
  have hMass : (∫ z, fixed z ∂m) = u := β.integral_normed_smul m u
  have hDiff : (∫ z, map z ∂m) - u = ∫ z, δ z ∂m := by
    calc
      _ = (∫ z, map z ∂m) - ∫ z, fixed z ∂m := by rw [hMass]
      _ = _ := by
        rw [← integral_sub hMapInt hFixInt]
        apply integral_congr_ae
        exact Eventually.of_forall fun z => (smul_sub (bumpKernel β z) (translation z u) u).symm
  have hb (z : X) : ‖δ z‖ ≤ bumpKernel β z * ε := by
    by_cases hz : z ∈ tsupport (bumpKernel β)
    · have hz' : z ∈ Metric.closedBall (0 : X) β.rOut := by
        rwa [β.tsupport_normed_eq] at hz
      change ‖bumpKernel β z • (translation z u - u)‖ ≤ _
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (β.nonneg_normed z)]
      exact mul_le_mul_of_nonneg_left (hNear z hz') (β.nonneg_normed z)
    · have h0 : bumpKernel β z = 0 := image_eq_zero_of_notMem_tsupport hz
      simp only [δ,h0,zero_smul,norm_zero,zero_mul,le_refl]
  change ‖(∫ z, map z ∂m) - u‖ ≤ ε
  rw [hDiff]
  calc
    _ ≤ ∫ z, ‖δ z‖ ∂m := norm_integral_le_integral_norm _
    _ ≤ ∫ z, bumpKernel β z * ε ∂m := integral_mono hδInt.norm (β.integrable_normed.mul_const ε) hb
    _ = ε := by rw [integral_mul_const,β.integral_normed,one_mul]

private def finiteWords : ℕ → Finset Word
  | 0 => {[]}
  | n+1 => insert [] (Finset.univ.biUnion fun j : Fin 4 => (finiteWords n).image (List.cons j))

private theorem mem_finiteWords {n : ℕ} {w : Word} (hw : w.length ≤ n) :
    w ∈ finiteWords n := by
  induction n generalizing w with
  | zero =>
    have he : w = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hw)
    simp [finiteWords,he]
  | succ n ih =>
    cases w with
    | nil => simp [finiteWords]
    | cons j w =>
      have h : w.length ≤ n := Nat.le_of_succ_le_succ hw
      apply Finset.mem_insert_of_mem
      exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, Finset.mem_image.mpr ⟨w,ih h,rfl⟩⟩

private abbrev fullClass (R : ℝ) (v : LocalLp R) : WholeLp :=
  (extend_mem R v).toLp (extend R v)

private theorem common_bump (R : ℝ) (hR : 1 < R) (N : ℕ) (Z : Word → LocalLp R) (ε : ℝ) (hε : 0 < ε) :
    ∃ β : ContDiffBump (0 : X), β.rOut < R-1 ∧
      ∀ w, w.length ≤ N+1 → ∀ z ∈ Metric.closedBall (0 : X) β.rOut,
        ‖translation z (fullClass R (Z w)) - fullClass R (Z w)‖ ≤ ε/2 := by
  have hn (w : Word) :
      ∀ᶠ z in 𝓝 (0 : X), ‖translation z (fullClass R (Z w)) - fullClass R (Z w)‖ < ε/2 := by
    let u := fullClass R (Z w)
    have hU : Continuous (fun z => ‖translation z u-u‖) :=
      ((translation_continuous u).sub continuous_const).norm
    apply (isOpen_lt hU continuous_const).mem_nhds
    change ‖translation 0 u-u‖ < ε/2
    rw [translation_zero,sub_self,norm_zero]
    positivity
  have hAll : ∀ᶠ z in 𝓝 (0 : X), ∀ w ∈ finiteWords (N+1),
      ‖translation z (fullClass R (Z w)) - fullClass R (Z w)‖ < ε/2 :=
    (eventually_all_finset (finiteWords (N+1))).mpr fun w _ => hn w
  obtain ⟨δ,hδ,hBall⟩ := Metric.mem_nhds_iff.mp hAll
  let r : ℝ := min δ (R-1) / 2
  have hr : 0 < r := div_pos (lt_min hδ (sub_pos.mpr hR)) (by norm_num)
  have hrδ : r < δ := (half_lt_self (lt_min hδ (sub_pos.mpr hR))).trans_le (min_le_left _ _)
  have hrR : r < R-1 := (half_lt_self (lt_min hδ (sub_pos.mpr hR))).trans_le (min_le_right _ _)
  let β : ContDiffBump (0 : X) := ⟨r/2,r,by positivity,half_lt_self hr⟩
  refine ⟨β,hrR,?_⟩
  intro w hw z hz
  have hzδ : z ∈ Metric.ball (0 : X) δ :=
    Metric.closedBall_subset_ball hrδ hz
  exact (hBall hzδ w (mem_finiteWords hw)).le

private theorem norm_sub_restriction {a b : LpB} {v u : WholeLp}
    (ha : (fun x => a x) =ᵐ[μ] fun x => v x) (hb : (fun x => b x) =ᵐ[μ] fun x => u x) :
    ‖a-b‖ ≤ ‖v-u‖ := by
  have hμ : μ ≤ m := Measure.restrict_le_self
  have hA : (fun x => (a-b) x) =ᵐ[μ] fun x => v x-u x :=
    (Lp.coeFn_sub a b).trans (ha.sub hb)
  have hB := hμ.absolutelyContinuous.ae_eq (Lp.coeFn_sub v u)
  rw [Lp.norm_def,Lp.norm_def,eLpNorm_congr_ae (hA.trans hB.symm)]
  exact ENNReal.toReal_mono (Lp.memLp (v-u)).eLpNorm_lt_top.ne (eLpNorm_mono_measure _ hμ)

private theorem approximates_on_ball {R : ℝ} (hR : 1 < R) (β : ContDiffBump (0 : X))
    (v : LocalLp R) (vB : LpB) (hVB : (fun x => vB x) =ᵐ[μ] fun x => v x)
    (u : X → ℝ) (hU : EqOn u (mollify β (extend R v)) C)
    {ε : ℝ} (hε : 0 < ε)
    (hNear : ∀ z ∈ Metric.closedBall (0 : X) β.rOut,
      ‖translation z (fullClass R v) - fullClass R v‖ ≤ ε/2) :
    ∃ h : MemLp u 2 μ, ‖h.toLp u-vB‖ < ε := by
  have hC := mollify_compact β (extend_compact R v)
  have hm : MemLp (mollify β (extend R v)) 2 m :=
    (mollify_smooth β (extend_mem R v)).continuous.memLp_of_hasCompactSupport hC
  have hA : u =ᵐ[μ] mollify β (extend R v) :=
    (ae_restrict_mem (μ := m) Metric.isOpen_ball.measurableSet).mono
      (fun x hx => hU (Metric.ball_subset_closedBall hx))
  let h := (hm.restrict B).ae_eq hA.symm
  refine ⟨h,?_⟩
  have hμ : μ ≤ m := Measure.restrict_le_self
  have hRead : (fun x => h.toLp u x) =ᵐ[μ] fun x => hm.toLp (mollify β (extend R v)) x :=
    h.coeFn_toLp.trans (hA.trans (hμ.absolutelyContinuous.ae_eq hm.coeFn_toLp).symm)
  have hvB : (fun x => vB x) =ᵐ[μ] fun x => fullClass R v x := by
    have hv : (fun x => v x) =ᵐ[μ] extend R v := by
      filter_upwards [ae_restrict_mem (μ := m) Metric.isOpen_ball.measurableSet] with x hx
      exact (Set.indicator_of_mem (Metric.ball_subset_ball hR.le hx) _).symm
    exact hVB.trans (hv.trans (hμ.absolutelyContinuous.ae_eq (extend_mem R v).coeFn_toLp).symm)
  have hNorm := norm_sub_restriction hRead hvB
  have hb : ‖hm.toLp (mollify β (extend R v)) - fullClass R v‖ ≤ ε/2 := by
    rw [average_representation β (extend_mem R v)]
    exact norm_average_sub β (fullClass R v) (ε/2) hNear
  exact (hNorm.trans hb).trans_lt (half_lt_self hε)

theorem same_local_weak_word_jets_are_simultaneously_approximated_by_one_smooth_function :
let E4 := S4StereographicMetric.E4;
  let b := S4StereographicMetric.basis;
  let d := fun (u : E4 → ℝ) (i : Fin 4) (x : E4) => fderiv ℝ u x (b i);
  let m : Measure E4 := volume;
  let B := Metric.ball (0 : E4) 1;
  let μ := m.restrict B;
  let LpB := Lp ℝ 2 μ;
  let W := fun (Ω : Set E4) (v : E4 → ℝ) (g : Fin 4 → E4 → ℝ) =>
    ∀ φ : E4 → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
      ∀ j : Fin 4, (∫ x : E4, g j x * φ x ∂(m.restrict Ω)) =
        -(∫ x : E4, v x * d φ j x ∂(m.restrict Ω));
  let C := Metric.closedBall (0 : E4) 1;
  let word := fun (f : E4 → ℝ) (w : List (Fin 4)) => w.foldl (fun g j => d g j) f;
  ∀ (R : ℝ), 1 < R →
    let O := Metric.ball (0 : E4) R;
    let mO := m.restrict O;
    ∀ (N : ℕ) (Z : List (Fin 4) → Lp ℝ 2 mO)
      (ZB : List (Fin 4) → LpB),
      (∀ (w : List (Fin 4)), w.length ≤ N+1 →
        (fun x => ZB w x) =ᵐ[μ] fun x => Z w x) →
      (∀ (w : List (Fin 4)), w.length ≤ N →
        W O (Z w) (fun j x => Z (w ++ [j]) x)) →
      ∀ (ε : ℝ), 0 < ε →
        ∃ (bump : ContDiffBump (0 : E4)) (f : E4 → ℝ),
          bump.rOut < R - 1 ∧ ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧
          ∀ (w : List (Fin 4)), w.length ≤ N+1 →
            (∀ x ∈ C, word f w x =
              ∫ y : E4, O.indicator (fun y => Z w y) y * bump.normed m (x-y) ∂m) ∧
            ∃ h : MemLp (word f w) 2 μ, ‖h.toLp (word f w) - ZB w‖ < ε := by
  intro E4 b₀ d₀ m₀ B₀ μ₀ LpB₀ W₀ C₀ word₀ R hR O₀ mO₀ N Z ZB hRead hWeak ε hε
  obtain ⟨β,hRadius,hNear⟩ := common_bump R hR N Z ε hε
  let f := mollify β (extend R (Z []))
  have hClosed : C ⊆ O (R-β.rOut) := Metric.closedBall_subset_ball (by linarith)
  have hWords := mollified_words β Z hWeak
  refine ⟨β,f,hRadius,mollify_smooth β (extend_mem R (Z [])),
    mollify_compact β (extend_compact R (Z [])),?_⟩
  intro w hw
  have he : EqOn (word f w) (mollify β (extend R (Z w))) C := (hWords w hw).mono hClosed
  refine ⟨fun x hx => (he hx).trans (mollify_eq β (extend R (Z w)) x),?_⟩
  exact approximates_on_ball hR β (Z w) (ZB w) (hRead w hw) (word f w) he hε (hNear w hw)

run_cmd recordBoundary "SAME_ONE_BUMP_AND_ALL_EXACT_CLOSED_BALL_WORDS"

end KnotHolonomy.ProofExecution20261113.OriginalBallLocalWeakJetsHaveExactSmoothConvolutionApproximants
