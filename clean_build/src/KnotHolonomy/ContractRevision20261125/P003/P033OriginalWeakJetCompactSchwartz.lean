import KnotHolonomy.ContractRevision20261117.SourceForward0306.Analytic.E06OrderedReadback
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Tactic

noncomputable section
set_option autoImplicit false
open scoped Topology ENNReal BigOperators ContDiff InnerProductSpace
open MeasureTheory Filter
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open NativeEuclideanL2

namespace KnotHolonomy.ContractRevision20261125.P003.P033OriginalWeakJetCompactSchwartz

private abbrev E (d : ℕ) := NativeE d
private abbrev V (r : ℕ) := NativeE r
private abbrev e {d : ℕ} (j : Fin d) : E d := EuclideanSpace.basisFun (Fin d) ℝ j

section Ordered
variable {d : ℕ} {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

private abbrev D (f : E d → Y) {n : ℕ} (a : Fin n → Fin d) : E d → Y :=
  fun x => iteratedFDeriv ℝ n f x (reverseBasisTuple d n a)

private theorem D0 (f : E d → Y) (a : Fin 0 → Fin d) : D f a = f := by
  funext x
  exact iteratedFDeriv_zero_apply _

private theorem Ddiff (f : E d → Y) (hf : ContDiff ℝ ∞ f)
    {n : ℕ} (a : Fin n → Fin d) (x : E d) : DifferentiableAt ℝ (D f a) x :=
  (NativeFiniteJets.orderedEvaluation (V := Y) (reverseBasisTuple d n a)).differentiableAt.comp x
    ((hf.differentiable_iteratedFDeriv
      (by exact_mod_cast (ENat.coe_lt_top n))) x)

private theorem Dcont (f : E d → Y) (hf : ContDiff ℝ ∞ f)
    {n : ℕ} (a : Fin n → Fin d) : Continuous (D f a) :=
  Differentiable.continuous (show Differentiable ℝ (D f a) from fun x => Ddiff f hf a x)

private theorem Dstep (f : E d → Y) (hf : ContDiff ℝ ∞ f)
    {n : ℕ} (a : Fin n → Fin d) (j : Fin d) (x : E d) :
    fderiv ℝ (D f a) x (e j) = D f (Fin.snoc a j) x := by
  have hd : DifferentiableAt ℝ (iteratedFDeriv ℝ n f) x :=
    (ContDiff.differentiable_iteratedFDeriv (n := ∞) (m := n)
      (by exact_mod_cast (ENat.coe_lt_top n)) hf) x
  unfold D
  rw [NativeFiniteJets.fderiv_orderedEvaluation _ x _ hd,
    reverseBasisTuple_snoc, iteratedFDeriv_succ_apply_left] <;> rfl

private theorem Dgerm (f g : E d → Y) (hf : ContDiff ℝ ∞ f)
    (hg : ContDiff ℝ ∞ g) {U : Set (E d)} (ho : IsOpen U)
    (hfg : Set.EqOn f g U) {n : ℕ} (a : Fin n → Fin d) :
    Set.EqOn (D f a) (D g a) U := by
  induction n with
  | zero => simpa only [D0] using hfg
  | succ n ih =>
    let b : Fin n → Fin d := Fin.init a
    let j : Fin d := a (Fin.last n)
    have hb := Fin.snoc_init_self a
    change Fin.snoc b j = a at hb
    rw [← hb]
    intro x hx
    have he : D f b =ᶠ[𝓝 x] D g b :=
      Filter.mem_of_superset (ho.mem_nhds hx) (fun y hy => ih b hy)
    rw [← Dstep f hf b j, ← Dstep g hg b j, he.fderiv_eq]

private theorem Dcompact (f : E d → Y) (hf : ContDiff ℝ ∞ f)
    (hfc : HasCompactSupport f) {n : ℕ} (a : Fin n → Fin d) :
    HasCompactSupport (D f a) := by
  apply hfc.of_isClosed_subset isClosed_closure
  apply closure_minimal _ isClosed_closure
  intro x hx
  by_contra h
  have hz : Set.EqOn f (fun _ => (0 : Y)) (tsupport f)ᶜ := by
    intro y hy
    by_contra hn
    exact hy (subset_tsupport f hn)
  have he := Dgerm f (fun _ => (0 : Y)) hf contDiff_const isClosed_closure.isOpen_compl hz a h
  have hzero : D (fun _ : E d => (0 : Y)) a x = 0 := by
    change iteratedFDeriv ℝ n (fun _ : E d => (0 : Y)) x _ = 0
    rw [iteratedFDeriv_fun_zero]
    rfl
  exact hx (he.trans hzero)

private theorem Dmem (f : E d → Y) (hf : ContDiff ℝ ∞ f)
    (hfc : HasCompactSupport f) {n : ℕ} (a : Fin n → Fin d) :
    MemLp (D f a) 2 (volume : Measure (E d)) :=
  (Dcont f hf a).memLp_of_hasCompactSupport (Dcompact f hf hfc a)

end Ordered

private def linearScale {d : ℕ} (α : ℝ) : E d →L[ℝ] E d :=
  α • ContinuousLinearMap.id ℝ (E d)

private theorem scaled_D {d n : ℕ} (χ : E d → ℝ) (hχ : ContDiff ℝ ∞ χ)
    (α : ℝ) (a : Fin n → Fin d) :
    D (χ ∘ linearScale α) a = fun x => α^n * D χ a (linearScale α x) := by
  have hc : ContDiff ℝ ∞ (χ ∘ linearScale α) := hχ.comp (linearScale α).contDiff
  induction n with
  | zero => rw [D0, D0]; simp [Function.comp_def]
  | succ n ih =>
    let b : Fin n → Fin d := Fin.init a
    let j : Fin d := a (Fin.last n)
    have hb : Fin.snoc b j = a := Fin.snoc_init_self a
    rw [← hb]
    funext x
    rw [← Dstep _ hc b j, ih b]
    have h0 := (Ddiff χ hχ b (linearScale α x)).hasFDerivAt.comp x
      (linearScale α).hasFDerivAt
    have h1 := (hasFDerivAt_const (𝕜 := ℝ) (x := x) (c := α^n)).mul h0
    change fderiv ℝ ((fun _ : E d => α^n) * (D χ b ∘ linearScale α)) x (e j) = _
    rw [h1.fderiv]
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.zero_apply, ContinuousLinearMap.comp_apply, smul_zero,
      add_zero, zero_add, smul_eq_mul, linearScale, ContinuousLinearMap.id_apply]
    rw [map_smul]
    simp only [smul_eq_mul]
    rw [Dstep χ hχ b j, pow_succ]
    ring

private def fixedBump (d : ℕ) : ContDiffBump (0 : E d) :=
  ⟨1, 2, by norm_num, by norm_num⟩

private def scale (N : ℕ) : ℝ := ((N : ℝ) + 1)⁻¹

private theorem scale_pos (N : ℕ) : 0 < scale N := by unfold scale; positivity

private theorem scale_le (N : ℕ) : scale N ≤ 1 := by
  have hn : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg _
  have h : (1 : ℝ) ≤ (N : ℝ) + 1 := by linarith
  exact inv_le_one_of_one_le₀ h

private def cut (d N : ℕ) : E d → ℝ := (fixedBump d : E d → ℝ) ∘ linearScale (scale N)

private theorem cut_smooth (d N : ℕ) : ContDiff ℝ ∞ (cut d N) :=
  (fixedBump d).contDiff.comp (linearScale (scale N)).contDiff

private theorem norm_scale {d : ℕ} (α : ℝ) (x : E d) :
    ‖linearScale α x‖ = ‖α‖ * ‖x‖ := by
  change ‖α • x‖ = _
  exact norm_smul _ _

private theorem cut_one {d N : ℕ} {x : E d} (hx : ‖x‖ ≤ (N : ℝ) + 1) :
    cut d N x = 1 := by
  apply (fixedBump d).one_of_mem_closedBall
  change dist (linearScale (scale N) x) 0 ≤ 1
  rw [dist_zero_right,norm_scale, Real.norm_eq_abs, abs_of_pos (scale_pos N)]
  calc
    scale N * ‖x‖ ≤ scale N * ((N : ℝ) + 1) :=
      mul_le_mul_of_nonneg_left hx (scale_pos N).le
    _ = 1 := inv_mul_cancel₀ (by positivity)

private theorem cut_compact (d N : ℕ) : HasCompactSupport (cut d N) := by
  have hR : 0 < (N : ℝ) + 1 := by positivity
  apply (isCompact_closedBall (0 : E d) (2 * ((N : ℝ) + 1))).of_isClosed_subset isClosed_closure
  apply closure_minimal _ Metric.isClosed_closedBall
  intro x hx
  by_contra h
  have hxN : 2 * ((N : ℝ) + 1) < ‖x‖ := by
    change ¬dist x 0 ≤ 2 * ((N : ℝ) + 1) at h
    rwa [dist_zero_right,not_le] at h
  have hm : 2 ≤ dist (linearScale (scale N) x) (0 : E d) := by
    rw [dist_zero_right,norm_scale,Real.norm_eq_abs,abs_of_pos (scale_pos N)]
    calc
      2 = scale N * (2 * ((N : ℝ) + 1)) := by unfold scale; field_simp
      _ ≤ scale N * ‖x‖ := mul_le_mul_of_nonneg_left hxN.le (scale_pos N).le
  exact hx ((fixedBump d).zero_of_le_dist (show (fixedBump d).rOut ≤ _ from hm))

private theorem cut_bound {d n : ℕ} (a : Fin n → Fin d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N x, ‖D (cut d N) a x‖ ≤ C := by
  let χ : E d → ℝ := fixedBump d
  have hC := Dcompact χ (fixedBump d).contDiff (fixedBump d).hasCompactSupport a
  obtain ⟨C,hC0⟩ := hC.exists_bound_of_continuous (Dcont χ (fixedBump d).contDiff a)
  refine ⟨max C 0,le_max_right _ _,?_⟩
  intro N x
  change ‖D (χ ∘ linearScale (scale N)) a x‖ ≤ _
  rw [scaled_D χ (fixedBump d).contDiff]
  simp only [norm_mul]
  rw [Real.norm_eq_abs,abs_of_nonneg (pow_nonneg (scale_pos N).le n)]
  calc
    scale N ^ n * ‖D χ a (linearScale (scale N) x)‖ ≤
        1 * ‖D χ a (linearScale (scale N) x)‖ :=
      mul_le_mul_of_nonneg_right (pow_le_one₀ (scale_pos N).le (scale_le N)) (norm_nonneg _)
    _ ≤ max C 0 := by rw [one_mul]; exact (hC0 _).trans (le_max_left _ _)

private theorem cut_D_eventually {d : ℕ} {Y : Type*} [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] (f : E d → Y) (hf : ContDiff ℝ ∞ f)
    {n : ℕ} (a : Fin n → Fin d) (x : E d) :
    ∀ᶠ N : ℕ in atTop, D (fun y => cut d N y • f y) a x = D f a x := by
  obtain ⟨K,hK⟩ := exists_nat_gt ‖x‖
  filter_upwards [eventually_ge_atTop K] with N hN
  have hx : x ∈ Metric.ball (0 : E d) ((N : ℝ) + 1) := by
    rw [Metric.mem_ball,dist_zero_right]
    have hh : (K : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  apply Dgerm _ _ ((cut_smooth d N).smul hf) hf Metric.isOpen_ball _ a hx
  intro y hy
  have hh : ‖y‖ ≤ (N : ℝ) + 1 := by
    have hy' : dist y 0 < (N : ℝ) + 1 := hy
    rw [dist_zero_right] at hy'
    exact hy'.le
  change cut d N y • f y = f y
  rw [cut_one hh, one_smul]

private theorem cut_mul_compact (d N : ℕ) {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (f : E d → Y) : HasCompactSupport (fun x => cut d N x • f x) := by
  apply (cut_compact d N).of_isClosed_subset isClosed_closure
  apply closure_mono
  intro x hx hn
  exact hx (by change cut d N x = 0 at hn; simp [hn])

private structure Split (d n : ℕ) where
  l : ℕ
  r : ℕ
  total : l + r = n
  leftWord : Fin l → Fin d
  rightWord : Fin r → Fin d

private def forkLeft {d n : ℕ} (s : Split d n) (j : Fin d) : Split d (n+1) :=
  ⟨s.l+1, s.r, by have h := s.total; omega, Fin.snoc s.leftWord j, s.rightWord⟩

private def forkRight {d n : ℕ} (s : Split d n) (j : Fin d) : Split d (n+1) :=
  ⟨s.l, s.r+1, by have h := s.total; omega, s.leftWord, Fin.snoc s.rightWord j⟩

private def splits {d : ℕ} : (n : ℕ) → (Fin n → Fin d) → List (Split d n)
  | 0, a => [⟨0, 0, rfl, a, a⟩]
  | n+1, a =>
      let j := a (Fin.last n)
      (splits n (Fin.init a)).flatMap (fun s => [forkLeft s j, forkRight s j])

section Product
variable {d : ℕ} {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

private def splitTerm (χ : E d → ℝ) (f : E d → Y) {n : ℕ} (s : Split d n) (x : E d) : Y :=
  D χ s.leftWord x • D f s.rightWord x

private theorem splitTerm_hasFDerivAt (χ : E d → ℝ) (f : E d → Y)
    (hχ : ContDiff ℝ ∞ χ) (hf : ContDiff ℝ ∞ f) {n : ℕ} (s : Split d n) (x : E d) :
    DifferentiableAt ℝ (splitTerm χ f s) x :=
  ((Ddiff χ hχ s.leftWord x).hasFDerivAt.smul
    (Ddiff f hf s.rightWord x).hasFDerivAt).differentiableAt

private theorem splitTerm_deriv (χ : E d → ℝ) (f : E d → Y)
    (hχ : ContDiff ℝ ∞ χ) (hf : ContDiff ℝ ∞ f) {n : ℕ} (s : Split d n) (x : E d) (j : Fin d) :
    fderiv ℝ (splitTerm χ f s) x (e j) =
      splitTerm χ f (forkLeft s j) x + splitTerm χ f (forkRight s j) x := by
  unfold splitTerm
  change fderiv ℝ (D χ s.leftWord • D f s.rightWord) x (e j) = _
  rw [((Ddiff χ hχ s.leftWord x).hasFDerivAt.smul
    (Ddiff f hf s.rightWord x).hasFDerivAt).fderiv]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.smulRight_apply, Dstep χ hχ, Dstep f hf, forkLeft, forkRight]
  abel

private theorem splitSum_hasFDerivAt (χ : E d → ℝ) (f : E d → Y)
    (hχ : ContDiff ℝ ∞ χ) (hf : ContDiff ℝ ∞ f) {n : ℕ} (l : List (Split d n)) (x : E d) :
    HasFDerivAt (fun y => (l.map (fun s => splitTerm χ f s y)).sum)
      ((l.map (fun s => fderiv ℝ (splitTerm χ f s) x)).sum) x := by
  induction l with
  | nil => simpa using (hasFDerivAt_const (𝕜 := ℝ) (x := x) (c := (0 : Y)))
  | cons s l ih =>
    exact (splitTerm_hasFDerivAt χ f hχ hf s x).hasFDerivAt.add ih

private theorem splitSum_step (χ : E d → ℝ) (f : E d → Y)
    (hχ : ContDiff ℝ ∞ χ) (hf : ContDiff ℝ ∞ f) {n : ℕ}
    (l : List (Split d n)) (x : E d) (j : Fin d) :
    fderiv ℝ (fun y => (l.map (fun s => splitTerm χ f s y)).sum) x (e j) =
      ((l.flatMap (fun s => [forkLeft s j, forkRight s j])).map
        (fun s => splitTerm χ f s x)).sum := by
  rw [(splitSum_hasFDerivAt χ f hχ hf l x).fderiv]
  induction l with
  | nil => rfl
  | cons s l ih =>
    simp only [List.map_cons, List.sum_cons, List.flatMap_cons, List.map_append,
      List.sum_append, List.map_nil, List.sum_nil, add_zero, ContinuousLinearMap.add_apply]
    rw [splitTerm_deriv χ f hχ hf, ih]

private theorem ordered_product (χ : E d → ℝ) (f : E d → Y)
    (hχ : ContDiff ℝ ∞ χ) (hf : ContDiff ℝ ∞ f) {n : ℕ} (a : Fin n → Fin d) :
    D (fun y => χ y • f y) a = fun x => ((splits n a).map (fun s => splitTerm χ f s x)).sum := by
  induction n with
  | zero =>
    funext x
    simp only [D0, splits, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, add_zero, splitTerm]
    rw [D0, D0, D0]
  | succ n ih =>
    let b : Fin n → Fin d := Fin.init a
    let j : Fin d := a (Fin.last n)
    have hb : Fin.snoc b j = a := Fin.snoc_init_self a
    funext x
    calc
      D (fun y => χ y • f y) a x = D (fun y => χ y • f y) (Fin.snoc b j) x :=
        congrArg (fun z => D (fun y => χ y • f y) z x) hb.symm
      _ = fderiv ℝ (D (fun y => χ y • f y) b) x (e j) :=
        (Dstep _ (hχ.smul hf) b j x).symm
      _ = ((splits (n+1) a).map (fun s => splitTerm χ f s x)).sum := by
        rw [ih b, splitSum_step χ f hχ hf]
        rfl

end Product

section Approximation
variable {d r m : ℕ}

private theorem fromLp_sq (u : ChartL2 d r) {f : E d → V r}
    (hf : (u : E d → V r) =ᵐ[volume] f) :
    ‖u‖^2 = ∫ x, ‖f x‖^2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf] with x hx
  rw [hx, real_inner_self_eq_norm_sq]

private theorem sum_majorant {n : ℕ} (hn : n ≤ m) (f : E d → V r)
    (hfLp : ∀ a : JetIndex d m, MemLp (D f a.2) 2 (volume : Measure (E d)))
    (l : List (Split d n)) :
    ∃ B : E d → ℝ, MemLp B 2 (volume : Measure (E d)) ∧
      (∀ x, 0 ≤ B x) ∧ ∀ N x, ‖(l.map (fun s => splitTerm (cut d N) f s x)).sum‖ ≤ B x := by
  induction l with
  | nil =>
    refine ⟨fun _ => 0, MemLp.zero, fun _ => le_rfl, ?_⟩
    simp
  | cons s l ih =>
    obtain ⟨C, hC, hc⟩ := cut_bound s.leftWord
    obtain ⟨B, hB, hb, hbound⟩ := ih
    have hs : s.r ≤ m := by have h := s.total; omega
    let a : JetIndex d m := ⟨⟨s.r,Nat.lt_succ_of_le hs⟩,s.rightWord⟩
    let b : E d → ℝ := fun x => ‖D f a.2 x‖
    have hbl : MemLp b 2 (volume : Measure (E d)) := (hfLp a).norm
    refine ⟨fun x => C * b x + B x, ?_, fun x => add_nonneg (mul_nonneg hC (norm_nonneg _)) (hb x), ?_⟩
    · exact (hbl.const_smul C).add hB
    · intro N x
      simp only [List.map_cons,List.sum_cons]
      calc
        ‖splitTerm (cut d N) f s x + (l.map (fun u => splitTerm (cut d N) f u x)).sum‖
            ≤ ‖splitTerm (cut d N) f s x‖ +
                ‖(l.map (fun u => splitTerm (cut d N) f u x)).sum‖ := norm_add_le _ _
        _ ≤ C * b x + B x := by
          refine add_le_add ?_ (hbound N x)
          rw [splitTerm, norm_smul]
          exact mul_le_mul_of_nonneg_right (hc N x) (norm_nonneg _)

private theorem cutLp_tendsto (f : E d → V r) (hf : ContDiff ℝ ∞ f)
    (hL : ∀ a : JetIndex d m, MemLp (D f a.2) 2 (volume : Measure (E d)))
    (a : JetIndex d m) :
    let g (N : ℕ) (x : E d) := cut d N x • f x
    let hG (N : ℕ) := Dmem (g N) ((cut_smooth d N).smul hf) (cut_mul_compact d N f) a.2
    Tendsto (fun N => (hG N).toLp (D (g N) a.2)) atTop (𝓝 ((hL a).toLp (D f a.2))) := by
  intro g hG
  let G (N : ℕ) : ChartL2 d r := (hG N).toLp (D (g N) a.2)
  let F : ChartL2 d r := (hL a).toLp (D f a.2)
  obtain ⟨B,hB,hb,hbound⟩ := sum_majorant (Nat.le_of_lt_succ a.1.isLt) f hL
    (splits a.1.val a.2)
  let b : E d → ℝ := fun x => B x + ‖D f a.2 x‖
  have hbl : MemLp b 2 (volume : Measure (E d)) := hB.add (hL a).norm
  have hInt : Integrable (fun x => ‖b x‖ ^ 2) (volume : Measure (E d)) :=
    (memLp_two_iff_integrable_sq_norm hbl.aestronglyMeasurable).mp hbl
  let U (N : ℕ) (x : E d) := ‖D (g N) a.2 x - D f a.2 x‖ ^ 2
  have hUG (N : ℕ) : AEStronglyMeasurable (U N) (volume : Measure (E d)) :=
    (((Dcont (g N) ((cut_smooth d N).smul hf) a.2).sub (Dcont f hf a.2)).norm.pow 2).aestronglyMeasurable
  have hDom (N : ℕ) (x : E d) : ‖U N x‖ ≤ ‖b x‖ ^ 2 := by
    have hDx : ‖D (g N) a.2 x‖ ≤ B x := by
      change ‖D (fun y => cut d N y • f y) a.2 x‖ ≤ _
      rw [ordered_product _ _ (cut_smooth d N) hf]
      exact hbound N x
    have hz : ‖D (g N) a.2 x - D f a.2 x‖ ≤ b x :=
      (norm_sub_le _ _).trans (add_le_add hDx (le_refl _))
    have hb0 : 0 ≤ b x := add_nonneg (hb x) (norm_nonneg _)
    change ‖‖D (g N) a.2 x - D f a.2 x‖ ^ 2‖ ≤ ‖b x‖ ^ 2
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), Real.norm_eq_abs, abs_of_nonneg hb0]
    nlinarith [norm_nonneg (D (g N) a.2 x - D f a.2 x)]
  have hPoint (x : E d) : Tendsto (fun N => U N x) atTop (𝓝 (0 : ℝ)) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [cut_D_eventually f hf a.2 x] with N hN
    change (0 : ℝ) = ‖D (g N) a.2 x - D f a.2 x‖ ^ 2
    rw [hN,sub_self,norm_zero]; norm_num
  have hinteg : Tendsto (fun N => ∫ x, U N x) atTop (𝓝 (0 : ℝ)) := by
    have h := tendsto_integral_filter_of_dominated_convergence
      (fun x => ‖b x‖^2) (Eventually.of_forall hUG) (Eventually.of_forall
        (fun N => Eventually.of_forall (hDom N))) hInt (Eventually.of_forall hPoint)
    simpa using h
  have hSq (N : ℕ) : ‖G N - F‖^2 = ∫ x, U N x := by
    apply fromLp_sq (G N - F)
    filter_upwards [Lp.coeFn_sub (G N) F,(hG N).coeFn_toLp,(hL a).coeFn_toLp] with x hsub h0 h1
    exact hsub.trans (congrArg₂ (· - ·) h0 h1)
  have hS : Tendsto (fun N => ‖G N - F‖^2) atTop (𝓝 (0 : ℝ)) := by
    simpa only [hSq] using hinteg
  change Tendsto G atTop (𝓝 F)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hR : Tendsto (fun N => Real.sqrt (‖G N - F‖^2)) atTop
      (𝓝 (Real.sqrt 0)) := Real.continuous_sqrt.continuousAt.tendsto.comp hS
  simpa only [Real.sqrt_zero,Real.sqrt_sq (norm_nonneg _)] using hR

end Approximation

theorem originalWeakJetData_exists_compactSchwartz_approx
    (d r m : ℕ) (J : WeakJetData d r m) :
    ∃ (g : ℕ → SchwartzMap (NativeE d) (NativeE r))
      (hL2 : ∀ (N : ℕ) (a : JetIndex d m),
        MemLp (fun x : NativeE d =>
          iteratedFDeriv ℝ a.1.val (fun y : NativeE d => g N y) x
            (reverseBasisTuple d a.1.val a.2)) 2 (volume : Measure (NativeE d))),
      let G (N : ℕ) (a : JetIndex d m) : ChartL2 d r :=
        (hL2 N a).toLp (fun x : NativeE d =>
          iteratedFDeriv ℝ a.1.val (fun y : NativeE d => g N y) x
            (reverseBasisTuple d a.1.val a.2))
      (∀ N, HasCompactSupport (fun x : NativeE d => g N x)) ∧
      (∀ a : JetIndex d m, Tendsto (fun N => G N a) atTop (𝓝 (J.slot a))) ∧
      Tendsto (fun N => ∑ a : JetIndex d m, ‖G N a - J.slot a‖ ^ 2)
        atTop (𝓝 (0 : ℝ)) := by
  classical
  let h1 : (0 : ℝ) < 1 := zero_lt_one
  let S (N : ℕ) := smoothWeakJetApproximation d r m
    (NativeMollifierApproximation.approximationRadius 1 N)
    (NativeMollifierApproximation.approximationRadius_pos 1 h1 N) J
  let f (N : ℕ) : E d → V r := (S N).representative (zeroJetIndex d m)
  have hf (N : ℕ) : ContDiff ℝ ∞ (f N) := (S N).smooth _
  have hOrd (N : ℕ) (a : JetIndex d m) : (S N).representative a = D (f N) a.2 := by
    funext x
    exact smoothWeakJet_ordered_readback d r m (S N) a.1.val
      (Nat.le_of_lt_succ a.1.isLt) a.2 x
  have hAE (N : ℕ) (a : JetIndex d m) :
      ((S N).jet.slot a : E d → V r) =ᵐ[volume] D (f N) a.2 := by
    rw [← hOrd N a]
    exact (S N).ae_readback a
  have hL (N : ℕ) (a : JetIndex d m) : MemLp (D (f N) a.2) 2 (volume : Measure (E d)) :=
    by
      rw [← hOrd N a]
      exact smoothTest_memLp d r (NativeMollifierApproximation.approximationRadius 1 N)
        (NativeMollifierApproximation.approximationRadius_pos 1 h1 N) (J.slot a)
  let F (N : ℕ) (a : JetIndex d m) : ChartL2 d r := (hL N a).toLp (D (f N) a.2)
  have hF (N : ℕ) (a : JetIndex d m) : F N a = slotApproximation d r m 1 h1 J a N := by
    change F N a = (S N).jet.slot a
    exact Lp.ext ((hL N a).coeFn_toLp.trans (hAE N a).symm)
  let φ (N k : ℕ) (x : E d) : V r := cut d k x • f N x
  have hφ (N k : ℕ) : ContDiff ℝ ∞ (φ N k) := (cut_smooth d k).smul (hf N)
  have hComp (N k : ℕ) : HasCompactSupport (φ N k) := cut_mul_compact d k (f N)
  have hφL (N k : ℕ) (a : JetIndex d m) : MemLp (D (φ N k) a.2) 2 (volume : Measure (E d)) :=
    Dmem (φ N k) (hφ N k) (hComp N k) a.2
  let G0 (N k : ℕ) (a : JetIndex d m) : ChartL2 d r := (hφL N k a).toLp (D (φ N k) a.2)
  have hG0 (N : ℕ) (a : JetIndex d m) : Tendsto (fun k => G0 N k a) atTop (𝓝 (F N a)) :=
    cutLp_tendsto (f N) (hf N) (hL N) a
  have hcommon (N : ℕ) : ∃ k : ℕ, ∀ a : JetIndex d m, ‖G0 N k a - F N a‖ < scale N := by
    have hterm (a : JetIndex d m) : ∃ k : ℕ, ∀ j ≥ k, ‖G0 N j a - F N a‖ < scale N := by
      simpa only [dist_eq_norm] using Metric.tendsto_atTop.1 (hG0 N a) (scale N) (scale_pos N)
    choose k hk using hterm
    refine ⟨Finset.univ.sup k, fun a => hk a _ ?_⟩
    exact Finset.le_sup (f := k) (Finset.mem_univ a)
  choose K hK using hcommon
  let g (N : ℕ) : SchwartzMap (E d) (V r) := (hComp N (K N)).toSchwartzMap (hφ N (K N))
  have hg (N : ℕ) : (fun x => g N x) = φ N (K N) := rfl
  have hL2 (N : ℕ) (a : JetIndex d m) : MemLp (D (fun x => g N x) a.2) 2
      (volume : Measure (E d)) := by rw [hg]; exact hφL N (K N) a
  let G (N : ℕ) (a : JetIndex d m) : ChartL2 d r := (hL2 N a).toLp (D (fun x => g N x) a.2)
  have hG (N : ℕ) (a : JetIndex d m) : G N a = G0 N (K N) a := by
    apply Lp.ext
    refine (hL2 N a).coeFn_toLp.trans ?_
    simpa only [hg N] using (hφL N (K N) a).coeFn_toLp.symm
  have hscale : Tendsto scale atTop (𝓝 0) := by
    refine tendsto_one_div_add_atTop_nhds_zero_nat.congr' (Eventually.of_forall fun n => ?_)
    exact one_div ((n : ℝ) + 1)
  have hdist (a : JetIndex d m) : Tendsto (fun N => ‖G N a - J.slot a‖) atTop (𝓝 0) := by
    have hhF : Tendsto (fun N => F N a) atTop (𝓝 (J.slot a)) := by
      simpa only [hF] using slotApproximation_tendsto d r m 1 h1 J a
    have hhfn := tendsto_iff_norm_sub_tendsto_zero.1 hhF
    have hu := hscale.add hhfn
    have hupper (N : ℕ) : ‖G N a - J.slot a‖ ≤ scale N + ‖F N a - J.slot a‖ := by
      calc
        ‖G N a - J.slot a‖ ≤ ‖G N a - F N a‖ + ‖F N a - J.slot a‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ ≤ _ := add_le_add (by rw [hG]; exact (hK N a).le) (le_refl _)
    exact squeeze_zero (fun N => norm_nonneg _) hupper (by simpa only [add_zero] using hu)
  have hLim (a : JetIndex d m) : Tendsto (fun N => G N a) atTop (𝓝 (J.slot a)) :=
    tendsto_iff_norm_sub_tendsto_zero.2 (hdist a)
  have hSq (a : JetIndex d m) : Tendsto (fun N => ‖G N a - J.slot a‖ ^ 2) atTop (𝓝 (0 : ℝ)) := by
    simpa only [zero_pow (by decide : (2 : ℕ) ≠ 0)] using (hdist a).pow 2
  refine ⟨g, hL2, ?_, hLim, ?_⟩
  · intro N
    rw [hg]
    exact hComp N (K N)
  · simpa only [Finset.sum_const_zero] using tendsto_finset_sum Finset.univ (fun a _ => hSq a)

set_option pp.universes true
set_option pp.fullNames true
#check originalWeakJetData_exists_compactSchwartz_approx
#print axioms originalWeakJetData_exists_compactSchwartz_approx
end KnotHolonomy.ContractRevision20261125.P003.P033OriginalWeakJetCompactSchwartz
