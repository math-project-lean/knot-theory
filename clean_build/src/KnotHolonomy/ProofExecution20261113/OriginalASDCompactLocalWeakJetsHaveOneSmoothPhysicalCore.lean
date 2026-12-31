import KnotHolonomy.ProofExecution20261113.OriginalASDPeriodicFiniteFourierCoresApproximateEveryActualOrderedJet
import KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredOrderedJetsMultiplyByTheActualSmoothScalar
import KnotHolonomy.ProofExecution20261113.OriginalASDAffineHaarReturnPreservesTheActualRestrictedWeakPairing
import KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalCellTestsMatchTheActualPeriodicWeakTests

noncomputable section
open Set Filter MeasureTheory Function
open scoped ContDiff BigOperators ENNReal InnerProductSpace _root_.Topology Matrix.Norms.Elementwise
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 22000000
namespace KnotHolonomy.ProofExecution20261113.OriginalASDCompactLocalWeakJetsHaveOneSmoothPhysicalCore

local instance fixedUnitCircleMeasure : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance fixedUnitCircleProb : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

private abbrev Phys := EuclideanSpace ℝ (Fin 4)
private abbrev Color (r : ℕ) := EuclideanSpace ℝ (Fin r)
private abbrev Word := List (Fin 4)
private abbrev Torus := UnitAddTorus (Fin 4)
private abbrev torusVolume := (volume : Measure Torus)
private abbrev basisDir (i : Fin 4) : Phys := EuclideanSpace.single i (1 : ℝ)

private abbrev physRead (z : Torus) : Phys :=
  WithLp.toLp 2 ((2 * Real.pi) •
    (UnitAddTorus.measurableEquivPiIoc (fun _ : Fin 4 => -(1 / 2 : ℝ)) z).val)

private abbrev dirDeriv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (i : Fin 4) (f : Phys → F) (x : Phys) : F :=
  fderiv ℝ f x (basisDir i)

private abbrev wordDeriv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (w : Word) (f : Phys → F) : Phys → F :=
  w.foldr dirDeriv f

private def wordSplits (w : Word) : List (Word × Word) :=
  w.foldr (fun i (s : List (Word × Word)) =>
    (s.map fun p => (i :: p.1, p.2)) ++ (s.map fun p => (p.1, i :: p.2))) [([], [])]

private theorem dirDeriv_smooth {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : Phys → F} (hf : ContDiff ℝ ∞ f) (i : Fin 4) :
    ContDiff ℝ ∞ (dirDeriv i f) :=
  (hf.fderiv_right (by simp)).clm_apply contDiff_const

private theorem wordDeriv_smooth {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : Phys → F} (hf : ContDiff ℝ ∞ f) (w : Word) :
    ContDiff ℝ ∞ (wordDeriv w f) := by
  induction w with
  | nil => exact hf
  | cons i w ih => exact dirDeriv_smooth ih i

private theorem wordDeriv_germ {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f g : Phys → F} {x : Phys} (h : f =ᶠ[𝓝 x] g) (w : Word) :
    wordDeriv w f =ᶠ[𝓝 x] wordDeriv w g := by
  induction w with
  | nil => exact h
  | cons i w ih =>
    filter_upwards [ih.fderiv (𝕜 := ℝ)] with y hy
    exact DFunLike.congr_fun hy (basisDir i)

private theorem wordDeriv_zero {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (w : Word) : wordDeriv w (fun _ : Phys => (0 : F)) = fun _ => 0 := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    funext x
    change fderiv ℝ (wordDeriv w (fun _ : Phys => (0 : F))) x (basisDir i) = 0
    rw [ih, (hasFDerivAt_const (0 : F) x).fderiv]
    rfl

private theorem wordDeriv_const_of_ne_nil {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (c : F) : ∀ {w : Word}, w ≠ [] → wordDeriv w (fun _ : Phys => c) = fun _ => 0
  | [], h => absurd rfl h
  | i :: [], _ => by
    funext x
    change fderiv ℝ (fun _ : Phys => c) x (basisDir i) = 0
    rw [(hasFDerivAt_const c x).fderiv]
    rfl
  | i :: j :: w, _ => by
    have ih := wordDeriv_const_of_ne_nil c (w := j :: w) (List.cons_ne_nil _ _)
    funext x
    change fderiv ℝ (wordDeriv (j :: w) (fun _ : Phys => c)) x (basisDir i) = 0
    rw [ih, (hasFDerivAt_const (0 : F) x).fderiv]
    rfl

private theorem tsupport_wordDeriv_subset {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : Phys → F) (w : Word) : tsupport (wordDeriv w f) ⊆ tsupport f := by
  intro x hx
  by_contra hxf
  have h0 : f =ᶠ[𝓝 x] fun _ => (0 : F) := notMem_tsupport_iff_eventuallyEq.mp hxf
  have hw : wordDeriv w f =ᶠ[𝓝 x] fun _ => (0 : F) := by
    simpa only [wordDeriv_zero] using wordDeriv_germ h0 w
  exact (notMem_tsupport_iff_eventuallyEq.mpr hw) hx

private theorem wordSplits_lengths (w : Word) (p : Word × Word) (hp : p ∈ wordSplits w) :
    p.1.length ≤ w.length ∧ p.2.length ≤ w.length := by
  induction w generalizing p with
  | nil =>
    have h : p = ([], []) := List.mem_singleton.mp hp
    subst p
    exact ⟨le_rfl, le_rfl⟩
  | cons i w ih =>
    change p ∈ (wordSplits w).map (fun q => (i :: q.1, q.2)) ++
      (wordSplits w).map (fun q => (q.1, i :: q.2)) at hp
    rcases List.mem_append.mp hp with hp | hp
    · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
      exact ⟨Nat.succ_le_succ (ih q hq).1, Nat.le_succ_of_le (ih q hq).2⟩
    · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
      exact ⟨Nat.le_succ_of_le (ih q hq).1, Nat.succ_le_succ (ih q hq).2⟩

private theorem list_sum_zero {ι F : Type*} [AddCommMonoid F] (s : List ι) (f : ι → F)
    (hf : ∀ a ∈ s, f a = 0) : (s.map f).sum = 0 := by
  induction s with
  | nil => rfl
  | cons a s ih =>
    simp only [List.map_cons, List.sum_cons, hf a List.mem_cons_self, zero_add]
    exact ih fun b hb => hf b (List.mem_cons_of_mem _ hb)

private theorem list_sum_add {ι F : Type*} [AddCommMonoid F] (s : List ι) (f g : ι → F) :
    (s.map fun p => f p + g p).sum = (s.map f).sum + (s.map g).sum := by
  induction s with
  | nil => simp
  | cons a s ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    exact add_add_add_comm _ _ _ _

private theorem wordSplits_sum_at_const_one {F : Type*} [AddCommMonoid F] [Module ℝ F]
    (f : Word → ℝ) (hf0 : f [] = 1) (hf1 : ∀ w, w ≠ [] → f w = 0) (g : Word → F) (w : Word) :
    ((wordSplits w).map fun p => f p.1 • g p.2).sum = g w := by
  induction w generalizing g with
  | nil =>
    simp [wordSplits, hf0]
  | cons i w ih =>
    change ((((wordSplits w).map fun p => (i :: p.1, p.2)) ++
      ((wordSplits w).map fun p => (p.1, i :: p.2))).map
        (fun p => f p.1 • g p.2)).sum = g (i :: w)
    rw [List.map_append, List.sum_append, List.map_map, List.map_map]
    have hleft : ((wordSplits w).map fun p => f (i :: p.1) • g p.2).sum = 0 :=
      list_sum_zero _ _ fun p _ => by rw [hf1 (i :: p.1) (List.cons_ne_nil _ _), zero_smul]
    change ((wordSplits w).map fun p => f (i :: p.1) • g p.2).sum +
      ((wordSplits w).map fun p => f p.1 • g (i :: p.2)).sum = g (i :: w)
    rw [hleft, zero_add]
    exact ih fun u => g (i :: u)

private theorem hasFDerivAt_list_sum {ι F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (s : List ι) (f : ι → Phys → F) (df : ι → Phys →L[ℝ] F) (x : Phys)
    (hf : ∀ p ∈ s, HasFDerivAt (f p) (df p) x) :
    HasFDerivAt (fun y => (s.map fun p => f p y).sum) (s.map df).sum x := by
  induction s with
  | nil => simpa using hasFDerivAt_const (0 : F) x
  | cons a s ih =>
    simp only [List.map_cons, List.sum_cons]
    exact (hf a List.mem_cons_self).add (ih fun b hb => hf b (List.mem_cons_of_mem _ hb))

private theorem list_sum_clm_apply {ι F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (s : List ι) (df : ι → Phys →L[ℝ] F) (v : Phys) :
    (s.map df).sum v = (s.map fun p => df p v).sum := by
  induction s with
  | nil => simp
  | cons a s ih =>
    simp only [List.map_cons, List.sum_cons, add_apply, ih]

private theorem dirDeriv_list_sum {ι F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (s : List ι) (f : ι → Phys → F) (hf : ∀ p ∈ s, ContDiff ℝ ∞ (f p)) (i : Fin 4) (x : Phys) :
    dirDeriv i (fun y => (s.map fun p => f p y).sum) x =
      (s.map fun p => dirDeriv i (f p) x).sum := by
  have h := hasFDerivAt_list_sum s f (fun p => fderiv ℝ (f p) x) x
    (fun p hp => ((hf p hp).differentiable (by simp) x).hasFDerivAt)
  change fderiv ℝ (fun y => (s.map fun p => f p y).sum) x (basisDir i) = _
  rw [h.fderiv, list_sum_clm_apply]

private theorem dirDeriv_smul {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {a : Phys → ℝ} {u : Phys → F} (ha : ContDiff ℝ ∞ a) (hu : ContDiff ℝ ∞ u)
    (i : Fin 4) (x : Phys) :
    dirDeriv i (fun y => a y • u y) x = dirDeriv i a x • u x + a x • dirDeriv i u x := by
  change fderiv ℝ (fun y => a y • u y) x (basisDir i) = _
  rw [fderiv_fun_smul ((ha.differentiable (by simp)) x) ((hu.differentiable (by simp)) x)]
  exact add_comm _ _

private theorem wordDeriv_smul {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {a : Phys → ℝ} {u : Phys → F} (ha : ContDiff ℝ ∞ a) (hu : ContDiff ℝ ∞ u) (w : Word) :
    wordDeriv w (fun y => a y • u y) =
      fun x => ((wordSplits w).map fun p => wordDeriv p.1 a x • wordDeriv p.2 u x).sum := by
  induction w with
  | nil =>
    funext x
    simp [wordDeriv, wordSplits]
  | cons i w ih =>
    funext x
    change dirDeriv i (wordDeriv w (fun y => a y • u y)) x = _
    rw [ih]
    have hSmooth (p : Word × Word) (_ : p ∈ wordSplits w) :
        ContDiff ℝ ∞ (fun y => wordDeriv p.1 a y • wordDeriv p.2 u y) :=
      (wordDeriv_smooth ha p.1).smul (wordDeriv_smooth hu p.2)
    rw [dirDeriv_list_sum (wordSplits w) _ hSmooth i x]
    have hTerm (p : Word × Word) :
        dirDeriv i (fun y => wordDeriv p.1 a y • wordDeriv p.2 u y) x =
          wordDeriv (i :: p.1) a x • wordDeriv p.2 u x +
            wordDeriv p.1 a x • wordDeriv (i :: p.2) u x :=
      dirDeriv_smul (wordDeriv_smooth ha p.1) (wordDeriv_smooth hu p.2) i x
    simp_rw [hTerm]
    rw [list_sum_add]
    change ((wordSplits w).map fun p => wordDeriv (i :: p.1) a x • wordDeriv p.2 u x).sum +
        ((wordSplits w).map fun p => wordDeriv p.1 a x • wordDeriv (i :: p.2) u x).sum =
      ((((wordSplits w).map fun p => (i :: p.1, p.2)) ++
        ((wordSplits w).map fun p => (p.1, i :: p.2))).map
          (fun p => wordDeriv p.1 a x • wordDeriv p.2 u x)).sum
    rw [List.map_append, List.sum_append, List.map_map, List.map_map]
    rfl

private theorem exists_compact_cutoff_in_ball (x₀ : Phys) (radius : ℝ)
    (K : Set Phys) (hK : IsCompact K) (hKB : K ⊆ Metric.ball x₀ radius) :
    ∃ f : Phys → ℝ,
      ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧ tsupport f ⊆ Metric.ball x₀ radius ∧
      ∀ x ∈ K, f =ᶠ[𝓝 x] (fun _ => 1) := by
  obtain ⟨ε, hε, hεB⟩ := hK.exists_thickening_subset_open Metric.isOpen_ball hKB
  let V := Metric.thickening (2 * ε / 3) K
  let T := Metric.cthickening (ε / 3) K
  have hTV : T ⊆ V := Metric.cthickening_subset_thickening' (by linarith) (by linarith) K
  obtain ⟨f, hSmooth, _, hSupport, hOne⟩ :=
    exists_contDiff_support_eq_eq_one_iff (n := (⊤ : ℕ∞))
      Metric.isOpen_thickening Metric.isClosed_cthickening hTV
  have hSupp : tsupport f ⊆ Metric.ball x₀ radius := by
    change closure (Function.support f) ⊆ Metric.ball x₀ radius
    rw [hSupport]
    exact (Metric.closure_thickening_subset_cthickening _ K).trans
      ((Metric.cthickening_subset_thickening' hε (by linarith) K).trans hεB)
  have hCompact : HasCompactSupport f :=
    (isCompact_closedBall x₀ radius).of_isClosed_subset (isClosed_tsupport f)
      (hSupp.trans Metric.ball_subset_closedBall)
  refine ⟨f, hSmooth, hCompact, hSupp, ?_⟩
  intro x hx
  have hp : ∀ᶠ y in 𝓝 x, y ∈ Metric.thickening (ε / 3) K :=
    Metric.isOpen_thickening.mem_nhds (Metric.self_subset_thickening (by linarith) K hx)
  filter_upwards [hp] with y hy
  exact (hOne y).mp (Metric.thickening_subset_cthickening _ K hy)

private theorem exists_global_bound_of_compact_support {a : Phys → ℝ}
    (ha : Continuous a) {K : Set Phys} (hK : IsCompact K) (hSupp : tsupport a ⊆ K) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x : Phys, ‖a x‖ ≤ M := by
  obtain ⟨R, hR⟩ := hK.exists_bound_of_continuousOn ha.continuousOn
  refine ⟨max 0 R, le_max_left 0 R, fun x => ?_⟩
  by_cases hx : x ∈ K
  · exact (hR x hx).trans (le_max_right 0 R)
  · rw [image_eq_zero_of_notMem_tsupport (fun h => hx (hSupp h)), norm_zero]
    exact le_max_left 0 R

private theorem extMul_memLp {r : ℕ} {B S : Set Phys} (hSub : S ⊆ B) (hS : MeasurableSet S)
    {a : Phys → ℝ} (ha : Continuous a) {M : ℝ} (hB : ∀ x, ‖a x‖ ≤ M)
    (g : Lp (Color r) 2 ((volume : Measure Phys).restrict S)) :
    MemLp (S.indicator fun x => a x • g x) 2 ((volume : Measure Phys).restrict B) := by
  have hMuS : ((volume : Measure Phys).restrict B).restrict S = (volume : Measure Phys).restrict S :=
    Measure.restrict_restrict_of_subset hSub
  have hLoc : MemLp (fun x => a x • g x) 2 ((volume : Measure Phys).restrict S) := by
    apply (Lp.memLp g).of_le_mul (c := M)
      (ha.aestronglyMeasurable.smul (Lp.aestronglyMeasurable g))
    exact ae_of_all _ fun x => (norm_smul _ _).trans_le
      (mul_le_mul_of_nonneg_right (hB x) (norm_nonneg _))
  rw [memLp_iff, eLpNorm_indicator_eq_eLpNorm_restrict hS, hMuS]
  exact hLoc.eLpNorm_lt_top

private def extMulFun {r : ℕ} {B S : Set Phys} (hSub : S ⊆ B) (hS : MeasurableSet S)
    {a : Phys → ℝ} (ha : Continuous a) {M : ℝ} (hB : ∀ x, ‖a x‖ ≤ M)
    (g : Lp (Color r) 2 ((volume : Measure Phys).restrict S)) :
    Lp (Color r) 2 ((volume : Measure Phys).restrict B) :=
  (extMul_memLp hSub hS ha hB g).toLp (S.indicator fun x => a x • g x)

private def extMulCLM {r : ℕ} {B S : Set Phys} (hSub : S ⊆ B) (hS : MeasurableSet S)
    {a : Phys → ℝ} (ha : Continuous a) {M : ℝ} (hM : 0 ≤ M) (hB : ∀ x, ‖a x‖ ≤ M) :
    Lp (Color r) 2 ((volume : Measure Phys).restrict S) →L[ℝ]
      Lp (Color r) 2 ((volume : Measure Phys).restrict B) :=
  LinearMap.mkContinuous
    { toFun := extMulFun hSub hS ha hB
      map_add' := fun g₁ g₂ => by
        have hMuS : ((volume : Measure Phys).restrict B).restrict S =
            (volume : Measure Phys).restrict S := Measure.restrict_restrict_of_subset hSub
        apply Lp.ext
        have hAdd : ∀ᵐ x ∂((volume : Measure Phys).restrict B),
            x ∈ S → (g₁ + g₂) x = ((g₁ : Phys → Color r) + (g₂ : Phys → Color r)) x :=
          (ae_restrict_iff' hS).mp (by rw [hMuS]; exact Lp.coeFn_add g₁ g₂)
        filter_upwards [(extMul_memLp hSub hS ha hB (g₁ + g₂)).coeFn_toLp,
          Lp.coeFn_add (extMulFun hSub hS ha hB g₁) (extMulFun hSub hS ha hB g₂),
          (extMul_memLp hSub hS ha hB g₁).coeFn_toLp,
          (extMul_memLp hSub hS ha hB g₂).coeFn_toLp, hAdd] with x h12 hSum h1 h2 ha_x
        change extMulFun hSub hS ha hB (g₁ + g₂) x =
          (extMulFun hSub hS ha hB g₁ + extMulFun hSub hS ha hB g₂) x
        rw [hSum, Pi.add_apply]
        change (extMul_memLp hSub hS ha hB (g₁ + g₂)).toLp _ x =
          (extMul_memLp hSub hS ha hB g₁).toLp _ x + (extMul_memLp hSub hS ha hB g₂).toLp _ x
        rw [h12, h1, h2]
        by_cases hx : x ∈ S
        · simp only [Set.indicator_of_mem hx, ha_x hx, Pi.add_apply, smul_add]
        · simp only [Set.indicator_of_notMem hx, add_zero]
      map_smul' := fun c g => by
        have hMuS : ((volume : Measure Phys).restrict B).restrict S =
            (volume : Measure Phys).restrict S := Measure.restrict_restrict_of_subset hSub
        apply Lp.ext
        dsimp only [RingHom.id_apply]
        have hSmul : ∀ᵐ x ∂((volume : Measure Phys).restrict B),
            x ∈ S → (c • g) x = (c • (g : Phys → Color r)) x :=
          (ae_restrict_iff' hS).mp (by rw [hMuS]; exact Lp.coeFn_smul c g)
        filter_upwards [(extMul_memLp hSub hS ha hB (c • g)).coeFn_toLp,
          Lp.coeFn_smul c (extMulFun hSub hS ha hB g),
          (extMul_memLp hSub hS ha hB g).coeFn_toLp, hSmul] with x hcg hSml hg hs_x
        change extMulFun hSub hS ha hB (c • g) x = (c • extMulFun hSub hS ha hB g) x
        rw [hSml, Pi.smul_apply]
        change (extMul_memLp hSub hS ha hB (c • g)).toLp _ x =
          c • (extMul_memLp hSub hS ha hB g).toLp _ x
        rw [hcg, hg]
        by_cases hx : x ∈ S
        · simp only [Set.indicator_of_mem hx, hs_x hx, Pi.smul_apply]
          exact smul_comm (a x) c (g x)
        · simp only [Set.indicator_of_notMem hx, smul_zero] }
    M fun g => by
      have hMuS : ((volume : Measure Phys).restrict B).restrict S =
          (volume : Measure Phys).restrict S := Measure.restrict_restrict_of_subset hSub
      change ‖extMulFun hSub hS ha hB g‖ ≤ M * ‖g‖
      rw [Lp.norm_def, Lp.norm_def]
      have hEq : eLpNorm (extMulFun hSub hS ha hB g) 2
            ((volume : Measure Phys).restrict B) =
          eLpNorm (fun x => a x • g x) 2 ((volume : Measure Phys).restrict S) := by
        unfold extMulFun
        rw [eLpNorm_congr_ae (extMul_memLp hSub hS ha hB g).coeFn_toLp,
          eLpNorm_indicator_eq_eLpNorm_restrict hS, hMuS]
      rw [hEq]
      have hPt : ∀ᵐ x ∂((volume : Measure Phys).restrict S), ‖a x • g x‖ ≤ M * ‖g x‖ :=
        ae_of_all _ fun x => (norm_smul _ _).trans_le
          (mul_le_mul_of_nonneg_right (hB x) (norm_nonneg _))
      have hE := eLpNorm_le_mul_eLpNorm_of_ae_le_mul
        (ha.aestronglyMeasurable.smul (Lp.aestronglyMeasurable g)) hPt 2
      have hf : ENNReal.ofReal M * eLpNorm g 2 ((volume : Measure Phys).restrict S) ≠ ⊤ :=
        ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.memLp g).eLpNorm_ne_top
      rw [← ENNReal.toReal_ofReal hM, ← ENNReal.toReal_mul]
      exact ENNReal.toReal_mono hf hE

private theorem extMulCLM_coeFn_of_ae {r : ℕ} {B S : Set Phys} (hSub : S ⊆ B)
    (hS : MeasurableSet S) {a : Phys → ℝ} (ha : Continuous a) (haSupp : tsupport a ⊆ S)
    {M : ℝ} (hM : 0 ≤ M) (hB : ∀ x, ‖a x‖ ≤ M)
    (g : Lp (Color r) 2 ((volume : Measure Phys).restrict S)) (f : Phys → Color r)
    (hgf : (fun x => g x) =ᵐ[(volume : Measure Phys).restrict S] f) :
    (fun x => extMulCLM hSub hS ha hM hB g x) =ᵐ[(volume : Measure Phys).restrict B]
      fun x => a x • f x := by
  have hMuS : ((volume : Measure Phys).restrict B).restrict S =
      (volume : Measure Phys).restrict S := Measure.restrict_restrict_of_subset hSub
  have hRestrict : ∀ᵐ x ∂((volume : Measure Phys).restrict B), x ∈ S → g x = f x :=
    (ae_restrict_iff' hS).mp (by rw [hMuS]; exact hgf)
  filter_upwards [(extMul_memLp hSub hS ha hB g).coeFn_toLp, hRestrict] with x hx hgx
  change (extMul_memLp hSub hS ha hB g).toLp (S.indicator fun y => a y • g y) x = a x • f x
  rw [hx]
  by_cases hxS : x ∈ S
  · rw [Set.indicator_of_mem hxS, hgx hxS]
  · rw [Set.indicator_of_notMem hxS,
      image_eq_zero_of_notMem_tsupport (fun h => hxS (haSupp h)), zero_smul]

private def smoothCompactExtMul {r : ℕ} {B S : Set Phys} (hSub : S ⊆ B) (hS : IsCompact S)
    {a : Phys → ℝ} (ha : ContDiff ℝ ∞ a) (haSupp : tsupport a ⊆ S) :
    Lp (Color r) 2 ((volume : Measure Phys).restrict S) →L[ℝ]
      Lp (Color r) 2 ((volume : Measure Phys).restrict B) :=
  let hBound := exists_global_bound_of_compact_support ha.continuous hS haSupp
  extMulCLM hSub hS.isClosed.measurableSet ha.continuous hBound.choose_spec.1 hBound.choose_spec.2

private theorem smoothCompactExtMul_coeFn_of_ae {r : ℕ} {B S : Set Phys}
    (hSub : S ⊆ B) (hS : IsCompact S) {a : Phys → ℝ} (ha : ContDiff ℝ ∞ a)
    (haSupp : tsupport a ⊆ S)
    (g : Lp (Color r) 2 ((volume : Measure Phys).restrict S)) (f : Phys → Color r)
    (hgf : (fun x => g x) =ᵐ[(volume : Measure Phys).restrict S] f) :
    (fun x => smoothCompactExtMul hSub hS ha haSupp g x) =ᵐ[(volume : Measure Phys).restrict B]
      fun x => a x • f x :=
  let hBound := exists_global_bound_of_compact_support ha.continuous hS haSupp
  extMulCLM_coeFn_of_ae hSub hS.isClosed.measurableSet ha.continuous haSupp
    hBound.choose_spec.1 hBound.choose_spec.2 g f hgf

private theorem coe_list_sum {ι : Type*} {r : ℕ} {μ : Measure Phys} (s : List ι)
    (q : ι → Lp (Color r) 2 μ) (f : ι → Phys → Color r)
    (hf : ∀ a ∈ s, (fun x => q a x) =ᵐ[μ] f a) :
    (fun x => (s.map q).sum x) =ᵐ[μ] fun x => (s.map fun a => f a x).sum := by
  induction s with
  | nil => exact Lp.coeFn_zero (Color r) 2 μ
  | cons a s ih =>
    have h₁ := hf a List.mem_cons_self
    have h₂ := ih fun b hb => hf b (List.mem_cons_of_mem _ hb)
    simp only [List.map_cons, List.sum_cons]
    filter_upwards [Lp.coeFn_add (q a) (s.map q).sum, h₁, h₂] with x hx hax hsx
    exact hx.trans (congrArg₂ (· + ·) hax hsx)

private theorem tendsto_list_sum {ι α E : Type*} [AddCommMonoid E] [TopologicalSpace E]
    [ContinuousAdd E] {l : Filter α} (s : List ι) (f : ι → α → E) (g : ι → E)
    (hf : ∀ a ∈ s, Tendsto (f a) l (𝓝 (g a))) :
    Tendsto (fun n => (s.map fun a => f a n).sum) l (𝓝 (s.map g).sum) := by
  induction s with
  | nil => simpa using tendsto_const_nhds
  | cons a s ih =>
    simp only [List.map_cons, List.sum_cons]
    exact (hf a List.mem_cons_self).add (ih fun b hb => hf b (List.mem_cons_of_mem _ hb))

private theorem ae_forall_mem_list {ι α : Type*} [MeasurableSpace α] {μ : Measure α} (s : List ι)
    (P : ι → α → Prop) (hP : ∀ a ∈ s, ∀ᵐ x ∂μ, P a x) :
    ∀ᵐ x ∂μ, ∀ a ∈ s, P a x := by
  induction s with
  | nil => exact ae_of_all _ fun _ _ h => by cases h
  | cons a s ih =>
    filter_upwards [hP a List.mem_cons_self, ih fun b hb => hP b (List.mem_cons_of_mem _ hb)]
      with x ha hs b hb
    rcases List.mem_cons.mp hb with rfl | hb'
    · exact ha
    · exact hs b hb'

private theorem physRead_mem_closedBall (z : Torus) :
    physRead z ∈ Metric.closedBall (0 : Phys) (2 * Real.pi) := by
  have hz :=
    (FourTorusPhysicalChartScalingAndFourier.original_four_torus_physical_box_scaled_fourier_measure.2.2.1 z).1
  rw [Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq]
  have hcoord (i : Fin 4) : ‖(physRead z) i‖ ^ 2 ≤ Real.pi ^ 2 := by
    have hi : |(physRead z).ofLp i| ≤ Real.pi := abs_le.mpr ⟨(hz i).1.le, (hz i).2⟩
    simpa only [Real.norm_eq_abs] using pow_le_pow_left₀ (abs_nonneg _) hi 2
  calc
    √(∑ i : Fin 4, ‖(physRead z) i‖ ^ 2)
        ≤ √(∑ _i : Fin 4, Real.pi ^ 2) :=
          Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ => hcoord i)
    _ = √((2 * Real.pi) ^ 2) := by
          congr 1
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
    _ = 2 * Real.pi := Real.sqrt_sq (by positivity)

theorem the_same_cutoff_local_weak_jets_have_one_compact_smooth_physical_core :
∀ r : ℕ,
  let E := EuclideanSpace ℝ (Fin 4);
  let A := EuclideanSpace ℝ (Fin r);
  let openBox : Set E := {x | ∀ i : Fin 4, x.ofLp i ∈ Set.Ioo (-Real.pi) Real.pi};
  let vol := (volume : Measure E);
  let d := fun i : Fin 4 => EuclideanSpace.single i (1 : ℝ);
  let δ := fun (v : E → A) (i : Fin 4) x => fderiv ℝ v x (d i);
  let Test := fun (O : Set E) (v : E → A) =>
    ContDiff ℝ ∞ v ∧ HasCompactSupport v ∧ tsupport v ⊆ O;
  let δword := fun (word : List (Fin 4)) (v : E → A) =>
    word.foldr (fun i v => fun x => δ v i x) v;
  ∀ (x₀ : E) (radius : ℝ), 0 < radius → Metric.closedBall x₀ radius ⊆ openBox →
    let B := Metric.ball x₀ radius;
    let μ := vol.restrict B;
    ∀ Q : Set E, IsCompact Q → Q ⊆ B →
    ∃ χ η : E → ℝ,
      ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧ tsupport χ ⊆ B ∧
      ContDiff ℝ ∞ η ∧ HasCompactSupport η ∧ tsupport η ⊆ B ∧
      (∀ x ∈ Q, χ =ᶠ[𝓝 x] (fun _ => 1)) ∧
      (∀ x ∈ tsupport χ, η =ᶠ[𝓝 x] (fun _ => 1)) ∧
      let diff := fun (i : Fin 4) (f : E → ℝ) x => fderiv ℝ f x (d i);
      let deriv := fun (word : List (Fin 4)) => word.foldr diff χ;
      let splits := fun (word : List (Fin 4)) =>
        word.foldr (fun i (s : List (List (Fin 4) × List (Fin 4))) =>
          (s.map fun p => (i :: p.1, p.2)) ++ (s.map fun p => (p.1, i :: p.2))) [([], [])];
      ∀ m : ℕ, ∃ C > (0 : ℝ),
        ∀ jets : List (Fin 4) → Lp A 2 μ,
          (∀ (word : List (Fin 4)) (i : Fin 4), word.length < m →
            ∀ v, Test B v →
              (∫ x : E, inner ℝ (jets (i :: word) x) (v x) ∂μ) =
                -(∫ x : E, inner ℝ (jets word x) (δ v i x) ∂μ)) →
          ∃ (localJets : List (Fin 4) → Lp A 2 μ) (v : ℕ → E → A)
            (approx : List (Fin 4) → ℕ → Lp A 2 μ),
            (∀ n, ContDiff ℝ ∞ (v n) ∧ HasCompactSupport (v n) ∧ tsupport (v n) ⊆ tsupport η) ∧
            (∀ word, word.length ≤ m →
              ((fun x : E => localJets word x) =ᵐ[μ] fun x =>
                ((splits word).map (fun p => (deriv p.1 x) • jets p.2 x)).sum) ∧
              ((fun x : E => localJets word x) =ᵐ[μ.restrict (tsupport χ)ᶜ] fun _ => 0) ∧
              ((fun x : E => localJets word x) =ᵐ[vol.restrict Q] fun x => jets word x) ∧
              (∀ n, (fun x : E => approx word n x) =ᵐ[μ] δword word (v n)) ∧
              Tendsto (approx word) atTop (𝓝 (localJets word))) ∧
            ∀ (k : ℕ) (i : Fin k → Fin 4), k ≤ m →
              ‖localJets (List.ofFn i)‖ ≤ C *
                ∑ j : Fin (m + 1), ∑ a : Fin j.val → Fin 4, ‖jets (List.ofFn a)‖
:= by
  intro r E A openBox vol d δ Test δword x₀ radius hrad hClosed B μ Q hQ hQB
  obtain ⟨χ, hχ_smooth, hχ_compact, hχ_tsupp, hχ_one⟩ :=
    exists_compact_cutoff_in_ball x₀ radius Q hQ hQB
  obtain ⟨η, hη_smooth, hη_compact, hη_tsupp, hη_one⟩ :=
    exists_compact_cutoff_in_ball x₀ radius (tsupport χ) hχ_compact hχ_tsupp
  refine ⟨χ, η, hχ_smooth, hχ_compact, hχ_tsupp, hη_smooth, hη_compact, hη_tsupp,
    hχ_one, hη_one, ?_⟩
  dsimp only
  intro m
  obtain ⟨C, hCpos, hB1407⟩ :=
    OriginalASDMeasuredOrderedJetsMultiplyByTheActualSmoothScalar.the_actual_local_scalar_multiplier_has_all_ordered_weak_jets_and_a_fixed_bound
      r Set.univ x₀ radius isOpen_univ hrad (subset_univ _) χ hχ_smooth.contDiffOn m
  refine ⟨C, hCpos, ?_⟩
  intro jets hWeak
  obtain ⟨localJets, hLocalSplit, hLocalWeak, hLocalBound⟩ := hB1407 jets hWeak
  have hLocalZero (word : Word) (hw : word.length ≤ m) :
      (fun x : E => localJets word x) =ᵐ[μ.restrict (tsupport χ)ᶜ] fun _ => 0 := by
    filter_upwards [ae_restrict_of_ae (hLocalSplit word hw),
      ae_restrict_mem (isClosed_tsupport χ).isOpen_compl.measurableSet] with x hSplit hx
    rw [hSplit]
    have hχ0 : χ =ᶠ[𝓝 x] fun _ => (0 : ℝ) := notMem_tsupport_iff_eventuallyEq.mp hx
    refine list_sum_zero _ _ fun p _ => ?_
    have hp0 : wordDeriv p.1 χ x = 0 := by
      have hg := (wordDeriv_germ hχ0 p.1).eq_of_nhds
      rw [wordDeriv_zero] at hg
      exact hg
    change wordDeriv p.1 χ x • jets p.2 x = 0
    rw [hp0, zero_smul]
  have hLocalOnQ (word : Word) (hw : word.length ≤ m) :
      (fun x : E => localJets word x) =ᵐ[vol.restrict Q] fun x => jets word x := by
    have hMuQ : μ.restrict Q = vol.restrict Q := Measure.restrict_restrict_of_subset hQB
    have hSplitQ : (fun x : E => localJets word x) =ᵐ[vol.restrict Q]
        fun x => ((wordSplits word).map fun p => wordDeriv p.1 χ x • jets p.2 x).sum := by
      rw [← hMuQ]
      exact ae_restrict_of_ae (hLocalSplit word hw)
    filter_upwards [hSplitQ, ae_restrict_mem hQ.isClosed.measurableSet] with x hSplit hxQ
    rw [hSplit]
    refine wordSplits_sum_at_const_one (fun w => wordDeriv w χ x) ?_ ?_ (fun w => jets w x) word
    · exact (hχ_one x hxQ).eq_of_nhds
    · intro w hwNe
      have hg := (wordDeriv_germ (hχ_one x hxQ) w).eq_of_nhds
      rw [wordDeriv_const_of_ne_nil (1 : ℝ) hwNe] at hg
      exact hg
  -- Transfer localJets to the 4-torus via B1174 on K_eta = tsupport η.
  let K_eta : Set E := tsupport η
  have hMuK_eta : μ.restrict K_eta = vol.restrict K_eta :=
    Measure.restrict_restrict_of_subset hη_tsupp
  let L : E ≃L[ℝ] E := ContinuousLinearEquiv.refl ℝ E
  have hDet : LinearMap.det L.toLinearEquiv.toLinearMap = 1 := LinearMap.det_id
  have hJac : 0 < |LinearMap.det L.toLinearEquiv.toLinearMap| := by
    rw [hDet, abs_one]
    exact zero_lt_one
  have hCoordId : (fun x : E => (0 : E) + L x) = id := funext fun x => zero_add x
  have hVolMap : Measure.map (fun x : E => (0 : E) + L x) (volume : Measure E) =
      ENNReal.ofReal (|LinearMap.det L.toLinearEquiv.toLinearMap|⁻¹) • (volume : Measure E) := by
    rw [hCoordId, Measure.map_id, hDet, abs_one, inv_one, ENNReal.ofReal_one, one_smul]
  have hK_eta_box : K_eta ⊆ (fun x : E => (0 : E) + L x) ''
      {x : E | ∀ i : Fin 4, x.ofLp i ∈ Ioc (-Real.pi) Real.pi} := by
    intro x hx
    have hxOpen : x ∈ openBox := hClosed (Metric.ball_subset_closedBall (hη_tsupp hx))
    exact ⟨x, fun i => Ioo_subset_Ioc_self (hxOpen i), zero_add x⟩
  obtain ⟨hEmb, hMap, hLeft, _, read, ret, hRead, _, _, _, hComp, _, _, _, hWeak1174⟩ :=
    OriginalASDAffineHaarReturnPreservesTheActualRestrictedWeakPairing.actual_affine_return_and_read_preserve_the_same_restricted_weak_test_pairing
      A (0 : E) L hJac hVolMap K_eta hη_compact hK_eta_box
  have hChartEq : ((fun x : E => (0 : E) + L x) ∘ physRead) = physRead :=
    funext fun z => zero_add (physRead z)
  rw [hChartEq] at hEmb hMap hLeft hWeak1174
  let mass : ℝ := ((2 * Real.pi) ^ 4)⁻¹ * |LinearMap.det L.toLinearEquiv.toLinearMap|⁻¹
  have hMass : 0 < mass :=
    mul_pos (inv_pos.mpr (pow_pos (mul_pos (by norm_num) Real.pi_pos) 4)) (inv_pos.mpr hJac)
  have hMassNe : ENNReal.ofReal mass ≠ 0 := (ENNReal.ofReal_pos.mpr hMass).ne'
  have hMemQ (w : Word) : MemLp (localJets w) 2 (vol.restrict K_eta) := by
    rw [← hMuK_eta]
    exact (Lp.memLp (localJets w)).restrict K_eta
  let localJetsQ (w : Word) : Lp A 2 (vol.restrict K_eta) := (hMemQ w).toLp (localJets w)
  have hLocalJetsQ_coe (w : Word) :
      (fun x : E => localJetsQ w x) =ᵐ[vol.restrict K_eta] fun x => localJets w x :=
    (hMemQ w).coeFn_toLp
  have hPairTorus (w : Word) (φ : E → A) (hφ : ContDiff ℝ ∞ φ) :
      (∫ z : Torus, inner ℝ (ret (localJetsQ w) z) (φ (physRead z)) ∂torusVolume) =
        mass * ∫ x : E, inner ℝ (localJetsQ w x) (φ x) ∂(vol.restrict K_eta) := by
    obtain ⟨R1, hR1⟩ := hη_compact.exists_bound_of_continuousOn hφ.continuous.continuousOn
    have : IsFiniteMeasure (vol.restrict K_eta) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact hη_compact.measure_lt_top⟩
    have hMemPsi : MemLp φ 2 (vol.restrict K_eta) := by
      apply (memLp_const R1 : MemLp (fun _ : E => R1) 2 (vol.restrict K_eta)).mono'
        hφ.continuous.aestronglyMeasurable
      filter_upwards [ae_restrict_mem hη_compact.isClosed.measurableSet] with x hx
      exact hR1 x hx
    let psi : Lp A 2 (vol.restrict K_eta) := hMemPsi.toLp φ
    have hPsi : (fun x => psi x) =ᵐ[vol.restrict K_eta] φ := hMemPsi.coeFn_toLp
    obtain ⟨R2, hR2⟩ :=
      (isCompact_closedBall (0 : E) (2 * Real.pi)).exists_bound_of_continuousOn
        hφ.continuous.continuousOn
    have hMemPhi : MemLp (fun z : Torus => φ (physRead z)) 2 torusVolume := by
      apply (memLp_const R2 : MemLp (fun _ : Torus => R2) 2 torusVolume).mono'
        (hφ.continuous.aestronglyMeasurable.comp_measurable hEmb.measurable)
      exact ae_of_all _ fun z => hR2 (physRead z) (physRead_mem_closedBall z)
    let phi : Lp A 2 torusVolume := hMemPhi.toLp (fun z => φ (physRead z))
    have hPhi : (fun z => phi z) =ᵐ[torusVolume] fun z => φ (physRead z) := hMemPhi.coeFn_toLp
    have hPsiPull : (fun z : Torus => psi (physRead z)) =ᵐ[torusVolume.restrict (physRead ⁻¹' K_eta)]
        fun z => φ (physRead z) := by
      have hMapPsi : ∀ᵐ x ∂Measure.map physRead (torusVolume.restrict (physRead ⁻¹' K_eta)),
          psi x = φ x := by
        rw [hMap.map_eq, Measure.ae_ennreal_smul_measure_eq hMassNe]
        exact hPsi
      exact (hEmb.ae_map_iff (p := fun x => psi x = φ x)).mp hMapPsi
    have hMatch : (fun z : Torus => phi z) =ᵐ[torusVolume.restrict (physRead ⁻¹' K_eta)]
        fun z => psi (physRead z) := by
      filter_upwards [ae_restrict_of_ae hPhi, hPsiPull] with z h1 h2
      exact h1.trans h2.symm
    have hEq := (hWeak1174 (localJetsQ w) psi phi hMatch).2.2
    calc
      (∫ z : Torus, inner ℝ (ret (localJetsQ w) z) (φ (physRead z)) ∂torusVolume)
          = ∫ z : Torus, inner ℝ (ret (localJetsQ w) z) (phi z) ∂torusVolume := by
              apply integral_congr_ae
              filter_upwards [hPhi] with z hz
              rw [hz]
      _ = mass * ∫ x : E, inner ℝ (localJetsQ w x) (psi x) ∂(vol.restrict K_eta) := hEq
      _ = mass * ∫ x : E, inner ℝ (localJetsQ w x) (φ x) ∂(vol.restrict K_eta) := by
              congr 1
              apply integral_congr_ae
              filter_upwards [hPsi] with x hx
              rw [hx]
  have hPairLocal (w : Word) (hw : w.length ≤ m) (φ₁ φ₂ : E → A)
      (hAgree : ∀ x ∈ tsupport χ, φ₁ x = φ₂ x) :
      (∫ x : E, inner ℝ (localJetsQ w x) (φ₁ x) ∂(vol.restrict K_eta)) =
        ∫ x : E, inner ℝ (localJets w x) (φ₂ x) ∂μ := by
    have h1 : (∫ x : E, inner ℝ (localJetsQ w x) (φ₁ x) ∂(vol.restrict K_eta)) =
        ∫ x : E, inner ℝ (localJets w x) (φ₁ x) ∂(μ.restrict K_eta) := by
      rw [hMuK_eta]
      apply integral_congr_ae
      filter_upwards [hLocalJetsQ_coe w] with x hx
      rw [hx]
    rw [h1, ← integral_indicator hη_compact.isClosed.measurableSet]
    apply integral_congr_ae
    have hZeroOut : ∀ᵐ x ∂μ, x ∉ tsupport χ → localJets w x = 0 :=
      (ae_restrict_iff' (isClosed_tsupport χ).isOpen_compl.measurableSet).mp (hLocalZero w hw)
    filter_upwards [hZeroOut] with x hx0
    by_cases hxχ : x ∈ tsupport χ
    · have hxη : x ∈ K_eta := by
        have h1x : η x = 1 := (hη_one x hxχ).eq_of_nhds
        exact subset_tsupport η (by simp [Function.mem_support, h1x])
      rw [Set.indicator_of_mem hxη, hAgree x hxχ]
    · have hz : localJets w x = 0 := hx0 hxχ
      by_cases hxη : x ∈ K_eta
      · rw [Set.indicator_of_mem hxη, hz, inner_zero_left, inner_zero_left]
      · rw [Set.indicator_of_notMem hxη, hz, inner_zero_left]
  -- Apply AGY50 to the torus-returned ordered weak jets.
  have hWeakTorus :
      ∀ (word : Word) (i : Fin 4), word.length < m →
        ∀ φ : E → A, ContDiff ℝ ∞ φ →
          (∀ k : Fin 4 → ℤ, ∀ x : E,
            φ (x + WithLp.toLp 2 fun j => (2 * Real.pi) * (k j : ℝ)) = φ x) →
          (∫ z : Torus, inner ℝ (ret (localJetsQ (i :: word)) z) (φ (physRead z)) ∂torusVolume) =
            -(∫ z : Torus, inner ℝ (ret (localJetsQ word) z)
              (fderiv ℝ φ (physRead z) (d i)) ∂torusVolume) := by
    intro word i hlt φ hφ _
    let ψ : E → A := fun x => η x • φ x
    have hψ_test : Test B ψ :=
      ⟨hη_smooth.smul hφ,
        hη_compact.of_isClosed_subset (isClosed_tsupport ψ) (tsupport_smul_subset_left η φ),
        (tsupport_smul_subset_left η φ).trans hη_tsupp⟩
    have hAgree0 : ∀ x ∈ tsupport χ, φ x = ψ x := by
      intro x hx
      change φ x = η x • φ x
      rw [(hη_one x hx).eq_of_nhds, one_smul]
    have hAgree1 : ∀ x ∈ tsupport χ, dirDeriv i φ x = dirDeriv i ψ x := by
      intro x hx
      have hGerm : ψ =ᶠ[𝓝 x] φ := by
        filter_upwards [hη_one x hx] with y hy
        change η y • φ y = φ y
        rw [hy, one_smul]
      change fderiv ℝ φ x (basisDir i) = fderiv ℝ ψ x (basisDir i)
      rw [hGerm.fderiv_eq (𝕜 := ℝ)]
    have hLocalWeak' :
        (∫ x : E, inner ℝ (localJets (i :: word) x) (ψ x) ∂μ) =
          -(∫ x : E, inner ℝ (localJets word x) (dirDeriv i ψ x) ∂μ) :=
      hLocalWeak word i hlt ψ hψ_test
    change (∫ z : Torus, inner ℝ (ret (localJetsQ (i :: word)) z) (φ (physRead z)) ∂torusVolume) =
      -(∫ z : Torus, inner ℝ (ret (localJetsQ word) z) (dirDeriv i φ (physRead z)) ∂torusVolume)
    rw [hPairTorus (i :: word) φ hφ,
      hPairTorus word (dirDeriv i φ) (dirDeriv_smooth hφ i),
      hPairLocal (i :: word) hlt φ ψ hAgree0,
      hPairLocal word hlt.le (dirDeriv i φ) (dirDeriv i ψ) hAgree1,
      hLocalWeak', mul_neg]
  obtain ⟨v_per, approx_per, hSmooth_per, hVal_per, _, hLim_per⟩ :=
    OriginalASDPeriodicFiniteFourierCoresApproximateEveryActualOrderedJet.the_same_periodic_scalar_and_all_finite_ordered_weak_jets_have_one_smooth_fourier_core_sequence
      r m (fun word => ret (localJetsQ word)) hWeakTorus
  -- Pull the smooth periodic approximants back to B and multiply by η.
  let v (n : ℕ) (x : E) : A := η x • v_per n x
  let approx (word : Word) (n : ℕ) : Lp A 2 μ :=
    ((wordSplits word).map fun p =>
      smoothCompactExtMul hη_tsupp hη_compact (wordDeriv_smooth hη_smooth p.1)
        (tsupport_wordDeriv_subset η p.1) (read (approx_per p.2 n))).sum
  refine ⟨localJets, v, approx, ?_, ?_, hLocalBound⟩
  · intro n
    refine ⟨hη_smooth.smul (hSmooth_per n).1, ?_, tsupport_smul_subset_left η (v_per n)⟩
    exact hη_compact.of_isClosed_subset (isClosed_tsupport (v n))
      (tsupport_smul_subset_left η (v_per n))
  · intro word hw
    refine ⟨hLocalSplit word hw, hLocalZero word hw, hLocalOnQ word hw, ?_, ?_⟩
    · intro n
      have hReadVal (w : Word) (hww : w.length ≤ m) :
          (fun x : E => read (approx_per w n) x) =ᵐ[vol.restrict K_eta]
            wordDeriv w (v_per n) := by
        let chartInv := fun x : E =>
          fun j : Fin 4 => (((L.symm (x - (0 : E))).ofLp j / (2 * Real.pi) : ℝ) : UnitAddCircle)
        have hLeft' : ∀ z : Torus, chartInv (physRead z) = z := hLeft
        have hRead' : (fun x : E => read (approx_per w n) x) =ᵐ[vol.restrict K_eta]
            fun x => approx_per w n (chartInv x) := hRead (approx_per w n)
        have hOnU : ∀ᵐ z ∂(torusVolume.restrict (physRead ⁻¹' K_eta)),
            approx_per w n (chartInv (physRead z)) = wordDeriv w (v_per n) (physRead z) := by
          filter_upwards [ae_restrict_of_ae (hVal_per w hww n)] with z hz
          rw [hLeft' z]
          exact hz
        have hOnMap : ∀ᵐ x ∂Measure.map physRead (torusVolume.restrict (physRead ⁻¹' K_eta)),
            approx_per w n (chartInv x) = wordDeriv w (v_per n) x :=
          (hEmb.ae_map_iff
            (p := fun x => approx_per w n (chartInv x) = wordDeriv w (v_per n) x)).mpr hOnU
        rw [hMap.map_eq, Measure.ae_ennreal_smul_measure_eq hMassNe] at hOnMap
        filter_upwards [hRead', hOnMap] with x h1 h2
        exact h1.trans h2
      have hSumVal := coe_list_sum (wordSplits word)
        (fun p => smoothCompactExtMul hη_tsupp hη_compact (wordDeriv_smooth hη_smooth p.1)
          (tsupport_wordDeriv_subset η p.1) (read (approx_per p.2 n)))
        (fun p x => wordDeriv p.1 η x • wordDeriv p.2 (v_per n) x)
        (fun p hp => smoothCompactExtMul_coeFn_of_ae hη_tsupp hη_compact
          (wordDeriv_smooth hη_smooth p.1) (tsupport_wordDeriv_subset η p.1)
          (read (approx_per p.2 n)) (wordDeriv p.2 (v_per n))
          (hReadVal p.2 ((wordSplits_lengths word p hp).2.trans hw)))
      filter_upwards [hSumVal] with x hx
      rw [hx]
      exact (congrFun (wordDeriv_smul hη_smooth (hSmooth_per n).1 word) x).symm
    · have hPieceLim (p : Word × Word) (hp : p ∈ wordSplits word) :
          Tendsto (fun n => smoothCompactExtMul hη_tsupp hη_compact
            (wordDeriv_smooth hη_smooth p.1) (tsupport_wordDeriv_subset η p.1)
            (read (approx_per p.2 n))) atTop
            (𝓝 (smoothCompactExtMul hη_tsupp hη_compact
              (wordDeriv_smooth hη_smooth p.1) (tsupport_wordDeriv_subset η p.1)
              (localJetsQ p.2))) := by
        have hReadLim : Tendsto (fun n => read (approx_per p.2 n)) atTop (𝓝 (localJetsQ p.2)) := by
          have h1 := (read.continuous.tendsto _).comp
            (hLim_per p.2 ((wordSplits_lengths word p hp).2.trans hw))
          have hId : read (ret (localJetsQ p.2)) = localJetsQ p.2 :=
            DFunLike.congr_fun hComp (localJetsQ p.2)
          rw [hId] at h1
          exact h1
        exact ((smoothCompactExtMul hη_tsupp hη_compact (wordDeriv_smooth hη_smooth p.1)
          (tsupport_wordDeriv_subset η p.1)).continuous.tendsto _).comp hReadLim
      have hLim := tendsto_list_sum (wordSplits word)
        (fun p n => smoothCompactExtMul hη_tsupp hη_compact
          (wordDeriv_smooth hη_smooth p.1) (tsupport_wordDeriv_subset η p.1)
          (read (approx_per p.2 n)))
        (fun p => smoothCompactExtMul hη_tsupp hη_compact
          (wordDeriv_smooth hη_smooth p.1) (tsupport_wordDeriv_subset η p.1)
          (localJetsQ p.2))
        hPieceLim
      have hLimEq : ((wordSplits word).map fun p =>
          smoothCompactExtMul hη_tsupp hη_compact (wordDeriv_smooth hη_smooth p.1)
            (tsupport_wordDeriv_subset η p.1) (localJetsQ p.2)).sum = localJets word := by
        apply Lp.ext
        have hSumCoe := coe_list_sum (wordSplits word)
          (fun p => smoothCompactExtMul hη_tsupp hη_compact (wordDeriv_smooth hη_smooth p.1)
            (tsupport_wordDeriv_subset η p.1) (localJetsQ p.2))
          (fun p x => wordDeriv p.1 η x • localJets p.2 x)
          (fun p _ => smoothCompactExtMul_coeFn_of_ae hη_tsupp hη_compact
            (wordDeriv_smooth hη_smooth p.1) (tsupport_wordDeriv_subset η p.1)
            (localJetsQ p.2) (fun x => localJets p.2 x) (hLocalJetsQ_coe p.2))
        have hZeroAll : ∀ᵐ x ∂μ, ∀ p ∈ wordSplits word, x ∉ tsupport χ → localJets p.2 x = 0 :=
          ae_forall_mem_list (wordSplits word) (fun p x => x ∉ tsupport χ → localJets p.2 x = 0)
            fun p hp => (ae_restrict_iff' (isClosed_tsupport χ).isOpen_compl.measurableSet).mp
              (hLocalZero p.2 ((wordSplits_lengths word p hp).2.trans hw))
        have hZeroSelf : ∀ᵐ x ∂μ, x ∉ tsupport χ → localJets word x = 0 :=
          (ae_restrict_iff' (isClosed_tsupport χ).isOpen_compl.measurableSet).mp
            (hLocalZero word hw)
        filter_upwards [hSumCoe, hZeroAll, hZeroSelf] with x hSum hZAll hZSelf
        rw [hSum]
        by_cases hxχ : x ∈ tsupport χ
        · refine wordSplits_sum_at_const_one (fun w => wordDeriv w η x) ?_ ?_
            (fun w => localJets w x) word
          · exact (hη_one x hxχ).eq_of_nhds
          · intro w hwNe
            have hg := (wordDeriv_germ (hη_one x hxχ) w).eq_of_nhds
            rw [wordDeriv_const_of_ne_nil (1 : ℝ) hwNe] at hg
            exact hg
        · rw [hZSelf hxχ]
          exact list_sum_zero _ _ fun p hp => by rw [hZAll p hp hxχ, smul_zero]
      rwa [hLimEq] at hLim

end KnotHolonomy.ProofExecution20261113.OriginalASDCompactLocalWeakJetsHaveOneSmoothPhysicalCore
