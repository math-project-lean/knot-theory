import KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredOrderedJetsMultiplyByTheActualSmoothScalar
import KnotHolonomy.ProofExecution20261113.OriginalASDFirstOrderConnectionProductsHaveTheirActualOrderedSobolevJets
import KnotHolonomy.ProofExecution20261113.OriginalASDZeroOrderConnectionProductsHaveTheirActualOrderedSobolevJets

noncomputable section
open Set Filter MeasureTheory Function
open scoped ContDiff BigOperators ENNReal InnerProductSpace _root_.Topology Matrix.Norms.Elementwise
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 22000000
namespace KnotHolonomy.ProofExecution20261113.OriginalASDSmoothMatrixCoefficientsMultiplyTheSameOrderedWeakJets

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B1433:{stage}:TIMING_ONLY {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  let path ← IO.getEnv "B1433_AUTHOR_BOUNDARIES"
  let path := path.orElse fun _ =>
    if cwd.fileName == some "s" then some ".lake/build/log_4fdecae83b5a_B1433_BOUNDARIES.log" else none
  if let some path := path then
    IO.FS.withFile path .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "ACTUAL_IMPORTS_READY"


private abbrev X := EuclideanSpace ℝ (Fin 4)
private abbrev Word := List (Fin 4)
private abbrev basisVector (i : Fin 4) : X := EuclideanSpace.single i (1 : ℝ)
private abbrev coordDerivative {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (i : Fin 4) (f : X → F) (x : X) := fderiv ℝ f x (basisVector i)
private abbrev orderedDerivative {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (a : X → F) (w : Word) := w.foldr coordDerivative a

private def orderedSplits (w : Word) : List (Word × Word) :=
  w.foldr (fun i s => (s.map fun p => (i :: p.1,p.2)) ++ (s.map fun p => (p.1,i :: p.2))) [([],[])]

private theorem smooth_coefficient_extension {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (U : Set X) (p : X) (r : ℝ)
    (hU : IsOpen U) (hsub : Metric.closedBall p r ⊆ U)
    (a : X → F) (ha : ContDiffOn ℝ ∞ a U) :
    ∃ a' : X → F, ContDiff ℝ ∞ a' ∧
      ∀ x ∈ Metric.closedBall p r, a' =ᶠ[𝓝 x] a := by
  let K := Metric.closedBall p r
  obtain ⟨ε,hε,hεU⟩ := (isCompact_closedBall p r).exists_thickening_subset_open hU hsub
  let V := Metric.thickening (2*ε/3) K
  let T := Metric.cthickening (ε/3) K
  have hTV : T ⊆ V := Metric.cthickening_subset_thickening' (by linarith) (by linarith) K
  obtain ⟨χ,hSmooth,_,hSupport,hOne⟩ :=
    exists_contDiff_support_eq_eq_one_iff (n := (⊤ : ℕ∞)) Metric.isOpen_thickening Metric.isClosed_cthickening hTV
  have hχ : tsupport χ ⊆ U := by
    change closure (Function.support χ) ⊆ U
    rw [hSupport]
    exact (Metric.closure_thickening_subset_cthickening _ K).trans
      ((Metric.cthickening_subset_thickening' hε (by linarith) K).trans hεU)
  let a' : X → F := fun x => χ x • a x
  refine ⟨a',?_,?_⟩
  · apply contDiff_iff_contDiffAt.mpr
    intro x
    by_cases hx : x ∈ U
    · exact hSmooth.contDiffAt.smul ((ha x hx).contDiffAt (hU.mem_nhds hx))
    · have hxs : x ∉ tsupport χ := fun hh => hx (hχ hh)
      apply (contDiffAt_const (c := (0 : F))).congr_of_eventuallyEq
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hxs] with y hy
      change χ y • a y = 0
      rw [show χ y = 0 from hy,zero_smul]
  · intro x hx
    have hp : ∀ᶠ y in 𝓝 x, y ∈ Metric.thickening (ε/3) K :=
      Metric.isOpen_thickening.mem_nhds (Metric.self_subset_thickening (by linarith) K hx)
    filter_upwards [hp] with y hy
    change χ y • a y = a y
    rw [(hOne y).mp (Metric.thickening_subset_cthickening _ K hy),one_smul]

private theorem orderedDerivative_smooth {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {a : X → F} (ha : ContDiff ℝ ∞ a) (w : Word) :
    ContDiff ℝ ∞ (orderedDerivative a w) := by
  induction w with
  | nil => exact ha
  | cons i w ih => exact (ih.fderiv_right (by simp)).clm_apply contDiff_const

private theorem orderedDerivative_germ {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {a b : X → F} {x : X}
    (h : a =ᶠ[𝓝 x] b) (w : Word) :
    orderedDerivative a w =ᶠ[𝓝 x] orderedDerivative b w := by
  induction w with
  | nil => exact h
  | cons i w ih =>
    filter_upwards [ih.fderiv (𝕜 := ℝ)] with y hy
    exact DFunLike.congr_fun hy (basisVector i)

private theorem orderedSplits_lengths (w : Word) (p : Word × Word)
    (hp : p ∈ orderedSplits w) : p.1.length ≤ w.length ∧ p.2.length ≤ w.length := by
  induction w generalizing p with
  | nil =>
      have h : p = ([],[]) := List.mem_singleton.mp hp
      subst p
      exact ⟨le_rfl,le_rfl⟩
  | cons i w ih =>
      change p ∈ (orderedSplits w).map (fun q => (i :: q.1,q.2)) ++
        (orderedSplits w).map (fun q => (q.1,i :: q.2)) at hp
      rcases List.mem_append.mp hp with hp | hp
      · obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
        exact ⟨Nat.succ_le_succ (ih q hq).1,Nat.le_succ_of_le (ih q hq).2⟩
      · obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
        exact ⟨Nat.le_succ_of_le (ih q hq).1,Nat.succ_le_succ (ih q hq).2⟩

private theorem orderedSplits_count (w : Word) : (orderedSplits w).length = 2 ^ w.length := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    change ((orderedSplits w).map (fun q => (i :: q.1,q.2)) ++
      (orderedSplits w).map (fun q => (q.1,i :: q.2))).length = 2^(w.length+1)
    simp only [List.length_append,List.length_map,ih,pow_succ,Nat.mul_two]

private theorem each_word_le_word_sum (n : ℕ) (f : Word → ℝ) (hf : ∀ w, 0 ≤ f w)
    (w : Word) (hw : w.length ≤ n) :
    f w ≤ ∑ k : Fin (n+1), ∑ j : Fin k.val → Fin 4, f (List.ofFn j) := by
  let k : Fin (n+1) := ⟨w.length,Nat.lt_succ_of_le hw⟩
  have h₁ : f (List.ofFn w.get) ≤ ∑ j : Fin k.val → Fin 4, f (List.ofFn j) :=
    Finset.single_le_sum (f := fun j : Fin k.val → Fin 4 => f (List.ofFn j))
      (fun j _ => hf _) (Finset.mem_univ w.get)
  rw [List.ofFn_get] at h₁
  refine h₁.trans ?_
  exact Finset.single_le_sum
    (f := fun k : Fin (n+1) => ∑ j : Fin k.val → Fin 4, f (List.ofFn j))
    (fun k _ => Finset.sum_nonneg fun j _ => hf _) (Finset.mem_univ k)

run_cmd recordBoundary "ACTUAL_OPERATOR_PLATEAU_PRESERVES_EVERY_WORD_AND_SPLIT_MULTIPLICITY"

private abbrev CompactTest {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (S : Set X) (v : X → F) := ContDiff ℝ ∞ v ∧ HasCompactSupport v ∧ tsupport v ⊆ S

private def pairing {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] (μ : Measure X) (f v : X → F) : ℝ := ∫ x, inner ℝ (f x) (v x) ∂μ

private abbrev Weak {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] (μ : Measure X) (S : Set X) (i : Fin 4) (f df : X → F) :=
  ∀ v, CompactTest S v → pairing μ df v = -pairing μ f (coordDerivative i v)

private theorem pair_ae {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {μ : Measure X} {f f' : X → F}
    (h : f =ᵐ[μ] f') (v : X → F) : pairing μ f v = pairing μ f' v :=
  integral_congr_ae (h.mono fun x hx => congrArg (fun z => inner ℝ z (v x)) hx)


section Products

variable {A F : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

private theorem operator_product_memLp {μ : Measure X} (a : X → A →L[ℝ] F)
    (ha : Continuous a) (u : Lp A 2 μ) {M : ℝ} (hM : ∀ᵐ x ∂μ, ‖a x‖ ≤ M) :
    MemLp (fun x => a x (u x)) 2 μ := by
  apply (Lp.memLp u).of_le_mul (c := M)
    ((continuous_fst.clm_apply continuous_snd :
          Continuous (fun p : (A →L[ℝ] F) × A => p.1 p.2)).comp_aestronglyMeasurable
        (ha.aestronglyMeasurable.prodMk (Lp.aestronglyMeasurable u)))
  filter_upwards [hM] with x hx
  exact ((a x).le_opNorm (u x)).trans (mul_le_mul_of_nonneg_right hx (norm_nonneg _))

private theorem operator_product_bound {μ : Measure X} (a : X → A →L[ℝ] F)
    (u : Lp A 2 μ) (y : Lp F 2 μ) (hy : (fun x => y x) =ᵐ[μ] (fun x => a x (u x)))
    {M : ℝ} (hM : 0 ≤ M) (hB : ∀ᵐ x ∂μ, ‖a x‖ ≤ M) :
    ‖y‖ ≤ M * ‖u‖ := by
  have hPt : ∀ᵐ x ∂μ, ‖y x‖ ≤ M * ‖u x‖ := by
    filter_upwards [hB,hy] with x hx he
    rw [he]
    exact ((a x).le_opNorm (u x)).trans (mul_le_mul_of_nonneg_right hx (norm_nonneg _))
  have hE := eLpNorm_le_mul_eLpNorm_of_ae_le_mul (Lp.aestronglyMeasurable y) hPt 2
  have hf : ENNReal.ofReal M * eLpNorm u 2 μ ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.memLp u).eLpNorm_ne_top
  rw [Lp.norm_def,Lp.norm_def,
    ← ENNReal.toReal_ofReal hM,← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono hf hE

end Products

section Pairings

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

omit [InnerProductSpace ℝ F] in
private theorem coe_list_sum {ι : Type} {μ : Measure X} (s : List ι)
    (q : ι → Lp F 2 μ) (f : ι → X → F)
    (hf : ∀ a ∈ s, (fun x => q a x) =ᵐ[μ] f a) :
    (fun x => (s.map q).sum x) =ᵐ[μ] (fun x => (s.map fun a => f a x).sum) := by
  induction s with
  | nil => exact Lp.coeFn_zero F 2 μ
  | cons a s ih =>
      have h₁ := hf a List.mem_cons_self
      have h₂ := ih fun b hb => hf b (List.mem_cons_of_mem _ hb)
      simp only [List.map_cons,List.sum_cons]
      filter_upwards [Lp.coeFn_add (q a) (s.map q).sum,h₁,h₂] with x hx hax hsx
      exact hx.trans (congrArg₂ (· + ·) hax hsx)

omit [InnerProductSpace ℝ F] in
private theorem memLp_list_sum {ι : Type} {μ : Measure X} (s : List ι)
    (f : ι → X → F) (hf : ∀ a ∈ s, MemLp (f a) 2 μ) :
    MemLp (fun x => (s.map (fun a => f a x)).sum) 2 μ := by
  induction s with
  | nil => exact MemLp.zero
  | cons a s ih =>
      simp only [List.map_cons,List.sum_cons]
      exact (hf a List.mem_cons_self).add (ih fun b hb => hf b (List.mem_cons_of_mem _ hb))

private theorem pair_integrable {μ : Measure X} {f v : X → F}
    (hf : MemLp f 2 μ) (hv : MemLp v 2 μ) :
    Integrable (fun x => inner ℝ (f x) (v x)) μ :=
  (hf.norm.integrable_mul hv.norm).mono' (hf.aestronglyMeasurable.inner hv.aestronglyMeasurable)
    (Eventually.of_forall fun x => norm_inner_le_norm (f x) (v x))

private theorem pair_add_left {μ : Measure X} {f g v : X → F}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) (hv : MemLp v 2 μ) :
    pairing μ (fun x => f x + g x) v = pairing μ f v + pairing μ g v := by
  unfold pairing
  simp only [inner_add_left]
  exact integral_add (pair_integrable hf hv) (pair_integrable hg hv)

private theorem pair_add_right {μ : Measure X} {f v z : X → F}
    (hf : MemLp f 2 μ) (hv : MemLp v 2 μ) (hz : MemLp z 2 μ) :
    pairing μ f (fun x => v x + z x) = pairing μ f v + pairing μ f z := by
  unfold pairing
  simp only [inner_add_right]
  exact integral_add (pair_integrable hf hv) (pair_integrable hf hz)

private theorem test_memLp {μ : Measure X} [IsFiniteMeasureOnCompacts μ]
    {S : Set X} {v : X → F} (hv : CompactTest S v) : MemLp v 2 μ :=
  hv.1.continuous.memLp_of_hasCompactSupport hv.2.1

private theorem test_derivative {S : Set X} {v : X → F} (hv : CompactTest S v) (i : Fin 4) :
    CompactTest S (coordDerivative i v) := by
  have hSub : tsupport (coordDerivative i v) ⊆ tsupport v :=
    tsupport_fderiv_apply_subset ℝ (basisVector i)
  exact ⟨orderedDerivative_smooth hv.1 [i],
    hv.2.1.of_isClosed_subset (isClosed_tsupport _) hSub, hSub.trans hv.2.2⟩

private theorem pair_list_sum {ι : Type} {μ : Measure X} [IsFiniteMeasureOnCompacts μ]
    (s : List ι) (f : ι → X → F) (hf : ∀ a ∈ s, MemLp (f a) 2 μ) {S : Set X}
    (v : X → F) (hv : CompactTest S v) :
    pairing μ (fun x => (s.map (fun a => f a x)).sum) v = (s.map (fun a => pairing μ (f a) v)).sum := by
  induction s with
  | nil => simp [pairing]
  | cons a s ih =>
    let tail : X → F := fun x => (s.map fun b => f b x).sum
    have hm : MemLp tail 2 μ := memLp_list_sum s f fun b hb => hf b (List.mem_cons_of_mem _ hb)
    have ha := hf a List.mem_cons_self
    simp only [List.map_cons,List.sum_cons]
    exact (pair_add_left ha hm (test_memLp hv)).trans
      (congrArg (fun z => pairing μ (f a) v + z) (ih fun b hb => hf b (List.mem_cons_of_mem _ hb)))
private theorem add_pair_list_sums {ι : Type} (s : List ι) (f g k : ι → ℝ)
    (h : ∀ p ∈ s, f p + g p = -k p) :
    (s.map f).sum + (s.map g).sum = -(s.map k).sum := by
  induction s with
  | nil => simp
  | cons a s ih =>
      simp only [List.map_cons,List.sum_cons]
      have h0 := h a List.mem_cons_self
      have ht := ih fun p hp => h p (List.mem_cons_of_mem _ hp)
      linarith

private theorem norm_list_bound {ι E : Type} [SeminormedAddCommGroup E]
    (s : List ι) (f : ι → E) (M : ℝ) (h : ∀ p ∈ s, ‖f p‖ ≤ M) :
    ‖(s.map f).sum‖ ≤ (s.length : ℝ) * M := by
  induction s with
  | nil => simp
  | cons a s ih =>
      simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.cast_succ]
      have h₁ := h a List.mem_cons_self
      have h₂ := ih fun p hp => h p (List.mem_cons_of_mem _ hp)
      exact (norm_add_le _ _).trans (by linarith)


end Pairings

run_cmd recordBoundary "SAME_MEASURE_L2_OPERATOR_NORMS_AND_COMPACT_TEST_PAIRINGS"

section Adjoint

variable {A F : Type*} [NormedAddCommGroup A] [NormedAddCommGroup F]
  [InnerProductSpace ℝ A] [InnerProductSpace ℝ F] [CompleteSpace A] [CompleteSpace F]

private def realAdjoint : (A →L[ℝ] F) →L[ℝ] F →L[ℝ] A := by
  let e := ContinuousLinearMap.adjoint (𝕜 := ℝ) (E := A) (F := F)
  refine { toFun := fun a => e a, map_add' := e.map_add, map_smul' := ?_, cont := e.continuous }
  intro c a
  simp

private theorem pair_adjoint (μ : Measure X) (a : X → A →L[ℝ] F)
    (f : X → A) (v : X → F) :
    pairing μ f (fun x => realAdjoint (a x) (v x)) =
      pairing μ (fun x => a x (f x)) v :=
  integral_congr_ae (Eventually.of_forall fun x => (a x).adjoint_inner_right (f x) (v x))

private theorem adjoint_test {S : Set X} {a : X → A →L[ℝ] F} {v : X → F}
    (ha : ContDiff ℝ ∞ a) (hv : CompactTest S v) :
    CompactTest S (fun x => realAdjoint (a x) (v x)) := by
  have hs : tsupport (fun x => realAdjoint (a x) (v x)) ⊆ tsupport v := by
    apply closure_minimal ?_ (isClosed_tsupport _)
    intro x hx
    by_contra h
    exact hx (by
      change realAdjoint (a x) (v x) = 0
      rw [image_eq_zero_of_notMem_tsupport h,map_zero])
  let L : (A →L[ℝ] F) →L[ℝ] F →L[ℝ] A := realAdjoint
  exact ⟨(L.contDiff.comp ha).clm_apply hv.1,
    hv.2.1.of_isClosed_subset (isClosed_tsupport _) hs, hs.trans hv.2.2⟩

private theorem derivative_adjoint_test {a : X → A →L[ℝ] F} {v : X → F}
    (ha : ContDiff ℝ ∞ a) (hv : ContDiff ℝ ∞ v) (i : Fin 4) :
    coordDerivative i (fun x => realAdjoint (a x) (v x)) =
      fun x => realAdjoint (a x) (coordDerivative i v x) +
        realAdjoint (coordDerivative i a x) (v x) := by
  funext x
  let L : (A →L[ℝ] F) →L[ℝ] F →L[ℝ] A := realAdjoint
  have hA : HasFDerivAt a (fderiv ℝ a x) x :=
    (ha.differentiable (by simp) x).hasFDerivAt
  have hV : HasFDerivAt v (fderiv ℝ v x) x :=
    (hv.differentiable (by simp) x).hasFDerivAt
  have hD := (L.hasFDerivAt.comp x hA).clm_apply hV
  have hDir := DFunLike.congr_fun hD.fderiv (basisVector i)
  exact hDir

private theorem weak_operator_product {μ : Measure X} [IsFiniteMeasureOnCompacts μ] {S : Set X}
    {f df : X → A} (hf : MemLp f 2 μ) {i : Fin 4} (h : Weak μ S i f df)
    (a : X → A →L[ℝ] F) (ha : ContDiff ℝ ∞ a) (v : X → F) (hv : CompactTest S v) :
    pairing μ (fun x => coordDerivative i a x (f x)) v +
        pairing μ (fun x => a x (df x)) v =
      -pairing μ (fun x => a x (f x)) (coordDerivative i v) := by
  have hWeak := h (fun x => realAdjoint (a x) (v x)) (adjoint_test ha hv)
  rw [derivative_adjoint_test ha hv.1 i] at hWeak
  have hDiff : CompactTest S (fun x => realAdjoint (a x) (coordDerivative i v x)) :=
    adjoint_test ha (test_derivative hv i)
  have hCoeff : CompactTest S (fun x => realAdjoint (coordDerivative i a x) (v x)) :=
    adjoint_test (orderedDerivative_smooth ha [i]) hv
  rw [pair_add_right hf (test_memLp hDiff) (test_memLp hCoeff),
    pair_adjoint μ a df v, pair_adjoint μ a f (coordDerivative i v),
    pair_adjoint μ (coordDerivative i a) f v] at hWeak
  linarith

end Adjoint

run_cmd recordBoundary "RECTANGULAR_REAL_ADJOINT_TRANSFERS_THE_ORIGINAL_WEAK_TEST"

set_option linter.unusedTactic false in
theorem the_same_smooth_matrix_coefficients_multiply_all_the_original_ordered_L2_weak_jets :
∀ (rA rB : ℕ),
  let E := EuclideanSpace ℝ (Fin 4);
  let F := fun r : ℕ => EuclideanSpace ℝ (Fin r);
  let vol := (volume : Measure E);
  let dir := fun i : Fin 4 => EuclideanSpace.single i (1 : ℝ);
  let δ := fun (r : ℕ) (v : E → F r) (i : Fin 4) x => fderiv ℝ v x (dir i);
  let Test := fun (r : ℕ) (O : Set E) (v : E → F r) =>
    ContDiff ℝ ∞ v ∧ HasCompactSupport v ∧ tsupport v ⊆ O;
  let W := fun (r : ℕ) (O : Set E) (m : ℕ) (jets : List (Fin 4) → Lp (F r) 2 (vol.restrict O)) =>
    ∀ (word : List (Fin 4)) (i : Fin 4), word.length < m → ∀ v, Test r O v →
      (∫ x : E, inner ℝ (jets (i :: word) x) (v x) ∂(vol.restrict O)) =
        -(∫ x : E, inner ℝ (jets word x) (δ r v i x) ∂(vol.restrict O));
  let splits := fun (word : List (Fin 4)) =>
    word.foldr (fun i (s : List (List (Fin 4) × List (Fin 4))) =>
      (s.map fun p => (i :: p.1, p.2)) ++ (s.map fun p => (p.1, i :: p.2))) [([], [])];
  let End := F rA →L[ℝ] F rB;
  let dEnd := fun (i : Fin 4) (f : E → End) (x : E) => fderiv ℝ f x (dir i);
  let iter := fun (w : List (Fin 4)) (f : E → End) => w.foldr dEnd f;
  ∀ (U : Set E) (x₀ : E) (R : ℝ),
    IsOpen U → 0 < R → Metric.closedBall x₀ R ⊆ U →
    let B := Metric.ball x₀ R;
    let μ := vol.restrict B;
    ∀ (M : E → End), ContDiffOn ℝ ∞ M U →
    ∀ n : ℕ, ∃ D > (0 : ℝ),
      ∀ jets : List (Fin 4) → Lp (F rA) 2 μ, W rA B n jets →
        ∃ out : List (Fin 4) → Lp (F rB) 2 μ,
          W rB B n out ∧
          (∀ word, word.length ≤ n → (fun x : E => out word x) =ᵐ[μ]
            fun x => ((splits word).map (fun p => iter p.1 M x (jets p.2 x))).sum) ∧
          ∀ (k : ℕ) (i : Fin k → Fin 4), k ≤ n →
            ‖out (List.ofFn i)‖ ≤
              D * ∑ j : Fin (n + 1), ∑ a : Fin j.val → Fin 4, ‖jets (List.ofFn a)‖ := by
  classical
  intro rA rB E F vol d δ Tst W splits End dEnd iter U x₀ radius hU hr hKU B μ η hη n
  obtain ⟨a,ha,hGerm⟩ := smooth_coefficient_extension U x₀ radius hU hKU η hη
  let K := Metric.closedBall x₀ radius
  have hK : IsCompact K := isCompact_closedBall _ _
  let D := orderedDerivative a
  have hSmooth (w : Word) : ContDiff ℝ ∞ (D w) := orderedDerivative_smooth ha w
  have hActual (w : Word) (x : E) (hx : x ∈ K) : D w x = iter w η x :=
    (orderedDerivative_germ (hGerm x hx) w).eq_of_nhds
  have hAE : ∀ᵐ x ∂μ, x ∈ K :=
    (ae_restrict_mem (μ := vol) (show MeasurableSet B from Metric.isOpen_ball.measurableSet)).mono
      fun _ hx => Metric.ball_subset_closedBall hx
  have hBounds (w : Word) : ∃ R : ℝ, ∀ x ∈ K, ‖D w x‖ ≤ R :=
    hK.exists_bound_of_continuousOn (hSmooth w).continuous.continuousOn
  choose R hR using hBounds
  let M : ℝ := 1 + ∑ k : Fin (n+1), ∑ j : Fin k.val → Fin 4, |R (List.ofFn j)|
  have hM : 0 < M :=
    add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)
  have hControl (w : Word) (hw : w.length ≤ n) : ∀ᵐ x ∂μ, ‖D w x‖ ≤ M := by
    have hSum := each_word_le_word_sum n (fun q => |R q|) (fun q => abs_nonneg _) w hw
    have hRw : R w ≤ M := (le_abs_self _).trans (hSum.trans (by dsimp [M]; linarith))
    filter_upwards [hAE] with x hx using (hR w x hx).trans hRw
  let C : ℝ := M * 2^n
  have hC : 0 < C := mul_pos hM (pow_pos (by norm_num) _)
  refine ⟨C,hC,?_⟩
  run_tac liftM (recordBoundary "COMPACT_COEFFICIENT_CONSTANT_BEFORE_JETS")
  intro jets hWeak
  have hMem (p : Word × Word) :
      MemLp (fun x => D p.1 x (jets p.2 x)) 2 μ :=
    operator_product_memLp (D p.1) (hSmooth p.1).continuous (jets p.2)
      (hAE.mono fun x hx => hR p.1 x hx)
  let read (p : Word × Word) : Lp (F rB) 2 μ := (hMem p).toLp (fun x => D p.1 x (jets p.2 x))
  have hRead (p : Word × Word) :
      (fun x => read p x) =ᵐ[μ] (fun x => D p.1 x (jets p.2 x)) := (hMem p).coeFn_toLp
  let out (w : Word) : Lp (F rB) 2 μ := ((orderedSplits w).map read).sum
  have hOut (w : Word) :
      (fun x => out w x) =ᵐ[μ]
        (fun x => ((orderedSplits w).map (fun p => D p.1 x (jets p.2 x))).sum) :=
    coe_list_sum (orderedSplits w) read _ (fun p _ => hRead p)
  run_tac liftM (recordBoundary "SAME_RESTRICTED_L2_AND_EXACT_ORDERED_LIST_READ")
  refine ⟨out,?weak,?read,?bound⟩
  case read =>
    intro w _
    refine (hOut w).trans ?_
    filter_upwards [hAE] with x hx
    change ((orderedSplits w).map (fun p => D p.1 x (jets p.2 x))).sum =
      ((orderedSplits w).map (fun p => iter p.1 η x (jets p.2 x))).sum
    simp only [fun q => hActual q x hx]
  case weak =>
    intro w i hw v hv
    change pairing μ (fun x => out (i :: w) x) v = -pairing μ (fun x => out w x) (coordDerivative i v)
    rw [pair_ae (hOut (i :: w)),pair_ae (hOut w)]
    let s := orderedSplits w
    let f (p : Word × Word) (x : E) := D p.1 x (jets p.2 x)
    let f₁ (p : Word × Word) (x : E) := D (i :: p.1) x (jets p.2 x)
    let f₂ (p : Word × Word) (x : E) := D p.1 x (jets (i :: p.2) x)
    have hAppend :
        (fun x => ((orderedSplits (i :: w)).map (fun p => f p x)).sum) =
        (fun x => (s.map (fun p => f₁ p x)).sum + (s.map (fun p => f₂ p x)).sum) := by
      funext x
      change (((s.map (fun p => (i :: p.1,p.2))) ++
          (s.map (fun p => (p.1,i :: p.2)))).map (fun p => f p x)).sum = _
      simp only [List.map_append,List.sum_append,List.map_map]
      rfl
    change pairing μ (fun x => ((orderedSplits (i :: w)).map (fun p => f p x)).sum) v =
      -pairing μ (fun x => (s.map (fun p => f p x)).sum) (coordDerivative i v)
    rw [hAppend]
    have hm₁ := memLp_list_sum s f₁ (fun p _ => hMem (i :: p.1,p.2))
    have hm₂ := memLp_list_sum s f₂ (fun p _ => hMem (p.1,i :: p.2))
    have hPair :
        pairing μ (fun x => (s.map (fun p => f₁ p x)).sum + (s.map (fun p => f₂ p x)).sum) v =
        pairing μ (fun x => (s.map (fun p => f₁ p x)).sum) v +
          pairing μ (fun x => (s.map (fun p => f₂ p x)).sum) v :=
      pair_add_left hm₁ hm₂ (test_memLp hv)
    have hd := test_derivative hv i
    rw [hPair,
      pair_list_sum s f₁ (fun p _ => hMem (i :: p.1,p.2)) v hv,
      pair_list_sum s f₂ (fun p _ => hMem (p.1,i :: p.2)) v hv,
      pair_list_sum s f (fun p _ => hMem p) (coordDerivative i v) hd]
    apply add_pair_list_sums
    intro p hp
    have hOrder : p.2.length < n := ((orderedSplits_lengths w p hp).2).trans_lt hw
    exact weak_operator_product (Lp.memLp (jets p.2))
      (hWeak p.2 i hOrder) (D p.1) (hSmooth p.1) v hv
  case bound =>
    intro m j hm
    let s : ℝ := ∑ k : Fin (n+1), ∑ i : Fin k.val → Fin 4, ‖jets (List.ofFn i)‖
    let w := List.ofFn j
    have hw : w.length ≤ n := List.length_ofFn.trans_le hm
    have hs : 0 ≤ s := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _
    have hPiece (p : Word × Word) (hp : p ∈ orderedSplits w) : ‖read p‖ ≤ M * s := by
      obtain ⟨hp₁,hp₂⟩ := orderedSplits_lengths w p hp
      exact (operator_product_bound (D p.1) (jets p.2) (read p) (hRead p) hM.le
        (hControl p.1 (hp₁.trans hw))).trans
          (mul_le_mul_of_nonneg_left
            (each_word_le_word_sum n (fun w' => ‖jets w'‖) (fun _ => norm_nonneg _) p.2 (hp₂.trans hw)) hM.le)
    have hLen : ((orderedSplits w).length : ℝ) ≤ (2 : ℝ)^n := by
      rw [orderedSplits_count,Nat.cast_pow,Nat.cast_ofNat]
      exact pow_le_pow_right₀ (by norm_num) hw
    change ‖out w‖ ≤ C * s
    calc
      _ ≤ ((orderedSplits w).length : ℝ) * (M*s) := norm_list_bound _ _ _ hPiece
      _ ≤ (2 : ℝ)^n * (M*s) := mul_le_mul_of_nonneg_right hLen (mul_nonneg hM.le hs)
      _ = _ := by dsimp [C]; ring



run_cmd recordBoundary "SOURCE_EOF"
#print axioms the_same_smooth_matrix_coefficients_multiply_all_the_original_ordered_L2_weak_jets

end KnotHolonomy.ProofExecution20261113.OriginalASDSmoothMatrixCoefficientsMultiplyTheSameOrderedWeakJets
