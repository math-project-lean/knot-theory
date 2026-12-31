import KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredScalarEquationGainsTwoOrdersForItsActualSource
import KnotHolonomy.ProofExecution20261113.OriginalASDLocalReciprocalWeakDerivativesHaveTheirActualCommutatorSource
import KnotHolonomy.ProofExecution20261113.OriginalASDWeakDensityHasItsUniqueSmoothPhysicalLocalRepresentative

noncomputable section
open Set Filter MeasureTheory Function
open scoped ContDiff BigOperators ENNReal InnerProductSpace _root_.Topology Matrix.Norms.Elementwise
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 22000000
namespace KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredOrderedJetsMultiplyByTheActualSmoothScalar

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B1407:{stage}:TIMING_ONLY {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  let path ← IO.getEnv "B1407_AUTHOR_BOUNDARIES"
  let path := path.orElse fun _ =>
    if cwd.fileName == some "s" then some ".lake/build/log_fafdd6915564_B1407_BOUNDARIES.log" else none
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
private abbrev orderedDerivative (a : X → ℝ) (w : Word) := w.foldr coordDerivative a

private def orderedSplits (w : Word) : List (Word × Word) :=
  w.foldr (fun i s => (s.map fun p => (i :: p.1,p.2)) ++ (s.map fun p => (p.1,i :: p.2))) [([],[])]

elab "comm1407% " k:str : term => do
  let mod := `KnotHolonomy.ProofExecution20261113.OriginalASDLocalReciprocalWeakDerivativesHaveTheirActualCommutatorSource
  let root := Lean.Name.num ((Lean.Name.str Lean.Name.anonymous "_private").append mod) 0
  Lean.Meta.mkConstWithFreshMVarLevels (root.append (mod ++ k.getString.toName))

private theorem smooth_scalar_extension (U : Set X) (p : X) (r : ℝ)
    (hU : IsOpen U) (hsub : Metric.closedBall p r ⊆ U)
    (a : X → ℝ) (ha : ContDiffOn ℝ ∞ a U) :
    ∃ a' : X → ℝ, ContDiff ℝ ∞ a' ∧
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
  let a' : X → ℝ := fun x => χ x * a x
  refine ⟨a',?_,?_⟩
  · apply contDiff_iff_contDiffAt.mpr
    intro x
    by_cases hx : x ∈ U
    · exact hSmooth.contDiffAt.mul ((ha x hx).contDiffAt (hU.mem_nhds hx))
    · have hxs : x ∉ tsupport χ := fun hh => hx (hχ hh)
      apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hxs] with y hy
      change χ y * a y = 0
      rw [show χ y = 0 from hy,zero_mul]
  · intro x hx
    have hp : ∀ᶠ y in 𝓝 x, y ∈ Metric.thickening (ε/3) K :=
      Metric.isOpen_thickening.mem_nhds (Metric.self_subset_thickening (by linarith) K hx)
    filter_upwards [hp] with y hy
    change χ y * a y = a y
    rw [(hOne y).mp (Metric.thickening_subset_cthickening _ K hy),one_mul]

private theorem orderedDerivative_smooth {a : X → ℝ} (ha : ContDiff ℝ ∞ a) (w : Word) :
    ContDiff ℝ ∞ (orderedDerivative a w) := by
  induction w with
  | nil => exact ha
  | cons i w ih => exact (comm1407% "partial_smooth") ih i

private theorem orderedDerivative_germ {a b : X → ℝ} {x : X}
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

run_cmd recordBoundary "ACTUAL_SCALAR_PLATEAU_PRESERVES_EVERY_WORD_AND_SPLIT_MULTIPLICITY"

section Pairings

variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

private abbrev Test {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (S : Set X) (v : X → F) := ContDiff ℝ ∞ v ∧ HasCompactSupport v ∧ tsupport v ⊆ S

private def pairing (μ : Measure X) (f v : X → F) : ℝ := ∫ x, inner ℝ (f x) (v x) ∂μ

private abbrev Weak (μ : Measure X) (S : Set X) (i : Fin 4) (f df : X → F) :=
  ∀ v, Test S v → pairing μ df v = -pairing μ f (coordDerivative i v)

private theorem pair_ae {μ : Measure X} {f f' : X → F}
    (h : f =ᵐ[μ] f') (v : X → F) : pairing μ f v = pairing μ f' v :=
  integral_congr_ae (h.mono fun x hx => congrArg (fun z => inner ℝ z (v x)) hx)

private theorem scalar_product_memLp {μ : Measure X} (a : X → ℝ)
    (ha : Continuous a) (u : Lp F 2 μ) {M : ℝ} (hM : ∀ᵐ x ∂μ, ‖a x‖ ≤ M) :
    MemLp (fun x => a x • u x) 2 μ := by
  apply (Lp.memLp u).of_le_mul (c := M)
    (ha.aestronglyMeasurable.smul (Lp.aestronglyMeasurable u))
  filter_upwards [hM] with x hx
  exact (norm_smul _ _).trans_le (mul_le_mul_of_nonneg_right hx (norm_nonneg _))

private theorem scalar_product_bound {μ : Measure X} (a : X → ℝ)
    (u y : Lp F 2 μ) (hy : (fun x => y x) =ᵐ[μ] (fun x => a x • u x))
    {M : ℝ} (hM : 0 ≤ M) (hB : ∀ᵐ x ∂μ, ‖a x‖ ≤ M) :
    ‖y‖ ≤ M * ‖u‖ := by
  have hPt : ∀ᵐ x ∂μ, ‖y x‖ ≤ M * ‖u x‖ := by
    filter_upwards [hB,hy] with x hx he
    rw [he,norm_smul]
    exact mul_le_mul_of_nonneg_right hx (norm_nonneg _)
  have hE := eLpNorm_le_mul_eLpNorm_of_ae_le_mul (Lp.aestronglyMeasurable y) hPt 2
  have hf : ENNReal.ofReal M * eLpNorm u 2 μ ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.memLp u).eLpNorm_ne_top
  rw [Lp.norm_def,Lp.norm_def,
    ← ENNReal.toReal_ofReal hM,← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono hf hE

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

variable [CompleteSpace F]

private theorem pair_list_sum {ι : Type} {μ : Measure X} [IsFiniteMeasureOnCompacts μ]
    (s : List ι) (f : ι → X → F) (hf : ∀ a ∈ s, MemLp (f a) 2 μ) {S : Set X}
    (v : X → F) (hv : Test S v) :
    pairing μ (fun x => (s.map (fun a => f a x)).sum) v = (s.map (fun a => pairing μ (f a) v)).sum := by
  induction s with
  | nil => simp [pairing]
  | cons a s ih =>
      let tail : X → F := fun x => (s.map fun b => f b x).sum
      have hm : MemLp tail 2 μ := memLp_list_sum s f fun b hb => hf b (List.mem_cons_of_mem _ hb)
      have ha := (hf a List.mem_cons_self)
      have he : pairing μ (fun x => f a x + tail x) v = pairing μ (f a) v + pairing μ tail v :=
        (comm1407% "pair_add_left") (fun K _ => ha.restrict K) (fun K _ => hm.restrict K) hv
      rw [List.map_cons,List.sum_cons]
      exact he.trans (congrArg (fun z => pairing μ (f a) v + z)
        (ih fun b hb => hf b (List.mem_cons_of_mem _ hb)))

private theorem weak_scalar_product {μ : Measure X} [IsFiniteMeasureOnCompacts μ] {S : Set X}
    {f df : X → F} (hf : MemLp f 2 μ) {i : Fin 4} (h : Weak μ S i f df)
    (a : X → ℝ) (ha : ContDiff ℝ ∞ a) (v : X → F) (hv : Test S v) :
    pairing μ (fun x => coordDerivative i a x • f x) v + pairing μ (fun x => a x • df x) v =
      -pairing μ (fun x => a x • f x) (coordDerivative i v) := by
  have hi := (comm1407% "scalar_ibp") (fun K _ => hf.restrict K) h hv ha
  have hs : pairing μ f (fun x => a x • coordDerivative i v x) =
      pairing μ (fun x => a x • f x) (coordDerivative i v) :=
    (comm1407% "pair_scalar") μ a f (coordDerivative i v)
  change pairing μ f (fun x => a x • coordDerivative i v x) =
    -(pairing μ (fun x => a x • df x) v + pairing μ (fun x => coordDerivative i a x • f x) v) at hi
  rw [hs] at hi
  linarith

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

run_cmd recordBoundary "ACTUAL_L2_SCALAR_PRODUCTS_AND_SIGNED_WEAK_TEST_LEIBNIZ"

set_option linter.unusedVariables false in
set_option linter.tacticAnalysis.introMerge false in
set_option linter.style.haveILetI false in
set_option linter.unusedTactic false in
set_option backward.isDefEq.respectTransparency false in
theorem the_actual_local_scalar_multiplier_has_all_ordered_weak_jets_and_a_fixed_bound :
∀ r : ℕ,
  let E := EuclideanSpace ℝ (Fin 4);
  let A := EuclideanSpace ℝ (Fin r);
  let EndA := A →L[ℝ] A;
  let G := Matrix (Fin 4) (Fin 4) ℝ;
  let openBox : Set E := {x | ∀ i : Fin 4, x.ofLp i ∈ Set.Ioo (-Real.pi) Real.pi};
  let vol := (volume : Measure E);
  let d := fun i : Fin 4 => EuclideanSpace.single i (1 : ℝ);
  let δ := fun (v : E → A) (i : Fin 4) x => fderiv ℝ v x (d i);
  let Test := fun (O : Set E) (v : E → A) =>
    ContDiff ℝ ∞ v ∧ HasCompactSupport v ∧ tsupport v ⊆ O;
  ∀ (U : Set E) (x₀ : E) (radius : ℝ),
    IsOpen U → 0 < radius → Metric.closedBall x₀ radius ⊆ U →
    ∀ η : E → ℝ, ContDiffOn ℝ ∞ η U →
      let B := Metric.ball x₀ radius;
      let μ := vol.restrict B;
      let diff := fun (i : Fin 4) (f : E → ℝ) x => fderiv ℝ f x (d i);
      let deriv := fun (word : List (Fin 4)) => word.foldr diff η;
      let splits := fun (word : List (Fin 4)) =>
        word.foldr (fun i (s : List (List (Fin 4) × List (Fin 4))) =>
          (s.map fun p => (i :: p.1, p.2)) ++ (s.map fun p => (p.1, i :: p.2)))
          [([], [])];
      ∀ n : ℕ, ∃ C > (0 : ℝ),
        ∀ jets : List (Fin 4) → Lp A 2 μ,
          (∀ (word : List (Fin 4)) (i : Fin 4), word.length < n →
            ∀ v, Test B v →
              (∫ x : E, inner ℝ (jets (i :: word) x) (v x) ∂μ) =
                -(∫ x : E, inner ℝ (jets word x) (δ v i x) ∂μ)) →
          ∃ out : List (Fin 4) → Lp A 2 μ,
            (∀ word, word.length ≤ n →
              (fun x : E => out word x) =ᵐ[μ] fun x =>
                ((splits word).map (fun p => (deriv p.1 x) • jets p.2 x)).sum) ∧
            (∀ (word : List (Fin 4)) (i : Fin 4), word.length < n →
              ∀ v, Test B v →
                (∫ x : E, inner ℝ (out (i :: word) x) (v x) ∂μ) =
                  -(∫ x : E, inner ℝ (out word x) (δ v i x) ∂μ)) ∧
            ∀ (m : ℕ) (i : Fin m → Fin 4), m ≤ n →
              ‖out (List.ofFn i)‖ ≤ C *
                ∑ k : Fin (n + 1), ∑ j : Fin k.val → Fin 4, ‖jets (List.ofFn j)‖
:= by
  classical
  intro r E A EndA G openBox vol d δ Tst U x₀ radius hU hr hKU η hη B μ diff deriv splits n
  obtain ⟨a,ha,hGerm⟩ := smooth_scalar_extension U x₀ radius hU hKU η hη
  let K := Metric.closedBall x₀ radius
  have hK : IsCompact K := isCompact_closedBall _ _
  let D := orderedDerivative a
  have hSmooth (w : Word) : ContDiff ℝ ∞ (D w) := orderedDerivative_smooth ha w
  have hActual (w : Word) (x : E) (hx : x ∈ K) : D w x = deriv w x :=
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
  intro jets hWeak
  have hMem (p : Word × Word) :
      MemLp (fun x => D p.1 x • jets p.2 x) 2 μ :=
    scalar_product_memLp (D p.1) (hSmooth p.1).continuous (jets p.2)
      (hAE.mono fun x hx => hR p.1 x hx)
  let read (p : Word × Word) : Lp A 2 μ := (hMem p).toLp (fun x => D p.1 x • jets p.2 x)
  have hRead (p : Word × Word) :
      (fun x => read p x) =ᵐ[μ] (fun x => D p.1 x • jets p.2 x) := (hMem p).coeFn_toLp
  let out (w : Word) : Lp A 2 μ := ((orderedSplits w).map read).sum
  have hOut (w : Word) :
      (fun x => out w x) =ᵐ[μ]
        (fun x => ((orderedSplits w).map (fun p => D p.1 x • jets p.2 x)).sum) :=
    coe_list_sum (orderedSplits w) read _ (fun p _ => hRead p)
  refine ⟨out,?_,?_,?_⟩
  · intro w _
    refine (hOut w).trans ?_
    filter_upwards [hAE] with x hx
    change ((orderedSplits w).map (fun p => D p.1 x • jets p.2 x)).sum =
      ((orderedSplits w).map (fun p => deriv p.1 x • jets p.2 x)).sum
    simp only [fun q => hActual q x hx]
  · intro w i hw v hv
    change pairing μ (fun x => out (i :: w) x) v = -pairing μ (fun x => out w x) (coordDerivative i v)
    rw [pair_ae (hOut (i :: w)),pair_ae (hOut w)]
    let s := orderedSplits w
    let f (p : Word × Word) (x : E) := D p.1 x • jets p.2 x
    let f₁ (p : Word × Word) (x : E) := D (i :: p.1) x • jets p.2 x
    let f₂ (p : Word × Word) (x : E) := D p.1 x • jets (i :: p.2) x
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
      (comm1407% "pair_add_left") (fun K _ => hm₁.restrict K) (fun K _ => hm₂.restrict K) hv
    have hd := (comm1407% "test_partial") hv i
    rw [hPair,
      pair_list_sum s f₁ (fun p _ => hMem (i :: p.1,p.2)) v hv,
      pair_list_sum s f₂ (fun p _ => hMem (p.1,i :: p.2)) v hv,
      pair_list_sum s f (fun p _ => hMem p) (coordDerivative i v) hd]
    apply add_pair_list_sums
    intro p hp
    have hOrder : p.2.length < n := ((orderedSplits_lengths w p hp).2).trans_lt hw
    exact weak_scalar_product (Lp.memLp (jets p.2))
      (hWeak p.2 i hOrder) (D p.1) (hSmooth p.1) v hv
  · intro m j hm
    let s : ℝ := ∑ k : Fin (n+1), ∑ i : Fin k.val → Fin 4, ‖jets (List.ofFn i)‖
    let w := List.ofFn j
    have hw : w.length ≤ n := List.length_ofFn.trans_le hm
    have hs : 0 ≤ s := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _
    have hPiece (p : Word × Word) (hp : p ∈ orderedSplits w) : ‖read p‖ ≤ M * s := by
      obtain ⟨hp₁,hp₂⟩ := orderedSplits_lengths w p hp
      exact (scalar_product_bound (D p.1) (jets p.2) (read p) (hRead p) hM.le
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

run_cmd recordBoundary "ALL_ACTUAL_ORDERED_SPLITS_THE_WEAK_PRODUCT_LAW_AND_ONE_FIXED_BOUND"

run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredOrderedJetsMultiplyByTheActualSmoothScalar
