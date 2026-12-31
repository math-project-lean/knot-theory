import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import KnotHolonomy.ProofExecution20261113.OriginalReflectedSignedNormalFactorsPreserveTangentialWeakJets

noncomputable section
open Filter Set MeasureTheory
open scoped _root_.Topology MeasureTheory ContDiff BigOperators InnerProductSpace ENNReal Matrix Pointwise
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 12000000

namespace KnotHolonomy.ProofExecution20261113.OriginalReflectedWeakTangentForcingHasItsFiniteWordDerivative

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B990:{stage}:NOT_PASS {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_833f104c8601_B990_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else if (cwd.parent.bind (fun p => p.fileName)) == some "B990" then
    IO.FS.withFile "B990_RESIDENT_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else
    pure ()

run_cmd recordBoundary "IMPORTS_READY"


private abbrev E := S4StereographicMetric.E4
private abbrev b := S4StereographicMetric.basis
private abbrev n : Fin 4 := 3
private abbrev Dir := {i : Fin 4 // i ≠ n}
private abbrev Word := List Dir
private abbrev Split := Word × Word
private abbrev t (x : E) := inner ℝ x (b n)
private abbrev sg (s : ℝ) := if 0 < s then (1 : ℝ) else if s < 0 then -1 else 0
private abbrev d (c : E → ℝ) (i : Fin 4) (x : E) := fderiv ℝ c x (b i)
private abbrev ball (r : ℝ) := Metric.ball (0 : E) r
private abbrev μ (r : ℝ) := (volume : Measure E).restrict (ball r)

private def WeakDirectional (r : ℝ) (ℓ : Dir) (u v : E → ℝ) : Prop :=
  ∀ φ : E → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ ball r →
    (∫ x, v x * φ x ∂(μ r)) = -(∫ x, u x * d φ ℓ.val x ∂(μ r))

private def WeakPair (r : ℝ) (ℓ : Dir) (u v : E → ℝ) : Prop :=
  MemLp u 2 (μ r) ∧ MemLp v 2 (μ r) ∧ WeakDirectional r ℓ u v

private theorem integrable_test_mul {r : ℝ} {f φ : E → ℝ}
    (hf : MemLp f 2 (μ r)) (hφ : Continuous φ) (hK : HasCompactSupport φ) :
    Integrable (fun x => f x * φ x) (μ r) := by
  let _ : IsFiniteMeasure (μ r) := ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  exact (hf.integrable (by norm_num)).mul_of_top_left (hφ.memLp_top_of_hasCompactSupport hK (μ r))

private theorem weak_pair_zero {r : ℝ} {ℓ : Dir} : WeakPair r ℓ (fun _ => 0) (fun _ => 0) := by
  refine ⟨MemLp.zero, MemLp.zero, ?_⟩
  intro φ _ _ _
  simp

private theorem weak_pair_ae {r : ℝ} {ℓ : Dir} {u v u' v' : E → ℝ}
    (hu : u =ᵐ[μ r] u') (hv : v =ᵐ[μ r] v') (h : WeakPair r ℓ u v) :
    WeakPair r ℓ u' v' := by
  refine ⟨(memLp_congr_ae hu).mp h.1, (memLp_congr_ae hv).mp h.2.1, ?_⟩
  intro φ hφ hK hS
  calc
    _ = ∫ x, v x * φ x ∂(μ r) := integral_congr_ae (hv.symm.mul Filter.EventuallyEq.rfl)
    _ = -(∫ x, u x * d φ ℓ.val x ∂(μ r)) := h.2.2 φ hφ hK hS
    _ = _ := congrArg Neg.neg (integral_congr_ae (hu.mul Filter.EventuallyEq.rfl))

private theorem weak_pair_eq {r : ℝ} {ℓ : Dir} {u v u' v' : E → ℝ}
    (hu : u = u') (hv : v = v') (h : WeakPair r ℓ u v) :
    WeakPair r ℓ u' v' := by simpa only [← hu, ← hv] using h

private theorem weak_pair_add {r : ℝ} {ℓ : Dir} {u v U V : E → ℝ}
    (h₁ : WeakPair r ℓ u v) (h₂ : WeakPair r ℓ U V) :
    WeakPair r ℓ (fun x => u x + U x) (fun x => v x + V x) := by
  refine ⟨h₁.1.add h₂.1, h₁.2.1.add h₂.2.1, ?_⟩
  intro φ hφ hK hS
  have hD : Continuous (d φ ℓ.val) := (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hDK : HasCompactSupport (d φ ℓ.val) := hK.fderiv_apply ℝ (b ℓ.val)
  simp only [add_mul]
  rw [integral_add (integrable_test_mul h₁.2.1 hφ.continuous hK) (integrable_test_mul h₂.2.1 hφ.continuous hK),
    integral_add (integrable_test_mul h₁.1 hD hDK) (integrable_test_mul h₂.1 hD hDK),
    h₁.2.2 φ hφ hK hS, h₂.2.2 φ hφ hK hS]
  ring

private theorem weak_pair_const_mul {r : ℝ} {ℓ : Dir} {u v : E → ℝ}
    (k : ℝ) (h : WeakPair r ℓ u v) :
    WeakPair r ℓ (fun x => k * u x) (fun x => k * v x) := by
  refine ⟨h.1.const_mul k, h.2.1.const_mul k, ?_⟩
  intro φ hφ hK hS
  simp only [mul_assoc, integral_const_mul, h.2.2 φ hφ hK hS, mul_neg]

private theorem weak_pair_sub {r : ℝ} {ℓ : Dir} {u v U V : E → ℝ}
    (h₁ : WeakPair r ℓ u v) (h₂ : WeakPair r ℓ U V) :
    WeakPair r ℓ (fun x => u x - U x) (fun x => v x - V x) := by
  simpa only [neg_one_mul, sub_eq_add_neg] using weak_pair_add h₁ (weak_pair_const_mul (-1) h₂)

private theorem weak_pair_finset {ι : Type} {r : ℝ} {ℓ : Dir}
    (s : Finset ι) (u v : ι → E → ℝ) (h : ∀ i ∈ s, WeakPair r ℓ (u i) (v i)) :
    WeakPair r ℓ (fun x => ∑ i ∈ s, u i x) (fun x => ∑ i ∈ s, v i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using (weak_pair_zero (r := r) (ℓ := ℓ))
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact weak_pair_add (h a (Finset.mem_insert_self a s)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

private theorem weak_pair_list {ι : Type} {r : ℝ} {ℓ : Dir}
    (s : List ι) (u v : ι → E → ℝ) (h : ∀ i ∈ s, WeakPair r ℓ (u i) (v i)) :
    WeakPair r ℓ (fun x => (s.map (fun i => u i x)).sum) (fun x => (s.map (fun i => v i x)).sum) := by
  induction s with
  | nil => simpa only [List.map_nil, List.sum_nil] using (weak_pair_zero (r := r) (ℓ := ℓ))
  | cons a s ih =>
    simp only [List.map_cons, List.sum_cons]
    exact weak_pair_add (h a List.mem_cons_self) (ih fun i hi => h i (List.mem_cons_of_mem a hi))

private theorem directional_smoothOn {R : ℝ} {c : E → ℝ}
    (hc : ContDiffOn ℝ ∞ c (ball R)) (i : Fin 4) :
    ContDiffOn ℝ ∞ (d c i) (ball R) :=
  (hc.fderiv_of_isOpen Metric.isOpen_ball (m := ∞) (by simp)).clm_apply contDiffOn_const

private theorem directional_second_symmetric {R : ℝ} {f : E → ℝ} (hf : ContDiffOn ℝ ∞ f (ball R))
    {x : E} (hx : x ∈ ball R) (i j : Fin 4) :
    d (d f i) j x = d (d f j) i x := by
  have hc := hf.contDiffAt (Metric.isOpen_ball.mem_nhds hx)
  have hD : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hc.fderiv_right (m := 1) (by simp)).differentiableAt one_ne_zero
  have hEval (k l : Fin 4) :
      d (d f k) l x = fderiv ℝ (fderiv ℝ f) x (b l) (b k) := by
    let eval := ContinuousLinearMap.apply ℝ ℝ (b k)
    have hOuter : HasFDerivAt eval eval (fderiv ℝ f x) := eval.hasFDerivAt
    exact congrArg (fun L : E →L[ℝ] ℝ => L (b l)) (hOuter.comp x hD.hasFDerivAt).fderiv
  have hSymm : IsSymmSndFDerivAt ℝ f x := hc.isSymmSndFDerivAt (by simp)
  rw [hEval i j, hEval j i]
  exact hSymm.eq (b j) (b i)

private def factor (signed : Bool) (q : ℕ) (x : E) : ℝ :=
  (if signed then sg (t x) else 1) * (1 - |t x|)^q

private theorem factor_unsigned (q : ℕ) (x : E) : factor false q x = (1 - |t x|)^q := by
  simp [factor]

private theorem factor_signed (q : ℕ) (x : E) :
    factor true q x = sg (t x) * (1 - |t x|)^q := rfl

private theorem factor_weak_pair {r R : ℝ} (hr : 0 < r) (hR : r < R)
    (signed : Bool) (q : ℕ) {c : E → ℝ} (hc : ContDiffOn ℝ ∞ c (ball R))
    {ℓ : Dir} {u v : E → ℝ} (h : WeakPair r ℓ u v) :
    WeakPair r ℓ (fun x => factor signed q x * c x * u x)
      (fun x => factor signed q x * c x * v x + factor signed q x * d c ℓ.val x * u x) := by
  obtain ⟨_, _, _, hp⟩ :=
    OriginalReflectedSignedNormalFactorsPreserveTangentialWeakJets.the_original_reflected_signed_normal_factors_preserve_the_same_tangential_weak_jet
      r R q hr hR signed c hc
  exact (hp ℓ.val ℓ.property).2 u v h.1 h.2.1 h.2.2

run_cmd recordBoundary "SAME_B988_SINGLE_DIRECTION_WEAK_RULE_AND_FINITE_PAIRINGS"

private def splitStep (ps : List Split) (ℓ : Dir) : List Split :=
  ps.flatMap fun p => [(p.1 ++ [ℓ], p.2), (p.1, p.2 ++ [ℓ])]

private def splitList (w : Word) : List Split :=
  w.foldl splitStep [([], [])]

private def properSplits (ps : List Split) : List Split :=
  ps.filter fun p => !p.2.isEmpty

private def emptyRight (ps : List Split) : List Split :=
  ps.filter fun p => p.2.isEmpty

private theorem split_append (w : Word) (ℓ : Dir) :
    splitList (w ++ [ℓ]) = splitStep (splitList w) ℓ := by
  simp [splitList, List.foldl_append]

private theorem split_length (w : Word) :
    ∀ p ∈ splitList w, p.1.length + p.2.length = w.length := by
  refine List.reverseRecOn w ?_ ?_
  · intro p hp
    have h : p = ([], []) := by simpa [splitList] using hp
    subst p
    simp
  · intro v ℓ ih p hp
    rw [split_append] at hp
    obtain ⟨s, hs, hps⟩ := List.mem_flatMap.mp hp
    have h := ih s hs
    simp at hps
    rcases hps with hps | hps <;>
      rw [hps] <;>
      simp only [List.length_append, List.length_singleton] <;>
      omega

private theorem split_step_cons (p : Split) (ps : List Split) (ℓ : Dir) :
    splitStep (p :: ps) ℓ =
      [(p.1 ++ [ℓ], p.2), (p.1, p.2 ++ [ℓ])] ++ splitStep ps ℓ := rfl

private theorem empty_right_step (ps : List Split) (ℓ : Dir) :
    emptyRight (splitStep ps ℓ) = (emptyRight ps).map (fun p => (p.1 ++ [ℓ], p.2)) := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    rcases p with ⟨v, u⟩
    cases u with
    | nil => simpa [split_step_cons, emptyRight, List.filter_append] using congrArg (List.cons (v ++ [ℓ], [])) ih
    | cons u us => simpa [split_step_cons, emptyRight, List.filter_append] using ih

private theorem empty_right_unique (w : Word) : emptyRight (splitList w) = [(w, [])] := by
  refine List.reverseRecOn w ?_ ?_
  · rfl
  · intro v ℓ ih
    rw [split_append, empty_right_step, ih]
    rfl

private theorem proper_step_sum (ps : List Split) (ℓ : Dir) (D : Word → Word → ℝ) :
    ((properSplits (splitStep ps ℓ)).map (fun p => D p.1 p.2)).sum =
      ((properSplits ps).map (fun p => D (p.1 ++ [ℓ]) p.2 + D p.1 (p.2 ++ [ℓ]))).sum +
      ((emptyRight ps).map (fun p => D p.1 (p.2 ++ [ℓ]))).sum := by
  induction ps with
  | nil => simp [splitStep, properSplits, emptyRight]
  | cons p ps ih =>
    rcases p with ⟨v, w⟩
    cases w with
    | nil =>
      have h := congrArg (fun z : ℝ => D v [ℓ] + z) ih
      simpa [split_step_cons, properSplits, emptyRight, List.filter_append, List.map_append,
        List.sum_append, add_assoc, add_comm, add_left_comm] using h
    | cons u us =>
      have h := congrArg (fun z : ℝ => D (v ++ [ℓ]) (u :: us) + D v ((u :: us) ++ [ℓ]) + z) ih
      simpa [split_step_cons, properSplits, emptyRight, List.filter_append, List.map_append,
        List.sum_append, add_assoc, add_comm, add_left_comm] using h

private theorem proper_left_lt (w : Word) {p : Split}
    (hp : p ∈ properSplits (splitList w)) : p.1.length < w.length := by
  have hall := List.mem_filter.mp hp
  have h := split_length w p hall.1
  have hRight : 0 < p.2.length := by
    rcases he : p.2 with _ | ⟨_, _⟩
    · simpa [he] using hall.2
    · simp
  omega

run_cmd recordBoundary "SPLIT_MULTIPLICITIES_AND_THE_EXACT_EMPTY_RIGHT_CORRECTION"

private def wordDerivative (w : Word) (c : E → ℝ) : E → ℝ :=
  w.foldl (fun g ℓ => d g ℓ.val) c

private theorem word_append (w : Word) (ℓ : Dir) (c : E → ℝ) :
    wordDerivative (w ++ [ℓ]) c = d (wordDerivative w c) ℓ.val := by
  simp [wordDerivative, List.foldl_append]

private theorem word_smoothOn {R : ℝ} {c : E → ℝ}
    (hc : ContDiffOn ℝ ∞ c (ball R)) (w : Word) :
    ContDiffOn ℝ ∞ (wordDerivative w c) (ball R) := by
  refine List.reverseRecOn w hc ?_
  intro v ℓ ih
  rw [word_append]
  exact directional_smoothOn ih ℓ.val

private def powerCoeff (q : ℕ) (c : E → ℝ) (x : E) : ℝ :=
  (1 - |t x|)^q * c x

private def divergenceCoeff (q : ℕ) (i : Fin 4) (c : E → ℝ) (x : E) : ℝ :=
  powerCoeff q (d c i) x -
    (q : ℝ) * (1 - |t x|)^(q - 1) * sg (t x) * inner ℝ (b i) (b n) * c x

private theorem divergence_component_pair {r R : ℝ} (hr : 0 < r) (hR : r < R)
    (q : ℕ) (i : Fin 4) {c : E → ℝ} (hc : ContDiffOn ℝ ∞ c (ball R))
    {ℓ : Dir} {u v U V : E → ℝ} (hu : WeakPair r ℓ u v) (hU : WeakPair r ℓ U V) :
    WeakPair r ℓ (fun x => divergenceCoeff q i c x * u x + powerCoeff q c x * U x)
      (fun x => (divergenceCoeff q i c x * v x + powerCoeff q c x * V x) +
        (divergenceCoeff q i (d c ℓ.val) x * u x + powerCoeff q (d c ℓ.val) x * U x)) := by
  have hA := factor_weak_pair hr hR false q hc hU
  have hD := factor_weak_pair hr hR false q (directional_smoothOn hc i) hu
  have hNormal := factor_weak_pair hr hR true (q - 1) hc hu
  have hRaw := weak_pair_add
    (weak_pair_sub hD (weak_pair_const_mul ((q : ℝ) * inner ℝ (b i) (b n)) hNormal)) hA
  refine weak_pair_ae ?_ ?_ hRaw
  · exact Filter.Eventually.of_forall fun x => by
      simp only [factor_unsigned, factor_signed, divergenceCoeff, powerCoeff]
      ring
  · filter_upwards [ae_restrict_mem (μ := (volume : Measure E)) Metric.isOpen_ball.measurableSet] with x hx
    have hs := directional_second_symmetric hc (Metric.ball_subset_ball hR.le hx) i ℓ.val
    simp only [factor_unsigned, factor_signed, divergenceCoeff, powerCoeff, hs]
    ring

run_cmd recordBoundary "SAME_A_AND_DIV_A_WORD_FACTORS_WITH_THEIR_ACTUAL_WEAK_PRODUCTS"

set_option linter.unusedTactic false in
theorem the_actual_reflected_finite_word_forcing_has_its_next_weak_tangent_derivative :
let E4 := S4StereographicMetric.E4;
  let b := S4StereographicMetric.basis;
  let n : Fin 4 := 3;
  let Dir := {i : Fin 4 // i ≠ n};
  let t := fun x : E4 => inner ℝ x (b n);
  let sg := fun s : ℝ => if 0 < s then (1 : ℝ) else if s < 0 then -1 else 0;
  let d := fun (u : E4 → ℝ) (i : Fin 4) (x : E4) => fderiv ℝ u x (b i);
  ∀ (r R : ℝ), 0 < r → r < R →
    let Q := Metric.ball (0 : E4) r;
    let μ := (volume : Measure E4).restrict Q;
    let L2 := Lp ℝ 2 μ;
    let WD := fun (u v : E4 → ℝ) (ℓ : Dir) =>
      ∀ φ : E4 → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Q →
        (∫ x : E4, v x * φ x ∂μ) = -(∫ x : E4, u x * d φ ℓ.val x ∂μ);
    ∀ (q : Fin 4 → Fin 4 → ℕ) (c : Fin 4 → Fin 4 → E4 → ℝ),
      (∀ i j, ContDiffOn ℝ ∞ (c i j) (Metric.ball (0 : E4) R)) →
      let a := fun x : E4 => 1 - |t x|;
      let cw := fun (w : List Dir) (i j : Fin 4) => w.foldl (fun f ℓ => d f ℓ.val) (c i j);
      let A := fun (w : List Dir) (i j : Fin 4) (x : E4) => a x ^ q i j * cw w i j x;
      let D := fun (w : List Dir) (i j : Fin 4) (x : E4) =>
        a x ^ q i j * d (cw w i j) i x -
          (q i j : ℝ) * a x ^ (q i j - 1) * sg (t x) * inner ℝ (b i) (b n) * cw w i j x;
      let splits := fun (w : List Dir) =>
        w.foldl (fun (z : List (List Dir × List Dir)) ℓ =>
          z.flatMap (fun p => [(p.1 ++ [ℓ], p.2), (p.1, p.2 ++ [ℓ])])) [([], [])];
      ∀ (N : ℕ) (F : List Dir → L2)
        (g : List Dir → Fin 4 → L2) (H : List Dir → Fin 4 → Fin 4 → L2),
        (∀ w, w.length ≤ N → ∀ ℓ : Dir, WD (F w) (F (w ++ [ℓ])) ℓ) →
        (∀ w, w.length < N → ∀ (ℓ : Dir) (j : Fin 4),
          WD (g w j) (g (w ++ [ℓ]) j) ℓ) →
        (∀ w, w.length < N → ∀ (ℓ : Dir) (i j : Fin 4),
          WD (H w i j) (H (w ++ [ℓ]) i j) ℓ) →
        let divTerm := fun (v w : List Dir) (x : E4) =>
          ∑ i : Fin 4, ∑ j : Fin 4, (D w i j x * g v j x + A w i j x * H v i j x);
        let f := fun (w : List Dir) (x : E4) => F w x -
          (((splits w).filter (fun p => !p.2.isEmpty)).map (fun p => divTerm p.1 p.2 x)).sum;
        ∀ w, w.length ≤ N →
          MemLp (f w) 2 μ ∧
          ∀ ℓ : Dir,
            let next := fun x : E4 => f (w ++ [ℓ]) x + divTerm w [ℓ] x;
            MemLp next 2 μ ∧ WD (f w) next ℓ := by
  intro E4 b n Dir t sg d r R hr hR Q μ L2 WD q c hc a cw A D splits N F g H hF hG hH divTerm f w hw
  have hNext (ℓ : Dir) :
      WeakPair r ℓ (f w) (fun x => f (w ++ [ℓ]) x + divTerm w [ℓ] x) := by
    have hDiv (v u : Word) (hv : v.length < N) :
        WeakPair r ℓ (divTerm v u)
          (fun x => divTerm (v ++ [ℓ]) u x + divTerm v (u ++ [ℓ]) x) := by
      let old (i j : Fin 4) (x : E4) := D u i j x * g v j x + A u i j x * H v i j x
      let left (i j : Fin 4) (x : E4) :=
        D u i j x * g (v ++ [ℓ]) j x + A u i j x * H (v ++ [ℓ]) i j x
      let right (i j : Fin 4) (x : E4) :=
        D (u ++ [ℓ]) i j x * g v j x + A (u ++ [ℓ]) i j x * H v i j x
      have hTerm (i j : Fin 4) : WeakPair r ℓ (old i j) (fun x => left i j x + right i j x) := by
        have hC : ContDiffOn ℝ ∞ (cw u i j) (Metric.ball (0 : E4) R) := word_smoothOn (hc i j) u
        have hCW : cw (u ++ [ℓ]) i j = d (cw u i j) ℓ.val := word_append u ℓ (c i j)
        have hA : A (u ++ [ℓ]) i j = powerCoeff (q i j) (d (cw u i j) ℓ.val) := by
          change powerCoeff (q i j) (cw (u ++ [ℓ]) i j) = _
          rw [hCW]
        have hD : D (u ++ [ℓ]) i j = divergenceCoeff (q i j) i (d (cw u i j) ℓ.val) := by
          change divergenceCoeff (q i j) i (cw (u ++ [ℓ]) i j) = _
          rw [hCW]
        have hg : WeakPair r ℓ (fun x => g v j x) (fun x => g (v ++ [ℓ]) j x) :=
          ⟨Lp.memLp _, Lp.memLp _, hG v hv ℓ j⟩
        have hHess : WeakPair r ℓ (fun x => H v i j x) (fun x => H (v ++ [ℓ]) i j x) :=
          ⟨Lp.memLp _, Lp.memLp _, hH v hv ℓ i j⟩
        unfold right
        rw [hA, hD]
        exact divergence_component_pair hr hR (q i j) i hC hg hHess
      have hTerms : WeakPair r ℓ (fun x => ∑ i : Fin 4, ∑ j : Fin 4, old i j x)
          (fun x => ∑ i : Fin 4, ∑ j : Fin 4, (left i j x + right i j x)) :=
        weak_pair_finset Finset.univ _ _ (fun i _ =>
          weak_pair_finset Finset.univ _ _ (fun j _ => hTerm i j))
      refine weak_pair_eq rfl ?_ hTerms
      funext x
      change (∑ i : Fin 4, ∑ j : Fin 4, (left i j x + right i j x)) =
        (∑ i : Fin 4, ∑ j : Fin 4, left i j x) + ∑ i : Fin 4, ∑ j : Fin 4, right i j x
      simp only [Finset.sum_add_distrib]
    let ps := properSplits (splitList w)
    let old (p : Split) := divTerm p.1 p.2
    let next (p : Split) (x : E4) :=
      divTerm (p.1 ++ [ℓ]) p.2 x + divTerm p.1 (p.2 ++ [ℓ]) x
    have hTerms := weak_pair_list ps old next (fun p hp =>
      hDiv p.1 p.2 ((proper_left_lt w hp).trans_le hw))
    have hForce : WeakPair r ℓ (fun x => F w x) (fun x => F (w ++ [ℓ]) x) :=
      ⟨Lp.memLp _, Lp.memLp _, hF w hw ℓ⟩
    have hNextEq : (fun x => F (w ++ [ℓ]) x - (ps.map (fun p => next p x)).sum) =
        fun x => f (w ++ [ℓ]) x + divTerm w [ℓ] x := by
      funext x
      have hSum : ((properSplits (splitList (w ++ [ℓ]))).map (fun p => divTerm p.1 p.2 x)).sum =
          (ps.map (fun p => next p x)).sum + divTerm w [ℓ] x := by
        rw [split_append, proper_step_sum _ _ (fun v u => divTerm v u x), empty_right_unique]
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.nil_append, add_zero]
        rfl
      change F (w ++ [ℓ]) x - (ps.map (fun p => next p x)).sum =
        F (w ++ [ℓ]) x -
          ((properSplits (splitList (w ++ [ℓ]))).map (fun p => divTerm p.1 p.2 x)).sum +
            divTerm w [ℓ] x
      rw [hSum]
      ring
    exact weak_pair_eq rfl hNextEq (weak_pair_sub hForce hTerms)
  exact ⟨(hNext ⟨0, by decide⟩).1, fun ℓ => (hNext ℓ).2⟩

run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalReflectedWeakTangentForcingHasItsFiniteWordDerivative
