import KnotHolonomy.ProofExecution20261113.OriginalWeakEllipticEquationHasItsHessianOnTheSameQuarterBall
import KnotHolonomy.ProofExecution20261113.OriginalReflectedDivergenceTangentialDerivativeHasActualForcing
import KnotHolonomy.ProofExecution20261113.OriginalWeakHessiansCommuteWithTheSameWeakDirectionalDerivative
import KnotHolonomy.ProofExecution20261113.OriginalReflectedWeakTangentForcingHasItsFiniteWordDerivative

noncomputable section
open Filter Set MeasureTheory
open scoped _root_.Topology MeasureTheory ContDiff BigOperators InnerProductSpace ENNReal Matrix Pointwise
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 12000000

namespace KnotHolonomy.ProofExecution20261113.OriginalReflectedNeumannHasItsFiniteTangentialWeakJetTower

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B991:{stage}:NOT_PASS {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_4f8f7dc3fbb6_B991_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else if (cwd.parent.bind (fun p => p.fileName)) == some "B991" then
    IO.FS.withFile "B991_RESIDENT_BOUNDARIES.log" .append fun out => do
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
private abbrev Field := E → ℝ
private abbrev MatrixField := Fin 4 → Fin 4 → Field
private abbrev Mat := Matrix (Fin 4) (Fin 4) ℝ
private abbrev t (x : E) := inner ℝ x (b n)
private abbrev sg (s : ℝ) := if 0 < s then (1 : ℝ) else if s < 0 then -1 else 0
private abbrev d (c : Field) (i : Fin 4) (x : E) := fderiv ℝ c x (b i)
private abbrev ball (r : ℝ) := Metric.ball (0 : E) r
private abbrev μ (r : ℝ) := (volume : Measure E).restrict (ball r)
private abbrev L2 (r : ℝ) := Lp ℝ 2 (μ r)
private abbrev Grad (r : ℝ) := Fin 4 → L2 r
private abbrev Hess (r : ℝ) := Fin 4 → Fin 4 → L2 r

private def WD (r : ℝ) (u v : Field) (i : Fin 4) : Prop :=
  ∀ φ : Field, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ ball r →
    (∫ x, v x * φ x ∂(μ r)) = -(∫ x, u x * d φ i x ∂(μ r))

private def W (r : ℝ) (u : Field) (g : Fin 4 → Field) : Prop :=
  ∀ i : Fin 4, WD r u (g i) i

private def EqOnBall (r : ℝ) (A : MatrixField) (g : Fin 4 → Field) (f : Field) : Prop :=
  ∀ φ : Field, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ ball r →
    (∑ i : Fin 4, ∑ j : Fin 4, ∫ x, A i j x * g j x * d φ i x ∂(μ r)) =
      -(∫ x, f x * φ x ∂(μ r))

private theorem measure_mono {ρ r : ℝ} (h : ρ ≤ r) : μ ρ ≤ μ r :=
  Measure.restrict_mono (Metric.ball_subset_ball h) le_rfl

private theorem ae_lower {ρ r : ℝ} (h : ρ ≤ r) {u v : Field} (hu : u =ᵐ[μ r] v) :
    u =ᵐ[μ ρ] v :=
  hu.filter_mono (measure_mono h).absolutelyContinuous.ae_le

private noncomputable def cut {ρ r : ℝ} (h : ρ ≤ r) (u : L2 r) : L2 ρ :=
  ((Lp.memLp u).mono_measure (measure_mono h)).toLp _

private theorem cut_ae {ρ r : ℝ} (h : ρ ≤ r) (u : L2 r) :
    (fun x => cut h u x) =ᵐ[μ ρ] (fun x => u x) :=
  ((Lp.memLp u).mono_measure (measure_mono h)).coeFn_toLp

private theorem test_cut {ρ r : ℝ} (h : ρ ≤ r) {f φ : Field} (hφ : tsupport φ ⊆ ball ρ) :
    (∫ x, f x * φ x ∂(μ ρ)) = ∫ x, f x * φ x ∂(μ r) := by
  have hz (x : E) (hx : x ∉ ball ρ) : f x * φ x = 0 := by
    rw [image_eq_zero_of_notMem_tsupport (fun h' => hx (hφ h')), mul_zero]
  calc
    _ = ∫ x, f x * φ x := setIntegral_eq_integral_of_forall_compl_eq_zero hz
    _ = _ := (setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun x hx => hz x (fun hy => hx (Metric.ball_subset_ball h hy)))).symm

private theorem wd_cut {ρ r : ℝ} (h : ρ ≤ r) {u v : Field} {i : Fin 4}
    (hw : WD r u v i) : WD ρ u v i := by
  intro φ hφ hK hSupp
  have hD : tsupport (d φ i) ⊆ ball ρ := (tsupport_fderiv_apply_subset ℝ (b i)).trans hSupp
  calc
    _ = ∫ x, v x * φ x ∂(μ r) := test_cut h hSupp
    _ = -(∫ x, u x * d φ i x ∂(μ r)) := hw φ hφ hK (hSupp.trans (Metric.ball_subset_ball h))
    _ = _ := congrArg Neg.neg (test_cut h hD).symm

private theorem wd_ae {ρ : ℝ} {u v u' v' : Field} {i : Fin 4}
    (hu : u =ᵐ[μ ρ] u') (hv : v =ᵐ[μ ρ] v') (hw : WD ρ u v i) : WD ρ u' v' i := by
  intro φ hφ hK hSupp
  calc
    _ = ∫ x, v x * φ x ∂(μ ρ) := integral_congr_ae (hv.symm.mul Filter.EventuallyEq.rfl)
    _ = -(∫ x, u x * d φ i x ∂(μ ρ)) := hw φ hφ hK hSupp
    _ = _ := congrArg Neg.neg (integral_congr_ae (hu.mul Filter.EventuallyEq.rfl))

private theorem weak_cut {ρ r : ℝ} (h : ρ ≤ r) {u u' : Field} {g g' : Fin 4 → Field}
    (hu : u =ᵐ[μ ρ] u') (hg : ∀ j, g j =ᵐ[μ ρ] g' j) (hw : W r u g) :
    W ρ u' g' :=
  fun j => wd_ae hu (hg j) (wd_cut h (hw j))

private theorem eq_cut {ρ r : ℝ} (h : ρ ≤ r) {A : MatrixField}
    {g : Fin 4 → Field} {f : Field} (he : EqOnBall r A g f) : EqOnBall ρ A g f := by
  intro φ hφ hK hSupp
  calc
    _ = ∑ i : Fin 4, ∑ j : Fin 4, ∫ x, A i j x * g j x * d φ i x ∂(μ r) := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      exact test_cut h ((tsupport_fderiv_apply_subset ℝ (b i)).trans hSupp)
    _ = -(∫ x, f x * φ x ∂(μ r)) := he φ hφ hK (hSupp.trans (Metric.ball_subset_ball h))
    _ = _ := congrArg Neg.neg (test_cut h hSupp).symm

private theorem eq_ae {ρ : ℝ} {A : MatrixField} {g g' : Fin 4 → Field} {f f' : Field}
    (hg : ∀ j, g j =ᵐ[μ ρ] g' j) (hf : f =ᵐ[μ ρ] f') (he : EqOnBall ρ A g f) :
    EqOnBall ρ A g' f' := by
  intro φ hφ hK hSupp
  calc
    _ = ∑ i : Fin 4, ∑ j : Fin 4, ∫ x, A i j x * g j x * d φ i x ∂(μ ρ) := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      exact integral_congr_ae ((Filter.EventuallyEq.rfl.mul (hg j).symm).mul Filter.EventuallyEq.rfl)
    _ = -(∫ x, f x * φ x ∂(μ ρ)) := he φ hφ hK hSupp
    _ = _ := congrArg Neg.neg (integral_congr_ae (hf.mul Filter.EventuallyEq.rfl))

private structure Elliptic (r : ℝ) (A : MatrixField) (M L c₀ : ℝ) : Prop where
  cont : ∀ i j, ContinuousOn (A i j) (ball r)
  bound : ∀ x ∈ ball r, ∀ i j, |A i j x| ≤ M
  lip : ∀ x ∈ ball r, ∀ y ∈ ball r, ∀ i j, |A i j x - A i j y| ≤ L * ‖x-y‖
  lower : ∀ x ∈ ball r, ∀ ξ : Fin 4 → ℝ, c₀ * (∑ i, (ξ i)^2) ≤
    ∑ i, ∑ j, ξ i * A i j x * ξ j

private theorem Elliptic.cut {ρ r M L c₀ : ℝ} {A : MatrixField}
    (hA : Elliptic r A M L c₀) (h : ρ ≤ r) : Elliptic ρ A M L c₀ := by
  have hm : ball ρ ⊆ ball r := Metric.ball_subset_ball h
  exact ⟨fun i j => (hA.cont i j).mono hm,
    fun x hx => hA.bound x (hm hx), fun x hx y hy => hA.lip x (hm hx) y (hm hy),
    fun x hx => hA.lower x (hm hx)⟩

private theorem get_hessian {r M L c₀ : ℝ} (hr : 0 < r) (hCut : r/4 ≤ r) (hM : 0 ≤ M)
    (hL : 0 ≤ L) (hc₀ : 0 < c₀) {A : MatrixField} (hA : Elliptic r A M L c₀)
    (u : L2 r) (g : Grad r) (f : Field) (hf : MemLp f 2 (μ r))
    (hw : W r u (fun j x => g j x)) (he : EqOnBall r A (fun j x => g j x) f) :
    ∃ H : Hess (r/4), (∀ j, W (r/4) (cut hCut (g j)) (fun i x => H i j x)) ∧
      ∀ i j, H i j = H j i := by
  obtain ⟨_, _, hh⟩ :=
    OriginalWeakEllipticEquationHasItsHessianOnTheSameQuarterBall.the_original_local_weak_solution_has_its_actual_symmetric_Hessian_on_the_quarter_ball
      (0 : E) r M L c₀ hr hM hL hc₀
  obtain ⟨H, hH, hS, _⟩ := hh (fun x i j => A i j x) hA.cont hA.bound hA.lip hA.lower
    u f (fun j x => g j x) (Lp.memLp u) hf (fun j => Lp.memLp (g j))
    (fun φ hφ hK hSupp j => hw j φ hφ hK hSupp) he
  exact ⟨H, fun j i => wd_ae (cut_ae hCut (g j)).symm Filter.EventuallyEq.rfl
      (fun φ hφ hK hSupp => hH j φ hφ hK hSupp i), hS⟩

run_cmd recordBoundary "SAME_LP_RESTRICTION_AND_B971_HESSIAN"
private def splitStep (ps : List Split) (ℓ : Dir) : List Split :=
  ps.flatMap fun p => [(p.1 ++ [ℓ], p.2), (p.1, p.2 ++ [ℓ])]

private def splitList (w : Word) : List Split :=
  w.foldl splitStep [([], [])]

private def properSplits (ps : List Split) : List Split :=
  ps.filter fun p => !p.2.isEmpty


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

private theorem proper_left_lt (w : Word) {p : Split}
    (hp : p ∈ properSplits (splitList w)) : p.1.length < w.length := by
  have hall := List.mem_filter.mp hp
  have h := split_length w p hall.1
  have hRight : 0 < p.2.length := by
    rcases he : p.2 with _ | ⟨_, _⟩
    · simpa [he] using hall.2
    · simp
  omega


private def wordCoeff (c : MatrixField) (w : Word) (i j : Fin 4) : Field :=
  w.foldl (fun f ℓ => d f ℓ.val) (c i j)

private def aCoeff (q : Fin 4 → Fin 4 → ℕ) (c : MatrixField) (w : Word) : MatrixField :=
  fun i j x => (1 - |t x|)^q i j * wordCoeff c w i j x

private def dCoeff (q : Fin 4 → Fin 4 → ℕ) (c : MatrixField) (w : Word) : MatrixField :=
  fun i j x => (1 - |t x|)^q i j * d (wordCoeff c w i j) i x -
    (q i j : ℝ) * (1 - |t x|)^(q i j - 1) * sg (t x) * inner ℝ (b i) (b n) * wordCoeff c w i j x

private def divTerm (q : Fin 4 → Fin 4 → ℕ) (c : MatrixField)
    (g : Word → Fin 4 → Field) (H : Word → MatrixField) (v w : Word) : Field :=
  fun x => ∑ i : Fin 4, ∑ j : Fin 4,
    (dCoeff q c w i j x * g v j x + aCoeff q c w i j x * H v i j x)

private def forcing (q : Fin 4 → Fin 4 → ℕ) (c : MatrixField)
    (F : Word → Field) (g : Word → Fin 4 → Field) (H : Word → MatrixField) (w : Word) : Field :=
  fun x => F w x - ((properSplits (splitList w)).map (fun p => divTerm q c g H p.1 p.2 x)).sum

private theorem forcing_nil (q : Fin 4 → Fin 4 → ℕ) (c : MatrixField)
    (F : Word → Field) (g : Word → Fin 4 → Field) (H : Word → MatrixField) :
    forcing q c F g H [] = F [] := by
  funext x
  simp [forcing, splitList, properSplits]

private theorem list_sum_ae {r : ℝ} (ps : List Split) {A B : Split → Field}
    (h : ∀ p ∈ ps, A p =ᵐ[μ r] B p) :
    (fun x => (ps.map (fun p => A p x)).sum) =ᵐ[μ r] (fun x => (ps.map (fun p => B p x)).sum) := by
  induction ps with
  | nil => exact Filter.EventuallyEq.rfl
  | cons p ps ih =>
    have h₁ := h p List.mem_cons_self
    have h₂ := ih (fun s hs => h s (List.mem_cons_of_mem p hs))
    exact h₁.add h₂

private theorem forcing_ae {r : ℝ} {q : Fin 4 → Fin 4 → ℕ} {c : MatrixField}
    {F F' : Word → Field} {g g' : Word → Fin 4 → Field} {H H' : Word → MatrixField} (w : Word)
    (hF : F w =ᵐ[μ r] F' w)
    (hg : ∀ v, v.length < w.length → ∀ j, g v j =ᵐ[μ r] g' v j)
    (hH : ∀ v, v.length < w.length → ∀ i j, H v i j =ᵐ[μ r] H' v i j) :
    forcing q c F g H w =ᵐ[μ r] forcing q c F' g' H' w := by
  apply hF.sub
  apply list_sum_ae
  intro p hp
  have hv := proper_left_lt w hp
  have hga := ae_all_iff.2 (hg p.1 hv)
  have hHa := ae_all_iff.2 (fun i => ae_all_iff.2 (hH p.1 hv i))
  filter_upwards [hga, hHa] with x hxG hxH
  unfold divTerm
  simp only [hxG, hxH]

private abbrev rawGrad {r : ℝ} (g : Word → Grad r) : Word → Fin 4 → Field :=
  fun w i x => g w i x
private abbrev rawHess {r : ℝ} (H : Word → Hess r) : Word → MatrixField :=
  fun w i j x => H w i j x
private abbrev rawLoad {r : ℝ} (F : Word → L2 r) : Word → Field :=
  fun w x => F w x

private structure Tower (r ρ : ℝ) (N : ℕ) (q : Fin 4 → Fin 4 → ℕ) (c : MatrixField)
    (u₀ : L2 r) (g₀ : Grad r) (F : Word → L2 r) where
  u : Word → L2 ρ
  g : Word → Grad ρ
  H : Word → Hess ρ
  baseU : (fun x => u [] x) =ᵐ[μ ρ] (fun x => u₀ x)
  baseG : ∀ j, (fun x => g [] j x) =ᵐ[μ ρ] (fun x => g₀ j x)
  solved : ∀ w, w.length ≤ N →
    W ρ (u w) (rawGrad g w) ∧
    (∀ j, W ρ (g w j) (fun i x => H w i j x)) ∧
    (∀ i j, H w i j = H w j i) ∧
    MemLp (forcing q c (rawLoad F) (rawGrad g) (rawHess H) w) 2 (μ ρ) ∧
    EqOnBall ρ (aCoeff q c []) (rawGrad g w) (forcing q c (rawLoad F) (rawGrad g) (rawHess H) w)
  link : ∀ w, w.length < N → ∀ ℓ : Dir,
    u (w ++ [ℓ]) = g w ℓ.val ∧ (∀ j, g (w ++ [ℓ]) j = H w j ℓ.val) ∧
    ∀ i j, WD ρ (H w i j) (H (w ++ [ℓ]) i j) ℓ.val

run_cmd recordBoundary "EXACT_FORCE_TRANSPORT_USES_ONLY_PROPER_PREFIX_LENGTHS"

private theorem base_tower {r M L c₀ : ℝ} (hr : 0 < r) (hM : 0 ≤ M) (hL : 0 ≤ L) (hc₀ : 0 < c₀)
    {q : Fin 4 → Fin 4 → ℕ} {c : MatrixField} (he : Elliptic r (aCoeff q c []) M L c₀)
    (u₀ : L2 r) (g₀ : Grad r) (F : Word → L2 r)
    (hw : W r u₀ (fun i x => g₀ i x)) (hEq : EqOnBall r (aCoeff q c []) (fun i x => g₀ i x) (F [])) :
    Nonempty (Tower r (r/4) 0 q c u₀ g₀ F) := by
  have hCut : r/4 ≤ r := by linarith
  obtain ⟨H₀, hH₀, hSym⟩ := get_hessian hr hCut hM hL hc₀ he u₀ g₀ (F []) (Lp.memLp (F [])) hw hEq
  refine ⟨⟨fun _ => cut hCut u₀, fun _ i => cut hCut (g₀ i), fun _ => H₀,
    cut_ae hCut u₀, fun j => cut_ae hCut (g₀ j), ?_, ?_⟩⟩
  · intro w hwlen
    have hz : w.length = 0 := by omega
    have hNil : w = [] := List.length_eq_zero_iff.mp hz
    subst w
    rw [forcing_nil]
    exact ⟨weak_cut hCut (cut_ae hCut u₀).symm (fun i => (cut_ae hCut (g₀ i)).symm) hw, hH₀, hSym,
      (Lp.memLp (F [])).mono_measure (measure_mono hCut),
      eq_ae (fun i => (cut_ae hCut (g₀ i)).symm) Filter.EventuallyEq.rfl (eq_cut hCut hEq)⟩
  · intro w hwlen
    omega

private theorem advance_branch {r ρ R M L c₀ : ℝ} {N : ℕ}
    {q : Fin 4 → Fin 4 → ℕ} {c : MatrixField} {u₀ : L2 r} {g₀ : Grad r} {F : Word → L2 r}
    (T : Tower r ρ N q c u₀ g₀ F)
    (hρ : 0 < ρ) (hρr : ρ ≤ r) (hρR : ρ < R) (hCut : ρ/4 ≤ ρ)
    (hM : 0 ≤ M) (hL : 0 ≤ L) (hc₀ : 0 < c₀)
    (hc : ∀ i j, ContDiffOn ℝ ∞ (c i j) (ball R)) (he : Elliptic ρ (aCoeff q c []) M L c₀)
    (hF : ∀ (w : Word) (ℓ : Dir), WD r (F w) (F (w ++ [ℓ])) ℓ.val)
    (w : Word) (hw : w.length ≤ N) (ℓ : Dir) :
    ∃ K : Hess (ρ/4),
      W (ρ/4) (cut hCut (T.g w ℓ.val)) (fun j x => cut hCut (T.H w j ℓ.val) x) ∧
      (∀ j, W (ρ/4) (cut hCut (T.H w j ℓ.val)) (fun i x => K i j x)) ∧
      (∀ i j, K i j = K j i) ∧
      MemLp (forcing q c (rawLoad F) (rawGrad T.g) (rawHess T.H) (w ++ [ℓ])) 2 (μ (ρ/4)) ∧
      EqOnBall (ρ/4) (aCoeff q c []) (fun j x => cut hCut (T.H w j ℓ.val) x)
        (forcing q c (rawLoad F) (rawGrad T.g) (rawHess T.H) (w ++ [ℓ])) := by
  let Fρ (v : Word) : L2 ρ := cut hρr (F v)
  have hFρ (v : Word) (_ : v.length ≤ N) (i : Dir) : WD ρ (Fρ v) (Fρ (v ++ [i])) i.val :=
    wd_ae (cut_ae hρr (F v)).symm (cut_ae hρr (F (v ++ [i]))).symm (wd_cut hρr (hF v i))
  have hGρ (v : Word) (hv : v.length < N) (i : Dir) (j : Fin 4) :
      WD ρ (T.g v j) (T.g (v ++ [i]) j) i.val := by
    rw [(T.link v hv i).2.1 j, (T.solved v hv.le).2.2.1 j i.val]
    exact (T.solved v hv.le).2.1 j i.val
  have hHρ (v : Word) (hv : v.length < N) (i : Dir) (j k : Fin 4) :
      WD ρ (T.H v j k) (T.H (v ++ [i]) j k) i.val :=
    (T.link v hv i).2.2 j k
  have h990 :=
    OriginalReflectedWeakTangentForcingHasItsFiniteWordDerivative.the_actual_reflected_finite_word_forcing_has_its_next_weak_tangent_derivative
      ρ R hρ hρR q c hc N Fρ T.g T.H hFρ hGρ hHρ w hw
  let load := forcing q c (rawLoad F) (rawGrad T.g) (rawHess T.H)
  let loadρ := forcing q c (rawLoad Fρ) (rawGrad T.g) (rawHess T.H)
  let correction := divTerm q c (rawGrad T.g) (rawHess T.H) w [ℓ]
  let next (x : E) := load (w ++ [ℓ]) x + correction x
  let nextρ (x : E) := loadρ (w ++ [ℓ]) x + correction x
  have hlo (v : Word) : loadρ v =ᵐ[μ ρ] load v :=
    forcing_ae v (cut_ae hρr (F v)) (fun _ _ _ => Filter.EventuallyEq.rfl)
      (fun _ _ _ _ => Filter.EventuallyEq.rfl)
  have hNextρ : MemLp nextρ 2 (μ ρ) ∧ WD ρ (loadρ w) nextρ ℓ.val := h990.2 ℓ
  have hNextEq : nextρ =ᵐ[μ ρ] next := (hlo (w ++ [ℓ])).add Filter.EventuallyEq.rfl
  have hNext : MemLp next 2 (μ ρ) := (memLp_congr_ae hNextEq).mp hNextρ.1
  let fℓ : L2 ρ := hNext.toLp next
  have hfℓ : (fun x => fℓ x) =ᵐ[μ ρ] next := hNext.coeFn_toLp
  have hLoadDerivative : WD ρ (load w) fℓ ℓ.val :=
    wd_ae (hlo w) (hNextEq.trans hfℓ.symm) hNextρ.2
  obtain ⟨hW, hH, hSym, hLoad, hEq⟩ := T.solved w hw
  let newLoad (x : E) := fℓ x - correction x
  have h981 : MemLp newLoad 2 (μ ρ) ∧
      W ρ (T.g w ℓ.val) (fun j x => T.H w j ℓ.val x) ∧
      EqOnBall ρ (aCoeff q c []) (fun j x => T.H w j ℓ.val x) newLoad := by
    obtain ⟨hm, hw', he'⟩ :=
      OriginalReflectedDivergenceTangentialDerivativeHasActualForcing.the_exact_original_reflected_weak_equation_differentiates_tangentially_with_its_actual_forcing
        ρ R hρ hρR q c hc ℓ.val ℓ.property (T.u w) (load w) fℓ (T.g w) (T.H w)
        (Lp.memLp (T.u w)) hLoad (fun φ hφ hK hs j => hW j φ hφ hK hs)
        (fun j φ hφ hK hs i => hH j i φ hφ hK hs) hSym hLoadDerivative hEq
    exact ⟨hm, fun j φ hφ hK hs => hw' φ hφ hK hs j, he'⟩
  have hCancel : newLoad =ᵐ[μ ρ] load (w ++ [ℓ]) := by
    filter_upwards [hfℓ] with x hx
    change fℓ x - correction x = _
    rw [hx]
    exact add_sub_cancel_right _ _
  have hm : MemLp (load (w ++ [ℓ])) 2 (μ ρ) := (memLp_congr_ae hCancel).mp h981.1
  have hEqNew : EqOnBall ρ (aCoeff q c []) (fun j x => T.H w j ℓ.val x) (load (w ++ [ℓ])) :=
    eq_ae (fun _ => Filter.EventuallyEq.rfl) hCancel h981.2.2
  obtain ⟨K, hK, hKsym⟩ := get_hessian hρ hCut hM hL hc₀ he (T.g w ℓ.val)
    (fun j => T.H w j ℓ.val) (load (w ++ [ℓ])) hm h981.2.1 hEqNew
  exact ⟨K, weak_cut hCut (cut_ae hCut (T.g w ℓ.val)).symm
      (fun j => (cut_ae hCut (T.H w j ℓ.val)).symm) h981.2.1,
    hK, hKsym, hm.mono_measure (measure_mono hCut),
    eq_ae (fun j => (cut_ae hCut (T.H w j ℓ.val)).symm) Filter.EventuallyEq.rfl (eq_cut hCut hEqNew)⟩

run_cmd recordBoundary "B990_SINGLETON_CANCELED_IN_THE_SAME_B981_PDE_BEFORE_B971"

private def lastDir (w : Word) : Dir := w.getLast?.getD ⟨0, by decide⟩

private theorem lastDir_append (w : Word) (ℓ : Dir) : lastDir (w ++ [ℓ]) = ℓ := by
  simp [lastDir]

private theorem decompose_nonempty {w : Word} (h : w ≠ []) : ∃ v : Word, ∃ ℓ : Dir, w = v ++ [ℓ] :=
  ⟨w.dropLast, w.getLast h, (List.dropLast_append_getLast h).symm⟩

private theorem tower_step {r ρ R M L c₀ : ℝ} {N : ℕ}
    {q : Fin 4 → Fin 4 → ℕ} {c : MatrixField} {u₀ : L2 r} {g₀ : Grad r} {F : Word → L2 r}
    (T : Tower r ρ N q c u₀ g₀ F)
    (hρ : 0 < ρ) (hρr : ρ ≤ r) (hρR : ρ < R)
    (hM : 0 ≤ M) (hL : 0 ≤ L) (hc₀ : 0 < c₀)
    (hc : ∀ i j, ContDiffOn ℝ ∞ (c i j) (ball R)) (he : Elliptic ρ (aCoeff q c []) M L c₀)
    (hF : ∀ (w : Word) (ℓ : Dir), WD r (F w) (F (w ++ [ℓ])) ℓ.val) :
    Nonempty (Tower r (ρ/4) (N+1) q c u₀ g₀ F) := by
  classical
  have hCut : ρ/4 ≤ ρ := by linarith
  let advance := advance_branch T hρ hρr hρR hCut hM hL hc₀ hc he hF
  let nextH (v : Word) (ℓ : Dir) : Hess (ρ/4) :=
    if h : v.length ≤ N then Classical.choose (advance v h ℓ) else 0
  let uNew (w : Word) : L2 (ρ/4) :=
    if w.length ≤ N then cut hCut (T.u w) else cut hCut (T.g w.dropLast (lastDir w).val)
  let gNew (w : Word) (j : Fin 4) : L2 (ρ/4) :=
    if w.length ≤ N then cut hCut (T.g w j) else cut hCut (T.H w.dropLast j (lastDir w).val)
  let HNew (w : Word) (i j : Fin 4) : L2 (ρ/4) :=
    if w.length ≤ N then cut hCut (T.H w i j) else nextH w.dropLast (lastDir w) i j
  have hUold (w : Word) (hw : w.length ≤ N) : uNew w = cut hCut (T.u w) := by
    simp [uNew, hw]
  have hGold (w : Word) (hw : w.length ≤ N) (j : Fin 4) : gNew w j = cut hCut (T.g w j) := by
    simp [gNew, hw]
  have hHold (w : Word) (hw : w.length ≤ N) (i j : Fin 4) : HNew w i j = cut hCut (T.H w i j) := by
    simp [HNew, hw]
  have hUedge (v : Word) (ℓ : Dir) (hv : ¬ (v ++ [ℓ]).length ≤ N) :
      uNew (v ++ [ℓ]) = cut hCut (T.g v ℓ.val) := by
    dsimp only [uNew]
    rw [ite_eq_right hv, List.dropLast_concat, lastDir_append]
  have hGedge (v : Word) (ℓ : Dir) (hv : ¬ (v ++ [ℓ]).length ≤ N) (j : Fin 4) :
      gNew (v ++ [ℓ]) j = cut hCut (T.H v j ℓ.val) := by
    dsimp only [gNew]
    rw [ite_eq_right hv, List.dropLast_concat, lastDir_append]
  have hHedge (v : Word) (ℓ : Dir) (hv : v.length ≤ N) (hEdge : ¬ (v ++ [ℓ]).length ≤ N) (i j : Fin 4) :
      HNew (v ++ [ℓ]) i j = Classical.choose (advance v hv ℓ) i j := by
    dsimp only [HNew]
    rw [ite_eq_right hEdge, List.dropLast_concat, lastDir_append]
    simp only [nextH, dite_eq_left hv]
  let oldLoad := forcing q c (rawLoad F) (rawGrad T.g) (rawHess T.H)
  let newLoad := forcing q c (rawLoad F) (rawGrad gNew) (rawHess HNew)
  have hGae (v : Word) (hv : v.length ≤ N) (j : Fin 4) :
      rawGrad T.g v j =ᵐ[μ (ρ/4)] rawGrad gNew v j := by
    change (fun x => T.g v j x) =ᵐ[μ (ρ/4)] (fun x => gNew v j x)
    rw [hGold v hv j]
    exact (cut_ae hCut (T.g v j)).symm
  have hHae (v : Word) (hv : v.length ≤ N) (i j : Fin 4) :
      rawHess T.H v i j =ᵐ[μ (ρ/4)] rawHess HNew v i j := by
    change (fun x => T.H v i j x) =ᵐ[μ (ρ/4)] (fun x => HNew v i j x)
    rw [hHold v hv i j]
    exact (cut_ae hCut (T.H v i j)).symm
  have hLoad (w : Word) (hw : w.length ≤ N+1) : oldLoad w =ᵐ[μ (ρ/4)] newLoad w :=
    forcing_ae w Filter.EventuallyEq.rfl (fun v hv => hGae v (by omega))
      (fun v hv => hHae v (by omega))
  have hSolved (w : Word) (hw : w.length ≤ N+1) :
      W (ρ/4) (uNew w) (rawGrad gNew w) ∧
      (∀ j, W (ρ/4) (gNew w j) (fun i x => HNew w i j x)) ∧
      (∀ i j, HNew w i j = HNew w j i) ∧
      MemLp (newLoad w) 2 (μ (ρ/4)) ∧
      EqOnBall (ρ/4) (aCoeff q c []) (rawGrad gNew w) (newLoad w) := by
    by_cases hOld : w.length ≤ N
    · obtain ⟨hW, hH, hSym, hMem, hEq⟩ := T.solved w hOld
      have hUae : (fun x => T.u w x) =ᵐ[μ (ρ/4)] (fun x => uNew w x) := by
        rw [hUold w hOld]
        exact (cut_ae hCut (T.u w)).symm
      refine ⟨weak_cut hCut hUae (hGae w hOld) hW, ?_, ?_,
        (memLp_congr_ae (hLoad w hw)).mp (hMem.mono_measure (measure_mono hCut)),
        eq_ae (hGae w hOld) (hLoad w hw) (eq_cut hCut hEq)⟩
      · intro j
        exact weak_cut hCut (hGae w hOld j) (fun i => hHae w hOld i j) (hH j)
      · intro i j
        rw [hHold w hOld i j, hHold w hOld j i, hSym i j]
    · have hNonempty : w ≠ [] := by
        intro hz
        subst w
        exact hOld (Nat.zero_le _)
      obtain ⟨v, ℓ, rfl⟩ := decompose_nonempty hNonempty
      have hv : v.length ≤ N := by
        simp only [List.length_append, List.length_singleton] at hw
        omega
      obtain ⟨hW, hH, hSym, hMem, hEq⟩ := Classical.choose_spec (advance v hv ℓ)
      have hEdgeGrad : rawGrad gNew (v ++ [ℓ]) = (fun j x => cut hCut (T.H v j ℓ.val) x) := by
        funext j x
        change gNew (v ++ [ℓ]) j x = _
        rw [hGedge v ℓ hOld j]
      refine ⟨?_, ?_, ?_, (memLp_congr_ae (hLoad _ hw)).mp hMem, ?_⟩
      · rw [hUedge v ℓ hOld, hEdgeGrad]
        exact hW
      · intro j
        rw [hGedge v ℓ hOld]
        simpa only [hHedge v ℓ hv hOld] using hH j
      · intro i j
        rw [hHedge v ℓ hv hOld i j, hHedge v ℓ hv hOld j i]
        exact hSym i j
      · have he := eq_ae (fun _ => Filter.EventuallyEq.rfl) (hLoad _ hw) hEq
        rw [hEdgeGrad]
        exact he
  refine ⟨⟨uNew, gNew, HNew, ?_, ?_, hSolved, ?_⟩⟩
  · rw [hUold [] (Nat.zero_le _)]
    exact (cut_ae hCut (T.u [])).trans (ae_lower hCut T.baseU)
  · intro j
    rw [hGold [] (Nat.zero_le _) j]
    exact (cut_ae hCut (T.g [] j)).trans (ae_lower hCut (T.baseG j))
  · intro w hw ℓ
    have hw₀ : w.length ≤ N := by omega
    have hw₁ : (w ++ [ℓ]).length ≤ N+1 := by simp only [List.length_append, List.length_singleton]; omega
    have hMatches : uNew (w ++ [ℓ]) = gNew w ℓ.val ∧
        ∀ j, gNew (w ++ [ℓ]) j = HNew w j ℓ.val := by
      by_cases hOld : (w ++ [ℓ]).length ≤ N
      · have hlt : w.length < N := by simp only [List.length_append, List.length_singleton] at hOld; omega
        have h := T.link w hlt ℓ
        refine ⟨?_, ?_⟩
        · rw [hUold _ hOld, hGold _ hw₀, h.1]
        · intro j
          rw [hGold _ hOld, hHold _ hw₀, h.2.1 j]
      · refine ⟨?_, ?_⟩
        · rw [hUedge w ℓ hOld, hGold _ hw₀]
        · intro j
          rw [hGedge w ℓ hOld, hHold _ hw₀]
    have hPrev := hSolved w hw.le
    have hNew := hSolved (w ++ [ℓ]) hw₁
    have hFirst : WD (ρ/4) (uNew w) (uNew (w ++ [ℓ])) ℓ.val := by
      rw [hMatches.1]
      exact hPrev.1 ℓ.val
    have hCom :=
      OriginalWeakHessiansCommuteWithTheSameWeakDirectionalDerivative.the_same_weak_directional_derivative_commutes_with_first_and_second_weak_jets
        (ρ/4) (by positivity) (uNew w) (uNew (w ++ [ℓ])) (gNew w) (gNew (w ++ [ℓ]))
        (HNew w) (HNew (w ++ [ℓ])) ℓ.val hFirst
        (fun j => ⟨hPrev.1 j, hNew.1 j⟩)
        (fun i j => ⟨hPrev.2.1 j i, hNew.2.1 j i⟩)
    exact ⟨hMatches.1, hMatches.2, hCom.2⟩

private def towerRadius (r : ℝ) : ℕ → ℝ
  | 0 => r/4
  | N+1 => towerRadius r N / 4

private theorem radius_pos {r : ℝ} (hr : 0 < r) (N : ℕ) : 0 < towerRadius r N := by
  induction N with
  | zero => exact div_pos hr (by norm_num)
  | succ N ih => exact div_pos ih (by norm_num)

private theorem radius_le {r : ℝ} (hr : 0 < r) (N : ℕ) : towerRadius r N ≤ r := by
  induction N with
  | zero => change r/4 ≤ r; linarith
  | succ N ih =>
    change towerRadius r N / 4 ≤ r
    linarith [radius_pos hr N]

private theorem radius_eq (r : ℝ) (N : ℕ) : towerRadius r N = r / (4 : ℝ)^(N+1) := by
  induction N with
  | zero => simp [towerRadius]
  | succ N ih =>
    change towerRadius r N / 4 = r / (4 : ℝ)^((N+1)+1)
    rw [ih, div_div, pow_succ (4 : ℝ) (N + 1)]

private theorem finite_tower {r R M L c₀ : ℝ} (hr : 0 < r) (hR : r < R)
    (hM : 0 ≤ M) (hL : 0 ≤ L) (hc₀ : 0 < c₀)
    {q : Fin 4 → Fin 4 → ℕ} {c : MatrixField}
    (hc : ∀ i j, ContDiffOn ℝ ∞ (c i j) (ball R)) (he : Elliptic r (aCoeff q c []) M L c₀)
    (u₀ : L2 r) (g₀ : Grad r) (F : Word → L2 r)
    (hw : W r u₀ (fun i x => g₀ i x)) (hEq : EqOnBall r (aCoeff q c []) (fun i x => g₀ i x) (F []))
    (hF : ∀ (w : Word) (ℓ : Dir), WD r (F w) (F (w ++ [ℓ])) ℓ.val) (N : ℕ) :
    Nonempty (Tower r (towerRadius r N) N q c u₀ g₀ F) := by
  induction N with
  | zero => exact base_tower hr hM hL hc₀ he u₀ g₀ F hw hEq
  | succ N ih =>
    obtain ⟨T⟩ := ih
    have hp := radius_pos hr N
    have hle := radius_le hr N
    exact tower_step T hp hle (hle.trans_lt hR) hM hL hc₀ hc (he.cut hle) hF

run_cmd recordBoundary "FINITE_TOWER_AND_B986_SAME_HESSIAN_LINKS"

set_option linter.unusedTactic false in
theorem the_same_reflected_neumann_equation_has_its_actual_finite_tangent_tower :
let E4 := S4StereographicMetric.E4;
  let b := S4StereographicMetric.basis;
  let n : Fin 4 := 3;
  let Dir := {i : Fin 4 // i ≠ n};
  let t := fun x : E4 => inner ℝ x (b n);
  let sg := fun s : ℝ => if 0 < s then (1 : ℝ) else if s < 0 then -1 else 0;
  let d := fun (u : E4 → ℝ) (i : Fin 4) (x : E4) => fderiv ℝ u x (b i);
  let Q := fun ρ : ℝ => Metric.ball (0 : E4) ρ;
  let μ := fun ρ : ℝ => (volume : Measure E4).restrict (Q ρ);
  let L2 := fun ρ : ℝ => Lp ℝ 2 (μ ρ);
  let WD := fun (ρ : ℝ) (u v : E4 → ℝ) (i : Fin 4) =>
    ∀ φ : E4 → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Q ρ →
      (∫ x : E4, v x * φ x ∂(μ ρ)) = -(∫ x : E4, u x * d φ i x ∂(μ ρ));
  let W := fun (ρ : ℝ) (u : E4 → ℝ) (g : Fin 4 → E4 → ℝ) =>
    ∀ i : Fin 4, WD ρ u (g i) i;
  let Eq := fun (ρ : ℝ) (A : Fin 4 → Fin 4 → E4 → ℝ) (g : Fin 4 → E4 → ℝ) (f : E4 → ℝ) =>
    ∀ φ : E4 → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Q ρ →
      (∑ i : Fin 4, ∑ j : Fin 4, ∫ x : E4, A i j x * g j x * d φ i x ∂(μ ρ)) =
        -(∫ x : E4, f x * φ x ∂(μ ρ));
  ∀ (r R M L c₀ : ℝ), 0 < r → r < R → 0 ≤ M → 0 ≤ L → 0 < c₀ →
    ∀ (q : Fin 4 → Fin 4 → ℕ) (c : Fin 4 → Fin 4 → E4 → ℝ),
      (∀ i j, ContDiffOn ℝ ∞ (c i j) (Q R)) →
      let a := fun x : E4 => 1 - |t x|;
      let cw := fun (w : List Dir) (i j : Fin 4) => w.foldl (fun f ℓ => d f ℓ.val) (c i j);
      let A := fun (w : List Dir) (i j : Fin 4) (x : E4) => a x ^ q i j * cw w i j x;
      let D := fun (w : List Dir) (i j : Fin 4) (x : E4) =>
        a x ^ q i j * d (cw w i j) i x -
          (q i j : ℝ) * a x ^ (q i j - 1) * sg (t x) * inner ℝ (b i) (b n) * cw w i j x;
      let splits := fun (w : List Dir) =>
        w.foldl (fun (z : List (List Dir × List Dir)) ℓ =>
          z.flatMap (fun p => [(p.1 ++ [ℓ], p.2), (p.1, p.2 ++ [ℓ])])) [([], [])];
      (∀ i j, ContinuousOn (A [] i j) (Q r)) →
      (∀ x ∈ Q r, ∀ i j, |A [] i j x| ≤ M) →
      (∀ x ∈ Q r, ∀ y ∈ Q r, ∀ i j, |A [] i j x - A [] i j y| ≤ L * ‖x-y‖) →
      (∀ x ∈ Q r, ∀ ξ : Fin 4 → ℝ, c₀ * (∑ i, (ξ i)^2) ≤
        ∑ i, ∑ j, ξ i * A [] i j x * ξ j) →
      ∀ (u₀ : L2 r) (g₀ : Fin 4 → L2 r) (F : List Dir → L2 r),
        W r u₀ (fun i x => g₀ i x) → Eq r (A []) (fun i x => g₀ i x) (F []) →
        (∀ (w : List Dir) (ℓ : Dir), WD r (F w) (F (w ++ [ℓ])) ℓ.val) →
        ∀ N : ℕ,
          let ρ := r / (4 : ℝ) ^ (N+1);
          ∃ (u : List Dir → L2 ρ) (g : List Dir → Fin 4 → L2 ρ)
            (H : List Dir → Fin 4 → Fin 4 → L2 ρ),
            let divTerm := fun (v w : List Dir) (x : E4) =>
              ∑ i : Fin 4, ∑ j : Fin 4, (D w i j x * g v j x + A w i j x * H v i j x);
            let f := fun (w : List Dir) (x : E4) => F w x -
              (((splits w).filter (fun p => !p.2.isEmpty)).map (fun p => divTerm p.1 p.2 x)).sum;
            ((fun x => u [] x) =ᵐ[μ ρ] fun x => u₀ x) ∧
            (∀ j, (fun x => g [] j x) =ᵐ[μ ρ] fun x => g₀ j x) ∧
            (∀ w, w.length ≤ N →
              W ρ (u w) (fun i x => g w i x) ∧
              (∀ j, W ρ (g w j) (fun i x => H w i j x)) ∧
              (∀ i j, H w i j = H w j i) ∧
              MemLp (f w) 2 (μ ρ) ∧ Eq ρ (A []) (fun i x => g w i x) (f w)) ∧
            ∀ w, w.length < N → ∀ ℓ : Dir,
              u (w ++ [ℓ]) = g w ℓ.val ∧
              (∀ j, g (w ++ [ℓ]) j = H w j ℓ.val) ∧
              ∀ i j, WD ρ (H w i j) (H (w ++ [ℓ]) i j) ℓ.val
 := by
  intro E4 b n Dir t sg d Q μ L2 WD W Eq r R M L c₀ hr hR hM hL hc₀ q c hc a cw A D splits
    hCont hBound hLip hEll u₀ g₀ F hu hEq hF N ρ
  have he : Elliptic r (aCoeff q c []) M L c₀ := ⟨hCont, hBound, hLip, hEll⟩
  have hAll := finite_tower hr hR hM hL hc₀ hc he u₀ g₀ F hu hEq hF N
  rw [radius_eq] at hAll
  obtain ⟨T⟩ := hAll
  exact ⟨T.u, T.g, T.H, T.baseU, T.baseG, T.solved, T.link⟩

run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalReflectedNeumannHasItsFiniteTangentialWeakJetTower
