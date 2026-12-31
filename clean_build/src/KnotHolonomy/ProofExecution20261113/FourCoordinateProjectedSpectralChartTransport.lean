import KnotHolonomy.ProofExecution20261113.S4NativeSpectralChartSmoothDirac
import KnotHolonomy.ProofExecution20261113.FourCoordinateSpectralKernelSpatialSeries
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.InnerProductSpace.ProdL2

noncomputable section
open Set Filter
open scoped _root_.Topology ContDiff BigOperators InnerProductSpace

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 1400000
set_option debug.skipKernelTC false

namespace KnotHolonomy.ProofExecution20261113.FourCoordinateProjectedSpectralChartTransport
universe u

private def recordBoundary (stage : String) : IO Unit := do
  let msg := s!"B626:{stage}:NOT_PASS {← IO.monoMsNow}"
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_265d0a580672_B626_BOUNDARIES.log" .append fun out => do
      out.putStrLn msg
      out.flush
  else if (cwd.parent.bind (fun path => path.fileName)) == some "B626" then
    IO.FS.withFile "B626_RESIDENT_BOUNDARIES.log" .append fun out => do
      out.putStrLn msg
      out.flush

run_cmd recordBoundary "BEGIN"

private abbrev E4 := EuclideanSpace ℝ (Fin 4)
private abbrev C := EuclideanSpace ℂ (Fin 2 × Fin 2)
private abbrev ChiralPair := WithLp 2 (C × C)
private abbrev direction (i : Fin 4) : E4 := EuclideanSpace.single i (1 : ℝ)

private abbrev derivative {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (i : Fin 4) (f : E4 → Y) (x : E4) : Y := fderiv ℝ f x (direction i)

private abbrev derivWord {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (a : List (Fin 4)) (f : E4 → Y) : E4 → Y := a.foldr derivative f

private theorem derivative_smooth {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {U : Set E4} (hU : IsOpen U) {f : E4 → Y} (hf : ContDiffOn ℝ ∞ f U) (i : Fin 4) :
    ContDiffOn ℝ ∞ (derivative i f) U :=
  ((contDiffOn_infty_iff_fderiv_of_isOpen hU).1 hf).2.clm_apply contDiffOn_const

private theorem word_smooth {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {U : Set E4} (hU : IsOpen U) {f : E4 → Y} (hf : ContDiffOn ℝ ∞ f U)
    (a : List (Fin 4)) : ContDiffOn ℝ ∞ (derivWord a f) U := by
  induction a with
  | nil => exact hf
  | cons i a ih => exact derivative_smooth hU ih i

private theorem word_append_singleton {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (a : List (Fin 4)) (i : Fin 4) (f : E4 → Y) :
    derivWord (a ++ [i]) f = derivWord a (derivative i f) := by
  simp only [derivWord, List.foldr_append, List.foldr_cons, List.foldr_nil]

private theorem derivative_congr {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {U : Set E4} (hU : IsOpen U) {f g : E4 → Y} (h : EqOn f g U) (i : Fin 4) :
    EqOn (derivative i f) (derivative i g) U := by
  intro x hx
  have heq : f =ᶠ[𝓝 x] g := by
    filter_upwards [hU.mem_nhds hx] with y hy using h hy
  exact congrArg (fun L : E4 →L[ℝ] Y => L (direction i)) (heq.fderiv_eq (𝕜 := ℝ))

private theorem word_congr {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {U : Set E4} (hU : IsOpen U) {f g : E4 → Y} (h : EqOn f g U)
    (a : List (Fin 4)) : EqOn (derivWord a f) (derivWord a g) U := by
  induction a with
  | nil => exact h
  | cons i a ih => exact derivative_congr hU ih i

private theorem smooth_at_on {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {U : Set E4} (hU : IsOpen U) {f : E4 → Y} (hf : ContDiffOn ℝ ∞ f U)
    {x : E4} (hx : x ∈ U) : DifferentiableAt ℝ f x :=
  (hf.differentiableOn (by simp) x hx).differentiableAt (hU.mem_nhds hx)

private theorem word_add {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {U : Set E4} (hU : IsOpen U) {f g : E4 → Y}
    (hf : ContDiffOn ℝ ∞ f U) (hg : ContDiffOn ℝ ∞ g U) (a : List (Fin 4)) :
    EqOn (derivWord a (fun y => f y + g y))
      (fun x => derivWord a f x + derivWord a g x) U := by
  induction a with
  | nil => exact fun _ _ => rfl
  | cons i a ih =>
    intro x hx
    change derivative i (derivWord a (fun y => f y + g y)) x =
      derivative i (derivWord a f) x + derivative i (derivWord a g) x
    rw [derivative_congr hU ih i hx]
    have h := ((smooth_at_on hU (word_smooth hU hf a) hx).hasFDerivAt.add
      (smooth_at_on hU (word_smooth hU hg a) hx).hasFDerivAt).fderiv
    exact congrArg (fun L : E4 →L[ℝ] Y => L (direction i)) h

private theorem bilinear_smooth {X Y Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (L : X →L[ℝ] Y →L[ℝ] Z) {U : Set E4} {f : E4 → X} {g : E4 → Y}
    (hf : ContDiffOn ℝ ∞ f U) (hg : ContDiffOn ℝ ∞ g U) :
    ContDiffOn ℝ ∞ (fun x => L (f x) (g x)) U :=
  (L.contDiff.comp_contDiffOn hf).clm_apply hg

private theorem derivative_bilinear {X Y Z : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (L : X →L[ℝ] Y →L[ℝ] Z) {U : Set E4} (hU : IsOpen U) {f : E4 → X} {g : E4 → Y}
    (hf : ContDiffOn ℝ ∞ f U) (hg : ContDiffOn ℝ ∞ g U) (i : Fin 4) :
    EqOn (derivative i (fun x => L (f x) (g x)))
      (fun x => L (derivative i f x) (g x) + L (f x) (derivative i g x)) U := by
  intro x hx
  have hPair := (smooth_at_on hU hf hx).hasFDerivAt.prodMk
    (smooth_at_on hU hg hx).hasFDerivAt
  have h := ((L.isBoundedBilinearMap.hasFDerivAt (f x, g x)).comp x hPair).fderiv
  change fderiv ℝ (fun y => L (f y) (g y)) x = _ at h
  change fderiv ℝ (fun y => L (f y) (g y)) x (direction i) = _
  rw [h]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    IsBoundedBilinearMap.deriv_apply, derivative, add_comm]

private theorem bilinear_word_bound {X Y Z : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (L : X →L[ℝ] Y →L[ℝ] Z) (hL : ∀ p q, ‖L p q‖ ≤ ‖p‖ * ‖q‖)
    {U : Set E4} (hU : IsOpen U) (a : List (Fin 4)) :
    ∀ (f : E4 → X) (g : E4 → Y), ContDiffOn ℝ ∞ f U → ContDiffOn ℝ ∞ g U →
      ∀ P Q : ℝ, 0 ≤ P → 0 ≤ Q →
      (∀ b : List (Fin 4), b.length ≤ a.length → ∀ x ∈ U, ‖derivWord b f x‖ ≤ P) →
      (∀ b : List (Fin 4), b.length ≤ a.length → ∀ x ∈ U, ‖derivWord b g x‖ ≤ Q) →
      ∀ x ∈ U, ‖derivWord a (fun y => L (f y) (g y)) x‖ ≤ (2 : ℝ) ^ a.length * P * Q := by
  induction a using List.reverseRecOn with
  | nil =>
    intro f g _ _ P Q hP _ hf hg x hx
    simpa only [List.length_nil, pow_zero, one_mul, derivWord, List.foldr_nil] using
      (hL (f x) (g x)).trans
        (mul_le_mul (hf [] le_rfl x hx) (hg [] le_rfl x hx) (norm_nonneg _) hP)
  | append_singleton a i ih =>
    intro f g hf hg P Q hP hQ hfB hgB x hx
    have hLen (b : List (Fin 4)) (hb : b.length ≤ a.length) :
        b.length ≤ (a ++ [i]).length := by
      simpa only [List.length_append, List.length_cons, List.length_nil, Nat.zero_add] using
        hb.trans (Nat.le_succ a.length)
    have hLen' (b : List (Fin 4)) (hb : b.length ≤ a.length) :
        (b ++ [i]).length ≤ (a ++ [i]).length := by
      simp only [List.length_append]
      exact Nat.add_le_add_right hb _
    have hfD (b : List (Fin 4)) (hb : b.length ≤ a.length) (y : E4) (hy : y ∈ U) :
        ‖derivWord b (derivative i f) y‖ ≤ P := by
      rw [← word_append_singleton b i f]
      exact hfB _ (hLen' _ hb) y hy
    have hgD (b : List (Fin 4)) (hb : b.length ≤ a.length) (y : E4) (hy : y ∈ U) :
        ‖derivWord b (derivative i g) y‖ ≤ Q := by
      rw [← word_append_singleton b i g]
      exact hgB _ (hLen' _ hb) y hy
    let l : E4 → Z := fun y => L (derivative i f y) (g y)
    let r : E4 → Z := fun y => L (f y) (derivative i g y)
    have hl : ContDiffOn ℝ ∞ l U := bilinear_smooth L (derivative_smooth hU hf i) hg
    have hr : ContDiffOn ℝ ∞ r U := bilinear_smooth L hf (derivative_smooth hU hg i)
    have hEq : derivWord (a ++ [i]) (fun y => L (f y) (g y)) x =
        derivWord a l x + derivWord a r x := by
      rw [word_append_singleton]
      exact (word_congr hU (derivative_bilinear L hU hf hg i) a hx).trans
        (word_add hU hl hr a hx)
    have hLeft : ‖derivWord a l x‖ ≤ (2 : ℝ) ^ a.length * P * Q :=
      ih (derivative i f) g (derivative_smooth hU hf i) hg P Q hP hQ
        hfD (fun b hb => hgB b (hLen b hb)) x hx
    have hRight : ‖derivWord a r x‖ ≤ (2 : ℝ) ^ a.length * P * Q :=
      ih f (derivative i g) hf (derivative_smooth hU hg i) P Q hP hQ
        (fun b hb => hfB b (hLen b hb)) hgD x hx
    rw [hEq]
    calc
      _ ≤ ‖derivWord a l x‖ + ‖derivWord a r x‖ := norm_add_le _ _
      _ ≤ _ := add_le_add hLeft hRight
      _ = _ := by simp only [List.length_append, List.length_cons, List.length_nil,
            Nat.zero_add, pow_succ]; ring

run_cmd recordBoundary "ORDERED_LEIBNIZ_GROWTH"

private theorem compact_word_bound {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {U K : Set E4} (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U) (k : ℕ) :
    ∀ f : E4 → Y, ContDiffOn ℝ ∞ f U →
      ∃ B : ℝ, 0 ≤ B ∧
        ∀ a : List (Fin 4), a.length ≤ k → ∀ x ∈ K, ‖derivWord a f x‖ ≤ B := by
  have hBase (f : E4 → Y) (hf : ContDiffOn ℝ ∞ f U) :
      ∃ B : ℝ, 0 ≤ B ∧ ∀ x ∈ K, ‖f x‖ ≤ B := by
    obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn (hf.continuousOn.mono hKU)
    exact ⟨max 0 B, le_max_left _ _, fun x hx => (hB x hx).trans (le_max_right _ _)⟩
  induction k with
  | zero =>
    intro f hf
    obtain ⟨B, hB, hBaseF⟩ := hBase f hf
    refine ⟨B, hB, ?_⟩
    intro a ha x hx
    have hNil : a = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero ha)
    subst a
    exact hBaseF x hx
  | succ k ih =>
    intro f hf
    obtain ⟨B0, hB0, hBaseF⟩ := hBase f hf
    choose B hB hDB using fun i : Fin 4 => ih (derivative i f) (derivative_smooth hU hf i)
    let M := B0 + ∑ i : Fin 4, B i
    have hSum : 0 ≤ ∑ i : Fin 4, B i := Finset.sum_nonneg fun i _ => hB i
    refine ⟨M, add_nonneg hB0 hSum, ?_⟩
    intro a
    induction a using List.reverseRecOn with
    | nil =>
      intro _ x hx
      exact (hBaseF x hx).trans (le_add_of_nonneg_right hSum)
    | append_singleton a i _ =>
      intro ha x hx
      rw [word_append_singleton]
      have hLen : a.length ≤ k := by
        simp only [List.length_append, List.length_cons, List.length_nil, Nat.zero_add] at ha
        omega
      have hSingle : B i ≤ ∑ j : Fin 4, B j :=
        Finset.single_le_sum (fun j _ => hB j) (Finset.mem_univ i)
      exact (hDB i a hLen x hx).trans (hSingle.trans (le_add_of_nonneg_left hB0))

private def pack : C × C →L[ℝ] ChiralPair :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ C C).symm.toContinuousLinearMap

private theorem pack_norm (x y : C) : ‖pack (x, y)‖ ≤ ‖x‖ + ‖y‖ := by
  have hSplit : pack (x, y) = pack (x, 0) + pack (0, y) := by
    rw [← map_add]
    simp only [Prod.mk_add_mk, add_zero, zero_add]
  rw [hSplit]
  calc
    _ ≤ ‖pack (x, 0)‖ + ‖pack (0, y)‖ := norm_add_le _ _
    _ = _ := by
      change ‖WithLp.toLp 2 (x, (0 : C))‖ + ‖WithLp.toLp 2 ((0 : C), y)‖ = _
      rw [WithLp.norm_toLp_fst, WithLp.norm_toLp_snd]

private theorem pack_smooth {U : Set E4} {f g : E4 → C}
    (hf : ContDiffOn ℝ ∞ f U) (hg : ContDiffOn ℝ ∞ g U) :
    ContDiffOn ℝ ∞ (fun x => pack (f x, g x)) U :=
  pack.contDiff.comp_contDiffOn (hf.prodMk hg)

private theorem word_pack {U : Set E4} (hU : IsOpen U) {f g : E4 → C}
    (hf : ContDiffOn ℝ ∞ f U) (hg : ContDiffOn ℝ ∞ g U) (a : List (Fin 4)) :
    EqOn (derivWord a (fun x => pack (f x, g x)))
      (fun x => pack (derivWord a f x, derivWord a g x)) U := by
  induction a with
  | nil => exact fun _ _ => rfl
  | cons i a ih =>
    intro x hx
    change derivative i (derivWord a (fun y => pack (f y, g y))) x =
      pack (derivative i (derivWord a f) x, derivative i (derivWord a g) x)
    rw [derivative_congr hU ih i hx]
    have hl := (smooth_at_on hU (word_smooth hU hf a) hx).hasFDerivAt
    have hr := (smooth_at_on hU (word_smooth hU hg a) hx).hasFDerivAt
    have hd := (pack.hasFDerivAt.comp x (hl.prodMk hr)).fderiv
    change fderiv ℝ (fun y => pack (derivWord a f y, derivWord a g y)) x = _ at hd
    change fderiv ℝ (fun y => pack (derivWord a f y, derivWord a g y)) x (direction i) = _
    rw [hd]
    rfl

private abbrev projection (s : Bool) (p : ChiralPair) : C :=
  if s then (WithLp.ofLp p).2 else (WithLp.ofLp p).1

private theorem projection_smul (s : Bool) (a : ℂ) (p : ChiralPair) :
    projection s (a • p) = a • projection s p := by
  cases s <;> rfl

private def complex_eval_real (n : ℕ) :
    (ChiralPair →L[ℂ] EuclideanSpace ℂ (Fin n)) →L[ℝ]
      ChiralPair →L[ℝ] EuclideanSpace ℂ (Fin n) :=
  ((ContinuousLinearMap.apply ℂ (EuclideanSpace ℂ (Fin n)) :
    ChiralPair →L[ℂ] (ChiralPair →L[ℂ] EuclideanSpace ℂ (Fin n)) →L[ℂ]
      EuclideanSpace ℂ (Fin n)).flip).bilinearRestrictScalars ℝ

private theorem complex_eval_norm (n : ℕ)
    (T : ChiralPair →L[ℂ] EuclideanSpace ℂ (Fin n)) (p : ChiralPair) :
    ‖complex_eval_real n T p‖ ≤ ‖T‖ * ‖p‖ := by
  change ‖T p‖ ≤ _
  exact T.le_opNorm p

run_cmd recordBoundary "FIXED_COMPACT_WORD_BOUNDS_AND_NATIVE_PAIR"

set_option linter.unusedTactic false in
theorem original_chiral_chart_operator_and_spatial_bounds_pass_to_the_same_projected_eigenfields :
let E4 := EuclideanSpace ℝ (Fin 4);
let basis := fun (i : Fin 4) => EuclideanSpace.single i (1 : ℝ);
let C := EuclideanSpace ℂ (Fin 2 × Fin 2);
let CM := C →L[ℂ] C;
let Pair := WithLp 2 (C × C);
∀ (I : Type u) (ev : I → ℝ) (n : ℕ),
  let F := EuclideanSpace ℂ (Fin n);
  let W := fun (word : List (Fin 4)) (f : E4 → C) =>
    word.foldr (fun i g x => fderiv ℝ g x (basis i)) f;
  let WF := fun (word : List (Fin 4)) (f : E4 → F) =>
    word.foldr (fun i g x => fderiv ℝ g x (basis i)) f;
  ∀ (c : E4) (R : ℝ), 0 < R →
    let U := Metric.ball c R;
    ∀ (A : Bool → Fin 4 → E4 → CM) (B : Bool → E4 → CM),
      (∀ s i, ContDiffOn ℝ ∞ (A s i) U) → (∀ s, ContDiffOn ℝ ∞ (B s) U) →
      let Act := fun (s : Bool) (ψ : E4 → C) (x : E4) =>
        (∑ i : Fin 4, A s i x (fderiv ℝ ψ x (basis i))) + B s x (ψ x);
      let D := fun (ψ : E4 → Pair) (x : E4) =>
        (WithLp.toLp 2
          (Act true (fun y => (WithLp.ofLp (ψ y)).2) x,
           Act false (fun y => (WithLp.ofLp (ψ y)).1) x) : Pair);
      ∀ (G : E4 → Pair →L[ℂ] F) (H : E4 → F →L[ℂ] Pair),
        ContDiffOn ℝ ∞ G U → ContDiffOn ℝ ∞ H U →
        (∀ x ∈ U, ∀ z : Pair, H x (G x z) = z) →
        let Dp := fun (f : E4 → F) (x : E4) => G x (D (fun y => H y (f y)) x);
        ∃ r : ℝ, 0 < r ∧ r < R ∧
          let V := Metric.ball c r;
          ∀ (v : I → Bool → E4 → C),
            (∀ j s, ContDiffOn ℝ ∞ (v j s) U) →
            (∀ j s x, x ∈ U → Act s (v j s) x = (ev j : ℂ) • v j (Bool.not s) x) →
            (∀ k : ℕ, ∃ (K : ℝ) (m : ℕ), 0 ≤ K ∧
              ∀ (word : List (Fin 4)), word.length ≤ k → ∀ j s x, x ∈ U →
                ‖W word (v j s) x‖ ≤ K * (1 + |ev j|) ^ m) →
            let e := fun (j : I) (x : E4) =>
              G x (WithLp.toLp 2 (v j false x, v j true x));
            (∀ j, ContDiffOn ℝ ∞ (e j) V) ∧
            (∀ j x, x ∈ V → G x (H x (e j x)) = e j x) ∧
            (∀ j x, x ∈ V → Dp (e j) x = (ev j : ℂ) • e j x ∧
              Dp (Dp (e j)) x = (((ev j) ^ 2 : ℝ) : ℂ) • e j x) ∧
            ∀ k : ℕ, ∃ (K : ℝ) (m : ℕ), 0 ≤ K ∧
              ∀ (word : List (Fin 4)), word.length ≤ k → ∀ j x, x ∈ V →
                ‖WF word (e j) x‖ ≤ K * (1 + |ev j|) ^ m := by
  intro E4 basis C CM Pair I ev n F W WF c R hR U A B _hA _hB Act D G H hG _hH hHG Dp
  let r := R / 2
  have hr : 0 < r := half_pos hR
  have hrR : r < R := half_lt_self hR
  let S := Metric.closedBall c r
  have hS : IsCompact S := isCompact_closedBall c r
  have hSU : S ⊆ U := Metric.closedBall_subset_ball hrR
  have hU : IsOpen U := Metric.isOpen_ball
  refine ⟨r, hr, hrR, ?_⟩
  intro V v hv hEigen hGrowth e
  have hV : IsOpen V := Metric.isOpen_ball
  have hVS : V ⊆ S := Metric.ball_subset_closedBall
  have hVU : V ⊆ U := hVS.trans hSU
  let vpair (j : I) (x : E4) : ChiralPair := pack (v j false x, v j true x)
  have hPairSmooth (j : I) : ContDiffOn ℝ ∞ (vpair j) U :=
    pack_smooth (hv j false) (hv j true)
  have hE (j : I) : ContDiffOn ℝ ∞ (e j) V :=
    (bilinear_smooth (complex_eval_real n) hG (hPairSmooth j)).mono hVU
  have hRead (j : I) : EqOn (fun y => H y (e j y)) (vpair j) U := by
    intro x hx
    exact hHG x hx (vpair j x)
  have hProject (j : I) : EqOn (fun y => G y (H y (e j y))) (e j) U := by
    intro x hx
    exact congrArg (G x) (hRead j hx)
  have hProjection (j : I) (s : Bool) :
      EqOn (fun y => projection s (H y (e j y))) (v j s) U := by
    intro x hx
    change projection s (H x (e j x)) = v j s x
    have hPoint : H x (e j x) = vpair j x := hRead j hx
    rw [hPoint]
    cases s <;> rfl
  have hActCongr (s : Bool) {f g : E4 → C} (hfg : EqOn f g U) :
      EqOn (Act s f) (Act s g) U := by
    intro x hx
    have hDir (i : Fin 4) :
        fderiv ℝ f x (basis i) = fderiv ℝ g x (basis i) :=
      derivative_congr hU hfg i hx
    dsimp only [Act]
    simp only [hDir, hfg hx]
  have hActScale (s : Bool) (a : ℂ) {f : E4 → C} (hf : ContDiffOn ℝ ∞ f U)
      (x : E4) (hx : x ∈ U) :
      Act s (fun y => a • f y) x = a • Act s f x := by
    have hd : fderiv ℝ (fun y => a • f y) x = a • fderiv ℝ f x :=
      ((smooth_at_on hU hf hx).hasFDerivAt.const_smul a).fderiv
    dsimp only [Act]
    simp only [hd, smul_apply, map_smul, smul_add, Finset.smul_sum]
  have hNative (j : I) (s : Bool) (x : E4) (hx : x ∈ U) :
      Act s (fun y => projection s (H y (e j y))) x =
        (ev j : ℂ) • v j (Bool.not s) x :=
    (hActCongr s (hProjection j s) hx).trans (hEigen j s x hx)
  have hD (j : I) (x : E4) (hx : x ∈ U) :
      D (fun y => H y (e j y)) x = (ev j : ℂ) • vpair j x := by
    change (WithLp.toLp 2
      (Act true (fun y => projection true (H y (e j y))) x,
       Act false (fun y => projection false (H y (e j y))) x) : ChiralPair) =
      WithLp.toLp 2 ((ev j : ℂ) • v j false x, (ev j : ℂ) • v j true x)
    exact congrArg (WithLp.toLp 2) (Prod.ext (hNative j true x hx) (hNative j false x hx))
  have hFirst (j : I) : EqOn (Dp (e j)) (fun y => (ev j : ℂ) • e j y) U := by
    intro x hx
    calc
      Dp (e j) x = G x (D (fun y => H y (e j y)) x) := rfl
      _ = G x ((ev j : ℂ) • vpair j x) := congrArg (G x) (hD j x hx)
      _ = (ev j : ℂ) • e j x := (G x).map_smul (ev j : ℂ) (vpair j x)
  run_tac do liftM (recordBoundary "SAME_NATIVE_PROJECTOR_AND_FIRST_DIRAC")
  have hProjectionsSecond (j : I) (s : Bool) :
      EqOn (fun y => projection s (H y (Dp (e j) y)))
        (fun y => (ev j : ℂ) • v j s y) U := by
    intro x hx
    change projection s (H x (Dp (e j) x)) = (ev j : ℂ) • v j s x
    have hPoint : Dp (e j) x = (ev j : ℂ) • e j x := hFirst j hx
    rw [hPoint, map_smul, projection_smul]
    exact congrArg ((ev j : ℂ) • ·) (hProjection j s hx)
  have hNativeSecond (j : I) (s : Bool) (x : E4) (hx : x ∈ U) :
      Act s (fun y => projection s (H y (Dp (e j) y))) x =
        (ev j : ℂ) • ((ev j : ℂ) • v j (Bool.not s) x) := by
    calc
      _ = Act s (fun y => (ev j : ℂ) • v j s y) x :=
        hActCongr s (hProjectionsSecond j s) hx
      _ = (ev j : ℂ) • Act s (v j s) x := hActScale s (ev j : ℂ) (hv j s) x hx
      _ = _ := congrArg ((ev j : ℂ) • ·) (hEigen j s x hx)
  have hDSecond (j : I) (x : E4) (hx : x ∈ U) :
      D (fun y => H y (Dp (e j) y)) x = (ev j : ℂ) • ((ev j : ℂ) • vpair j x) := by
    change (WithLp.toLp 2
      (Act true (fun y => projection true (H y (Dp (e j) y))) x,
       Act false (fun y => projection false (H y (Dp (e j) y))) x) : ChiralPair) =
      WithLp.toLp 2 ((ev j : ℂ) • ((ev j : ℂ) • v j false x),
        (ev j : ℂ) • ((ev j : ℂ) • v j true x))
    exact congrArg (WithLp.toLp 2) (Prod.ext (hNativeSecond j true x hx) (hNativeSecond j false x hx))
  have hSquare (j : I) (x : E4) (hx : x ∈ U) :
      Dp (Dp (e j)) x = (((ev j) ^ 2 : ℝ) : ℂ) • e j x := by
    calc
      Dp (Dp (e j)) x = G x (D (fun y => H y (Dp (e j) y)) x) := rfl
      _ = G x ((ev j : ℂ) • ((ev j : ℂ) • vpair j x)) := congrArg (G x) (hDSecond j x hx)
      _ = (ev j : ℂ) • ((ev j : ℂ) • e j x) := by simp only [map_smul]; rfl
      _ = _ := by simp only [smul_smul, pow_two, Complex.ofReal_mul]
  run_tac do liftM (recordBoundary "SAME_NATIVE_ORDERED_SQUARE")
  refine ⟨hE, (fun j _ hx => hProject j (hVU hx)),
    (fun j x hx => ⟨hFirst j (hVU hx), hSquare j x (hVU hx)⟩), ?_⟩
  intro k
  obtain ⟨P, hP, hPG⟩ := compact_word_bound hU hS hSU k G hG
  obtain ⟨K, m, hK, hKV⟩ := hGrowth k
  have hPairBound (b : List (Fin 4)) (hb : b.length ≤ k) (j : I) (x : E4) (hx : x ∈ V) :
      ‖derivWord b (vpair j) x‖ ≤ (2 * K) * (1 + |ev j|) ^ m := by
    have hPairWord := word_pack hU (hv j false) (hv j true) b (hVU hx)
    change derivWord b (vpair j) x =
      pack (derivWord b (v j false) x, derivWord b (v j true) x) at hPairWord
    rw [hPairWord]
    calc
      _ ≤ ‖derivWord b (v j false) x‖ + ‖derivWord b (v j true) x‖ := pack_norm _ _
      _ ≤ K * (1 + |ev j|) ^ m + K * (1 + |ev j|) ^ m :=
        add_le_add (hKV b hb j false x (hVU hx)) (hKV b hb j true x (hVU hx))
      _ = _ := by ring
  refine ⟨(2 : ℝ) ^ k * P * (2 * K), m, by positivity, ?_⟩
  intro a ha j x hx
  have hField := bilinear_word_bound (complex_eval_real n) (complex_eval_norm n) hV a
    G (vpair j) (hG.mono hVU) ((hPairSmooth j).mono hVU) P
    ((2 * K) * (1 + |ev j|) ^ m) hP (by positivity)
    (fun b hb y hy => hPG b (hb.trans ha) y (hVS hy))
    (fun b hb y hy => hPairBound b (hb.trans ha) j y hy) x hx
  calc
    _ ≤ (2 : ℝ) ^ a.length * P * ((2 * K) * (1 + |ev j|) ^ m) := hField
    _ ≤ (2 : ℝ) ^ k * P * ((2 * K) * (1 + |ev j|) ^ m) := by
      have hPow : (2 : ℝ) ^ a.length ≤ (2 : ℝ) ^ k :=
        pow_le_pow_right₀ (by norm_num) ha
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hPow hP) (by positivity)
    _ = _ := by ring

run_cmd recordBoundary "SAME_PROJECTED_ALL_ORDER_BOUNDS"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.FourCoordinateProjectedSpectralChartTransport
