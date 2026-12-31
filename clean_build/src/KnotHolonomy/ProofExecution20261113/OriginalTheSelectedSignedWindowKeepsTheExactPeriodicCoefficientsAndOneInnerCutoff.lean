import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherFullAxisSignedPrincipal
import KnotHolonomy.ProofExecution20261113.OriginalASDBodyChartParametrix

noncomputable section

open Set Function MeasureTheory
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherFullAxisSignedPrincipal
open scoped Topology ContDiff BigOperators Matrix.Norms.Elementwise Matrix InnerProductSpace

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 140000

open private actual_compact_cutoff cutoff_smul_contDiff cutoff_compact cutoff_tsupport
  periodize periodize_contDiff periodize_periodic periodize_closedBox periodize_norm_le
  lattice openBox closedBox from
  KnotHolonomy.ProofExecution20261113.OriginalASDBodyChartParametrix

namespace KnotHolonomy.ProofExecution20261113.OriginalTheSelectedSignedWindowKeepsTheExactPeriodicCoefficientsAndOneInnerCutoff

/-- The intermediate closed window stays inside the open domain of smoothness.
The larger closed ball is used only for the box and norm hypotheses. -/
private theorem nested_windows (r : ℝ) (hr : 0 < r)
    (hbox : Metric.closedBall (0 : V) (4 * r) ⊆ openBox) :
    let O₀ := Metric.ball (0 : V) (4 * r)
    let O := Metric.ball (0 : V) (3 * r)
    let K := Metric.closedBall (0 : V) (2 * r)
    let L := Metric.closedBall (0 : V) r
    O₀ ⊆ openBox ∧ IsCompact (closure O) ∧ closure O ⊆ O₀ ∧
      IsCompact K ∧ K ⊆ O ∧ IsCompact L ∧ L ⊆ interior K := by
  intro O₀ O K L
  have h₁₂ : r < 2 * r := by linarith
  have h₂₃ : 2 * r < 3 * r := by linarith
  have h₃₄ : 3 * r < 4 * r := by linarith
  have hcl : closure O ⊆ Metric.closedBall (0 : V) (3 * r) :=
    closure_minimal Metric.ball_subset_closedBall Metric.isClosed_closedBall
  have hc : IsCompact (closure O) :=
    (isCompact_closedBall (0 : V) (3 * r)).of_isClosed_subset isClosed_closure hcl
  have houter : closure O ⊆ O₀ :=
    hcl.trans (Metric.closedBall_subset_ball h₃₄)
  have hinner : L ⊆ Metric.ball (0 : V) (2 * r) :=
    Metric.closedBall_subset_ball h₁₂
  exact ⟨Metric.ball_subset_closedBall.trans hbox, hc, houter,
    isCompact_closedBall _ _, Metric.closedBall_subset_ball h₂₃,
    isCompact_closedBall _ _, hinner.trans Metric.ball_subset_interior_closedBall⟩

/-- Multiplication by the cutoff preserves any uniform norm bound on its open
domain, even when the chosen representative is uncontrolled off that domain. -/
private theorem bound_after_cutoff
    {U : Set V} {θ : V → ℝ} (hθU : tsupport θ ⊆ U)
    (hθrange : ∀ x, θ x ∈ Icc (0 : ℝ) 1)
    (D : V → End) (ε : ℝ) (hε : 0 ≤ ε)
    (hD : ∀ x ∈ U, ‖D x‖ ≤ ε) :
    ∀ x, ‖θ x • D x‖ ≤ ε := by
  intro x
  by_cases hx : x ∈ U
  · have hlo : 0 ≤ θ x := (hθrange x).1
    have hhi : θ x ≤ 1 := (hθrange x).2
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hlo]
    calc
      θ x * ‖D x‖ ≤ 1 * ‖D x‖ :=
        mul_le_mul_of_nonneg_right hhi (norm_nonneg _)
      _ = ‖D x‖ := one_mul _
      _ ≤ ε := hD x hx
  · have hzero : θ x = 0 :=
      image_eq_zero_of_notMem_tsupport (fun h => hx (hθU h))
    rw [norm_smul, hzero, Real.norm_eq_abs, abs_zero, zero_mul]
    exact hε

/-- A common extension for the principal differences and the lower term.
The bound is conditional here so that the lower coefficient requires no
auxiliary smallness assumption. -/
private theorem extend_cutoff_field
    {U T : Set V} (hU : IsOpen U) (hbox : U ⊆ openBox) (hTU : T ⊆ U)
    {θ : V → ℝ} (hθ : ContDiff ℝ ∞ θ)
    (hθc : HasCompactSupport θ) (hθU : tsupport θ ⊆ U)
    (hθrange : ∀ x, θ x ∈ Icc (0 : ℝ) 1)
    (hθone : T ⊆ interior {x | θ x = 1})
    (D : V → End) (hD : ContDiffOn ℝ ∞ D U) :
    ∃ P : V → End, ContDiff ℝ ∞ P ∧
      (∀ n x, P (x + lattice n) = P x) ∧
      (∀ x ∈ T, P x = D x) ∧
      (∀ ε : ℝ, 0 ≤ ε → (∀ x ∈ U, ‖D x‖ ≤ ε) → ∀ x, ‖P x‖ ≤ ε) := by
  let F : V → End := fun x => θ x • D x
  have hFs : ContDiff ℝ ∞ F :=
    cutoff_smul_contDiff hU hθ hθU hD
  have hFc : HasCompactSupport F := cutoff_compact hθc D
  have hFt : tsupport F ⊆ U :=
    (cutoff_tsupport θ D).trans hθU
  have hFb : Function.support F ⊆ openBox :=
    (subset_tsupport F).trans (hFt.trans hbox)
  refine ⟨periodize F, periodize_contDiff hFs hFc,
    periodize_periodic F, ?_, ?_⟩
  · intro x hx
    have hxopen : x ∈ openBox := hbox (hTU hx)
    have hxclosed : x ∈ closedBox := by
      intro j
      exact ⟨(hxopen j).1.le, (hxopen j).2.le⟩
    have hone : θ x = 1 := (show x ∈ {y : V | θ y = 1} from interior_subset (hθone hx))
    calc
      periodize F x = F x := periodize_closedBox hFb hxclosed
      _ = θ x • D x := rfl
      _ = D x := by rw [hone, one_smul]
  · intro ε hε hb x
    have hFbound : ∀ y, ‖F y‖ ≤ ε :=
      bound_after_cutoff hθU hθrange D ε hε hb
    exact periodize_norm_le hFb hε hFbound x

/-- Reinsert the same frozen signed symbol after periodizing its difference.
This step only uses the supplied coefficient values and local bounds. -/
private theorem principal_extension
    {U T : Set V} (hU : IsOpen U) (hbox : U ⊆ openBox) (hTU : T ⊆ U)
    {θ : V → ℝ} (hθ : ContDiff ℝ ∞ θ)
    (hθc : HasCompactSupport θ) (hθU : tsupport θ ⊆ U)
    (hθrange : ∀ x, θ x ∈ Icc (0 : ℝ) 1)
    (hθone : T ⊆ interior {x | θ x = 1})
    (s : ℝ) (A : V → Fin 4 → End)
    (hA : ∀ j, ContDiffOn ℝ ∞ (fun x => A x j) U)
    (hb : ∀ x ∈ U, ∀ j, ‖A x j - signedPrincipal 1 s j‖ ≤ 1 / 16) :
    ∃ Aper : Fin 4 → V → End,
      (∀ j, ContDiff ℝ ∞ (Aper j)) ∧
      (∀ j n x, Aper j (x + lattice n) = Aper j x) ∧
      (∀ j x, ‖Aper j x - signedPrincipal 1 s j‖ ≤ 1 / 16) ∧
      (∀ x ∈ T, ∀ j, Aper j x = A x j) := by
  let a : Fin 4 → End := fun j => signedPrincipal 1 s j
  let D : Fin 4 → V → End := fun j x => A x j - a j
  have hD (j : Fin 4) : ContDiffOn ℝ ∞ (D j) U :=
    (hA j).sub contDiffOn_const
  have hDb (j : Fin 4) : ∀ x ∈ U, ‖D j x‖ ≤ 1 / 16 :=
    fun x hx => hb x hx j
  have hcolumn (j : Fin 4) :
      ∃ P : V → End, ContDiff ℝ ∞ P ∧
        (∀ n x, P (x + lattice n) = P x) ∧
        (∀ x ∈ T, P x = D j x) ∧
        (∀ x, ‖P x‖ ≤ 1 / 16) := by
    obtain ⟨P, hP, hPper, hPeq, hPbound⟩ :=
      extend_cutoff_field hU hbox hTU hθ hθc hθU hθrange hθone (D j) (hD j)
    exact ⟨P, hP, hPper, hPeq, hPbound (1 / 16) (by norm_num) (hDb j)⟩
  choose P hP hPper hPeq hPbound using hcolumn
  let Aper : Fin 4 → V → End := fun j x => a j + P j x
  refine ⟨Aper, ?_, ?_, ?_, ?_⟩
  · intro j
    exact contDiff_const.add (hP j)
  · intro j n x
    exact congrArg (fun w => a j + w) (hPper j n x)
  · intro j x
    change ‖a j + P j x - a j‖ ≤ 1 / 16
    rw [add_sub_cancel_left]
    exact hPbound j x
  · intro x hx j
    change a j + P j x = A x j
    rw [hPeq j x hx]
    change a j + (A x j - a j) = A x j
    rw [add_comm, sub_add_cancel]

/-- Both extensions use a single outer cutoff equal to one on a neighborhood
of the entire closed test window. -/
private theorem joint_periodic_extension
    {U T : Set V} (hU : IsOpen U) (hbox : U ⊆ openBox)
    (hT : IsCompact T) (hTU : T ⊆ U)
    (s : ℝ) (A : V → Fin 4 → End) (B : V → End)
    (hA : ∀ j, ContDiffOn ℝ ∞ (fun x => A x j) U)
    (hB : ContDiffOn ℝ ∞ B U)
    (hb : ∀ x ∈ U, ∀ j, ‖A x j - signedPrincipal 1 s j‖ ≤ 1 / 16) :
    ∃ (Aper : Fin 4 → V → End) (Bper : V → End),
      (∀ j, ContDiff ℝ ∞ (Aper j)) ∧
      (∀ j n x, Aper j (x + lattice n) = Aper j x) ∧
      ContDiff ℝ ∞ Bper ∧
      (∀ n x, Bper (x + lattice n) = Bper x) ∧
      (∀ j x, ‖Aper j x - signedPrincipal 1 s j‖ ≤ 1 / 16) ∧
      (∀ x ∈ T, (∀ j, Aper j x = A x j) ∧ Bper x = B x) := by
  obtain ⟨θ, hθ, hθc, hθU, hθrange, hθone⟩ :=
    actual_compact_cutoff hU hT hTU
  obtain ⟨Aper, hAs, hAper, hAb, hAeq⟩ :=
    principal_extension hU hbox hTU hθ hθc hθU hθrange hθone s A hA hb
  obtain ⟨Bper, hBs, hBper, hBeq, _⟩ :=
    extend_cutoff_field hU hbox hTU hθ hθc hθU hθrange hθone B hB
  refine ⟨Aper, Bper, hAs, hAper, hBs, hBper, hAb, ?_⟩
  intro x hx
  exact ⟨hAeq x hx, hBeq x hx⟩

/-- Retain the actual coefficients on the middle closed window. The second
cutoff is supported in the middle open window and fixes the inner compact
ball independently of the cutoff used to periodize the coefficients. -/
theorem selected_signed_periodic_window :
    ∀ (r : ℝ), 0 < r →
    let O₀ := Metric.ball (0 : V) (4 * r)
    let O := Metric.ball (0 : V) (3 * r)
    let K := Metric.closedBall (0 : V) (2 * r)
    let L := Metric.closedBall (0 : V) r
    let Λ := fun n : Fin 4 → ℤ => (WithLp.toLp 2 (fun j => 2 * Real.pi * (n j : ℝ)) : V)
    ∀ (s : ℝ) (A : V → Fin 4 → End) (B : V → End),
      (s = 1 ∨ s = -1) →
      (∀ j, ContDiffOn ℝ ∞ (fun z => A z j) O₀) →
      ContDiffOn ℝ ∞ B O₀ →
      Metric.closedBall (0 : V) (4 * r) ⊆
        {z : V | ∀ i : Fin 4, z.ofLp i ∈ Set.Ioo (-Real.pi) Real.pi} →
      (∀ z ∈ Metric.closedBall (0 : V) (4 * r), ∀ j,
        ‖A z j - signedPrincipal 1 s j‖ ≤ 1 / 16) →
      IsOpen O ∧ IsCompact (closure O) ∧
      O ⊆ {z : V | ∀ i : Fin 4, z.ofLp i ∈ Set.Ioo (-Real.pi) Real.pi} ∧
      IsCompact K ∧ K ⊆ O ∧ IsCompact L ∧ L ⊆ interior K ∧
      ∃ (Aper : Fin 4 → V → End) (Bper : V → End),
        (∀ j, ContDiff ℝ ∞ (Aper j)) ∧
        (∀ j n x, Aper j (x + Λ n) = Aper j x) ∧
        ContDiff ℝ ∞ Bper ∧ (∀ n x, Bper (x + Λ n) = Bper x) ∧
        (∀ j x, ‖Aper j x - signedPrincipal 1 s j‖ ≤ 1 / 16) ∧
        (∀ z ∈ closure O, (∀ j, Aper j z = A z j) ∧ Bper z = B z) ∧
        ∃ χ : V → ℝ, ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧ tsupport χ ⊆ O ∧
          K ⊆ interior {z | χ z = 1} ∧ (∀ z, χ z ∈ Icc (0 : ℝ) 1) := by
  intro r hr O₀ O K L Λ s A B _hs hA hB hbox hb
  obtain ⟨hbox₀, hc, hcl, hK, hKO, hL, hLK⟩ :=
    nested_windows r hr hbox
  have hopen₀ : IsOpen O₀ := Metric.isOpen_ball
  have hopen : IsOpen O := Metric.isOpen_ball
  have hOBox : O ⊆ openBox :=
    subset_closure.trans (hcl.trans hbox₀)
  have hbound : ∀ x ∈ O₀, ∀ j,
      ‖A x j - signedPrincipal 1 s j‖ ≤ 1 / 16 :=
    fun x hx => hb x (Metric.ball_subset_closedBall hx)
  obtain ⟨Aper, Bper, hAs, hAper, hBs, hBper, hAb, heq⟩ :=
    joint_periodic_extension hopen₀ hbox₀ hc hcl s A B hA hB hbound
  obtain ⟨χ, hχ, hχc, hχO, hχrange, hχone⟩ :=
    actual_compact_cutoff hopen hK hKO
  have hperiodA : ∀ j n x, Aper j (x + Λ n) = Aper j x :=
    fun j n x => hAper j n x
  have hperiodB : ∀ n x, Bper (x + Λ n) = Bper x :=
    fun n x => hBper n x
  exact ⟨hopen, hc, hOBox, hK, hKO, hL, hLK,
    Aper, Bper, hAs, hperiodA, hBs, hperiodB, hAb, heq,
    χ, hχ, hχc, hχO, hχone, hχrange⟩

private theorem checkedExpected :
  ∀ (r : ℝ), 0 < r →
    let O₀ := Metric.ball (0 : V) (4 * r)
    let O := Metric.ball (0 : V) (3 * r)
    let K := Metric.closedBall (0 : V) (2 * r)
    let L := Metric.closedBall (0 : V) r
    let Λ := fun n : Fin 4 → ℤ => (WithLp.toLp 2 (fun j => 2 * Real.pi * (n j : ℝ)) : V)
    ∀ (s : ℝ) (A : V → Fin 4 → End) (B : V → End),
      (s = 1 ∨ s = -1) →
      (∀ j, ContDiffOn ℝ ∞ (fun z => A z j) O₀) →
      ContDiffOn ℝ ∞ B O₀ →
      Metric.closedBall (0 : V) (4 * r) ⊆
        {z : V | ∀ i : Fin 4, z.ofLp i ∈ Set.Ioo (-Real.pi) Real.pi} →
      (∀ z ∈ Metric.closedBall (0 : V) (4 * r), ∀ j,
        ‖A z j - signedPrincipal 1 s j‖ ≤ 1 / 16) →
      IsOpen O ∧ IsCompact (closure O) ∧
      O ⊆ {z : V | ∀ i : Fin 4, z.ofLp i ∈ Set.Ioo (-Real.pi) Real.pi} ∧
      IsCompact K ∧ K ⊆ O ∧ IsCompact L ∧ L ⊆ interior K ∧
      ∃ (Aper : Fin 4 → V → End) (Bper : V → End),
        (∀ j, ContDiff ℝ ∞ (Aper j)) ∧
        (∀ j n x, Aper j (x + Λ n) = Aper j x) ∧
        ContDiff ℝ ∞ Bper ∧ (∀ n x, Bper (x + Λ n) = Bper x) ∧
        (∀ j x, ‖Aper j x - signedPrincipal 1 s j‖ ≤ 1 / 16) ∧
        (∀ z ∈ closure O, (∀ j, Aper j z = A z j) ∧ Bper z = B z) ∧
        ∃ χ : V → ℝ, ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧ tsupport χ ⊆ O ∧
          K ⊆ interior {z | χ z = 1} ∧ (∀ z, χ z ∈ Icc (0 : ℝ) 1) := selected_signed_periodic_window

end KnotHolonomy.ProofExecution20261113.OriginalTheSelectedSignedWindowKeepsTheExactPeriodicCoefficientsAndOneInnerCutoff
