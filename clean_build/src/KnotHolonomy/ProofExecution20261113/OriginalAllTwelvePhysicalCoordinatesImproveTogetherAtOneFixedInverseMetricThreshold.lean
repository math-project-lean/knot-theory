import KnotHolonomy.ProofExecution20261113.OriginalTheScalarPhysicalRowsAndTheActualInverseMetricMeetTheUniformLocalBootstrapBounds
import KnotHolonomy.ProofExecution20261113.OriginalTheUniformLimitOfTheLocalWeakSignedSystemsHasItsOwnConvergentFirstDerivatives
import KnotHolonomy.ProofExecution20261113.OriginalTheActualSignedSystemYieldsConvergentSecondDerivativesOfThePhysicalSequence

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Set Filter Function
open scoped Topology
set_option maxRecDepth 12000
set_option maxHeartbeats 12500000
open MeasureTheory KnotHolonomy.ProofExecution20261113
open scoped ENNReal ContDiff BigOperators
open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (E4)
open OriginalPhysicalCoulombHasItsSameLocalW16 (lebesgueWeakJet coordinateDerivative)
open OriginalGoodBallCoulombHasItsSameHolderFields
set_option maxHeartbeats 54000000
set_option maxRecDepth 28000
open OriginalTheScalarPhysicalRowsAndTheActualInverseMetricMeetTheUniformLocalBootstrapBounds
open OriginalTheUniformLimitOfTheLocalWeakSignedSystemsHasItsOwnConvergentFirstDerivatives
open OriginalTheActualSignedSystemYieldsConvergentSecondDerivativesOfThePhysicalSequence
open OriginalASDRegularSourcePRO002HigherFullAxisSignedPrincipal (G4 signedRaw C)
open scoped Matrix.Norms.Elementwise
set_option maxHeartbeats 175000000
set_option maxRecDepth 60000
set_option synthInstance.maxSize 4096

namespace KnotHolonomy.ProofExecution20261113.OriginalAllTwelvePhysicalCoordinatesImproveTogetherAtOneFixedInverseMetricThreshold

/-- The regularity required by the normalized equation is on the open
ball. Restrict the entire scalar jet, retaining its ambient derivative. -/
private theorem restrict_scalar_jet
    {K O : Set E4} (hOK : O ⊆ K) {M p : ℝ} (v : E4 → ℝ)
    (h : (∀ x ∈ K, HasFDerivAt v (fderiv ℝ v x) x ∧
          ‖fderiv ℝ v x‖ ≤ M) ∧
        ContinuousOn (fderiv ℝ v) K ∧
        ∀ x ∈ K, ∀ y ∈ K,
          ‖fderiv ℝ v x - fderiv ℝ v y‖ ≤ M * dist x y ^ p) :
    (∀ x ∈ O, HasFDerivAt v (fderiv ℝ v x) x ∧
      ‖fderiv ℝ v x‖ ≤ M) ∧
    ContinuousOn (fderiv ℝ v) O ∧
    ∀ x ∈ O, ∀ y ∈ O,
      ‖fderiv ℝ v x - fderiv ℝ v y‖ ≤ M * dist x y ^ p := by
  obtain ⟨hderiv, hcont, hinc⟩ := h
  refine ⟨?_, hcont.mono hOK, ?_⟩
  · intro x hx
    exact hderiv x (hOK hx)
  · intro x hx y hy
    exact hinc x (hOK hx) y (hOK hy)

/-- The undifferentiated equation uses the joint increment bound on
the same two points for the unknown and the forcing. -/
private theorem restrict_scalar_pair
    {K O : Set E4} (hOK : O ⊆ K) {M p : ℝ} (u f : E4 → ℝ)
    (hc : ContinuousOn u K)
    (hb : ∀ x ∈ K, ‖u x‖ ≤ M)
    (hi : ∀ x ∈ K, ∀ y ∈ K, ‖u x - u y‖ ≤ M * dist x y ^ p ∧
      ‖f x - f y‖ ≤ M * dist x y ^ p) :
    ContinuousOn u O ∧ (∀ x ∈ O, ‖u x‖ ≤ M) ∧
    ∀ x ∈ O, ∀ y ∈ O, ‖u x - u y‖ ≤ M * dist x y ^ p ∧
      ‖f x - f y‖ ≤ M * dist x y ^ p := by
  refine ⟨hc.mono hOK, ?_, ?_⟩
  · intro x hx
    exact hb x (hOK hx)
  · intro x hx y hy
    exact hi x (hOK hx) y (hOK hy)

/-- Enlarge the weak jet bound without changing the representatives,
the testing domain or the measure. Each application fixes a colour. -/
private theorem weak_rows_at_larger_bound
    (O : Set E4) {L M : ℝ} (hLM : L ≤ M)
    (u : ℕ → Fin 4 → E4 → ℝ)
    (J : ℕ → Fin 4 → Fin 4 → E4 → ℝ)
    (h : ∀ n j i,
      MemLp (J n j i) 6 ((volume : Measure E4).restrict O) ∧
      (eLpNorm (J n j i) 6 ((volume : Measure E4).restrict O)).toReal ≤ L ∧
      lebesgueWeakJet O (u n i) (J n j i) j) :
    ∀ n j i,
      MemLp (J n j i) 6 ((volume : Measure E4).restrict O) ∧
      (eLpNorm (J n j i) 6 ((volume : Measure E4).restrict O)).toReal ≤ M ∧
      lebesgueWeakJet O (u n i) (J n j i) j := by
  intro n j i
  obtain ⟨hmem, hnorm, hweak⟩ := h n j i
  exact ⟨hmem, hnorm.trans hLM, hweak⟩

/-- In the subcritical case both the sequence and its uniform limit
inherit the estimate on every smaller ball with the same constant. -/
private theorem restrict_subcritical
    {V U : Set E4} (hUV : U ⊆ V) {A p : ℝ}
    (u : ℕ → E4 → ℝ) (v : E4 → ℝ)
    (h : (∀ n, ∀ x ∈ V, ∀ y ∈ V,
            ‖u n x - u n y‖ ≤ A * dist x y ^ (p + 1/3)) ∧
          ∀ x ∈ V, ∀ y ∈ V, ‖v x - v y‖ ≤ A * dist x y ^ (p + 1/3)) :
    (∀ n, ∀ x ∈ U, ∀ y ∈ U,
      ‖u n x - u n y‖ ≤ A * dist x y ^ (p + 1/3)) ∧
    ∀ x ∈ U, ∀ y ∈ U, ‖v x - v y‖ ≤ A * dist x y ^ (p + 1/3) := by
  constructor
  · intro n x hx y hy
    exact h.1 n x (hUV hx) y (hUV hy)
  · intro x hx y hy
    exact h.2 x (hUV hx) y (hUV hy)

/-- The supercritical conclusion has no separate continuity hypothesis.
Restrict the pointwise derivatives, their increments, and convergence. -/
private theorem restrict_supercritical
    {V U : Set E4} (hUV : U ⊆ V) {A p : ℝ}
    (u : ℕ → E4 → ℝ) (v : E4 → ℝ) :
    let regular := fun (W : Set E4) (b : E4 → ℝ) =>
      (∀ x ∈ W, HasFDerivAt b (fderiv ℝ b x) x ∧ ‖fderiv ℝ b x‖ ≤ A) ∧
      (∀ x ∈ W, ∀ y ∈ W,
        ‖fderiv ℝ b x - fderiv ℝ b y‖ ≤ A * dist x y ^ (p + 1/3 - 1))
    ((∀ n, regular V (u n)) ∧ regular V v ∧
      TendstoUniformlyOn (fun n => fderiv ℝ (u n)) (fderiv ℝ v) atTop V) →
    (∀ n, regular U (u n)) ∧ regular U v ∧
      TendstoUniformlyOn (fun n => fderiv ℝ (u n)) (fderiv ℝ v) atTop U := by
  intro regular h
  have restrict_one (b : E4 → ℝ) (hb : regular V b) : regular U b := by
    constructor
    · intro x hx
      exact hb.1 x (hUV hx)
    · intro x hx y hy
      exact hb.2 x (hUV hx) y (hUV hy)
  obtain ⟨hseq, hlim, hconv⟩ := h
  refine ⟨?_, restrict_one v hlim, hconv.mono hUV⟩
  intro n
  exact restrict_one (u n) (hseq n)

theorem the_corrected_weak_equations_supply_both_scalar_gains_on_every_inner_ball_for_the_same_metric :
  ∃ θ : ℝ, 0 < θ ∧
    ∀ (Ω : Set E4), IsOpen Ω →
    ∀ (g : E4 → G4), ContDiffOn ℝ ∞ g Ω → (∀ x ∈ Ω, (g x).PosDef) →
    (∀ x ∈ Ω, ∀ j k : Fin 4, |(1 : G4) j k - (g x)⁻¹ j k| ≤ θ) →
    ∀ (B : E4 → C →L[ℝ] C) (T : E4 → C →L[ℝ] C →L[ℝ] C),
      ContDiffOn ℝ ∞ B Ω → ContDiffOn ℝ ∞ T Ω →
    ∀ (a : E4) (d p L : ℝ), 0 < d → 5*d ≤ 1 → 0 < p → p ≤ 1 → 0 ≤ L →
    let K := Metric.closedBall a (5*(5*d))
    let O := Metric.ball a (5*(5*d))
    let U := Metric.ball a d
    let m := (volume : Measure E4).restrict O
    K ⊆ Ω →
    let basic := fun (A : ℝ) (v : E4 → C) =>
      (∀ x ∈ K, ‖v x‖ ≤ A) ∧
      ∀ x ∈ K, ∀ y ∈ K, ‖v x - v y‖ ≤ A * dist x y ^ p
    let reg := fun (A : ℝ) (v : E4 → C) =>
      (∀ x ∈ K, HasFDerivAt v (fderiv ℝ v x) x ∧ ‖fderiv ℝ v x‖ ≤ A) ∧
      ∀ x ∈ K, ∀ y ∈ K, ‖fderiv ℝ v x - fderiv ℝ v y‖ ≤ A * dist x y ^ p
    ∀ (w : ℕ → E4 → C) (z : E4 → C) (S : ℕ → E4 → C)
      (J : ℕ → Fin 3 → Fin 4 → Fin 4 → E4 → ℝ),
    let y := fun (v : E4 → C) (t : Fin 3 × Fin 4) (x : E4) => (v x).ofLp t
    let H := fun (n : ℕ) (x : E4) => S n x + B x (w n x) + T x (w n x) (w n x)
    (∀ n, basic L (w n) ∧ basic L (S n)) →
    (∀ n c, (∀ i, MemLp (y (w n) (c,i)) 6 m) ∧
      (∀ j i, MemLp (J n c j i) 6 m ∧ (eLpNorm (J n c j i) 6 m).toReal ≤ L ∧
        lebesgueWeakJet O (y (w n) (c,i)) (J n c j i) j) ∧
      (∀ᵐ x ∂m, ∀ k, (∑ j, ∑ i, signedRaw (g x) 1 k j i * J n c j i x) = y (H n) (c,k) x)) →
    (∀ t, TendstoUniformlyOn (fun n => y (w n) t) (y z t) atTop O) →
    (
      ∃ A : ℝ, 0 < A ∧ ∀ t : Fin 3 × Fin 4,
        let u := fun n => y (w n) t
        let v := y z t
        (p + 1/3 < 1 →
          (∀ n, ∀ x ∈ U, ∀ y ∈ U, ‖u n x - u n y‖ ≤ A * dist x y ^ (p + 1/3)) ∧
            ∀ x ∈ U, ∀ y ∈ U, ‖v x - v y‖ ≤ A * dist x y ^ (p + 1/3)) ∧
        (1 < p + 1/3 →
          let regular := fun b : E4 → ℝ =>
            (∀ x ∈ U, HasFDerivAt b (fderiv ℝ b x) x ∧ ‖fderiv ℝ b x‖ ≤ A) ∧
            (∀ x ∈ U, ∀ y ∈ U, ‖fderiv ℝ b x - fderiv ℝ b y‖ ≤ A * dist x y ^ (p + 1/3 - 1))
          (∀ n, regular (u n)) ∧ regular v ∧
          TendstoUniformlyOn (fun n => fderiv ℝ (u n)) (fderiv ℝ v) atTop U)) ∧
    ((∀ n, reg L (w n) ∧ reg L (S n)) →
      (∀ t, TendstoUniformlyOn (fun n => fderiv ℝ (y (w n) t)) (fderiv ℝ (y z t)) atTop O) →
      ∃ A : ℝ, 0 < A ∧ ∀ t : Fin 3 × Fin 4,
        let u := fun n => fderiv ℝ (y (w n) t)
        let v := fderiv ℝ (y z t)
        (p + 1/3 < 1 →
          (∀ n, ∀ x ∈ U, ∀ y ∈ U, ‖u n x - u n y‖ ≤ A * dist x y ^ (p + 1/3)) ∧
            ∀ x ∈ U, ∀ y ∈ U, ‖v x - v y‖ ≤ A * dist x y ^ (p + 1/3)) ∧
        (1 < p + 1/3 →
          let regular := fun b : E4 → E4 →L[ℝ] ℝ =>
            (∀ x ∈ U, HasFDerivAt b (fderiv ℝ b x) x ∧ ‖fderiv ℝ b x‖ ≤ A) ∧
            (∀ x ∈ U, ∀ y ∈ U, ‖fderiv ℝ b x - fderiv ℝ b y‖ ≤ A * dist x y ^ (p + 1/3 - 1))
          (∀ n, regular (u n)) ∧ regular v ∧
          TendstoUniformlyOn (fun n => fderiv ℝ (u n)) (fderiv ℝ v) atTop U)) := by
  -- Both physical systems have sign +1. Their thresholds are fixed
  -- before any of the domains, coefficients, or sequences are chosen.
  obtain ⟨η₀, hη₀, hfirst⟩ :=
    the_same_local_signed_system_improves_every_member_and_gives_uniform_convergence_of_the_first_derivatives
      1 (Or.inl rfl)
  obtain ⟨η₁, hη₁, hsecond⟩ :=
    the_physical_sequence_has_one_improved_first_derivative_bound_and_convergent_second_derivatives
      1 (Or.inl rfl)
  let η := min η₀ η₁
  have hη : 0 < η := lt_min hη₀ hη₁
  obtain ⟨θ, hθ, hscalar⟩ :=
    the_same_inverse_metric_threshold_supplies_the_scalar_bounds_for_the_original_and_normalized_systems
      η hη
  refine ⟨θ, hθ, ?_⟩
  intro Ω hopen g hg hpos hinv B T hB hT a d p L hd hd₁ hp hp₁ hL K O U m hKΩ
  have hcompact : IsCompact K := isCompact_closedBall _ _
  have hconvex : Convex ℝ K := convex_closedBall _ _
  have hOK : O ⊆ K := Metric.ball_subset_closedBall
  have hgK : ContDiffOn ℝ ∞ g K := hg.mono hKΩ
  have hposK : ∀ x ∈ K, (g x).PosDef := by
    intro x hx
    exact hpos x (hKΩ hx)
  have hinvK : ∀ x ∈ K, ∀ j k : Fin 4,
      |(1 : G4) j k - (g x)⁻¹ j k| ≤ θ := by
    intro x hx
    exact hinv x (hKΩ hx)
  obtain ⟨M, hM, hLM, hmetric, hbounds⟩ :=
    hscalar Ω K hopen hcompact hconvex hKΩ g hg hpos hinvK
      B T hB hT L hL
  have hsmall₀ : ∀ x ∈ O, ‖g x - 1‖ ≤ η₀ := by
    intro x hx
    exact (hmetric x (hOK hx)).trans (min_le_left _ _)
  have hsmall₁ : ∀ x ∈ O, ‖g x - 1‖ ≤ η₁ := by
    intro x hx
    exact (hmetric x (hOK hx)).trans (min_le_right _ _)
  obtain ⟨hcoeff, hfields⟩ := hbounds p hp hp₁
  let good := fun (v : E4 → ℝ) =>
    (∀ x ∈ O, HasFDerivAt v (fderiv ℝ v x) x ∧ ‖fderiv ℝ v x‖ ≤ M) ∧
    ContinuousOn (fderiv ℝ v) O ∧
    ∀ x ∈ O, ∀ y ∈ O, ‖fderiv ℝ v x - fderiv ℝ v y‖ ≤ M * dist x y ^ p
  have hcoeffO : ∀ k j i, good (fun x => signedRaw (g x) 1 k j i) := by
    intro k j i
    exact restrict_scalar_jet hOK (M := M) (p := p)
      (fun x => signedRaw (g x) 1 k j i) (hcoeff k j i)

  -- Radii 5d and d give literally the same outer ball O and closure K.
  -- In particular neither weak equation needs extension or a cut-off.
  let V := Metric.ball a (5*d)
  have hUV : U ⊆ V := Metric.ball_subset_ball (show d ≤ 5*d by linarith)
  have h5d : 0 < 5*d := mul_pos (by norm_num) hd
  obtain ⟨A₀, hA₀, hrows₀⟩ :=
    hfirst a (5*d) p M h5d hd₁ hp hp₁ hM.le g hgK hposK hsmall₀
  obtain ⟨A₁, hA₁, hrows₁⟩ :=
    hsecond a d p M hd hd₁ hp hp₁ hM.le g hgK hposK hsmall₁ hcoeffO
  intro basic reg w z S J y H hbasic hweak hlim

  -- Keep the colour fixed in each four-row system. Both uses of the
  -- equation read the same coordinate of the entire corrected forcing.
  let u := fun (c : Fin 3) (n : ℕ) (i : Fin 4) => y (w n) (c,i)
  let f := fun (c : Fin 3) (n : ℕ) (i : Fin 4) => y (H n) (c,i)
  let v := fun (c : Fin 3) (i : Fin 4) => y z (c,i)
  let jets := fun (c : Fin 3) (n : ℕ) => J n c
  have hmem (c : Fin 3) : ∀ n i, MemLp (u c n i) 6 m := by
    intro n i
    exact (hweak n c).1 i
  have hjets (c : Fin 3) : ∀ n j i,
      MemLp (jets c n j i) 6 m ∧
      (eLpNorm (jets c n j i) 6 m).toReal ≤ M ∧
      lebesgueWeakJet O (u c n i) (jets c n j i) j := by
    apply weak_rows_at_larger_bound O hLM (u c) (jets c)
    intro n
    exact (hweak n c).2.1
  have heq (c : Fin 3) : ∀ n, ∀ᵐ x ∂m, ∀ k,
      (∑ j, ∑ i, signedRaw (g x) 1 k j i * jets c n j i x) = f c n k x := by
    intro n
    exact (hweak n c).2.2
  have hpair (c : Fin 3) (n : ℕ) (i : Fin 4) :
      ContinuousOn (u c n i) O ∧ (∀ x ∈ O, ‖u c n i x‖ ≤ M) ∧
      ∀ x ∈ O, ∀ y ∈ O,
        ‖u c n i x - u c n i y‖ ≤ M * dist x y ^ p ∧
        ‖f c n i x - f c n i y‖ ≤ M * dist x y ^ p := by
    obtain ⟨hw, hS⟩ := hbasic n
    obtain ⟨hc, hb, hi, _⟩ := hfields (w n) (S n) hw hS (c,i)
    exact restrict_scalar_pair hOK (M := M) (p := p)
      (u c n i) (f c n i) hc hb hi

  constructor
  · refine ⟨A₀, hA₀, ?_⟩
    intro t
    obtain ⟨c, i⟩ := t
    intro seq lim
    have hconv : ∀ j,
        TendstoUniformlyOn (fun n => u c n j) (v c j) atTop O := by
      intro j
      exact hlim (c,j)
    have hrow :=
      hrows₀ (u c) (f c) (jets c) (v c)
        (hmem c) (hjets c) (heq c) (hpair c) hconv i
    constructor
    · intro hsub
      exact restrict_subcritical hUV (A := A₀) (p := p)
        seq lim (hrow.1 hsub)
    · intro hsuper
      exact restrict_supercritical hUV (A := A₀) (p := p)
        seq lim (hrow.2.1 hsuper)

  -- The derivative inputs are used only for this second conclusion.
  intro hreg hlimD
  have hstrong (c : Fin 3) (n : ℕ) (i : Fin 4) :
      (∀ x ∈ O, ‖u c n i x‖ ≤ M) ∧ good (u c n i) ∧ good (f c n i) := by
    obtain ⟨hw, hS⟩ := hbasic n
    obtain ⟨hwD, hSD⟩ := hreg n
    have hregular := (hfields (w n) (S n) hw hS (c,i)).2.2.2
    obtain ⟨huD, hfD⟩ := hregular hwD hSD
    refine ⟨(hpair c n i).2.1, ?_, ?_⟩
    · exact restrict_scalar_jet hOK (M := M) (p := p) (u c n i) huD
    · exact restrict_scalar_jet hOK (M := M) (p := p) (f c n i) hfD
  refine ⟨A₁, hA₁, ?_⟩
  intro t
  obtain ⟨c, i⟩ := t
  have hconvD : ∀ j, TendstoUniformlyOn
      (fun n => fderiv ℝ (u c n j)) (fderiv ℝ (v c j)) atTop O := by
    intro j
    exact hlimD (c,j)
  exact hrows₁ (u c) (f c) (jets c) (v c)
    (hmem c) (hjets c) (heq c) (hstrong c) hconvD i

end KnotHolonomy.ProofExecution20261113.OriginalAllTwelvePhysicalCoordinatesImproveTogetherAtOneFixedInverseMetricThreshold
