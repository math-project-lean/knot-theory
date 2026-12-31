import KnotHolonomy.ProofExecution20261113.OriginalTheActualSignedPrefixAndPeriodLimitsGiveBothBoundsForOneTimedGradientReading

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Set Filter Function Matrix
open scoped _root_.Topology ContDiff Matrix Matrix.Norms.Elementwise
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development.BoundaryTransport
open KnotHolonomy.Dots.Development.FlatCorrespondence
open KnotHolonomy.Dots.Development.ManifoldConnections
open KnotHolonomy.Dots.Development.HolonomyPerturbation
attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology
open KnotHolonomy.ProofExecution20261113
open OriginalUniformHolderBoundsForTheTrueSmoothReadOfAFiniteTupleWithAnExactSupportCutoff OriginalTheSupportedReadOfTheFiniteTupleInTheTrueEndFramesKeepsTheThirdMixedIncrement
set_option maxRecDepth 125000
set_option maxHeartbeats 627000000
set_option synthInstance.maxHeartbeats 4800000
set_option synthInstance.maxSize 5600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open OriginalTheActualSignedPrefixAndPeriodLimitsGiveBothBoundsForOneTimedGradientReading
set_option maxRecDepth 127000
set_option maxHeartbeats 661000000

namespace KnotHolonomy.ProofExecution20261113.OriginalOneNeighborhoodAndOneBoundForAllTheFinitePiecesOfTheTwoActualTimeProfiles

private theorem weighted_bound {ι F : Type} [Fintype ι] [NormedAddCommGroup F]
    [NormedSpace ℝ F] (w C : ι → ℝ) (hw : ∀ i, |w i| ≤ 1)
    (u : ι → F) (t : ℝ) (ht : 0 ≤ t) (hu : ∀ i, ‖u i‖ ≤ C i * t) :
    ‖∑ i, w i • u i‖ ≤ (1 + ∑ i, C i) * t := by
  calc
    _ ≤ ∑ i, ‖w i • u i‖ := norm_sum_le _ _
    _ ≤ ∑ i, C i * t := by
      refine Finset.sum_le_sum (fun i _ => ?_)
      rw [norm_smul, Real.norm_eq_abs]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hw i)).trans (hu i)
    _ ≤ _ := by
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) ht

private theorem weighted_values {ι F : Type} [Fintype ι] [NormedAddCommGroup F]
    [NormedSpace ℝ F] (w C : ι → ℝ) (hw : ∀ i, |w i| ≤ 1)
    (u : ι → F) (hu : ∀ i, ‖u i‖ ≤ C i) :
    ‖∑ i, w i • u i‖ ≤ 1 + ∑ i, C i := by
  simpa only [mul_one] using weighted_bound w C hw u 1 zero_le_one
    (fun i => by simpa only [mul_one] using hu i)

theorem the_same_series_entry_on_one_neighborhood_has_both_bounds_from_the_true_moving_path_limits :
  ∀ {E G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G],
    ∀ p : ℝ, 0 < p → p ≤ 1 → ∀ nextStep lastStep : Prop, (lastStep → p = 1 ∧ nextStep) →
    let control := fun {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
        (W : Set E) (L : ℝ) (f : E → F) =>
      (∀ x ∈ W, ‖f x‖ ≤ L) ∧
      (∀ x ∈ W, ∀ y ∈ W, ‖f x - f y‖ ≤ L * dist x y ^ p) ∧
      (nextStep →
        (∀ x ∈ W, HasFDerivAt f (fderiv ℝ f x) x ∧ ‖fderiv ℝ f x‖ ≤ L) ∧
        ∀ x ∈ W, ∀ y ∈ W, ‖fderiv ℝ f x - fderiv ℝ f y‖ ≤ L * dist x y ^ p)
    let diff₀ := fun (f : E → Matrix2) (x y h : E) =>
      (f (x+h) - f x) - (f (y+h) - f y)
    let third₀ := fun (D : Set E) (C : ℝ) (f : E → Matrix2) =>
      ∀ x ∈ D, ∀ y ∈ D, ∀ h v : E, ‖v‖ ≤ 1 →
        x+h ∈ D → y+h ∈ D → x+v ∈ D → y+v ∈ D →
        x+v+h ∈ D → y+v+h ∈ D →
        ‖diff₀ f (x+v) (y+v) h - diff₀ f x y h‖ ≤
          C * (‖h‖ * dist x y * ‖v‖ ^ (1/4 : ℝ))
    let diff := fun (f : E → G) (x y h : E) =>
      (f (x+h) - f x) - (f (y+h) - f y)
    let third := fun (K : Set E) (C : ℝ) (f : E → G) =>
      ∀ x ∈ K, ∀ y ∈ K, ∀ h v : E, ‖v‖ ≤ 1 →
        x+h ∈ K → y+h ∈ K → x+v ∈ K → y+v ∈ K →
        x+v+h ∈ K → y+v+h ∈ K →
        ‖diff f (x+v) (y+v) h - diff f x y h‖ ≤
          C * (‖h‖ * dist x y * ‖v‖ ^ (1/4 : ℝ))
    let limits := fun (a : E) (Y : ℕ → ℕ → E → G) =>
      ∃ r C : ℝ, 0 < r ∧ 0 < C ∧ ∀ n, ∃ f : E → G,
        (∀ x ∈ Metric.ball a r, Tendsto (fun l => Y n l x) atTop (𝓝 (f x))) ∧
        control (Metric.ball a r) C f ∧ (lastStep → third (Metric.ball a r) C f)
    let piece := fun (a : E) (Y : ℕ → ℕ → E → G) =>
      ∃ W : Set E, IsOpen W ∧ a ∈ W ∧
      ((∀ n l, ∀ x ∈ W, Y n l x = 0) ∨
      ∃ (m : ℕ) (ζ : E → ℝ) (J : E → Matrix2 →L[ℝ] G)
        (Φ : (Fin m → Matrix2) → Matrix2) (D : Set E),
        ContDiffOn ℝ ∞ ζ W ∧ ContDiffOn ℝ ∞ J W ∧ ContDiff ℝ ∞ Φ ∧ a ∈ interior D ∧
        ∃ (g B : ℕ → E → Matrix2) (U : ℕ → ℕ → E → Matrix2)
          (H : ℕ → ℕ → E → Fin m → Matrix2),
          (∀ n, ∀ x ∈ W, (B n x)ᴴ * B n x = 1) ∧
          (∀ n l, ∀ x ∈ W, Y n l x = ζ x • J x (Φ (fun i =>
            (g n x * U n l x) * H n l x i * (g n x * U n l x)ᴴ))) ∧
          let A := fun (v : Option (Fin m)) n l x => match v with
            | none => g n x * U n l x * (B n x)ᴴ
            | some i => B n x * H n l x i * (B n x)ᴴ
          ∀ v, ∃ L : ℝ, 0 < L ∧ ∀ n, ∃ h : E → Matrix2,
            (∀ x ∈ W, Tendsto (fun l => A v n l x) atTop (𝓝 (h x))) ∧
            control W L h ∧ (lastStep → third₀ D L h))
    ∀ {ι : Type} [Fintype ι] (a : E) (Y : ι → ℕ → ℕ → E → G)
      (w : ι → ℕ → ℝ) (Z : ℕ → ℕ → E → G),
      (∀ i n, |w i n| ≤ 1) → (∀ i, piece a (Y i)) →
      (∀ᶠ x in 𝓝 a, ∀ n l, Z n l x = ∑ i, w i n • Y i n l x) →
      limits a Z := by
  intro E G _ _ _ _ _ p hp hp1 nextStep lastStep hl control diff₀ third₀ diff third limits piece
  intro ι _ a Y w Z hw hpiece hZ
  have restrict_control : ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
      {S W : Set E} {c b : ℝ} {f : E → F},
      S ⊆ W → c ≤ b → control W c f → control S b f := by
    intro F _ _ S W c b f hs hcb h
    refine ⟨fun x hx => (h.1 x (hs hx)).trans hcb, ?_, ?_⟩
    · intro x hx y hy
      exact (h.2.1 x (hs hx) y (hs hy)).trans (mul_le_mul_of_nonneg_right hcb (by positivity))
    · intro hn
      obtain ⟨hd, hi⟩ := h.2.2 hn
      refine ⟨fun x hx => ⟨(hd x (hs hx)).1, (hd x (hs hx)).2.trans hcb⟩, ?_⟩
      intro x hx y hy
      exact (hi x (hs hx) y (hs hy)).trans (mul_le_mul_of_nonneg_right hcb (by positivity))
  have individual : ∀ i, limits a (Y i) := by
    intro i
    obtain ⟨W, ho, ha, hzero | hdata⟩ := hpiece i
    · obtain ⟨r, hr, hs⟩ := Metric.mem_nhds_iff.mp (ho.mem_nhds ha)
      refine ⟨r, 1, hr, zero_lt_one, fun n => ⟨fun _ => 0, ?_, ?_, ?_⟩⟩
      · intro x hx
        have ez : (fun l => Y i n l x) = (fun _ : ℕ => (0 : G)) :=
          funext (fun l => hzero n l x (hs hx))
        rw [ez]
        exact tendsto_const_nhds
      · have hd : ∀ x : E, HasFDerivAt (fun _ : E => (0 : G)) (0 : E →L[ℝ] G) x :=
          fun x => hasFDerivAt_const (𝕜 := ℝ) (0 : G) x
        have he := fun x => (hd x).fderiv
        refine ⟨fun _ _ => by simp, ?_, ?_⟩
        · intro x _ y _
          rw [sub_self, norm_zero]
          positivity
        · intro _
          refine ⟨fun x _ => ?_, ?_⟩
          · rw [he x]
            exact ⟨hd x, by simp⟩
          · intro x _ y _
            rw [he x, he y, sub_self, norm_zero]
            positivity
      · intro _ x _ y _ h v _ _ _ _ _ _ _
        simp only [diff, sub_self, norm_zero]
        positivity
    · obtain ⟨m, ζ, J, Φ, D, hz, hJ, hΦ, haD, g, B, U, H, hB, hy, hraw⟩ := hdata
      dsimp only at hraw
      choose L hL hlim using hraw
      let M := ∑ v, L v
      have hm : 0 ≤ M := Finset.sum_nonneg (fun v _ => (hL v).le)
      have hle : ∀ v, L v ≤ M := fun v =>
        Finset.single_le_sum (f := L) (fun j _ => (hL j).le) (Finset.mem_univ v)
      obtain ⟨r, hr, hs⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
        (inter_mem (ho.mem_nhds ha) (isOpen_interior.mem_nhds haD))
      let K := Metric.closedBall a r
      have hwk : K ⊆ W := fun _ h => (hs h).1
      have hdk : K ⊆ interior D := fun _ h => (hs h).2
      obtain ⟨c, hc, read⟩ :=
        the_same_true_conjugation_limit_has_low_and_translated_estimates_for_every_supported_signed_prefix
          W K ho (isCompact_closedBall a r) (convex_closedBall a r) hwk m ζ J Φ hz hJ hΦ M hm
      refine ⟨r, c, hr, hc, ?_⟩
      intro n
      let A := fun (v : Option (Fin m)) l x => match v with
        | none => g n x * U n l x * (B n x)ᴴ
        | some j => B n x * H n l x j * (B n x)ᴴ
      have ha' : ∀ v, ∃ h : E → Matrix2,
          (∀ x ∈ K, Tendsto (fun l => A v l x) atTop (𝓝 (h x))) ∧
          control K M h ∧ (lastStep → third₀ D M h) := by
        intro v
        obtain ⟨h, ht, hh, h3⟩ := hlim v n
        refine ⟨h, ?_, restrict_control hwk (hle v) hh, ?_⟩
        · intro x hx
          cases v <;> exact ht x (hwk hx)
        intro last x hx y hy d b hb hxd hyd hxb hyb hxbd hybd
        exact (h3 last x hx y hy d b hb hxd hyd hxb hyb hxbd hybd).trans
          (mul_le_mul_of_nonneg_right (hle v) (by positivity))
      obtain ⟨f, ht, hf, h3⟩ :=
        read p hp hp1 nextStep lastStep hl D hdk (g n) (B n) (U n) (H n)
          (fun x hx => hB n x (hwk hx)) (by
            intro v
            cases v with
            | none => exact ha' none
            | some j => exact ha' (some j)) (Y i n) (fun l x hx => hy n l x (hwk hx))
      have sub : Metric.ball a r ⊆ K := Metric.ball_subset_closedBall
      refine ⟨f, fun x hx => ht x (sub hx), restrict_control sub le_rfl hf, ?_⟩
      intro last x hx y hy d b hb hxd hyd hxb hyb hxbd hybd
      exact h3 last x (sub hx) y (sub hy) d b hb (sub hxd) (sub hyd)
        (sub hxb) (sub hyb) (sub hxbd) (sub hybd)
  dsimp only [limits] at individual
  choose r C hr hC hlim using individual
  have hall : ∀ᶠ x in 𝓝 a, ∀ i, x ∈ Metric.ball a (r i) :=
    Filter.eventually_all.mpr (fun i => Metric.ball_mem_nhds a (hr i))
  obtain ⟨s, hs, hsub⟩ := Metric.mem_nhds_iff.mp (hall.and hZ)
  have hm : ∀ i, Metric.ball a s ⊆ Metric.ball a (r i) := fun i _ hx => (hsub hx).1 i
  have hsum : 0 ≤ ∑ i, C i := Finset.sum_nonneg (fun i _ => (hC i).le)
  refine ⟨s, 1 + ∑ i, C i, hs, by positivity, ?_⟩
  intro n
  choose f ht hf h3 using (fun i => hlim i n)
  let b := fun i => w i n
  have hb : ∀ i, |b i| ≤ 1 := fun i => hw i n
  let F := fun x => ∑ i, b i • f i x
  refine ⟨F, ?_, ?_, ?_⟩
  · intro x hx
    have eq : (fun l => Z n l x) = (fun l => ∑ i, b i • Y i n l x) :=
      funext (fun l => (hsub hx).2 n l)
    rw [eq]
    exact tendsto_finsetSum Finset.univ (fun i _ =>
      (tendsto_const_nhds (x := b i)).smul (ht i x (hm i hx)))
  · refine ⟨?_, ?_, ?_⟩
    · intro x hx
      exact weighted_values b C hb (fun i => f i x) (fun i => (hf i).1 x (hm i hx))
    · intro x hx y hy
      simp only [F, ← Finset.sum_sub_distrib, ← smul_sub]
      exact weighted_bound b C hb (fun i => f i x - f i y) (dist x y ^ p)
        (by positivity) (fun i => (hf i).2.1 x (hm i hx) y (hm i hy))
    · intro hn
      let d := fun x => ∑ i, b i • fderiv ℝ (f i) x
      have hd : ∀ x ∈ Metric.ball a s, HasFDerivAt F (d x) x := by
        intro x hx
        exact HasFDerivAt.fun_sum (u := Finset.univ) (A := fun i => b i • f i)
          (A' := fun i => b i • fderiv ℝ (f i) x)
          (fun i _ => ((((hf i).2.2 hn).1 x (hm i hx)).1).const_smul (b i))
      constructor
      · intro x hx
        rw [(hd x hx).fderiv]
        exact ⟨hd x hx, weighted_values b C hb (fun i => fderiv ℝ (f i) x)
          (fun i => (((hf i).2.2 hn).1 x (hm i hx)).2)⟩
      · intro x hx y hy
        rw [(hd x hx).fderiv, (hd y hy).fderiv]
        simp only [d, ← Finset.sum_sub_distrib, ← smul_sub]
        exact weighted_bound b C hb (fun i => fderiv ℝ (f i) x - fderiv ℝ (f i) y)
          (dist x y ^ p) (by positivity)
          (fun i => ((hf i).2.2 hn).2 x (hm i hx) y (hm i hy))
  · intro last x hx y hy h v hv hxh hyh hxv hyv hxvh hyvh
    simp only [diff, F, ← Finset.sum_sub_distrib, ← smul_sub]
    exact weighted_bound b C hb
      (fun i => diff (f i) (x+v) (y+v) h - diff (f i) x y h)
      (‖h‖ * dist x y * ‖v‖ ^ (1/4 : ℝ)) (by positivity)
      (fun i => h3 i last x (hm i hx) y (hm i hy) h v hv (hm i hxh) (hm i hyh)
        (hm i hxv) (hm i hyv) (hm i hxvh) (hm i hyvh))


end KnotHolonomy.ProofExecution20261113.OriginalOneNeighborhoodAndOneBoundForAllTheFinitePiecesOfTheTwoActualTimeProfiles
