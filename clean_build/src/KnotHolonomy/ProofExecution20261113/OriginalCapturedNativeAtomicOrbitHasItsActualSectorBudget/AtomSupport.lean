import KnotHolonomy.ProofExecution20261113.OriginalCapturedNativeOrbitLimitsHaveTheirActualFiniteAtomicDefects.JointSupport
import KnotHolonomy.ProofExecution20261113.OriginalCapturedNativeOrbitLimitsHaveTheirActualFiniteAtomicDefects.CapturedSupport

noncomputable section
open Set Filter MeasureTheory
open scoped _root_.Topology Classical ENNReal
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
namespace KnotHolonomy.ProofExecution20261113.OriginalCapturedNativeAtomicOrbitHasItsActualSectorBudget.AtomSupport
open KnotHolonomy.ProofExecution20261113.RoundS4CyclicGeometry (E4)
open KnotHolonomy.ProofExecution20261113.OriginalCapturedNativeOrbitLimitsHaveTheirActualFiniteAtomicDefects.JointSupport
  (NativeLocalMassBounds nativeFiniteDensity nativeFiniteDensity_measure)
open private affine_actual_closedBall_image from
  KnotHolonomy.ProofExecution20261113.OriginalCapturedNativeOrbitLimitsHaveTheirActualFiniteAtomicDefects.CapturedSupport
open KnotHolonomy.ProofExecution20261113.OriginalCapturedNativeOrbitLimitsHaveTheirActualAffineDensityIdentity.DensitySupport
  (actualNativeMatchingAffine actual_native_positive_affine_quartic_density_is_integrable
    actual_closed_native_rank_four_affine_volume_identity)

/-- Use the open lower bound and compact closed upper bound on the same
finite chart measure; there is no boundary-zero or all-ball convergence premise. -/
theorem the_actual_local_weak_bounds_dominate_the_transported_singleton
    (m : ℕ → FiniteMeasure E4) (L : FiniteMeasure E4) (p q : E4)
    (hBounds : NativeLocalMassBounds m L)
    (hTransport : ∀ ε : ℝ, 0 < ε →
      ∀ᶠ n in atTop, (m n : Measure E4) (Metric.ball p ε) ≤
        (m n : Measure E4) (Metric.closedBall q ε)) :
    (L : Measure E4) {p} ≤ (L : Measure E4) {q} := by
  have hEach (ε : ℝ) (hε : 0 < ε) :
      (L : Measure E4) {p} ≤ (L : Measure E4) (Metric.closedBall q ε) := by
    calc
      (L : Measure E4) {p} ≤ (L : Measure E4) (Metric.ball p ε) :=
        measure_mono (Set.singleton_subset_iff.mpr (Metric.mem_ball_self hε))
      _ ≤ atTop.liminf (fun n => (m n : Measure E4) (Metric.ball p ε)) :=
        hBounds.2 _ Metric.isOpen_ball
      _ ≤ atTop.limsup (fun n => (m n : Measure E4) (Metric.closedBall q ε)) :=
        Filter.liminf_le_limsup_of_frequently_le (hTransport ε hε).frequently
      _ ≤ _ := hBounds.1 _ (isCompact_closedBall _ _)
  let ε := fun n : ℕ => 1 / ((n : ℝ) + 1)
  let K := fun n : ℕ => Metric.closedBall q (ε n)
  have hRad (n : ℕ) : 0 < ε n := by dsimp [ε]; positivity
  have hAnti : Antitone K := by
    intro i j hij
    apply Metric.closedBall_subset_closedBall
    exact one_div_le_one_div_of_le (by positivity : 0 < (i : ℝ)+1)
      (by linarith [show (i : ℝ) ≤ j from Nat.cast_le.mpr hij])
  have hK : (⋂ i, K i) = {q} := by
    ext x
    simp only [mem_iInter,mem_singleton_iff]
    constructor
    · intro hx
      have hd : dist x q ≤ 0 :=
        ge_of_tendsto' tendsto_one_div_add_atTop_nhds_zero_nat (fun i => by
          have hi := hx i
          change x ∈ Metric.closedBall q (1 / ((i : ℝ)+1)) at hi
          exact Metric.mem_closedBall.mp hi)
      exact dist_eq_zero.mp (le_antisymm hd dist_nonneg)
    · rintro rfl i
      exact Metric.mem_closedBall.mpr (by simpa only [dist_self] using (hRad i).le)
  have hc := hAnti.measure_iInter (μ := (L : Measure E4))
    (fun i => (Metric.isClosed_closedBall.measurableSet : MeasurableSet (K i)).nullMeasurableSet)
    ⟨0,measure_ne_top (L : Measure E4) (K 0)⟩
  rw [hK] at hc
  rw [hc]
  exact le_iInf (fun i => hEach (ε i) (hRad i))

theorem the_actual_native_rotation_carries_its_open_ball
    (G : E4 ≃ₗᵢ[ℝ] E4) (p : E4) (ε : ℝ) :
    G '' Metric.ball p ε = Metric.ball (G p) ε := by
  ext q
  constructor
  · rintro ⟨x,hx,rfl⟩
    simpa only [Metric.mem_ball,G.dist_map] using hx
  · intro hq
    refine ⟨G.symm q,?_,G.apply_symm_apply q⟩
    rw [Metric.mem_ball, ← G.dist_map (G.symm q) p, G.apply_symm_apply]
    exact hq

theorem the_actual_native_rotation_carries_its_closed_ball
    (G : E4 ≃ₗᵢ[ℝ] E4) (p : E4) (ε : ℝ) :
    G '' Metric.closedBall p ε = Metric.closedBall (G p) ε := by
  ext q
  constructor
  · rintro ⟨x,hx,rfl⟩
    simpa only [Metric.mem_closedBall,G.dist_map] using hx
  · intro hq
    refine ⟨G.symm q,?_,G.apply_symm_apply q⟩
    rw [Metric.mem_closedBall, ← G.dist_map (G.symm q) p, G.apply_symm_apply]
    exact hq


/-- The named prelimit measure of the B2809 read tested on one exact affine
image of the same original globally integrable cutoff. -/
theorem the_actual_cutoff_affine_chart_test_is_its_physical_image_mass
    (m : FiniteMeasure E4) (e : E4 → ℝ) (c : E4) (s : ℝ) (hs : 0 < s)
    (he : Integrable e (volume : Measure E4)) (hn : ∀ x, 0 ≤ e x)
    (hm : (m : Measure E4) = (volume : Measure E4).withDensity
      (fun x => ENNReal.ofReal (s^4 * e (c+s • x))))
    (Q : Set E4) (hQ : MeasurableSet Q) :
    (m : Measure E4) Q =
      ENNReal.ofReal (∫ y in (fun x : E4 => c+s • x) '' Q, e y) := by
  let w : E4 → ℝ := fun x => s^4 * e (c+s • x)
  have hi : Integrable w (volume : Measure E4) :=
    actual_native_positive_affine_quartic_density_is_integrable c s hs e he
  have hp : 0 ≤ᵐ[(volume : Measure E4)] w :=
    Eventually.of_forall fun x => mul_nonneg (pow_nonneg hs.le _) (hn _)
  have h₁ : (m : Measure E4) Q = ENNReal.ofReal (∫ x in Q, w x) := by
    rw [hm]
    change (nativeFiniteDensity w hi hp : Measure E4) Q = _
    exact nativeFiniteDensity_measure w hi hp Q hQ
  have h₂ := actual_closed_native_rank_four_affine_volume_identity c s hs Q hQ e
  change (∫ y in (fun x : E4 => c+s • x) '' Q, e y) = (∫ x in Q, w x) at h₂
  exact h₁.trans (congrArg ENNReal.ofReal h₂.symm)

/-- Only the given open tube plateau is used for deck transport: the cutoff
density outside it is not assumed invariant. The spellings of the prelimit
measure, physical affine test and fixed stabilizing rotation remain explicit. -/
theorem the_same_stabilizing_native_rotation_preserves_its_eventual_open_ball_mass
    (m : ℕ → FiniteMeasure E4) (e : ℕ → E4 → ℝ)
    (c : ℕ → E4) (s : ℕ → ℝ) (U : Set E4)
    (G : E4 ≃ₗᵢ[ℝ] E4)
    (hs : ∀ n, 0 < s n)
    (he : ∀ n, Integrable (e n) (volume : Measure E4))
    (hn : ∀ n x, 0 ≤ e n x)
    (hm : ∀ n, (m n : Measure E4) = (volume : Measure E4).withDensity
      (fun x => ENNReal.ofReal ((s n)^4 * e n (c n+s n • x))))
    (hFix : ∀ n, G (c n) = c n)
    (hPl : ∀ R : ℝ, ∀ᶠ n in atTop, ∀ x ∈ Metric.closedBall (0 : E4) R, c n+s n • x ∈ U)
    (hOrb : ∀ n (Q : Set E4), MeasurableSet Q → Q ⊆ U → (G '' Q) ⊆ U →
      (∫ y in G '' Q, e n y) = (∫ y in Q, e n y))
    (p : E4) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n in atTop, (m n : Measure E4) (Metric.ball p ε) =
      (m n : Measure E4) (Metric.ball (G p) ε) := by
  let R := max ‖p‖ ‖G p‖ + ε
  have sub (q : E4) (h : ‖q‖ ≤ max ‖p‖ ‖G p‖) :
      Metric.ball q ε ⊆ Metric.closedBall (0 : E4) R := by
    intro x hx
    refine Metric.mem_closedBall.mpr ((dist_triangle x q 0).trans ?_)
    rw [dist_zero_right]
    exact (add_le_add (Metric.mem_ball.mp hx).le h).trans_eq (add_comm _ _)
  have hp := sub p (le_max_left _ _)
  have hGp := sub (G p) (le_max_right _ _)
  filter_upwards [hPl R] with n hnPl
  let Q := Metric.ball p ε
  let Q' := Metric.ball (G p) ε
  let Φ := actualNativeMatchingAffine (c n) (s n) (hs n)
  have hQ : MeasurableSet Q := Metric.isOpen_ball.measurableSet
  have hQ' : MeasurableSet Q' := Metric.isOpen_ball.measurableSet
  have hComm (x : E4) : G (Φ x) = Φ (G x) := by
    change G (c n+s n • x) = c n+s n • G x
    rw [map_add,map_smul,hFix]
  have hBall : G '' Q = Q' :=
    the_actual_native_rotation_carries_its_open_ball G p ε
  have hImg : G '' (Φ '' Q) = Φ '' Q' := by
    rw [← hBall]
    simp only [Set.image_image]
    exact congrArg (fun f : E4 → E4 => f '' Q) (funext hComm)
  have hInto : Φ '' Q ⊆ U := by
    rintro y ⟨x,hx,rfl⟩
    exact hnPl x (hp hx)
  have hInto' : G '' (Φ '' Q) ⊆ U := by
    rw [hImg]
    rintro y ⟨x,hx,rfl⟩
    exact hnPl x (hGp hx)
  have hIntegral := hOrb n (Φ '' Q) (Φ.measurableEmbedding.measurableSet_image.mpr hQ) hInto hInto'
  rw [hImg] at hIntegral
  have hNative (W : Set E4) (hW : MeasurableSet W) :
      (m n : Measure E4) W = ENNReal.ofReal (∫ y in Φ '' W, e n y) :=
    the_actual_cutoff_affine_chart_test_is_its_physical_image_mass (m n) (e n) (c n) (s n) (hs n)
      (he n) (hn n) (hm n) W hW
  rw [hNative Q hQ,hNative Q' hQ',hIntegral]


/-- Two labels in the same original physical orbit have exactly the same scale.
Their original separation therefore disjoins fixed bounded coordinate images.
This argument cannot be applied to unrelated nested rescale trees. -/
theorem the_same_scale_actual_native_lifts_eventually_disjoin_their_bounded_images
    (V : ℕ) (c : Fin V → ℕ → E4) (s : ℕ → ℝ)
    (hs : ∀ n, 0 < s n)
    (hSep : ∀ i j : Fin V, i ≠ j →
      Tendsto (fun n => s n/s n + s n/s n + dist (c i n) (c j n)/s n)
        atTop atTop)
    (R : ℝ) :
    ∀ᶠ n in atTop, Pairwise (fun i j : Fin V =>
      Disjoint ((fun x : E4 => c i n+s n • x) '' Metric.closedBall (0 : E4) R)
        ((fun x : E4 => c j n+s n • x) '' Metric.closedBall (0 : E4) R)) := by
  have he (i j : Fin V) : ∀ᶠ n in atTop, i ≠ j →
      Disjoint ((fun x : E4 => c i n+s n • x) '' Metric.closedBall (0 : E4) R)
        ((fun x : E4 => c j n+s n • x) '' Metric.closedBall (0 : E4) R) := by
    by_cases h : i = j
    · exact Eventually.of_forall fun _ hn => (hn h).elim
    · filter_upwards [(hSep i j h).eventually (eventually_gt_atTop (2+2*R))]
        with n hn hij
      have hib : 2*R < dist (c i n) (c j n)/s n := by
        rw [div_self (hs n).ne'] at hn
        linarith
      have hib' := (lt_div_iff₀ (hs n)).mp hib
      have hImage (k : Fin V) :
          (fun x : E4 => c k n+s n • x) '' Metric.closedBall (0 : E4) R =
            Metric.closedBall (c k n) (s n*R) := by
        simpa only [smul_zero,add_zero] using
          (affine_actual_closedBall_image (c k n) (0 : E4) (d := R) (hs n))
      rw [hImage i,hImage j]
      refine Set.disjoint_left.mpr ?_
      intro x hi hj
      have h₁ : dist (c i n) x ≤ s n*R := by
        rw [dist_comm]
        exact Metric.mem_closedBall.mp hi
      have h₂ : dist x (c j n) ≤ s n*R := Metric.mem_closedBall.mp hj
      have htri := dist_triangle (c i n) x (c j n)
      nlinarith
  have hAll : ∀ᶠ n in atTop, ∀ i j : Fin V, i ≠ j →
      Disjoint ((fun x : E4 => c i n+s n • x) '' Metric.closedBall (0 : E4) R)
        ((fun x : E4 => c j n+s n • x) '' Metric.closedBall (0 : E4) R) :=
    Filter.eventually_all.mpr (fun i => Filter.eventually_all.mpr (he i))
  filter_upwards [hAll] with n hn i j hij
  exact hn i j hij


def ExpectedExactAtomSupportB2814_1 : Prop :=
  ∀ (m : ℕ → FiniteMeasure E4) (L : FiniteMeasure E4) (p q : E4)
    (hBounds : NativeLocalMassBounds m L)
    (hTransport : ∀ ε : ℝ, 0 < ε →
      ∀ᶠ n in atTop, (m n : Measure E4) (Metric.ball p ε) ≤
        (m n : Measure E4) (Metric.closedBall q ε)),
  (L : Measure E4) {p} ≤ (L : Measure E4) {q}

def ExpectedExactAtomSupportB2814_2 : Prop :=
  ∀ (G : E4 ≃ₗᵢ[ℝ] E4) (p : E4) (ε : ℝ),
  G '' Metric.ball p ε = Metric.ball (G p) ε

def ExpectedExactAtomSupportB2814_3 : Prop :=
  ∀ (G : E4 ≃ₗᵢ[ℝ] E4) (p : E4) (ε : ℝ),
  G '' Metric.closedBall p ε = Metric.closedBall (G p) ε

def ExpectedExactAtomSupportB2814_4 : Prop :=
  ∀ (m : FiniteMeasure E4) (e : E4 → ℝ) (c : E4) (s : ℝ) (hs : 0 < s)
    (he : Integrable e (volume : Measure E4)) (hn : ∀ x, 0 ≤ e x)
    (hm : (m : Measure E4) = (volume : Measure E4).withDensity
      (fun x => ENNReal.ofReal (s^4 * e (c+s • x))))
    (Q : Set E4) (hQ : MeasurableSet Q),
  (m : Measure E4) Q =
      ENNReal.ofReal (∫ y in (fun x : E4 => c+s • x) '' Q, e y)

def ExpectedExactAtomSupportB2814_5 : Prop :=
  ∀ (m : ℕ → FiniteMeasure E4) (e : ℕ → E4 → ℝ)
    (c : ℕ → E4) (s : ℕ → ℝ) (U : Set E4)
    (G : E4 ≃ₗᵢ[ℝ] E4)
    (hs : ∀ n, 0 < s n)
    (he : ∀ n, Integrable (e n) (volume : Measure E4))
    (hn : ∀ n x, 0 ≤ e n x)
    (hm : ∀ n, (m n : Measure E4) = (volume : Measure E4).withDensity
      (fun x => ENNReal.ofReal ((s n)^4 * e n (c n+s n • x))))
    (hFix : ∀ n, G (c n) = c n)
    (hPl : ∀ R : ℝ, ∀ᶠ n in atTop, ∀ x ∈ Metric.closedBall (0 : E4) R, c n+s n • x ∈ U)
    (hOrb : ∀ n (Q : Set E4), MeasurableSet Q → Q ⊆ U → (G '' Q) ⊆ U →
      (∫ y in G '' Q, e n y) = (∫ y in Q, e n y))
    (p : E4) (ε : ℝ) (hε : 0 < ε),
  ∀ᶠ n in atTop, (m n : Measure E4) (Metric.ball p ε) =
      (m n : Measure E4) (Metric.ball (G p) ε)

def ExpectedExactAtomSupportB2814_6 : Prop :=
  ∀ (V : ℕ) (c : Fin V → ℕ → E4) (s : ℕ → ℝ)
    (hs : ∀ n, 0 < s n)
    (hSep : ∀ i j : Fin V, i ≠ j →
      Tendsto (fun n => s n/s n + s n/s n + dist (c i n) (c j n)/s n)
        atTop atTop)
    (R : ℝ),
  ∀ᶠ n in atTop, Pairwise (fun i j : Fin V =>
      Disjoint ((fun x : E4 => c i n+s n • x) '' Metric.closedBall (0 : E4) R)
        ((fun x : E4 => c j n+s n • x) '' Metric.closedBall (0 : E4) R))

end KnotHolonomy.ProofExecution20261113.OriginalCapturedNativeAtomicOrbitHasItsActualSectorBudget.AtomSupport
