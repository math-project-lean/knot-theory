import KnotHolonomy.ProofExecution20261113.OriginalShiftedSphereEnergySuppliesItsActualProtectedWindow

noncomputable section

open Set Filter Bundle Manifold MeasureTheory
open Module (Basis)
open scoped Classical
open scoped _root_.Topology Manifold ContDiff BigOperators Matrix InnerProductSpace
open scoped KnotHolonomy.ProofExecution20261113.S4RoundVolume
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.ProofExecution20261113.S4StereographicMetric

set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false

namespace KnotHolonomy.ProofExecution20261113.OriginalRoundBubbleKeepsItsActualPuncturedProtectedMass

universe u

def ExpectedWholeB2602 : Prop :=
  ∀ (E : ASDSectors.NativeSU2Bundle.{u} S4)
    (A : CovariantDerivative (𝓡 4) ASDSectors.SU2Model E.Fiber)
    (hA : CovariantDerivative.ContMDiffCovariantDerivative A ∞)
    (hC : ∀ (f : S4 → ℂ) (t : (q : S4) → E.Fiber q),
      ContMDiff (𝓡 4) 𝓘(ℝ, ℂ) ∞ f →
      ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDSectors.SU2Model)) ∞
        (fun q => Bundle.TotalSpace.mk' ASDSectors.SU2Model q (t q)) →
      ∀ (q : S4) (v : TangentSpace (𝓡 4) q),
        A (fun q => f q • t q) q v =
          f q • A t q v + (mvfderiv (𝓡 4) f q v) • t q),
    let μ := S4RoundVolume.roundVolume
    let K := fun (a p : S4) (hp : p ∈ (S4LocalTwistedCharts.fundamentalChart E a).baseSet)
        (v w : TangentSpace (𝓡 4) p) =>
      S4NativeGaugeCurvatureBivector.fundamentalGaugeCurvatureOnBivectors E A hA hC a p hp
        (exteriorPower.ιMulti ℝ 2 ![v,w])
    ∀ (energyUp : S4 → ℝ),
      Integrable energyUp μ →
      (∀ p, 0 ≤ energyUp p) →
      (∀ (a p : S4) (hp : p ∈ (S4LocalTwistedCharts.fundamentalChart E a).baseSet)
        (b : Basis (Fin 4) ℝ (TangentSpace (𝓡 4) p)),
        (b.orientation = S4OutwardNativeOrientation.nativeOutwardOrientation p ∧
          ∀ i j, roundInner p (b i) (b j) = if i = j then 1 else 0) →
        energyUp p = ∑ j : Fin 6, physicalFiberSquare
          (K a p hp (b (ASDGeometry.pairFirst j)) (b (ASDGeometry.pairSecond j)))) →
      ∀ (b : E4) (fEnergy : E4 → ℝ) (q : ℕ → E4 → ℝ),
        ((fun x : E4 => energyUp (sphereMap false x) * conformalDensity x) =ᵐ[(volume : Measure E4)]
          fun x => fEnergy (x - b)) →
        Integrable fEnergy (volume : Measure E4) → (∀ x, 0 ≤ fEnergy x) →
        (∀ n, Integrable (q n) (volume : Measure E4)) → (∀ n x, 0 ≤ q n x) →
        (∀ R : ℝ, 0 < R →
          Tendsto (fun n => ∫ x in Metric.closedBall (0 : E4) R, ‖q n x - fEnergy x‖)
            atTop (𝓝 0)) →
        ∀ (center : ℕ → E4) (radius : ℕ → ℝ)
          (sourceIndex : ℕ → ℕ) (e : ℕ → E4 → ℝ),
          (∀ n, 0 < radius n) →
          (∀ n, Integrable (e n) (volume : Measure E4)) →
          (∀ n x, 0 ≤ e n x) →
          let ψ := fun n (x : E4) => center n + radius n • x
          let observed := fun n => (volume : Measure E4).withDensity fun x =>
            ENNReal.ofReal (e n x)
          (∀ n (Q : Set E4), MeasurableSet Q →
            (∫ x in Q, q n x) =
              ∫ x in ψ n '' Q, e (sourceIndex n) x) →
          (∫ p, energyUp p ∂μ) = (∫ x, fEnergy x ∂(volume : Measure E4)) ∧
          (0 < ∫ x, fEnergy x ∂(volume : Measure E4) →
            ∃ R : ℝ, 1 < R ∧
              ∀ (P : Finset E4), ∃ δ : ℝ, 0 < δ ∧
                let W := Metric.closedBall (0 : E4) R \
                  ⋃ p ∈ P, Metric.ball p δ
                IsCompact W ∧ MeasurableSet W ∧
                (∫ p, energyUp p ∂μ) / 2 < (∫ x in W, fEnergy x) ∧
                (∀ n, MeasurableSet (ψ n '' W)) ∧
                ∀ (pseq : E4 → ℕ → E4) (hole : E4 → ℕ → ℝ),
                  (∀ p ∈ P, Tendsto (pseq p) atTop (𝓝 p)) →
                  (∀ p ∈ P, Tendsto (hole p) atTop (𝓝 0)) →
                  ∀ᶠ n in atTop,
                    (∀ p ∈ P, Disjoint W (Metric.closedBall (pseq p n) (hole p n))) ∧
                    (∫ p, energyUp p ∂μ) / 2 ≤ (∫ x in W, q n x) ∧
                    ENNReal.ofReal ((∫ p, energyUp p ∂μ) / 2) ≤
                      observed (sourceIndex n) (ψ n '' W))

end KnotHolonomy.ProofExecution20261113.OriginalRoundBubbleKeepsItsActualPuncturedProtectedMass


set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

namespace KnotHolonomy.ProofExecution20261113.OriginalRoundBubbleKeepsItsActualPuncturedProtectedMass

universe u

private def bufferedWindow (R : ℝ) (P : Finset E4) (δ : ℝ) : Set E4 :=
  Metric.closedBall (0 : E4) R \ ⋃ p ∈ P, Metric.ball p δ

private theorem bufferedWindow_compact (R : ℝ) (P : Finset E4) (δ : ℝ) :
    IsCompact (bufferedWindow R P δ) := by
  have hOpen : IsOpen (⋃ p ∈ P, Metric.ball p δ) :=
    isOpen_iUnion fun _ => isOpen_iUnion fun _ => Metric.isOpen_ball
  exact (isCompact_closedBall (0 : E4) R).of_isClosed_subset
    (Metric.isClosed_closedBall.sdiff hOpen) Set.sdiff_subset

private theorem exists_bufferedWindow_mass (R lower : ℝ) (P : Finset E4) {f : E4 → ℝ}
    (hf : Integrable f (volume : Measure E4))
    (hMass : lower < ∫ x in Metric.closedBall (0 : E4) R, f x) :
    ∃ δ : ℝ, 0 < δ ∧ lower < ∫ x in bufferedWindow R P δ, f x := by
  let δ : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  let windows : ℕ → Set E4 := fun n => bufferedWindow R P (δ n)
  have hPositive (n : ℕ) : 0 < δ n := by
    dsimp [δ]
    positivity
  have hMonotone : Monotone windows := by
    intro m n hmn x hx
    have hδ : δ n ≤ δ m := by
      apply one_div_le_one_div_of_le
      · positivity
      · exact add_le_add (by exact_mod_cast hmn) le_rfl
    refine ⟨hx.1, ?_⟩
    intro hHole
    obtain ⟨p, hp⟩ := Set.mem_iUnion.mp hHole
    obtain ⟨hpP, hpBall⟩ := Set.mem_iUnion.mp hp
    exact hx.2 (Set.mem_iUnion.2 ⟨p, Set.mem_iUnion.2 ⟨hpP, Metric.ball_subset_ball hδ hpBall⟩⟩)
  have hCover : (⋃ n, windows n) = Metric.closedBall (0 : E4) R \ (P : Set E4) := by
    ext x
    constructor
    · intro hx
      obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hx
      refine ⟨hn.1, ?_⟩
      intro hp
      exact hn.2 (Set.mem_iUnion.2 ⟨x, Set.mem_iUnion.2 ⟨hp, Metric.mem_ball_self (hPositive n)⟩⟩)
    · intro hx
      have hOpen : IsOpen ((P : Set E4)ᶜ) := P.finite_toSet.isClosed.isOpen_compl
      obtain ⟨r, hr, hBall⟩ := (Metric.isOpen_iff.mp hOpen) x hx.2
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hr
      refine Set.mem_iUnion.2 ⟨n, ⟨hx.1, ?_⟩⟩
      intro hHole
      obtain ⟨p, hp⟩ := Set.mem_iUnion.mp hHole
      obtain ⟨hpP, hpBall⟩ := Set.mem_iUnion.mp hp
      have hpDist : dist p x < r := by
        rw [dist_comm]
        exact (Metric.mem_ball.mp hpBall).trans hn
      exact hBall (Metric.mem_ball.mpr hpDist) hpP
  have hAway : ∀ᵐ x ∂(volume : Measure E4), x ∉ (P : Set E4) := by
    apply ae_iff.mpr
    have hSet : {x : E4 | ¬ x ∉ (P : Set E4)} = (P : Set E4) := by
      ext x
      simp
    rw [hSet]
    exact P.finite_toSet.measure_zero (volume : Measure E4)
  have hSame : (Metric.closedBall (0 : E4) R \ (P : Set E4)) =ᵐ[(volume : Measure E4)]
      Metric.closedBall (0 : E4) R := by
    filter_upwards [hAway] with x hx
    exact propext ⟨And.left, fun h => ⟨h, hx⟩⟩
  have hSameIntegral : (∫ x in ⋃ n, windows n, f x) =
      ∫ x in Metric.closedBall (0 : E4) R, f x := by
    rw [hCover, Measure.restrict_congr_set hSame]
  have hLimit := tendsto_setIntegral_of_monotone (s := windows)
    (fun n => (bufferedWindow_compact R P (δ n)).isClosed.measurableSet) hMonotone hf.integrableOn
  rw [hSameIntegral] at hLimit
  obtain ⟨n, hn⟩ := ((tendsto_order.1 hLimit).1 _ hMass).exists
  exact ⟨δ n, hPositive n, hn⟩

private theorem local_integrals_tendsto {f : E4 → ℝ} {q : ℕ → E4 → ℝ}
    {W : Set E4} {R : ℝ} (hW : W ⊆ Metric.closedBall (0 : E4) R)
    (hf : Integrable f (volume : Measure E4))
    (hq : ∀ n, Integrable (q n) (volume : Measure E4))
    (hLocal : Tendsto (fun n => ∫ x in Metric.closedBall (0 : E4) R, ‖q n x - f x‖)
      atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x in W, q n x) atTop (𝓝 (∫ x in W, f x)) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hLocal
    (fun _ => norm_nonneg _) (fun n => ?_)
  rw [← integral_sub (hq n).restrict hf.restrict]
  exact (norm_integral_le_integral_norm _).trans
    (setIntegral_mono_set ((hq n).sub hf).norm.integrableOn
      (Eventually.of_forall fun _ => norm_nonneg _)
      (Eventually.of_forall fun _ hx => hW hx))

private theorem eventually_avoids_moving_holes (R : ℝ) (P : Finset E4) {δ : ℝ} (hδ : 0 < δ)
    (pseq : E4 → ℕ → E4) (hole : E4 → ℕ → ℝ)
    (hCenter : ∀ p ∈ P, Tendsto (pseq p) atTop (𝓝 p))
    (hRadius : ∀ p ∈ P, Tendsto (hole p) atTop (𝓝 0)) :
    ∀ᶠ n in atTop, ∀ p ∈ P,
      Disjoint (bufferedWindow R P δ) (Metric.closedBall (pseq p n) (hole p n)) := by
  apply P.eventually_all.mpr
  intro p hp
  filter_upwards [(Metric.tendsto_nhds.1 (hCenter p hp)) (δ / 2) (half_pos hδ),
    (hRadius p hp).eventually_lt_const (half_pos hδ)] with n hnCenter hnRadius
  refine Set.disjoint_left.2 ?_
  intro x hxW hxClosedBall
  have hxDistance : dist x p < δ := by
    have hTriangle := dist_triangle x (pseq p n) p
    have hClosed := Metric.mem_closedBall.mp hxClosedBall
    linarith
  exact hxW.2 (Set.mem_iUnion.2 ⟨p, Set.mem_iUnion.2 ⟨hp, Metric.mem_ball.mpr hxDistance⟩⟩)

theorem the_same_round_bubble_keeps_its_actual_punctured_protected_mass :
    ExpectedWholeB2602.{u} := by
  intro E A hA hC μ K energyUp hUp hUpNonneg hSix b fEnergy q hChart hf hfNonneg hq hqNonneg hLocal
    center radius sourceIndex e _hRadius he heNonneg ψ observed hChange
  have hParent :=
    @OriginalShiftedSphereEnergySuppliesItsActualProtectedWindow.the_same_shifted_sphere_energy_supplies_its_actual_protected_window
      E A hA hC energyUp hUp hUpNonneg hSix b fEnergy q hChart hf hfNonneg hq hqNonneg hLocal
  refine ⟨hParent.1, ?_⟩
  intro hPositive
  obtain ⟨R, hR, hMass, _⟩ := hParent.2 hPositive
  refine ⟨R, hR, ?_⟩
  intro P
  let halfMass : ℝ := (∫ p, energyUp p ∂μ) / 2
  obtain ⟨δ, hδ, hWindowMass⟩ := exists_bufferedWindow_mass R halfMass P hf hMass
  let W := bufferedWindow R P δ
  have hCompact : IsCompact W := bufferedWindow_compact R P δ
  have hMeas : MeasurableSet W := hCompact.isClosed.measurableSet
  have hImage (n : ℕ) : MeasurableSet (ψ n '' W) := by
    have hψ : Continuous (ψ n) := continuous_const.add (continuous_id.const_smul (radius n))
    exact (hCompact.image hψ).isClosed.measurableSet
  have hWindowLimit := local_integrals_tendsto (W := W) Set.sdiff_subset hf hq
    (hLocal R (zero_lt_one.trans hR))
  have hHalf : ∀ᶠ n in atTop, halfMass ≤ ∫ x in W, q n x :=
    ((tendsto_order.1 hWindowLimit).1 _ hWindowMass).mono (fun _ hn => hn.le)
  have hObservation (n : ℕ) : observed (sourceIndex n) (ψ n '' W) =
      ENNReal.ofReal (∫ x in W, q n x) := by
    rw [hChange n W hMeas]
    change (volume : Measure E4).withDensity (fun x => ENNReal.ofReal (e (sourceIndex n) x))
      (ψ n '' W) = _
    rw [withDensity_apply _ (hImage n)]
    exact (ofReal_integral_eq_lintegral_ofReal (he (sourceIndex n)).integrableOn
      (Eventually.of_forall (heNonneg (sourceIndex n)))).symm
  refine ⟨δ, hδ, hCompact, hMeas, hWindowMass, hImage, ?_⟩
  intro pseq hole hpseq hhole
  filter_upwards [eventually_avoids_moving_holes R P hδ pseq hole hpseq hhole, hHalf] with n hn hMassN
  refine ⟨hn, hMassN, ?_⟩
  exact (ENNReal.ofReal_le_ofReal hMassN).trans_eq (hObservation n).symm

end KnotHolonomy.ProofExecution20261113.OriginalRoundBubbleKeepsItsActualPuncturedProtectedMass
