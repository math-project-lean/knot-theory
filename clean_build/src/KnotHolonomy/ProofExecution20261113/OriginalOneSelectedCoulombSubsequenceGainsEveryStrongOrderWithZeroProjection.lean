import KnotHolonomy.ProofExecution20261113.OriginalVanishingProjectedPairsGiveAllStrongOrdersOnTheActualCore
import KnotHolonomy.ProofExecution20261113.OriginalChosenCoulombWindowRetainsItsActualGaugeAndOuterDerivatives

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 159000
set_option synthInstance.maxHeartbeats 5000000
set_option synthInstance.maxSize 8100
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Filter MeasureTheory Matrix
open scoped _root_.Topology ENNReal ContDiff BigOperators InnerProductSpace Matrix Matrix.Norms.Elementwise
open scoped BoundedContinuousFunction
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.Analysis.SU2BoundaryPlane (SU2)
open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (E4 V Ball ClosedBall MetricField)
open OriginalUnitBallP3FirstJetsDescendToTheirActualP2Trace (Jet actualTraceGraph)
open OriginalBallMetricsShareTheSameNormalGraphsAndCriticalValues (BoundaryTrace)
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (curvatureRow actualAd)
open OriginalH1GaugeHasItsActualWeakSecondJet (GaugeSecondJet)
open OriginalCoulombGaugeHasItsActualFourCoordinateRows (PairValues nativePairRead positiveProjectedPair forcingRead)
open OriginalCoulombGraphKeepsItsActualPhysicalColorJets (colorRead)
open OriginalChosenCoulombWindowRetainsItsActualGaugeAndOuterDerivatives
open OriginalASDRegularSourcePRO002HigherFullAxisSignedPrincipal (C)
open OriginalASDRegularSourcePRO002HigherFixedReadWeakJets (OrderedWeakJets)
open OriginalASDRegularSourcePRO002HigherOrdinaryWeakJetAlgebra (Slots)
open OriginalVanishingProjectedPairsGiveAllStrongOrdersOnTheActualCore
open OriginalGoodBallCoulombHasItsSameHolderFields (SameHolderTransfer innerBall)
open private compact_interior_core lebesgue_color_reconstruction from
  KnotHolonomy.ProofExecution20261113.OriginalChosenCoulombWindowRetainsItsActualGaugeAndOuterDerivatives

namespace KnotHolonomy.ProofExecution20261113.OriginalOneSelectedCoulombSubsequenceGainsEveryStrongOrderWithZeroProjection

-- The extension belongs to the selected physical gauge.  We only transfer
-- its differentiability to the open unit ball, where the chart agrees.
set_option maxHeartbeats 900000 in
private theorem smooth_metric_from_the_same_extension
    (h g' : MetricField)
    (hsmooth : ∀ i j, ContDiff ℝ ∞ (fun z => g' z i j))
    (hagree : ∀ z ∈ ClosedBall, h z = g' z)
    (hpos : ∀ z ∈ ClosedBall, (g' z).PosDef) :
    ContDiffOn ℝ ∞ h Ball ∧ ∀ z ∈ ClosedBall, (h z).PosDef := by
  have hmatrix : ContDiff ℝ ∞ g' :=
    contDiff_pi.mpr fun i => contDiff_pi.mpr fun j => hsmooth i j
  have hsub : Ball ⊆ ClosedBall := Metric.ball_subset_closedBall
  constructor
  · apply hmatrix.contDiffOn.congr
    exact fun z hz => hagree z (hsub hz)
  · intro z hz
    rw [hagree z hz]
    exact hpos z hz

-- Matrix inversion is used at the identity only.  All entries have to be
-- controlled on one neighborhood before the radius is selected.
set_option maxHeartbeats 900000 in
private theorem inverse_entries_near_the_center
    (h : MetricField) (hzero : h 0 = 1)
    (hsmooth : ContDiffOn ℝ ∞ h Ball)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ z in 𝓝 (0 : E4), ∀ j k : Fin 4,
      |(1 : Matrix (Fin 4) (Fin 4) ℝ) j k - (h z)⁻¹ j k| < ε := by
  let G := Matrix (Fin 4) (Fin 4) ℝ
  have hnhds : Ball ∈ 𝓝 (0 : E4) := Metric.ball_mem_nhds _ zero_lt_one
  have hcont : ContinuousAt h (0 : E4) :=
    hsmooth.continuousOn.continuousAt hnhds
  have hinv : ContinuousAt (Inv.inv : G → G) (h 0) := by
    rw [hzero]
    exact continuousAt_matrix_inv (1 : G) (by
      simpa only [Matrix.det_one, Ring.inverse_eq_inv'] using
        (continuousAt_inv₀ (show (1 : ℝ) ≠ 0 by norm_num)))
  have hcomp : ContinuousAt (fun z => (h z)⁻¹) (0 : E4) :=
    hinv.comp hcont
  have hentry (j k : Fin 4) :
      ∀ᶠ z in 𝓝 (0 : E4), |(1 : G) j k - (h z)⁻¹ j k| < ε := by
    have heval : Continuous (fun M : G => M j k) :=
      (continuous_apply k).comp (continuous_apply j)
    have hdiff : ContinuousAt
        (fun z => |(1 : G) j k - (h z)⁻¹ j k|) (0 : E4) :=
      (continuousAt_const.sub (heval.continuousAt.comp hcomp)).abs
    have hlt : |(1 : G) j k - (h 0)⁻¹ j k| < ε := by
      simpa only [hzero, inv_one, sub_self, abs_zero] using hε
    exact hdiff.eventually (Iio_mem_nhds hlt)
  exact Filter.eventually_all.mpr fun j =>
    Filter.eventually_all.mpr fun k => hentry j k

set_option maxHeartbeats 900000 in
private theorem compact_normalized_window
    (h : MetricField) (hzero : h 0 = 1)
    (hsmooth : ContDiffOn ℝ ∞ h Ball)
    (hpos : ∀ z ∈ ClosedBall, (h z).PosDef)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ r < 1 / 8 ∧
      Metric.closedBall (0 : E4) r ⊆ Ball ∧
      Metric.closedBall (0 : E4) r ⊆
        {z : E4 | ∀ j : Fin 4, z.ofLp j ∈ Ioo (-Real.pi) Real.pi} ∧
      ContDiffOn ℝ ∞ h (Metric.ball 0 r) ∧
      ∀ z ∈ Metric.closedBall (0 : E4) r, (h z).PosDef ∧
        ∀ j k : Fin 4, |(1 : Matrix (Fin 4) (Fin 4) ℝ) j k - (h z)⁻¹ j k| ≤ ε := by
  let good := {z : E4 | ∀ j k : Fin 4,
    |(1 : Matrix (Fin 4) (Fin 4) ℝ) j k - (h z)⁻¹ j k| < ε}
  have hgood : good ∈ 𝓝 (0 : E4) :=
    inverse_entries_near_the_center h hzero hsmooth ε hε
  obtain ⟨R, hR, hRG⟩ := Metric.mem_nhds_iff.mp hgood
  let r := min (R / 2) (1 / 16)
  have hr : 0 < r := lt_min (half_pos hR) (by norm_num)
  have hrR : r < R :=
    lt_of_le_of_lt (min_le_left _ _) (half_lt_self hR)
  have hr₈ : r < 1 / 8 :=
    lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have hball : Metric.closedBall (0 : E4) r ⊆ Ball :=
    Metric.closedBall_subset_ball (hr₈.trans (by norm_num))
  have hsubset : Metric.closedBall (0 : E4) r ⊆ good :=
    (Metric.closedBall_subset_ball hrR).trans hRG
  have hbox : Metric.closedBall (0 : E4) r ⊆
      {z : E4 | ∀ j : Fin 4, z.ofLp j ∈ Ioo (-Real.pi) Real.pi} := by
    intro z hz j
    have hz₁ : ‖z‖ < 1 := by
      simpa only [Ball, Metric.mem_ball, dist_zero_right] using hball hz
    have hcoord : |z.ofLp j| ≤ ‖z‖ := by
      simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le z j
    exact abs_lt.mp (hcoord.trans_lt (hz₁.trans (by linarith [Real.pi_gt_three])))
  have hcore : Metric.ball (0 : E4) r ⊆ Ball :=
    Metric.ball_subset_closedBall.trans hball
  refine ⟨r, hr, hr₈, hball, hbox, hsmooth.mono hcore, ?_⟩
  intro z hz
  have hz' : z ∈ ClosedBall := Metric.ball_subset_closedBall (hball hz)
  exact ⟨hpos z hz', fun j k => (hsubset hz j k).le⟩

-- Read both the geometry and the compact representatives from the very
-- same witnesses.  In particular the physical-volume equality supplied by
-- the gauge is not silently treated as equality for Lebesgue measure.
set_option maxHeartbeats 6000000 in
private theorem recover_selected_window :
  ∀ [Fact (1 ≤ (2 : ℝ≥0∞))] [Fact (1 ≤ (4 : ℝ≥0∞))]
    (m : ℕ) (basisColor : OrthonormalBasis (Fin m) ℝ V)
    (X : Submodule ℝ (Jet 2)) (tr : BoundaryTrace 2 X) (δ C₀ E Q C₃ C₆ C_sec : ℝ)
    (ν ell : ℕ) (sgn₀ : ℝ) (c : E4) (K U : Set E4) (g : MetricField)
    (A : ℕ → Fin 4 → E4 → V) (J : ℕ → Fin 4 → Fin 4 → E4 → V)
    (L : E4 ≃L[ℝ] E4) (t : ℝ) (α : E4 ≃ₜ E4) (ρ : ℝ)
    (vs : ℕ → GaugeSecondJet) (Us : ℕ → E4 → SU2) (as_ : ℕ → Fin 4 → X),
    let P : Matrix (Fin 4) (Fin 4) ℝ := fun a i => (L (S4StereographicMetric.basis i)).ofLp a
    let h := fun z => Pᵀ * (g (α z) * P)
    SameSelectedPhysicalGauge m basisColor X tr δ C₀ E Q C₃ C₆ C_sec ν ell sgn₀ c K U g A J L t α ρ vs Us as_ →
    h 0 = 1 ∧ ContDiffOn ℝ ∞ h Ball ∧
    (∀ z ∈ ClosedBall, (h z).PosDef) ∧
    let K₀ := Metric.closedBall (0 : E4) (1/8 : ℝ)
    ∃ (s : ℕ → ℕ) (W : ℕ → Fin 4 → (↥K₀ →ᵇ V)) (w : Fin 4 → (↥K₀ →ᵇ V)),
      StrictMono s ∧
      (∀ n i, ∀ᵐ z ∂(volume : Measure E4).restrict K₀, ∀ hz : z ∈ K₀,
        W n i ⟨z,hz⟩ = (as_ (s n) i).val.1 z) ∧
      ∀ i, Tendsto (fun n => W n i) atTop (𝓝 (w i)) := by
  intro _ _ m basisColor X tr δ C₀ E Q C₃ C₆ C_sec ν ell sgn₀ c K U g A J
    L t α ρ vs Us as_ P h hselected
  unfold SameSelectedPhysicalGauge at hselected
  let x₀ := L.symm c
  let g₀ := fun x : E4 => Pᵀ * (g (L x) * P)
  let ψ := fun z : E4 => x₀ + t • z
  have hnormalized : g₀ x₀ = 1 := hselected.2.2.2.1
  have bounds := hselected.2.2.2.2.2.2.2.2.2
  refine Exists.elim bounds (fun _M estimate => ?_)
  have densities := estimate.2.2
  refine Exists.elim densities (fun _e energy => ?_)
  have hα : ⇑α = fun z => L (ψ z) := energy.2.1
  have hpull (z : E4) : h z = g₀ (ψ z) := by
    have hx : α z = L (ψ z) := congrFun hα z
    change Pᵀ * (g (α z) * P) = Pᵀ * (g (L (ψ z)) * P)
    rw [hx]
  have hcenter : h 0 = 1 := by
    have hψ : ψ 0 = x₀ := by simp only [ψ, smul_zero, add_zero]
    exact (hpull 0).trans ((congrArg g₀ hψ).trans hnormalized)

  have stage := energy.2.2.2.2.2.2.2
  have geometry := stage.2.2.2.2
  refine Exists.elim geometry (fun g' restG => ?_)
  refine Exists.elim restG (fun _G restD => ?_)
  refine Exists.elim restD (fun _d restN => ?_)
  refine Exists.elim restN (fun _N localData => ?_)
  have hsmooth : ∀ i j, ContDiff ℝ ∞ (fun z => g' z i j) := localData.1
  have hext := localData.2.1
  have hagree (z : E4) (hz : z ∈ ClosedBall) : h z = g' z := by
    have heq : g' z = g₀ (ψ z) := (hext z hz).2.1
    exact (hpull z).trans heq.symm
  have hpos (z : E4) (hz : z ∈ ClosedBall) : (g' z).PosDef :=
    (hext z hz).1
  have hmetric :=
    smooth_metric_from_the_same_extension h g' hsmooth hagree hpos
  refine ⟨hcenter, hmetric.1, hmetric.2, ?_⟩
  intro K₀

  have families := localData.2.2.2.2.2
  refine Exists.elim families (fun _Axs restF => ?_)
  refine Exists.elim restF (fun _Fs restFour => ?_)
  refine Exists.elim restFour (fun _as₄ rowsAndTransfer => ?_)
  have hK : IsCompact K₀ ∧ K₀ ⊆ innerBall :=
    compact_interior_core (1 / 8) (by norm_num)
  have transfers := rowsAndTransfer.2 K₀ hK.1 hK.2
  refine Exists.elim transfers (fun H fields => ?_)
  refine Exists.elim fields.2 (fun colors restS => ?_)
  refine Exists.elim restS (fun s restL => ?_)
  refine Exists.elim restL (fun l restW => ?_)
  refine Exists.elim restW (fun W restLimit => ?_)
  refine Exists.elim restLimit (fun w properties => ?_)

  -- Match the scalar colors for each n first, then select the indices.
  -- The compact limit stored in the transfer is used without modification.
  let field := fun n i (z : E4) => (as_ n i).val.1 z
  have htransfer : SameHolderTransfer H
      (fun n p j z => colorRead basisColor p (field n j z)) colors s l :=
    properties.1
  have hreads := lebesgue_color_reconstruction basisColor field H
    colors s l W htransfer properties.2.1
  have hlimit : ∀ i, Tendsto (fun n => W (s n) i) atTop (𝓝 (w i)) :=
    properties.2.2.2.2
  exact ⟨s, fun n => W (s n), w, htransfer.1, fun n i => hreads (s n) i, hlimit⟩

-- The caller can impose a further tolerance independently of the
-- elliptic threshold. The subsequence and window are returned even when
-- there is no assumption on the positive projection.

set_option maxHeartbeats 9000000 in
theorem one_selected_coulomb_subsequence_gains_every_strong_order_with_zero_projection :
  ∀ (b : OrthonormalBasis (Fin 3) ℝ V), ∃ θ : ℝ, 0 < θ ∧ θ < 1/16 ∧
    ∀ [Fact (1 ≤ (2 : ℝ≥0∞))] [Fact (1 ≤ (4 : ℝ≥0∞))]
    (m : ℕ) (basisColor : OrthonormalBasis (Fin m) ℝ V)
    (X : Submodule ℝ (Jet 2)) (tr : BoundaryTrace 2 X) (δ C₀ E Q C₃ C₆ C_sec : ℝ)
    (ν ell : ℕ) (sgn₀ : ℝ) (c : E4) (K U : Set E4) (g : MetricField)
    (A : ℕ → Fin 4 → E4 → V) (J : ℕ → Fin 4 → Fin 4 → E4 → V)
    (L : E4 ≃L[ℝ] E4) (t : ℝ) (α : E4 ≃ₜ E4) (ρ : ℝ)
    (vs : ℕ → GaugeSecondJet) (Us : ℕ → E4 → SU2) (as_ : ℕ → Fin 4 → X),
    let P : Matrix (Fin 4) (Fin 4) ℝ := fun a i => (L (S4StereographicMetric.basis i)).ofLp a
    let h := fun z => Pᵀ * (g (α z) * P)
    let VA := fun n (z : E4) (i : Fin 4) => ∑ k : Fin 4, P k i • A n k (α z)
    let VJ := fun n (z : E4) (i j : Fin 4) =>
      ∑ k : Fin 4, ∑ l : Fin 4, (P k i * P l j) • J n k l (α z)
    let ξ := fun n z p => t ^ 2 • positiveProjectedPair (h z)
      (nativePairRead (curvatureRow (VA n z) (VJ n z))) p
    let enc := fun F : Fin 4 → V => (WithLp.toLp 2
      (fun p : Fin 3 × Fin 4 => colorRead b p.1 (F p.2)) : C)
    let a := fun n z => enc (fun i => (as_ n i).val.1 z)
    let da := fun n j z => enc (fun i => (as_ n i).val.2 j z)
    actualTraceGraph X tr →
    SameSelectedPhysicalGauge m basisColor X tr δ C₀ E Q C₃ C₆ C_sec ν ell sgn₀ c K U g A J L t α ρ vs Us as_ →
    ∀ θ' : ℝ, 0 < θ' →
    let K₀ := Metric.closedBall (0 : E4) (1/8 : ℝ)
    ∃ (s : ℕ → ℕ) (W : ℕ → Fin 4 → (↥K₀ →ᵇ V)) (w : Fin 4 → (↥K₀ →ᵇ V)) (r : ℝ),
      StrictMono s ∧
      (∀ n i, ∀ᵐ z ∂(volume : Measure E4).restrict K₀, ∀ hz : z ∈ K₀,
        W n i ⟨z,hz⟩ = (as_ (s n) i).val.1 z) ∧
      (∀ i, Tendsto (fun n => W n i) atTop (𝓝 (w i))) ∧
      0 < r ∧ r < 1 / 8 ∧
      Metric.closedBall (0 : E4) r ⊆ Ball ∧
      Metric.closedBall (0 : E4) r ⊆
        {z : E4 | ∀ j : Fin 4, z.ofLp j ∈ Ioo (-Real.pi) Real.pi} ∧
      ContDiffOn ℝ ∞ h (Metric.ball 0 r) ∧
      (∀ z ∈ Metric.closedBall (0 : E4) r, (h z).PosDef ∧
        ∀ j k : Fin 4, |(1 : Matrix (Fin 4) (Fin 4) ℝ) j k - (h z)⁻¹ j k| ≤ θ') ∧
      (∀ z ∈ Metric.closedBall (0 : E4) r,
        ∀ j k : Fin 4, |(1 : Matrix (Fin 4) (Fin 4) ℝ) j k - (h z)⁻¹ j k| ≤ θ) ∧
      ((∀ n, ∀ᵐ z ∂(volume : Measure E4).restrict Ball, ∀ p, ξ n z p = 0) →
      ∀ k : ℕ,
      let D := Metric.ball (0 : E4) (r / 4)
      let muD := (volume : Measure E4).restrict D
      ∃ (v : ℕ → Slots D) (q : Slots D),
        (∀ n, OrderedWeakJets D (k+1) (v n) ∧
          ((fun z => v n [] z) =ᵐ[muD] a (s n)) ∧
          (∀ j, (fun z => v n [j] z) =ᵐ[muD] da (s n) j)) ∧
        OrderedWeakJets D (k+1) q ∧
        (∀ᵐ z ∂muD, ∀ hz : z ∈ K₀, q [] z = enc (fun i => w i ⟨z,hz⟩)) ∧
        (∀ l : List (Fin 4), l.length ≤ k+1 →
          CauchySeq (fun n => v n l) ∧ Tendsto (fun n => v n l) atTop (𝓝 (q l))) ∧
        ∃ B : ℝ, 0 ≤ B ∧ ∀ l : List (Fin 4), l.length ≤ k+1 →
          ‖q l‖ ≤ B ∧ ∀ n, ‖v n l‖ ≤ B) := by
  intro b
  obtain ⟨θ, hθ, hsmall, hgain⟩ :=
    vanishing_projected_pairs_give_all_strong_orders_on_the_actual_core b
  refine ⟨θ, hθ, hsmall, ?_⟩
  intro _ _ m basisColor X tr δ C₀ E Q C₃ C₆ C_sec ν ell sgn₀ c K U g A J
    L t α ρ vs Us as_ P h VA VJ ξ enc a da htr hselected θ' hθ' K₀
  obtain ⟨hzero, hsmooth, hpos, s, W, w, hs, hW, hw⟩ :=
    recover_selected_window m basisColor X tr δ C₀ E Q C₃ C₆ C_sec
      ν ell sgn₀ c K U g A J L t α ρ vs Us as_ hselected
  have hmin : 0 < min θ θ' := lt_min hθ hθ'
  obtain ⟨r, hr, hr₈, hball, hbox, hsmoothCore, hinv⟩ :=
    compact_normalized_window h hzero hsmooth hpos (min θ θ') hmin

  -- Both tolerances hold on the same closed ball.  The first data can
  -- therefore also be consumed separately from the positive-sign system.
  have hcaller : ∀ z ∈ Metric.closedBall (0 : E4) r, (h z).PosDef ∧
      ∀ j k : Fin 4, |(1 : Matrix (Fin 4) (Fin 4) ℝ) j k - (h z)⁻¹ j k| ≤ θ' := by
    intro z hz
    obtain ⟨hzpos, hzbound⟩ := hinv z hz
    exact ⟨hzpos, fun j k => (hzbound j k).trans (min_le_right _ _)⟩
  have hparent : ∀ z ∈ Metric.closedBall (0 : E4) r,
      ∀ j k : Fin 4, |(1 : Matrix (Fin 4) (Fin 4) ℝ) j k - (h z)⁻¹ j k| ≤ θ := by
    intro z hz j k
    exact ((hinv z hz).2 j k).trans (min_le_left _ _)
  refine ⟨s, W, w, r, hs, hW, hw, hr, hr₈, hball, hbox,
    hsmoothCore, hcaller, hparent, ?_⟩

  -- Only now is the forcing hypothesis used.  The index s, the radius
  -- and the two compact representatives precede every derivative order.
  intro hvanish k
  have hcore : Metric.ball (0 : E4) r ⊆ Ball :=
    Metric.ball_subset_closedBall.trans hball
  have hrestricted : ∀ n,
      ∀ᵐ z ∂(volume : Measure E4).restrict (Metric.ball 0 r),
        ∀ p, ξ (s n) z p = 0 := by
    intro n
    exact ae_restrict_of_ae_restrict_of_subset hcore (hvanish (s n))
  have hgram : ∀ z ∈ Metric.closedBall (0 : E4) r, (h z).PosDef ∧
      ∀ j k : Fin 4, |(1 : Matrix (Fin 4) (Fin 4) ℝ) j k - (h z)⁻¹ j k| ≤ θ :=
    fun z hz => ⟨(hcaller z hz).1, hparent z hz⟩
  have hhalf : 0 < r / 2 := half_pos hr
  have hinside : Metric.closedBall (0 : E4) (r / 2) ⊆ Metric.ball 0 r :=
    Metric.closedBall_subset_ball (half_lt_self hr)
  have hquarter : 0 < r / 4 := by linarith
  have hgap : r / 4 < r / 2 := by linarith
  exact hgain m basisColor X tr δ C₀ E Q C₃ C₆ C_sec ν ell sgn₀ c K U g A J
    L t α ρ vs Us as_ htr hselected r hr hr₈ hball hbox hsmoothCore hgram
    s W w hW hw hrestricted 0 (r / 2) hhalf hinside k (r / 4) hquarter hgap

private theorem checkedExpected :
  ∀ (b : OrthonormalBasis (Fin 3) ℝ V), ∃ θ : ℝ, 0 < θ ∧ θ < 1/16 ∧
    ∀ [Fact (1 ≤ (2 : ℝ≥0∞))] [Fact (1 ≤ (4 : ℝ≥0∞))]
    (m : ℕ) (basisColor : OrthonormalBasis (Fin m) ℝ V)
    (X : Submodule ℝ (Jet 2)) (tr : BoundaryTrace 2 X) (δ C₀ E Q C₃ C₆ C_sec : ℝ)
    (ν ell : ℕ) (sgn₀ : ℝ) (c : E4) (K U : Set E4) (g : MetricField)
    (A : ℕ → Fin 4 → E4 → V) (J : ℕ → Fin 4 → Fin 4 → E4 → V)
    (L : E4 ≃L[ℝ] E4) (t : ℝ) (α : E4 ≃ₜ E4) (ρ : ℝ)
    (vs : ℕ → GaugeSecondJet) (Us : ℕ → E4 → SU2) (as_ : ℕ → Fin 4 → X),
    let P : Matrix (Fin 4) (Fin 4) ℝ := fun a i => (L (S4StereographicMetric.basis i)).ofLp a
    let h := fun z => Pᵀ * (g (α z) * P)
    let VA := fun n (z : E4) (i : Fin 4) => ∑ k : Fin 4, P k i • A n k (α z)
    let VJ := fun n (z : E4) (i j : Fin 4) =>
      ∑ k : Fin 4, ∑ l : Fin 4, (P k i * P l j) • J n k l (α z)
    let ξ := fun n z p => t ^ 2 • positiveProjectedPair (h z)
      (nativePairRead (curvatureRow (VA n z) (VJ n z))) p
    let enc := fun F : Fin 4 → V => (WithLp.toLp 2
      (fun p : Fin 3 × Fin 4 => colorRead b p.1 (F p.2)) : C)
    let a := fun n z => enc (fun i => (as_ n i).val.1 z)
    let da := fun n j z => enc (fun i => (as_ n i).val.2 j z)
    actualTraceGraph X tr →
    SameSelectedPhysicalGauge m basisColor X tr δ C₀ E Q C₃ C₆ C_sec ν ell sgn₀ c K U g A J L t α ρ vs Us as_ →
    ∀ θ' : ℝ, 0 < θ' →
    let K₀ := Metric.closedBall (0 : E4) (1/8 : ℝ)
    ∃ (s : ℕ → ℕ) (W : ℕ → Fin 4 → (↥K₀ →ᵇ V)) (w : Fin 4 → (↥K₀ →ᵇ V)) (r : ℝ),
      StrictMono s ∧
      (∀ n i, ∀ᵐ z ∂(volume : Measure E4).restrict K₀, ∀ hz : z ∈ K₀,
        W n i ⟨z,hz⟩ = (as_ (s n) i).val.1 z) ∧
      (∀ i, Tendsto (fun n => W n i) atTop (𝓝 (w i))) ∧
      0 < r ∧ r < 1 / 8 ∧
      Metric.closedBall (0 : E4) r ⊆ Ball ∧
      Metric.closedBall (0 : E4) r ⊆
        {z : E4 | ∀ j : Fin 4, z.ofLp j ∈ Ioo (-Real.pi) Real.pi} ∧
      ContDiffOn ℝ ∞ h (Metric.ball 0 r) ∧
      (∀ z ∈ Metric.closedBall (0 : E4) r, (h z).PosDef ∧
        ∀ j k : Fin 4, |(1 : Matrix (Fin 4) (Fin 4) ℝ) j k - (h z)⁻¹ j k| ≤ θ') ∧
      (∀ z ∈ Metric.closedBall (0 : E4) r,
        ∀ j k : Fin 4, |(1 : Matrix (Fin 4) (Fin 4) ℝ) j k - (h z)⁻¹ j k| ≤ θ) ∧
      ((∀ n, ∀ᵐ z ∂(volume : Measure E4).restrict Ball, ∀ p, ξ n z p = 0) →
      ∀ k : ℕ,
      let D := Metric.ball (0 : E4) (r / 4)
      let muD := (volume : Measure E4).restrict D
      ∃ (v : ℕ → Slots D) (q : Slots D),
        (∀ n, OrderedWeakJets D (k+1) (v n) ∧
          ((fun z => v n [] z) =ᵐ[muD] a (s n)) ∧
          (∀ j, (fun z => v n [j] z) =ᵐ[muD] da (s n) j)) ∧
        OrderedWeakJets D (k+1) q ∧
        (∀ᵐ z ∂muD, ∀ hz : z ∈ K₀, q [] z = enc (fun i => w i ⟨z,hz⟩)) ∧
        (∀ l : List (Fin 4), l.length ≤ k+1 →
          CauchySeq (fun n => v n l) ∧ Tendsto (fun n => v n l) atTop (𝓝 (q l))) ∧
        ∃ B : ℝ, 0 ≤ B ∧ ∀ l : List (Fin 4), l.length ≤ k+1 →
          ‖q l‖ ≤ B ∧ ∀ n, ‖v n l‖ ≤ B) := one_selected_coulomb_subsequence_gains_every_strong_order_with_zero_projection

end KnotHolonomy.ProofExecution20261113.OriginalOneSelectedCoulombSubsequenceGainsEveryStrongOrderWithZeroProjection
