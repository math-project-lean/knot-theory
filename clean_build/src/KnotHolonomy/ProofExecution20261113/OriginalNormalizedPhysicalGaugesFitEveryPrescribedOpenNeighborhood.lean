import KnotHolonomy.ProofExecution20261113.OriginalOrdinaryAndCenteredCoverGaugesReadOneActualPhysicalSequence
import KnotHolonomy.ProofExecution20261113.OriginalNormalizedOverlapKeepsTheActualPhysicalUnitaryAndReferenceDifference

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Set Filter MeasureTheory Matrix
open scoped _root_.Topology ENNReal ContDiff BigOperators InnerProductSpace Matrix Matrix.Norms.Elementwise
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.Analysis.SU2BoundaryPlane (SU2)
open KnotHolonomy.Analysis.SU2AngularConnection (Matrix2)
open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (E4 V Ball ClosedBall Sphere μ σ MetricField)
open OriginalUnitBallP3FirstJetsDescendToTheirActualP2Trace (Jet actualTraceGraph)
open OriginalBallMetricChoicesShareTheirActualFirstRows (physicalCoefficientRows)
open OriginalBallMetricsShareTheSameNormalGraphsAndCriticalValues (BoundaryTrace traceNormal metricDelta)
open OriginalDeckConnectionHasItsActualSmallEnergyCoulombGauge (integerDeck integerRotationEntry integerLift)
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (curvatureRow actualAd matrixRead)
open OriginalH1GaugeHasItsActualWeakSecondJet (GaugeSecondJet weakMatrixSecond)
open OriginalCoulombGaugeHasItsActualFourCoordinateRows (PairValues nativePairRead positiveProjectedPair)
open OriginalDilationCurvatureHasItsActualCriticalSlots (Curvature)
open OriginalPhysicalCoulombHasItsSameLocalW16 (physicalVolume)
open OriginalWeakCurvatureKeepsItsActualWeightedEnergy (actualWeakBallCurvatureEnergy)
open OriginalDeckCoulombGaugeGivesItsActualPhysicalW16 (SamePhysicalLocalW16)
open OriginalAffineWeakConnectionEntersItsActualCoulombGraph (OriginalNativeAffineWeakRows)
open OriginalProtectedAffineMassIsItsActualWeakCurvatureEnergy (protectedCurvatureDensity)

open OriginalMovedRescalingCombinesItsActualMetricAndForcing (nativeChristoffel)

open KnotHolonomy.ProofExecution20261113.OriginalGoodBallCoulombHasItsSameHolderFields
open OriginalCoulombGraphKeepsItsActualPhysicalColorJets (fieldColor derivativeColor)
open OriginalPhysicalCoulombHasItsSameLocalW16 (lebesgueWeakJet)
open OriginalCoulombGaugeSuppliesItsActualLocalW16 (Graph6)
open OriginalNativeCurvatureObservationsFeedTheirActualInnerPlateau (nativeObservedEnergyDensity)
set_option maxRecDepth 18000
set_option synthInstance.maxHeartbeats 1400000
set_option maxHeartbeats 36000000
open OriginalOrdinaryAndCenteredCoverGaugesReadOneActualPhysicalSequence
set_option backward.isDefEq.respectTransparency false

def KnotHolonomy.ProofExecution20261113.OriginalNormalizedPhysicalGaugesFitEveryPrescribedOpenNeighborhood.SameArbitrarilySmallPhysicalWindows
    [Fact (1 ≤ (2 : ℝ≥0∞))] [Fact (1 ≤ (4 : ℝ≥0∞))]
    (m : ℕ) (basisColor : OrthonormalBasis (Fin m) ℝ V)
    (X : Submodule ℝ (Jet 2)) (tr : BoundaryTrace 2 X) (δ C E Q C₃ C₆ C_sec : ℝ)
    (ν ell : ℕ) (sgn₀ : ℝ) (c : E4) (K U : Set E4) (g : MetricField)
    (A : ℕ → Fin 4 → E4 → V) (J : ℕ → Fin 4 → Fin 4 → E4 → V) : Prop :=
    let raw := fun n => nativeObservedEnergyDensity g (A n) (J n)
    let hctr := fun (k : ℤ) (x : E4) => c + integerDeck ν k (x - c)
    ∃ L : E4 ≃L[ℝ] E4,
    let P : Matrix (Fin 4) (Fin 4) ℝ := fun a i => (L (S4StereographicMetric.basis i)).ofLp a
    let x₀ := L.symm c
    let g₀ := fun x : E4 => Pᵀ * (g (L x) * P)
    let A₀ := fun (j : ℕ) (i : Fin 4) (x : E4) => ∑ a : Fin 4, P a i • A j a (L x)
    let J₀ := fun (j : ℕ) (i l : Fin 4) (x : E4) =>
      ∑ a : Fin 4, ∑ b : Fin 4, (P a i * P b l) • J j a b (L x)
    let centered := fun (k : ℤ) (x : E4) => x₀ + integerDeck ν k (x - x₀)
    let F₀ := fun j x => curvatureRow (fun i => A₀ j i x) (fun i l => J₀ j i l x)
    let d₀ := fun x : E4 => Real.sqrt ((g₀ x).det)
    0 < sgn₀ * P.det ∧ P.det = LinearMap.det L.toLinearEquiv.toLinearMap ∧
    (∀ (k : ℤ) x, L (centered k x) = hctr k (L x)) ∧
    g₀ x₀ = 1 ∧ Measurable g₀ ∧
    (∀ i l, ContinuousOn (fun x => g₀ x i l) (L ⁻¹' K)) ∧
    (∀ i j : Fin 4, ContDiffOn ℝ ∞ (fun x => g₀ x i j) (L ⁻¹' U)) ∧
    (∀ x ∈ L ⁻¹' K, (g₀ x).PosDef) ∧
    ((∀ (k : ℤ) x, x ∈ L ⁻¹' U → centered k x ∈ L ⁻¹' U → ∀ i j : Fin 4,
        g₀ (centered k x) i j = ∑ p : Fin 4, ∑ q : Fin 4,
          integerRotationEntry ν k i p * g₀ x p q * integerRotationEntry ν k j q) ∧
      (∀ j (k : ℤ) i, A₀ j i =ᵐ[((volume : Measure E4).restrict (L ⁻¹' U))] fun x =>
        ∑ l : Fin 4, integerRotationEntry ν k l i •
          actualAd (integerLift ν ell k)⁻¹ (A₀ j l (centered k x)))) ∧
    ∃ M : ℝ, 0 ≤ M ∧
    (∀ j p, MemLp (fun x => positiveProjectedPair (g₀ x) (nativePairRead (F₀ j x)) p)
        ⊤ (physicalVolume (L ⁻¹' U) d₀) ∧
        eLpNorm (fun x => positiveProjectedPair (g₀ x) (nativePairRead (F₀ j x)) p)
          ⊤ (physicalVolume (L ⁻¹' U) d₀) ≤ ENNReal.ofReal M) ∧
      let ξ₀ := fun j x => positiveProjectedPair (g₀ x) (nativePairRead (F₀ j x))
      ∃ e : ℕ → E4 → ℝ,
      (∀ j, Integrable (e j) (volume : Measure E4) ∧
        e j =ᵐ[(volume : Measure E4).restrict (L ⁻¹' U)] fun x =>
          protectedCurvatureDensity (d₀ x) g₀ x (F₀ j x)) ∧
      ∀ (W : Set E4), IsOpen W → c ∈ W → ∀ ε : ℝ, 0 < ε →
      ∃ t : ℝ, t < ε ∧
        (∃ α : E4 ≃ₜ E4, (⇑α = fun x => L (x₀ + t • x)) ∧
          ContDiff ℝ ∞ α ∧ ContDiff ℝ ∞ α.symm ∧ α 0 = c ∧ α '' ClosedBall ⊆ W ∧
          ∃ ρ : ℝ, 0 < ρ ∧ Metric.closedBall c ρ ⊆ α '' Metric.ball 0 (1 / 8 : ℝ)) ∧
        let ψ := fun x : E4 => x₀ + t • x
        (∀ j (Q : Set E4), MeasurableSet Q → Q ⊆ ClosedBall →
          (∫ x in Q, t^4 * e j (ψ x)) = ∫ y in (L ∘ ψ) '' Q, raw j y) ∧
        0 < t ∧ t ≤ 1 ∧ ψ '' ClosedBall ⊆ L ⁻¹' U ∧
        ∃ (g G : MetricField) (d : E4 → ℝ) (normal : Sphere → Fin 4 → ℝ),
          (∀ i j, ContDiff ℝ ∞ (fun x => g x i j)) ∧
          (∀ x ∈ ClosedBall, (g x).PosDef ∧ g x = g₀ (ψ x) ∧ (1 / 2 : ℝ) ≤ d x ∧ d x ≤ 2) ∧
          physicalCoefficientRows g d G normal ∧
          (∀ k x, ψ (integerDeck ν k x) = centered k (ψ x)) ∧
          (∀ (k : ℤ) x, x ∈ ClosedBall → ∀ i j : Fin 4,
            G (integerDeck ν k x) i j = ∑ p : Fin 4, ∑ q : Fin 4,
              integerRotationEntry ν k i p * G x p q * integerRotationEntry ν k j q) ∧
          ∃ (Axs : ℕ → Fin 4 → X) (Fs : ℕ → Curvature 2) (vs : ℕ → GaugeSecondJet)
            (Us : ℕ → E4 → SU2) (as_ : ℕ → Fin 4 → X) (as₄ : ℕ → Fin 4 → Lp V 4 μ),
          (∀ j : ℕ,
            let Ain := Axs j
            let F := Fs j
            let v := vs j
            let U := Us j
            let a := as_ j
            let a₄ := as₄ j
            let eStage := fun x : E4 => t ^ 4 * e j (ψ x)
            let ξ := fun (x : E4) (p : Fin 6) => t ^ 2 • ξ₀ j (ψ x) p
          (∀ i, (fun x : E4 => (Ain i).val.1 x) =ᵐ[μ] fun x => t • A₀ j i (ψ x)) ∧
          (∀ k i, (fun x : E4 => (Ain i).val.2 k x) =ᵐ[μ] fun x => t ^ 2 • J₀ j k i (ψ x)) ∧
          (∀ i l, (fun x : E4 => F i l x) =ᵐ[μ] fun x => t ^ 2 • F₀ j (ψ x) i l) ∧
          actualWeakBallCurvatureEnergy g d F = ENNReal.ofReal (∫ x in Ball, eStage x) ∧
          weakMatrixSecond v ∧ Measurable U ∧
          ((fun x : E4 => v.1 x) =ᵐ[μ] fun x => (U x : Matrix2)) ∧
          (∀ k : ℤ, (fun x : E4 => U (integerDeck ν k x)) =ᵐ[μ]
            fun x => integerLift ν ell k * U x * (integerLift ν ell k)⁻¹) ∧
          (∀ᵐ x ∂μ, ∀ i, v.2.1 i x =
            (U x : Matrix2) * matrixRead ((Ain i).val.1 x) -
              matrixRead ((a i).val.1 x) * (U x : Matrix2)) ∧
          traceNormal tr normal a =ᵐ[σ] (0 : Sphere → V) ∧
          metricDelta d G (fun i => (a i).val) =ᵐ[μ] (0 : E4 → V) ∧
          (∀ i, (fun x : E4 => a₄ i x) =ᵐ[μ] fun x => (a i).val.1 x) ∧
          ‖a₄‖ < δ ∧
          ‖(fun i => (a i).val)‖ + ‖a₄‖ ≤ C * Real.sqrt (actualWeakBallCurvatureEnergy g d F).toReal ∧
          (∀ᵐ x ∂μ, ∀ i j,
            curvatureRow (fun k => (a k).val.1 x) (fun k l => (a l).val.2 k x) i j =
              actualAd (U x) (F i j x)) ∧
          (∀ p, MemLp (fun x => ξ x p) ⊤ (physicalVolume Ball d) ∧
            eLpNorm (fun x => ξ x p) ⊤ (physicalVolume Ball d) ≤ ENNReal.ofReal (t ^ 2 * M)) ∧
          (∀ᵐ x ∂physicalVolume Ball d, ∀ p,
            ‖ξ x p‖ ≤ t ^ 2 * M ∧
              positiveProjectedPair (g x) (nativePairRead (fun i j => F i j x)) p = ξ x p) ∧
          (fun x => protectedCurvatureDensity (d x) g x
            (curvatureRow (fun k => (a k).val.1 x) (fun k l => (a l).val.2 k x))) =ᵐ[μ] eStage ∧
          SamePhysicalLocalW16 basisColor a a₄ d E 8 Q C₃ C₆ C_sec M) ∧
          ∀ K : Set E4, IsCompact K → K ⊆ innerBall →
          ∃ H : ℝ, 0 ≤ H ∧
      ∃ (w : ℕ → Fin m → Fin 4 → (BoundedContinuousFunction K ℝ)) (s : ℕ → ℕ) (l : Fin m → Fin 4 → (BoundedContinuousFunction K ℝ))
          (W : ℕ → Fin 4 → (BoundedContinuousFunction K V)) (A : Fin 4 → (BoundedContinuousFunction K V)),
        SameHolderTransfer (H) (fun n => fieldColor basisColor (as_ n)) w s l ∧
        (∀ n i x, W n i x = ∑ c : Fin m, w n c i x • basisColor c) ∧
        (∀ i x, A i x = ∑ c : Fin m, l c i x • basisColor c) ∧
        (∀ n i, ∀ᵐ x ∂physicalVolume K d, ∀ hx : x ∈ K, W n i ⟨x,hx⟩ = (as_ n i).val.1 x) ∧
        ∀ i, Tendsto (fun n => W (s n) i) atTop (nhds (A i))

namespace KnotHolonomy.ProofExecution20261113.OriginalNormalizedPhysicalGaugesFitEveryPrescribedOpenNeighborhood

open KnotHolonomy.ProofExecution20261113.OriginalNormalizedOverlapKeepsTheActualPhysicalUnitaryAndReferenceDifference
open private affine_coordinates from
  KnotHolonomy.ProofExecution20261113.OriginalNormalizedOverlapKeepsTheActualPhysicalUnitaryAndReferenceDifference

/-- The displacement bound is uniform on the *closed* unit ball.  In
particular its constant depends only on the already selected signed frame. -/
private theorem displacement_on_the_unit_ball
    (L : E4 ≃L[ℝ] E4)
    (c : E4)
    (t : ℝ)
    (ht : 0 < t)
    (x : E4)
    (hx : x ∈ ClosedBall) :
    dist (L (L.symm c + t • x)) c ≤
      t * ‖L.toContinuousLinearMap‖ := by
  have hx_dist : dist x (0 : E4) ≤ 1 :=
    Metric.mem_closedBall.mp hx
  have hx_norm : ‖x‖ ≤ 1 := by
    rw [dist_zero_right] at hx_dist
    exact hx_dist
  have hL_nonneg : 0 ≤ ‖L.toContinuousLinearMap‖ :=
    norm_nonneg _
  have hLx : ‖L x‖ ≤ ‖L.toContinuousLinearMap‖ := by
    calc
      ‖L x‖ ≤ ‖L.toContinuousLinearMap‖ * ‖x‖ :=
        L.toContinuousLinearMap.le_opNorm x
      _ ≤ ‖L.toContinuousLinearMap‖ * 1 :=
        mul_le_mul_of_nonneg_left hx_norm hL_nonneg
      _ = ‖L.toContinuousLinearMap‖ := mul_one _
  have hmap :
      L (L.symm c + t • x) = c + t • L x := by
    rw [map_add, map_smul, L.apply_symm_apply]
  calc
    dist (L (L.symm c + t • x)) c =
        ‖(c + t • L x) - c‖ := by
          rw [hmap, dist_eq_norm]
    _ = ‖t • L x‖ := by rw [add_sub_cancel_left]
    _ = t * ‖L x‖ := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht]
    _ ≤ t * ‖L.toContinuousLinearMap‖ :=
          mul_le_mul_of_nonneg_left hLx ht.le

/-- Work with the given scale sequence so that the eventual physical
identities can later be intersected at exactly the same index. -/
private theorem eventually_inside_the_physical_neighborhood
    (L : E4 ≃L[ℝ] E4)
    (c : E4)
    (W : Set E4)
    (hW : IsOpen W)
    (hc : c ∈ W)
    (r : ℕ → ℝ)
    (hr : Tendsto r atTop (𝓝 0))
    (hpos : ∀ n, 0 < r n) :
    ∀ᶠ n in atTop,
      (fun x : E4 => L (L.symm c + r n • x)) '' ClosedBall ⊆ W := by
  obtain ⟨R, hR, hball⟩ :=
    Metric.isOpen_iff.mp hW c hc
  let B : ℝ := ‖L.toContinuousLinearMap‖
  have hB : Tendsto (fun _ : ℕ => B) atTop (𝓝 B) :=
    tendsto_const_nhds
  have hprod :
      Tendsto (fun n => r n * B) atTop (𝓝 (0 * B)) :=
    hr.mul hB
  have hzero :
      Tendsto (fun n => r n * B) atTop (𝓝 0) := by
    rw [zero_mul] at hprod
    exact hprod
  have hsmall : ∀ᶠ n in atTop, r n * B < R :=
    hzero.eventually (gt_mem_nhds hR)
  refine hsmall.mono ?_
  intro n hn
  intro y hy
  obtain ⟨x, hx, rfl⟩ := hy
  apply hball
  apply Metric.mem_ball.mpr
  have hdist :
      dist (L (L.symm c + r n • x)) c ≤ r n * B :=
    displacement_on_the_unit_ball L c (r n) (hpos n) x hx
  exact lt_of_le_of_lt hdist hn

/-- A physical closed neighborhood can be taken strictly within the
image of the open inner ball, even for an anisotropic frame. -/
private theorem closed_neighborhood_in_the_open_core
    (α : E4 ≃ₜ E4)
    (c : E4)
    (hc : α 0 = c) :
    ∃ ρ : ℝ, 0 < ρ ∧
      Metric.closedBall c ρ ⊆ α '' Metric.ball 0 (1 / 8 : ℝ) := by
  let core : Set E4 := Metric.ball 0 (1 / 8 : ℝ)
  have hcore : IsOpen core :=
    Metric.isOpen_ball
  have hzero : (0 : E4) ∈ core := by
    have hrad : (0 : ℝ) < 1 / 8 := by norm_num
    exact Metric.mem_ball_self hrad
  have hphysical : IsOpen (α '' core) :=
    α.isOpen_image.mpr hcore
  have hcenter : c ∈ α '' core :=
    ⟨0, hzero, hc⟩
  have hneigh : α '' core ∈ 𝓝 c :=
    hphysical.mem_nhds hcenter
  obtain ⟨ρ, hρ, hsub⟩ :=
    Metric.nhds_basis_closedBall.mem_iff.mp hneigh
  exact ⟨ρ, hρ, hsub⟩

/-- The homeomorphism and its smooth inverse come from the overlap
coordinates, using precisely the positive scale of this window. -/
private theorem smooth_physical_window_at_the_chosen_scale
    (L : E4 ≃L[ℝ] E4)
    (c : E4)
    (W : Set E4)
    (t : ℝ)
    (ht : 0 < t)
    (hsub :
      (fun x : E4 => L (L.symm c + t • x)) '' ClosedBall ⊆ W) :
    ∃ α : E4 ≃ₜ E4,
      (⇑α = fun x => L (L.symm c + t • x)) ∧
      ContDiff ℝ ∞ α ∧
      ContDiff ℝ ∞ α.symm ∧
      α 0 = c ∧
      α '' ClosedBall ⊆ W ∧
      ∃ ρ : ℝ, 0 < ρ ∧
        Metric.closedBall c ρ ⊆ α '' Metric.ball 0 (1 / 8 : ℝ) := by
  obtain ⟨α, hα, hsmooth, hinverse⟩ :=
    affine_coordinates L c t ht
  have hzero : α 0 = c := by
    rw [hα]
    change L (L.symm c + t • (0 : E4)) = c
    rw [smul_zero, add_zero, L.apply_symm_apply]
  have himage : α '' ClosedBall ⊆ W := by
    rw [hα]
    exact hsub
  have hcore :=
    closed_neighborhood_in_the_open_core α c hzero
  exact ⟨α,
    hα,
    hsmooth,
    hinverse,
    hzero,
    himage,
    hcore⟩

/-- Keep the entire statement at index n opaque to the selection
argument. In particular, all sequence terms and compact restrictions
will have the same index, independently of their own quantifiers. -/
private theorem select_one_index_with_its_entire_window
    (L : E4 ≃L[ℝ] E4)
    (c : E4)
    (W : Set E4)
    (hW : IsOpen W)
    (hc : c ∈ W)
    (ε : ℝ)
    (hε : 0 < ε)
    (r : ℕ → ℝ)
    (hr : Tendsto r atTop (𝓝 0))
    (hpos : ∀ n, 0 < r n)
    {dataAt : ℕ → Prop}
    (hdata : ∀ᶠ n in atTop, dataAt n) :
    ∃ n : ℕ,
      r n < ε ∧
      (∃ α : E4 ≃ₜ E4,
        (⇑α = fun x => L (L.symm c + r n • x)) ∧
        ContDiff ℝ ∞ α ∧
        ContDiff ℝ ∞ α.symm ∧
        α 0 = c ∧
        α '' ClosedBall ⊆ W ∧
        ∃ ρ : ℝ, 0 < ρ ∧
          Metric.closedBall c ρ ⊆ α '' Metric.ball 0 (1 / 8 : ℝ)) ∧
      dataAt n := by
  have htol : ∀ᶠ n in atTop, r n < ε :=
    hr.eventually (gt_mem_nhds hε)
  have hfit :=
    eventually_inside_the_physical_neighborhood L c W hW hc r hr hpos
  have hcommon :
      ∀ᶠ n in atTop,
        r n < ε ∧
        (fun x : E4 => L (L.symm c + r n • x)) '' ClosedBall ⊆ W ∧
        dataAt n :=
    htol.and (hfit.and hdata)
  obtain ⟨n, hn, hinside, hactual⟩ := hcommon.exists
  have hchart :=
    smooth_physical_window_at_the_chosen_scale
      L c W (r n) (hpos n) hinside
  exact ⟨n, hn, hchart, hactual⟩

theorem the_same_signed_frame_supplies_actual_gauge_windows_of_arbitrarily_small_scale_with_an_open_core :
  ∀ [Fact (1 ≤ (2 : ℝ≥0∞))] [Fact (1 ≤ (4 : ℝ≥0∞))]
    (m : ℕ) (basisColor : OrthonormalBasis (Fin m) ℝ V)
    (X : Submodule ℝ (Jet 2)) (tr : BoundaryTrace 2 X) (δ C E Q C₃ C₆ C_sec : ℝ)
    (ν ell : ℕ) (sgn₀ : ℝ) (c : E4) (K U : Set E4) (g : MetricField)
    (A : ℕ → Fin 4 → E4 → V) (J : ℕ → Fin 4 → Fin 4 → E4 → V),
    SameNormalizedPhysicalWindows m basisColor X tr δ C E Q C₃ C₆ C_sec ν ell sgn₀ c K U g A J →
    SameArbitrarilySmallPhysicalWindows m basisColor X tr δ C E Q C₃ C₆ C_sec ν ell sgn₀ c K U g A J := by
  intro _ _ m basisColor X tr δ C E Q C₃ C₆ C_sec
    ν ell sgn₀ c K U g A J old
  unfold SameNormalizedPhysicalWindows at old
  unfold SameArbitrarilySmallPhysicalWindows
  refine Exists.elim old (fun L frame => ?_)
  have orientation := frame.1
  have determinant := frame.2.1
  have commute := frame.2.2.1
  have metric := frame.2.2.2
  have normalized := metric.1
  have measurable := metric.2.1
  have continuous := metric.2.2.1
  have smooth := metric.2.2.2.1
  have positive := metric.2.2.2.2.1
  have equivariance := metric.2.2.2.2.2.1
  have bounds := metric.2.2.2.2.2.2
  refine ⟨L, orientation, determinant, commute,
    normalized, measurable, continuous, smooth, positive,
    equivariance, ?_⟩
  refine Exists.elim bounds (fun M estimate => ?_)
  have nonnegative := estimate.1
  have projections := estimate.2.1
  have densities := estimate.2.2
  refine ⟨M, nonnegative, projections, ?_⟩
  refine Exists.elim densities (fun e energy => ?_)
  have physicalDensity := energy.1
  have windows := energy.2
  refine ⟨e, physicalDensity, ?_⟩
  intro W hW hc ε hε
  let r : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have hr : Tendsto r atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hpos : ∀ n, 0 < r n := by
    intro n
    have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
    have hdenom : 0 < (n : ℝ) + 1 :=
      add_pos_of_nonneg_of_pos hn one_pos
    exact one_div_pos.mpr hdenom
  have actual := windows r hr hpos
  have selected :=
    select_one_index_with_its_entire_window
      L c W hW hc ε hε r hr hpos actual
  refine Exists.elim selected (fun n chosen => ?_)
  have hsmall := chosen.1
  have hchart := chosen.2.1
  have hwindow := chosen.2.2
  have integral := hwindow.1
  have scale := hwindow.2
  have strictlyPositive := scale.1
  have unitBound := scale.2.1
  have chartDomain := scale.2.2.1
  have metricAndGauges := scale.2.2.2
  refine ⟨r n, hsmall, hchart, ?_⟩
  refine ⟨integral,
    strictlyPositive,
    unitBound,
    chartDomain,
    ?_⟩
  with_reducible_and_instances exact metricAndGauges

end KnotHolonomy.ProofExecution20261113.OriginalNormalizedPhysicalGaugesFitEveryPrescribedOpenNeighborhood
