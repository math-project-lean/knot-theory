import KnotHolonomy.ProofExecution20261113.OriginalTheProtectedReadOfOneChartRulesOutTheOriginalPhysicalEscape
import KnotHolonomy.ProofExecution20261113.OriginalTheSignedProjectionOnTheActualSlabCarriesBothWeakTestsAndBothScales
import KnotHolonomy.ProofExecution20261113.OriginalTheSlabSelectionCarriesItsOwnProtectedBoundsAlongEveryLateChart

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Set Filter Function MeasureTheory Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors
open KnotHolonomy.ProofExecution20261113
open OriginalASDRegularSourcePRO002RealizationNativeSubmodules
open scoped _root_.Topology ContDiff Manifold Bundle ENNReal NNReal BigOperators InnerProductSpace Classical
open OriginalAllTheActualClosedGaugeRepresentativesHaveTheSamePhysicalCompactJetBounds
set_option maxHeartbeats 1070000000
set_option maxRecDepth 159000
set_option synthInstance.maxHeartbeats 5000000
set_option synthInstance.maxSize 8100
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open OriginalTheActualSmoothOrbifoldCoreBoundsEachSlotOfTheSameClosedPhysicalConnection OriginalActedMatrixReadingsInTheTrueLiftGiveTheStrongUnscaledNativeOrderedGerms OriginalFiniteDimensionalGaugeReadingsKeepEveryStrongLocalWordUnderTheActualSmoothProducts
open KnotHolonomy.Analysis.SU2AngularConnection (Matrix2)
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (matrixRead)
open scoped Matrix Matrix.Norms.Elementwise
set_option maxHeartbeats 1310000000
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SingularAnalysis
open OriginalASDRegularSourcePRO002OrdinaryAnchoredHomRead
open OriginalASDDataToCoulombQuotient OriginalASDLinearizationToNativeFredholm
open KnotHolonomy.FullContracts20261013.ASDGeometry (pairFirst pairSecond)
open FourCoordinatePhysicalHodgeCoefficients (physicalHodgeCoefficient)
open OriginalCoulombGaugeHasItsActualFourCoordinateRows (Gram firstPairs)
local notation "E4" => OriginalCoulombSameFieldHasItsActualHigherWeakJets.E4
open OriginalUnitBallSecondWeakJetsHaveTheirActualSmoothCriticalCore (Ball)
open OriginalLocalWeakSixJetsHaveTheirActualSupportedApproximation (weakSixLocalDirection)
open OriginalASDEndHigherGraphAndPhysicalDecay (tailCutoff)
local notation "Quat" => Quaternion ℝ
open OriginalTheProtectedReadOfOneChartRulesOutTheOriginalPhysicalEscape
open OriginalTheSignedProjectionOnTheActualSlabCarriesBothWeakTestsAndBothScales
open OriginalTheSlabSelectionCarriesItsOwnProtectedBoundsAlongEveryLateChart

namespace KnotHolonomy.ProofExecution20261113.OriginalTheTwoActualVanishingSlabCostsAloneExcludeTheProtectedEscape

universe u

private theorem normalizeSlabCosts (D c : ℕ → ℝ)
    (h : Tendsto D atTop (𝓝 0))
    (hc : Tendsto (fun n => (c n)^2 * D n) atTop (𝓝 0)) :
    ∃ (H : ℝ) (D' : ℕ → ℝ), 0 < H ∧
      (∀ n, Real.sqrt (D' n) ≤ 1) ∧
      Tendsto (fun n => Real.sqrt (D' n)) atTop (𝓝 0) ∧
      Tendsto (fun n => |c n| * Real.sqrt (D' n)) atTop (𝓝 0) ∧
      (∀ n, H * Real.sqrt (D' n) = Real.sqrt (D n)) := by
  have hd : Tendsto (fun n => Real.sqrt (D n)) atTop (𝓝 0) := by
    simpa only [Real.sqrt_zero] using h.sqrt
  have hw : Tendsto (fun n => |c n| * Real.sqrt (D n)) atTop (𝓝 0) := by
    simpa only [Real.sqrt_zero, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs] using hc.sqrt
  obtain ⟨B, hB⟩ := hd.bddAbove_range
  let H := max 1 B
  have hH : 0 < H := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let D' := fun n => (Real.sqrt (D n) / H)^2
  have heq (n : ℕ) : Real.sqrt (D' n) = Real.sqrt (D n) / H :=
    Real.sqrt_sq (div_nonneg (Real.sqrt_nonneg _) hH.le)
  refine ⟨H, D', hH, ?_, ?_, ?_, ?_⟩
  · intro n
    rw [heq, div_le_one hH]
    exact le_trans (hB (Set.mem_range_self n)) (le_max_right _ _)
  · simp only [heq]
    simpa only [zero_div] using hd.div_const H
  · simp only [heq, ← mul_div_assoc]
    simpa only [zero_div] using hw.div_const H
  · intro n
    rw [heq, mul_div_cancel₀ _ hH.ne']

theorem the_two_actual_vanishing_slab_costs_alone_exclude_the_protected_escape :
  ∀ {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion
    letI := G.ambientT2
    letI := G.ambientCharts
    letI := G.ambientManifold
    let P := ASDGeometry.Complement G
    letI : MeasurableSpace P := borel _
    let E := S.bundle
    let J := S.adjoint
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    let μ := S.measure
    let g := S.metricData.metric
    let A₀ := S.reference.val.val
    let D₀ := S.nativeAdjoint
    let k := S.order - 1
    let I := P ⊕ Completion.Surface disk
    let C := fun s => (S.atlas.charts s).chart
    let base := fun i : I => Sum.elim (fun a : P => a.val) (Completion.surfaceMap disk) i
    let ctr := fun i : I => Sum.elim (fun a : P => extChartAt (𝓡 4) a a)
      (fun s => (C s).chart.symm (Completion.surfaceMap disk s)) i
    let valid := fun i : I => Sum.elim (fun a : P => (extChartAt (𝓡 4) a).target)
      (fun s => ASDGeometry.uniformizingSource G ν (C s)) i
    let X := Model 4
    let e := fun j : Fin 4 => EuclideanSpace.single j (1 : ℝ)
    let T := fun i : I => Sum.elim
      (fun (a : P) (H : ASDAdjoint.CovariantTensor E 1) (z : X) =>
        (continuousMultilinearCurryFin1 ℝ X ASDAdjoint.AdjointModel).symm
          (anchoredHomRead ASDAdjoint.AdjointModel a H z))
      (fun s (H : ASDAdjoint.CovariantTensor E 1) =>
        originalActualOffAxisCoverTensor E J (S.atlas.charts s) 1 H) i
    S.GeometryConditions → 0 < ν → S.order = 4 →
    ∀ (i : I) (L : X ≃L[ℝ] X) (t R : ℝ) (α : X ≃ₜ X),
      (∀ s, i = .inr s → ASDGeometry.normalProjection (ctr i) = 0) →
      Metric.closedBall (ctr i) R ⊆ valid i →
      0 < t → (∀ z, α z = L (L.symm (ctr i) + t • z)) →
      α '' Metric.closedBall (0 : X) 1 ⊆ Metric.ball (ctr i) R →
      (∀ a : P, i = .inl a →
        Metric.closedBall (ctr i) R ⊆ AdjointTensorChartReadout.chartDomain E J a) →
      ∀ (y' : ℕ → S.Configuration) (B' : ℕ → ASDAdjoint.CovariantTensor E 1)
        (τ : ℕ → ℕ) (x₀ : Completion.Ambient disk),
        StrictMono τ → base i = x₀ →
        (∀ n, ASDDomains.PhysicalRealization E J S.atlas g μ A₀ D₀ 1 k (fun _ => 1) (y' (τ n)) (B' (τ n))) →
        ∀ (ρQ : Quaternion ℝ →L[ℝ] Matrix2),
  ∀ (split : E4 ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin 2) × ℂ)),
    let normal := fun x : E4 => (WithLp.ofLp (split x)).2
    let Z := {x : E4 | normal x = 0}
    ∀ (U : Set E4), IsOpen U → (0 : E4) ∈ U → U ⊆ Ball →
      ∀ R₀ : ℝ, 0 < R₀ →
      Metric.closedBall (0 : E4) R₀ ⊆ {x : E4 | ∀ i : Fin 4, x.ofLp i ∈ Set.Ioo (-Real.pi) Real.pi} →
  ∀ (ε : ℝ), |ε| = 1 →
    ∀ (G₁ : E4 → Gram) (ρ : E4 → ℝ) (B : Fin 4 → E4 → Quaternion ℝ),
    ContDiffOn ℝ ∞ G₁ U → (∀ x ∈ U, (G₁ x).PosDef) →
    ContDiffOn ℝ ∞ ρ U → (∀ i, ContDiffOn ℝ ∞ (B i) U) →
    G₁ (0 : E4) = 1 → ρ (0 : E4) = 1 →
    let d := fun (i : Fin 4) (v : E4 → Quaternion ℝ)
      (x : E4) =>
        fderiv ℝ v x (EuclideanSpace.single i (1 : ℝ))
    let D := fun (C₁ E₁ : Fin 4 → E4 → Quaternion ℝ)
      (i : Fin 4) (v : E4 → Quaternion ℝ) x =>
        d i v x + E₁ i x * v x - v x * C₁ i x
    let curv := fun (z : Fin 4 → Fin 4 → E4 → Quaternion ℝ)
      (C₁ : Fin 4 → E4 → Quaternion ℝ)
      (x : E4) (i j : Fin 4) =>
        z i j x - z j i x + C₁ i x * C₁ j x - C₁ j x * C₁ i x
    (∀ x ∈ U, ∀ i j, curv (fun i j => d i (B j)) B x i j = 0) →
    ∀ (C₁ : Fin 4 → ℕ → E4 → Quaternion ℝ)
      (_b : OrthonormalBasis (Fin 4) ℝ (Quaternion ℝ))
      (_coord : (Fin 2 × Fin 2) ≃ Fin 4),
    (∀ j, StrongReadAt 3 (0 : E4) (C₁ j)) →
      ∀ (Y : ℕ → E4 → Quaternion ℝ)
        (A : ℕ → Fin 4 → E4 → Quaternion ℝ)
        (a : ℕ → Fin 4 → Fin 4 → E4 → Quaternion ℝ),
      let V := U \ Z
      let μV := volume.restrict V
      (∀ n, ContDiffOn ℝ 1 (Y n) U ∧ (∀ x ∈ U, ‖Y n x‖ = 1) ∧
          (∀ O : Set E4, IsOpen O → IsCompact (closure O) → closure O ⊆ V →
            ∀ i j, MemLp (a n i j) 2 (volume.restrict O) ∧
              weakSixLocalDirection O (A n j) (a n i j) i) ∧
          (∀ᵐ x ∂μV, ∀ k : Fin 3,
            curv (a n) (A n) x (pairFirst (firstPairs k)) (pairSecond (firstPairs k)) +
              ε • (∑ q : Fin 6, physicalHodgeCoefficient (G₁ x) (firstPairs k) q •
                curv (a n) (A n) x (pairFirst q) (pairSecond q)) = 0) ∧
          (∀ i, ContinuousOn (A n i) V) ∧
          (∀ i x, x ∈ V → d i (Y n) x + C₁ i n x * Y n x = Y n x * A n i x)) →
      (∀ x ∈ U, 0 < ρ x) →
      (∀ n i, ContinuousOn (C₁ i n) U) →
      (∀ n i z, z ∈ U → (B i z).re = 0 ∧ (C₁ i n z).re = 0) →
      ∀ W : Set E4, V ⊆ W → W ⊆ U → volume.restrict V = volume.restrict U →
    ∀ (Yend : Type) [MeasurableSpace Yend] (νY : Measure Yend)
      (a₀ b₀ : ℕ → ℝ) (j : ℕ → ℕ) (Cend : ℝ≥0∞)
      (π₀ : ℕ → E4 → ℝ × Yend) (frame : E4 → Quat ≃ₗᵢ[ℝ] Quat)
      (v : ℕ → ℝ × Yend → Quat × PiLp 2 (fun _ : Fin 4 => Quat))
      (c : ℕ → ℝ),
      let m₀ := fun n => ((volume : Measure ℝ).restrict (Icc (a₀ n) (b₀ n))).prod νY
      let Dend := fun n => ∫ p in {p : ℝ × Yend | |p.1 - (j n : ℝ)| ≤ 2}, ‖(v n p).2‖ ^ 2 ∂(m₀ n)
      let K := 16 * (2 : ℝ) * Cend.toReal ^ (1 / 2 : ℝ)
      let obs := fun n u => frame u ((v n (π₀ n u)).1)
      Tendsto Dend atTop (𝓝 0) →
      Tendsto (fun n => (c n)^2 * Dend n) atTop (𝓝 0) →
    ∀ ε₀ : ℝ, ε₀ = 1 ∨ ε₀ = -1 →
      let Z₁ := Lp Quat 2 μV
      let g₀ := fun (i j : Fin 4) (x : E4) => ρ x * (G₁ x)⁻¹ j i
      ∀ (w : ℕ → Z₁) (Rend : ℕ → Fin 4 → Z₁),
      (∀ n,
        (⇑(w n) =ᵐ[μV] obs n) ∧
        (∑ i, (eLpNorm (⇑(Rend n i)) 2 (volume.restrict U)).toReal) = (∑ i, ‖Rend n i‖) ∧
        (∑ i, ‖Rend n i‖) ≤ K * Real.sqrt (Dend n) ∧
        (∀ φ : E4 → Quat,
          ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ V →
          let u := fun i => D (A n) B i φ
          (∀ i, MemLp (u i) 2 μV) ∧
          (∀ i, (∫ x, ⟪Rend n i x, φ x⟫_ℝ ∂μV) +
            (∫ x, ⟪w n x, u i x⟫_ℝ ∂μV) = 0) ∧
          Integrable (fun z => ∑ i, ∑ j, g₀ i j z * ⟪Rend n i z, u j z⟫_ℝ) μV ∧
          (∫ x, ∑ i, ∑ j, g₀ i j x * ⟪Rend n i x, u j x⟫_ℝ ∂μV) = 0)) →
      let r' := fun (n : ℕ) (i : Fin 4) (z : E4) => ε₀ • Rend n i z
      ∀ (j₀ len : ℕ → ℕ),
      (∀ n, j₀ n ≤ j n → ∀ z ∈ U, Y n z = 1) →
      (∀ n, 0 < len n) →
      ((∀ n, j n < j₀ n) ∨ (∀ n, j₀ n ≤ j n ∧ j n < j₀ n + len n ∧ c n = (len n : ℝ))) → Tendsto len atTop atTop →
      ∀ s : E4 → ℝ, ContDiffOn ℝ ∞ s U →
      MapsTo s U (Ioo (5 / 2 : ℝ) (129 / 32)) →
      ∀ pert : Fin 4 → ℕ → E4 → Quaternion ℝ,
      ((∀ n, j₀ n ≤ j n ∧ j n < j₀ n + len n ∧ c n = (len n : ℝ)) →
        (∀ i, StrongReadAt 3 (0 : E4) (pert i)) ∧
        (∀ i, StrongReadAt 3 (0 : E4) (fun n z => c n • pert i n z)) ∧
        (∀ᶠ z in 𝓝 (0 : E4), ∀ n i, C₁ i n z = B i z + pert i n z)) →
      let θ := fun t : ℝ => tailCutoff (25 / 2) (4 * t)
      let global_q := fun (n : ℕ) (t : ℝ) =>
        (∑ i ∈ Finset.range (len n), θ (t - ((j₀ n : ℝ) + (i : ℝ)) + 3)) / (len n : ℝ)
      let q := fun n z => global_q n (s z + (j n : ℝ) - 3)
      let dq := fun (i : Fin 4) n z => fderiv ℝ (q n) z (EuclideanSpace.single i (1 : ℝ))
      IsOpen W →
      ∀ (enc : ℝ × Yend → E4) (raw g : ℕ → E4 → Quat),
      let χ := fun n z => enc (π₀ n z)
      (∀ n p, raw n (enc p) = (v n p).1) →
      (∀ n,
            ∀ (V : Set E4) (χ : E4 → E4) (A : E4 → Quaternion ℝ ≃ₗᵢ[ℝ] Quaternion ℝ)
              (F Y : E4 → Quaternion ℝ), IsOpen V →
              (∀ z ∈ V, ContDiffAt ℝ 1 χ z ∧ (fderiv ℝ χ z).IsInvertible) →
              (∀ u : Quaternion ℝ, ContinuousOn (fun z => A z u) V) →
              ContinuousOn F V → ContinuousOn Y V →
              (∀ z ∈ V, ‖Y z‖ = 1) →
              (∀ᵐ z ∂volume.restrict V,
                F z = A z (raw n (χ z)) * (Y z)⁻¹) →
              ContinuousOn (g n ∘ χ) V ∧
              ContinuousOn (g n) (χ '' V) ∧
              (g n =ᵐ[volume.restrict (χ '' V)] raw n) ∧
              ∀ z ∈ V,
                A z (g n (χ z)) = F z * Y z ∧
                ‖g n (χ z)‖ = ‖F z‖ ∧
                (F z ≠ 0 →
                  (‖F z‖⁻¹ • F z) * Y z =
                    ‖A z (g n (χ z))‖⁻¹ • A z (g n (χ z)))) →
      (∀ n z, z ∈ W → ContDiffAt ℝ 1 (χ n) z ∧
        (fderiv ℝ (χ n) z).IsInvertible ∧ frame z 1 = 1) →
      (∀ u, ContinuousOn (fun z => frame z u) W) →
      ∀ (aBase : ℕ) (N : ℕ → ℕ),
      (∀ n, aBase + 2 ≤ j n) →
      (∀ n, j₀ n = N n - len n - 3) →
      (∀ n, len n + 3 ≤ N n) →
      (∀ n z, z ∈ W → (π₀ n z).1 = s z + (j n : ℝ) - 3) →
      (∀ n k : ℕ, aBase + 1 ≤ k → k + 3 ≤ N n →
        ∀ t : ℝ, (k : ℝ) ≤ t → t ≤ (k : ℝ) + 1 → ∀ y : Yend, ‖g n (enc (t, y))‖ ≤ 2) →
      (∀ n, ∀ t : ℝ, (aBase : ℝ) + 1 ≤ t → ∀ y : Yend,
        let w := g n (enc (t, y))
        5 / 32 ≤ ‖(1 - global_q n t) • (ε₀ • w) + global_q n t • (1 : Quaternion ℝ)‖ ^ 2) →
      (∀ n, ∀ᵐ z ∂(volume : Measure (Model 4)).restrict U,
        let val₀ := (1 - q n z) • (ε₀ • frame z ((v n (π₀ n z)).1)) + q n z • (1 : Quaternion ℝ)
        let unitRow := ‖val₀‖⁻¹ • val₀
        let row := fun i => (1 - q n z) • r' n i z -
          q n z • pert i n z + dq i n z • (1 - (ε₀ • frame z ((v n (π₀ n z)).1)))
        ∀ l : Fin 4, matrixRead (T i (B' (τ n)) (α z) (fun _ => t • L (e l))) =
          ρQ (c n • (-((‖val₀‖⁻¹ • (row l - ⟪unitRow, row l⟫_ℝ • unitRow)) * star unitRow)))) →
      (∀ ρ : ℕ → ℕ, StrictMono ρ →
          ∀ Z : Set (Completion.Ambient disk), x₀ ∈ interior Z →
            ¬ (∀ j : Fin (k+1), ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m n : ℕ,
              N ≤ m → N ≤ n →
              eLpNorm (fun p => (y' (τ (ρ m))).val j p - (y' (τ (ρ n))).val j p)
                2 (μ.restrict ((fun p : P => p.val) ⁻¹' Z)) < ENNReal.ofReal ε)) → False := by
  intro Knot disk ν omega S G
  let _ := G.ambientT2
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  intro P
  let _ : MeasurableSpace P := borel P
  intro E J
  let _ := J.fiberBundle
  let _ := J.vectorBundle
  let _ := J.smoothBundle
  intro μ g A₀ D₀ k I C base ctr valid X e T hG hν hOrder i L t R α
    haxis hvalid ht hα hball hDomain y' B' τ x₀ hτ hbase hPhys ρQ
    split _ _ U hU hx hUB R₀ hR₀ hbox ε hε G₁ ρ B hG₁ hpos hρ hB hG₀ hρ₀
    _ _ _ hflat C₁ b coord hC Y A a V _ hphys hρpos hCc hre
    W hVW hWU hfull Yend inst νY a₀ b₀ j Cend π₀ frame v c _ Dend K obs hD hc
    ε₀ he _ _ w Rend hproj r'
    j₀ len hhigh hL hj htop s hs hsU pert hdata _ _ _ _ hW enc raw gRead χ henc hread hχ hframe
    aBase N ha hj₀ hN hπ hnorm hsafe hMatrix hbad
  have hb := the_slab_selection_carries_its_own_protected_bounds_along_every_late_chart
    Yend enc W π₀ gRead ε₀ aBase N j₀ len j s c ha hj₀ hN hj
    (fun _ hz => hsU (hWU hz)) hπ hnorm hsafe
  obtain ⟨H, D', hH, hle, hd, hwc, heq⟩ := normalizeSlabCosts Dend c hD hc
  have hK : 0 ≤ K := by
    unfold K
    positivity
  have hKH := mul_nonneg hK hH.le
  have hsigned := the_signed_projection_on_the_actual_slab_carries_both_weak_tests_and_both_scales
    U V W hVW hWU hfull c D' (K * H) hKH hle hd hwc
    ε₀ he G₁ ρ B A obs w Rend (by
      intro n
      obtain ⟨hobs, hnormEq, hbound, htest⟩ := hproj n
      refine ⟨hobs, hnormEq, ?_, ?_⟩
      · rw [mul_assoc, heq]
        exact hbound
      · intro φ hφ hcompact hsupp
        obtain ⟨_, hweak, _, hpair⟩ := htest φ hφ hcompact hsupp
        exact ⟨hweak, hpair⟩)
  have hμ : volume.restrict W = volume.restrict U := by
    apply le_antisymm (Measure.restrict_mono hWU le_rfl)
    exact hfull.ge.trans (Measure.restrict_mono hVW le_rfl)
  let w₀ := fun (n : ℕ) (z : E4) => ε₀ • w n z
  have hEq (n : ℕ) : ∀ᵐ z ∂volume.restrict U,
      w₀ n z = ε₀ • frame z ((v n (π₀ n z)).1) := by
    rw [← hμ]
    exact (hsigned.1 n).2.2.1
  refine the_protected_read_of_one_chart_rules_out_the_original_physical_escape
    S hG hν hOrder i L t R α haxis hvalid ht hα hball hDomain
    y' B' τ x₀ hτ hbase hPhys ρQ
    split U hU hx hUB R₀ hR₀ hbox ε hε G₁ ρ B hG₁ hpos hρ hB hG₀ hρ₀
    hflat C₁ b coord hC r' Y A a w₀ ?_ hρpos hCc hre (K * H) hKH hsigned.2.1 c
    (Or.inr hsigned.2.2) j₀ len j hhigh hL hj htop s hs hsU pert hdata
    W hW hWU hμ ε₀ he raw gRead χ frame hread hχ hframe ?_ hb ?_ hbad
  · intro n
    obtain ⟨hY, hunit, hweak, hcurv, hA, hdY⟩ := hphys n
    obtain ⟨hr, hw, _, htests⟩ := hsigned.1 n
    exact ⟨hY, hunit, hr, hweak, hcurv, hA, hw, htests, hdY⟩
  · intro n
    rw [hμ]
    filter_upwards [hEq n] with z hz
    change w₀ n z = ε₀ • frame z (raw n (enc (π₀ n z)))
    rw [henc n (π₀ n z)]
    exact hz
  · intro n
    filter_upwards [hEq n, hMatrix n] with z hz hm
    rw [hz]
    exact hm

private theorem checkedExpected :
  ∀ {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion
    letI := G.ambientT2
    letI := G.ambientCharts
    letI := G.ambientManifold
    let P := ASDGeometry.Complement G
    letI : MeasurableSpace P := borel _
    let E := S.bundle
    let J := S.adjoint
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    let μ := S.measure
    let g := S.metricData.metric
    let A₀ := S.reference.val.val
    let D₀ := S.nativeAdjoint
    let k := S.order - 1
    let I := P ⊕ Completion.Surface disk
    let C := fun s => (S.atlas.charts s).chart
    let base := fun i : I => Sum.elim (fun a : P => a.val) (Completion.surfaceMap disk) i
    let ctr := fun i : I => Sum.elim (fun a : P => extChartAt (𝓡 4) a a)
      (fun s => (C s).chart.symm (Completion.surfaceMap disk s)) i
    let valid := fun i : I => Sum.elim (fun a : P => (extChartAt (𝓡 4) a).target)
      (fun s => ASDGeometry.uniformizingSource G ν (C s)) i
    let X := Model 4
    let e := fun j : Fin 4 => EuclideanSpace.single j (1 : ℝ)
    let T := fun i : I => Sum.elim
      (fun (a : P) (H : ASDAdjoint.CovariantTensor E 1) (z : X) =>
        (continuousMultilinearCurryFin1 ℝ X ASDAdjoint.AdjointModel).symm
          (anchoredHomRead ASDAdjoint.AdjointModel a H z))
      (fun s (H : ASDAdjoint.CovariantTensor E 1) =>
        originalActualOffAxisCoverTensor E J (S.atlas.charts s) 1 H) i
    S.GeometryConditions → 0 < ν → S.order = 4 →
    ∀ (i : I) (L : X ≃L[ℝ] X) (t R : ℝ) (α : X ≃ₜ X),
      (∀ s, i = .inr s → ASDGeometry.normalProjection (ctr i) = 0) →
      Metric.closedBall (ctr i) R ⊆ valid i →
      0 < t → (∀ z, α z = L (L.symm (ctr i) + t • z)) →
      α '' Metric.closedBall (0 : X) 1 ⊆ Metric.ball (ctr i) R →
      (∀ a : P, i = .inl a →
        Metric.closedBall (ctr i) R ⊆ AdjointTensorChartReadout.chartDomain E J a) →
      ∀ (y' : ℕ → S.Configuration) (B' : ℕ → ASDAdjoint.CovariantTensor E 1)
        (τ : ℕ → ℕ) (x₀ : Completion.Ambient disk),
        StrictMono τ → base i = x₀ →
        (∀ n, ASDDomains.PhysicalRealization E J S.atlas g μ A₀ D₀ 1 k (fun _ => 1) (y' (τ n)) (B' (τ n))) →
        ∀ (ρQ : Quaternion ℝ →L[ℝ] Matrix2),
  ∀ (split : E4 ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin 2) × ℂ)),
    let normal := fun x : E4 => (WithLp.ofLp (split x)).2
    let Z := {x : E4 | normal x = 0}
    ∀ (U : Set E4), IsOpen U → (0 : E4) ∈ U → U ⊆ Ball →
      ∀ R₀ : ℝ, 0 < R₀ →
      Metric.closedBall (0 : E4) R₀ ⊆ {x : E4 | ∀ i : Fin 4, x.ofLp i ∈ Set.Ioo (-Real.pi) Real.pi} →
  ∀ (ε : ℝ), |ε| = 1 →
    ∀ (G₁ : E4 → Gram) (ρ : E4 → ℝ) (B : Fin 4 → E4 → Quaternion ℝ),
    ContDiffOn ℝ ∞ G₁ U → (∀ x ∈ U, (G₁ x).PosDef) →
    ContDiffOn ℝ ∞ ρ U → (∀ i, ContDiffOn ℝ ∞ (B i) U) →
    G₁ (0 : E4) = 1 → ρ (0 : E4) = 1 →
    let d := fun (i : Fin 4) (v : E4 → Quaternion ℝ)
      (x : E4) =>
        fderiv ℝ v x (EuclideanSpace.single i (1 : ℝ))
    let D := fun (C₁ E₁ : Fin 4 → E4 → Quaternion ℝ)
      (i : Fin 4) (v : E4 → Quaternion ℝ) x =>
        d i v x + E₁ i x * v x - v x * C₁ i x
    let curv := fun (z : Fin 4 → Fin 4 → E4 → Quaternion ℝ)
      (C₁ : Fin 4 → E4 → Quaternion ℝ)
      (x : E4) (i j : Fin 4) =>
        z i j x - z j i x + C₁ i x * C₁ j x - C₁ j x * C₁ i x
    (∀ x ∈ U, ∀ i j, curv (fun i j => d i (B j)) B x i j = 0) →
    ∀ (C₁ : Fin 4 → ℕ → E4 → Quaternion ℝ)
      (_b : OrthonormalBasis (Fin 4) ℝ (Quaternion ℝ))
      (_coord : (Fin 2 × Fin 2) ≃ Fin 4),
    (∀ j, StrongReadAt 3 (0 : E4) (C₁ j)) →
      ∀ (Y : ℕ → E4 → Quaternion ℝ)
        (A : ℕ → Fin 4 → E4 → Quaternion ℝ)
        (a : ℕ → Fin 4 → Fin 4 → E4 → Quaternion ℝ),
      let V := U \ Z
      let μV := volume.restrict V
      (∀ n, ContDiffOn ℝ 1 (Y n) U ∧ (∀ x ∈ U, ‖Y n x‖ = 1) ∧
          (∀ O : Set E4, IsOpen O → IsCompact (closure O) → closure O ⊆ V →
            ∀ i j, MemLp (a n i j) 2 (volume.restrict O) ∧
              weakSixLocalDirection O (A n j) (a n i j) i) ∧
          (∀ᵐ x ∂μV, ∀ k : Fin 3,
            curv (a n) (A n) x (pairFirst (firstPairs k)) (pairSecond (firstPairs k)) +
              ε • (∑ q : Fin 6, physicalHodgeCoefficient (G₁ x) (firstPairs k) q •
                curv (a n) (A n) x (pairFirst q) (pairSecond q)) = 0) ∧
          (∀ i, ContinuousOn (A n i) V) ∧
          (∀ i x, x ∈ V → d i (Y n) x + C₁ i n x * Y n x = Y n x * A n i x)) →
      (∀ x ∈ U, 0 < ρ x) →
      (∀ n i, ContinuousOn (C₁ i n) U) →
      (∀ n i z, z ∈ U → (B i z).re = 0 ∧ (C₁ i n z).re = 0) →
      ∀ W : Set E4, V ⊆ W → W ⊆ U → volume.restrict V = volume.restrict U →
    ∀ (Yend : Type) [MeasurableSpace Yend] (νY : Measure Yend)
      (a₀ b₀ : ℕ → ℝ) (j : ℕ → ℕ) (Cend : ℝ≥0∞)
      (π₀ : ℕ → E4 → ℝ × Yend) (frame : E4 → Quat ≃ₗᵢ[ℝ] Quat)
      (v : ℕ → ℝ × Yend → Quat × PiLp 2 (fun _ : Fin 4 => Quat))
      (c : ℕ → ℝ),
      let m₀ := fun n => ((volume : Measure ℝ).restrict (Icc (a₀ n) (b₀ n))).prod νY
      let Dend := fun n => ∫ p in {p : ℝ × Yend | |p.1 - (j n : ℝ)| ≤ 2}, ‖(v n p).2‖ ^ 2 ∂(m₀ n)
      let K := 16 * (2 : ℝ) * Cend.toReal ^ (1 / 2 : ℝ)
      let obs := fun n u => frame u ((v n (π₀ n u)).1)
      Tendsto Dend atTop (𝓝 0) →
      Tendsto (fun n => (c n)^2 * Dend n) atTop (𝓝 0) →
    ∀ ε₀ : ℝ, ε₀ = 1 ∨ ε₀ = -1 →
      let Z₁ := Lp Quat 2 μV
      let g₀ := fun (i j : Fin 4) (x : E4) => ρ x * (G₁ x)⁻¹ j i
      ∀ (w : ℕ → Z₁) (Rend : ℕ → Fin 4 → Z₁),
      (∀ n,
        (⇑(w n) =ᵐ[μV] obs n) ∧
        (∑ i, (eLpNorm (⇑(Rend n i)) 2 (volume.restrict U)).toReal) = (∑ i, ‖Rend n i‖) ∧
        (∑ i, ‖Rend n i‖) ≤ K * Real.sqrt (Dend n) ∧
        (∀ φ : E4 → Quat,
          ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ V →
          let u := fun i => D (A n) B i φ
          (∀ i, MemLp (u i) 2 μV) ∧
          (∀ i, (∫ x, ⟪Rend n i x, φ x⟫_ℝ ∂μV) +
            (∫ x, ⟪w n x, u i x⟫_ℝ ∂μV) = 0) ∧
          Integrable (fun z => ∑ i, ∑ j, g₀ i j z * ⟪Rend n i z, u j z⟫_ℝ) μV ∧
          (∫ x, ∑ i, ∑ j, g₀ i j x * ⟪Rend n i x, u j x⟫_ℝ ∂μV) = 0)) →
      let r' := fun (n : ℕ) (i : Fin 4) (z : E4) => ε₀ • Rend n i z
      ∀ (j₀ len : ℕ → ℕ),
      (∀ n, j₀ n ≤ j n → ∀ z ∈ U, Y n z = 1) →
      (∀ n, 0 < len n) →
      ((∀ n, j n < j₀ n) ∨ (∀ n, j₀ n ≤ j n ∧ j n < j₀ n + len n ∧ c n = (len n : ℝ))) → Tendsto len atTop atTop →
      ∀ s : E4 → ℝ, ContDiffOn ℝ ∞ s U →
      MapsTo s U (Ioo (5 / 2 : ℝ) (129 / 32)) →
      ∀ pert : Fin 4 → ℕ → E4 → Quaternion ℝ,
      ((∀ n, j₀ n ≤ j n ∧ j n < j₀ n + len n ∧ c n = (len n : ℝ)) →
        (∀ i, StrongReadAt 3 (0 : E4) (pert i)) ∧
        (∀ i, StrongReadAt 3 (0 : E4) (fun n z => c n • pert i n z)) ∧
        (∀ᶠ z in 𝓝 (0 : E4), ∀ n i, C₁ i n z = B i z + pert i n z)) →
      let θ := fun t : ℝ => tailCutoff (25 / 2) (4 * t)
      let global_q := fun (n : ℕ) (t : ℝ) =>
        (∑ i ∈ Finset.range (len n), θ (t - ((j₀ n : ℝ) + (i : ℝ)) + 3)) / (len n : ℝ)
      let q := fun n z => global_q n (s z + (j n : ℝ) - 3)
      let dq := fun (i : Fin 4) n z => fderiv ℝ (q n) z (EuclideanSpace.single i (1 : ℝ))
      IsOpen W →
      ∀ (enc : ℝ × Yend → E4) (raw g : ℕ → E4 → Quat),
      let χ := fun n z => enc (π₀ n z)
      (∀ n p, raw n (enc p) = (v n p).1) →
      (∀ n,
            ∀ (V : Set E4) (χ : E4 → E4) (A : E4 → Quaternion ℝ ≃ₗᵢ[ℝ] Quaternion ℝ)
              (F Y : E4 → Quaternion ℝ), IsOpen V →
              (∀ z ∈ V, ContDiffAt ℝ 1 χ z ∧ (fderiv ℝ χ z).IsInvertible) →
              (∀ u : Quaternion ℝ, ContinuousOn (fun z => A z u) V) →
              ContinuousOn F V → ContinuousOn Y V →
              (∀ z ∈ V, ‖Y z‖ = 1) →
              (∀ᵐ z ∂volume.restrict V,
                F z = A z (raw n (χ z)) * (Y z)⁻¹) →
              ContinuousOn (g n ∘ χ) V ∧
              ContinuousOn (g n) (χ '' V) ∧
              (g n =ᵐ[volume.restrict (χ '' V)] raw n) ∧
              ∀ z ∈ V,
                A z (g n (χ z)) = F z * Y z ∧
                ‖g n (χ z)‖ = ‖F z‖ ∧
                (F z ≠ 0 →
                  (‖F z‖⁻¹ • F z) * Y z =
                    ‖A z (g n (χ z))‖⁻¹ • A z (g n (χ z)))) →
      (∀ n z, z ∈ W → ContDiffAt ℝ 1 (χ n) z ∧
        (fderiv ℝ (χ n) z).IsInvertible ∧ frame z 1 = 1) →
      (∀ u, ContinuousOn (fun z => frame z u) W) →
      ∀ (aBase : ℕ) (N : ℕ → ℕ),
      (∀ n, aBase + 2 ≤ j n) →
      (∀ n, j₀ n = N n - len n - 3) →
      (∀ n, len n + 3 ≤ N n) →
      (∀ n z, z ∈ W → (π₀ n z).1 = s z + (j n : ℝ) - 3) →
      (∀ n k : ℕ, aBase + 1 ≤ k → k + 3 ≤ N n →
        ∀ t : ℝ, (k : ℝ) ≤ t → t ≤ (k : ℝ) + 1 → ∀ y : Yend, ‖g n (enc (t, y))‖ ≤ 2) →
      (∀ n, ∀ t : ℝ, (aBase : ℝ) + 1 ≤ t → ∀ y : Yend,
        let w := g n (enc (t, y))
        5 / 32 ≤ ‖(1 - global_q n t) • (ε₀ • w) + global_q n t • (1 : Quaternion ℝ)‖ ^ 2) →
      (∀ n, ∀ᵐ z ∂(volume : Measure (Model 4)).restrict U,
        let val₀ := (1 - q n z) • (ε₀ • frame z ((v n (π₀ n z)).1)) + q n z • (1 : Quaternion ℝ)
        let unitRow := ‖val₀‖⁻¹ • val₀
        let row := fun i => (1 - q n z) • r' n i z -
          q n z • pert i n z + dq i n z • (1 - (ε₀ • frame z ((v n (π₀ n z)).1)))
        ∀ l : Fin 4, matrixRead (T i (B' (τ n)) (α z) (fun _ => t • L (e l))) =
          ρQ (c n • (-((‖val₀‖⁻¹ • (row l - ⟪unitRow, row l⟫_ℝ • unitRow)) * star unitRow)))) →
      (∀ ρ : ℕ → ℕ, StrictMono ρ →
          ∀ Z : Set (Completion.Ambient disk), x₀ ∈ interior Z →
            ¬ (∀ j : Fin (k+1), ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m n : ℕ,
              N ≤ m → N ≤ n →
              eLpNorm (fun p => (y' (τ (ρ m))).val j p - (y' (τ (ρ n))).val j p)
                2 (μ.restrict ((fun p : P => p.val) ⁻¹' Z)) < ENNReal.ofReal ε)) → False := the_two_actual_vanishing_slab_costs_alone_exclude_the_protected_escape.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTheTwoActualVanishingSlabCostsAloneExcludeTheProtectedEscape
