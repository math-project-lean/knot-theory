import KnotHolonomy.ProofExecution20261113.OriginalTheFinalLateChartNeedsJustTheActualGaugeChangeOfTheConnection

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
open OriginalTheFinalLateChartNeedsJustTheActualGaugeChangeOfTheConnection

namespace KnotHolonomy.ProofExecution20261113.OriginalTheActualEarlyGaugeOrLateScaledPerturbationSufficesForTheSameEscape

universe u

private theorem unitBox :
    Metric.closedBall (0 : E4) 1 ⊆
      {x : E4 | ∀ i : Fin 4, x.ofLp i ∈ Set.Ioo (-Real.pi) Real.pi} := by
  intro x hx i
  have hnorm : ‖x‖ ≤ 1 := by simpa only [Metric.mem_closedBall, dist_zero_right] using hx
  have hi : ‖x.ofLp i‖ ≤ 1 := (PiLp.norm_apply_le x i).trans hnorm
  rw [Real.norm_eq_abs] at hi
  exact abs_lt.mp (hi.trans_lt (by linarith [Real.pi_gt_three]))

private theorem enlargeCost (K D : ℝ) (hK : 0 ≤ K) :
    K * Real.sqrt D ≤
      (16 * (2 : ℝ) * (ENNReal.ofReal (K ^ 2)).toReal ^ (1 / 2 : ℝ)) * Real.sqrt D := by
  rw [ENNReal.toReal_ofReal (sq_nonneg K), ← Real.sqrt_eq_rpow, Real.sqrt_sq hK]
  exact mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg D)

theorem the_early_gauge_or_the_late_scaled_perturbation_alone_suffices :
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
        (x₀ : Completion.Ambient disk),
        base i = x₀ →
        (∀ n, ASDDomains.PhysicalRealization E J S.atlas g μ A₀ D₀ 1 k (fun _ => 1) (y' n) (B' n)) →
        ∀ (ρQ : Quaternion ℝ →L[ℝ] Matrix2),
  ∀ (split : E4 ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin 2) × ℂ)),
    let normal := fun x : E4 => (WithLp.ofLp (split x)).2
    let Z := {x : E4 | normal x = 0}
    ∀ (U : Set E4), IsOpen U → (0 : E4) ∈ U → U ⊆ Ball →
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
      ∀ (A : ℕ → Fin 4 → E4 → Quaternion ℝ)
        (a : ℕ → Fin 4 → Fin 4 → E4 → Quaternion ℝ),
      let V := U \ Z
      let μV := volume.restrict V
      (∀ n,
          (∀ O : Set E4, IsOpen O → IsCompact (closure O) → closure O ⊆ V →
            ∀ i j, MemLp (a n i j) 2 (volume.restrict O) ∧
              weakSixLocalDirection O (A n j) (a n i j) i) ∧
          (∀ᵐ x ∂μV, ∀ k : Fin 3,
            curv (a n) (A n) x (pairFirst (firstPairs k)) (pairSecond (firstPairs k)) +
              ε • (∑ q : Fin 6, physicalHodgeCoefficient (G₁ x) (firstPairs k) q •
                curv (a n) (A n) x (pairFirst q) (pairSecond q)) = 0) ∧
          (∀ i, ContinuousOn (A n i) V)) →
      (∀ x ∈ U, 0 < ρ x) →
      (∀ i z, z ∈ U → (B i z).re = 0) →
      ∀ W : Set E4, V ⊆ W → W ⊆ U → volume.restrict V = volume.restrict U →
    ∀ (Yend : Type) [MeasurableSpace Yend] (νY : Measure Yend)
      (aBase : ℕ) (b' : ℕ → ℝ) (N Φ σ j : ℕ → ℕ)
      (π₀ : ℕ → E4 → ℝ × Yend) (frame : E4 → Quat ≃ₗᵢ[ℝ] Quat)
      (vrow : ℕ × ℕ → ℝ × Yend → Quat × PiLp 2 (fun _ : Fin 4 => Quat))
      (c : ℕ → ℝ),
      StrictMono Φ → StrictMono σ → (∀ i, aBase ≤ Φ i) →
      (∀ n, n + (n + 1) + 12 + (n + 1)^6 ≤ N n) →
      let dIdx := Φ ∘ σ
      let v := fun n => vrow (aBase, dIdx n)
      let a₀ := fun _ : ℕ => (aBase : ℝ)
      let b₀ := fun n => b' (dIdx n)
      let m₀ := fun n => ((volume : Measure ℝ).restrict (Icc (a₀ n) (b₀ n))).prod νY
      let Dend := fun n => ∫ p in {p : ℝ × Yend | |p.1 - (j n : ℝ)| ≤ 2}, ‖(v n p).2‖ ^ 2 ∂(m₀ n)
      ∀ K : ℝ, 0 ≤ K →
      let obs := fun n u => frame u ((v n (π₀ n u)).1)
      Tendsto Dend atTop (𝓝 0) →
      Tendsto (fun n => (c n)^2 * Dend n) atTop (𝓝 0) →
    ∀ ε₀ : ℝ, ε₀ = 1 ∨ ε₀ = -1 →
      let Z₁ := Lp Quat 2 μV
      let g₀ := fun (i j : Fin 4) (x : E4) => ρ x * (G₁ x)⁻¹ j i
      let len := fun n => dIdx n + 1
      let j₀ := fun n => N (dIdx n) - len n - 3
      (((∀ n, j n < j₀ n) ∧
        ∃ (C₁ : Fin 4 → ℕ → E4 → Quat) (Y : ℕ → E4 → Quat),
          (∀ i, StrongReadAt 3 (0 : E4) (C₁ i)) ∧
          (∀ n, ContDiffOn ℝ 1 (Y n) U ∧ (∀ x ∈ U, ‖Y n x‖ = 1) ∧
            ∀ i x, x ∈ V → d i (Y n) x + C₁ i n x * Y n x = Y n x * A n i x) ∧
          (∀ n i, ContinuousOn (C₁ i n) U) ∧
          (∀ n i z, z ∈ U → (C₁ i n z).re = 0)) ∨
        ((∀ n, j₀ n ≤ j n ∧ j n < j₀ n + len n ∧ c n = (len n : ℝ)) ∧
          (∀ i, StrongReadAt 3 (0 : E4) (fun n => A n i)) ∧
          (∀ n i, ContinuousOn (A n i) U ∧ ∀ x ∈ U, (A n i x).re = 0) ∧
          (∀ i, StrongReadAt 3 (0 : E4) (fun n z => A n i z - B i z)) ∧
          (∀ i, StrongReadAt 3 (0 : E4) (fun n z => c n • (A n i z - B i z))))) →
      ∀ s : E4 → ℝ, ContDiffOn ℝ ∞ s U →
      MapsTo s U (Ioo (5 / 2 : ℝ) (129 / 32)) →
      let θ := fun t : ℝ => tailCutoff (25 / 2) (4 * t)
      let qOrig := fun (m : ℕ) (t : ℝ) =>
        (∑ k ∈ Finset.range (m + 1), θ (t - (((N m - (m + 1) - 3 : ℕ) : ℝ) + (k : ℝ)) + 3)) /
          ((m + 1 : ℕ) : ℝ)
      let q := fun n z => qOrig (dIdx n) (s z + (j n : ℝ) - 3)
      IsOpen W →
      ∀ (enc : ℝ × Yend → E4) (raw g : ℕ × ℕ → E4 → Quat),
      let χ := fun n z => enc (π₀ n z)
      (∀ n p, raw n (enc p) = (vrow n p).1) →
      (∀ n : ℕ × ℕ,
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
      (∀ n, aBase + 2 ≤ j n ∧ j n + 4 ≤ N (dIdx n)) →
      (∀ n z, z ∈ W → (π₀ n z).1 = s z + (j n : ℝ) - 3) →
      (∀ n ≥ aBase, ∀ k : ℕ, aBase + 1 ≤ k → k + 3 ≤ N n →
        ∀ t : ℝ, (k : ℝ) ≤ t → t ≤ (k : ℝ) + 1 → ∀ y : Yend,
          ‖g (aBase, n) (enc (t, y))‖ ≤ 2) →
      (∀ i, ∀ t : ℝ, (aBase : ℝ) + 1 ≤ t → ∀ y : Yend,
        let w := g (aBase, Φ i) (enc (t, y))
        let Q := qOrig (Φ i) t
        5 / 32 ≤ ‖(1 - Q) • (ε₀ • w) + Q • (1 : Quaternion ℝ)‖ ^ 2) →
      (∀ n, ∃ (w : Z₁) (Rend : Fin 4 → Z₁),
        ((⇑(w) =ᵐ[μV] obs n) ∧
        (∑ i, (eLpNorm (⇑(Rend i)) 2 (volume.restrict U)).toReal) = (∑ i, ‖Rend i‖) ∧
        (∑ i, ‖Rend i‖) ≤ K * Real.sqrt (Dend n) ∧
        (∀ φ : E4 → Quat,
          ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ V →
          let u := fun i => D (A n) B i φ
          (∀ i, MemLp (u i) 2 μV) ∧
          (∀ i, (∫ x, ⟪Rend i x, φ x⟫_ℝ ∂μV) +
            (∫ x, ⟪w x, u i x⟫_ℝ ∂μV) = 0) ∧
          Integrable (fun z => ∑ i, ∑ j, g₀ i j z * ⟪Rend i z, u j z⟫_ℝ) μV ∧
          (∫ x, ∑ i, ∑ j, g₀ i j x * ⟪Rend i x, u j x⟫_ℝ ∂μV) = 0))) →
      let W₀ := fun n z => ε₀ • frame z (g (aBase, dIdx n) (χ n z))
      let V₀ := fun n z => (1 - q n z) • W₀ n z + q n z • (1 : Quat)
      let P₀ := fun n z => ‖V₀ n z‖⁻¹ • V₀ n z
      (∀ n, ∀ᵐ z ∂volume.restrict V,
        DifferentiableAt ℝ (P₀ n) z → ‖P₀ n z‖ = 1 →
        ∀ l : Fin 4, matrixRead (T i (B' n) (α z) (fun _ => t • L (e l))) =
          ρQ (c n • (-((d l (P₀ n) z + B l z * P₀ n z - P₀ n z * A n l z) * star (P₀ n z))))) →
      (∀ ρ : ℕ → ℕ, StrictMono ρ →
          ∀ Z : Set (Completion.Ambient disk), x₀ ∈ interior Z →
            ¬ (∀ j : Fin (k+1), ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m n : ℕ,
              N ≤ m → N ≤ n →
              eLpNorm (fun p => (y' (ρ m)).val j p - (y' (ρ n)).val j p)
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
    haxis hvalid ht hα hball hDomain y' B' x₀ hbase hPhys ρQ
    split _ _ U hU hx hUB ε hε G₁ ρ B hG₁ hpos hρ hB hG₀ hρ₀
    d _ _ hflat A a V _ hphys hρpos hBim
    W hVW hWU hfull Yend inst νY aBase b' N Φ σ j π₀ frame vrow c
    hΦ hσ haΦ hN dIdx v a₀ b₀ _ Dend K hK _ hD hc ε₀ he _ _
    len j₀ hcase s hs hsU _ _ _ hW enc raw gRead
    _ henc hread hχ hframe ha hπ hnorm hsafe htable _ _ _ hMatrix hbad
  have hrank : Module.finrank ℝ (Quaternion ℝ) = 4 :=
    Quaternion.finrank_eq_four (R := ℝ)
  let b : OrthonormalBasis (Fin 4) ℝ (Quaternion ℝ) :=
    (stdOrthonormalBasis ℝ (Quaternion ℝ)).reindex (finCongr hrank)
  have hfields :
      ∃ (C₁ : Fin 4 → ℕ → E4 → Quat) (Y : ℕ → E4 → Quat)
        (pert : Fin 4 → ℕ → E4 → Quat),
        (∀ i, StrongReadAt 3 (0 : E4) (C₁ i)) ∧
        (∀ n, ContDiffOn ℝ 1 (Y n) U ∧ (∀ x ∈ U, ‖Y n x‖ = 1) ∧
          ∀ i x, x ∈ V → d i (Y n) x + C₁ i n x * Y n x = Y n x * A n i x) ∧
        (∀ n i, ContinuousOn (C₁ i n) U) ∧
        (∀ n i z, z ∈ U → (B i z).re = 0 ∧ (C₁ i n z).re = 0) ∧
        (∀ n, j₀ n ≤ j n → ∀ z ∈ U, Y n z = 1) ∧
        ((∀ n, j n < j₀ n) ∨
          (∀ n, j₀ n ≤ j n ∧ j n < j₀ n + len n ∧ c n = (len n : ℝ))) ∧
        ((∀ n, j₀ n ≤ j n ∧ j n < j₀ n + len n ∧ c n = (len n : ℝ)) →
          (∀ i, StrongReadAt 3 (0 : E4) (pert i)) ∧
          (∀ i, StrongReadAt 3 (0 : E4) (fun n z => c n • pert i n z)) ∧
          (∀ᶠ z in 𝓝 (0 : E4), ∀ n i, C₁ i n z = B i z + pert i n z)) := by
    rcases hcase with ⟨hj, C₁, Y, hC, hY, hcont, him⟩ | ⟨hj, hA, hcont, hp, hcp⟩
    · refine ⟨C₁, Y, fun _ _ _ => 0, hC, hY, hcont,
        fun n i z hz => ⟨hBim i z hz, him n i z hz⟩, ?_, Or.inl hj, ?_⟩
      · exact fun n hn => False.elim ((hj n).not_ge hn)
      · exact fun hlate => False.elim ((hj 0).not_ge (hlate 0).1)
    · refine ⟨fun i n => A n i, fun _ _ => 1, fun i n z => A n i z - B i z,
        hA, ?_, fun n i => (hcont n i).1,
        fun n i z hz => ⟨hBim i z hz, (hcont n i).2 z hz⟩,
        fun _ _ _ _ => rfl, Or.inr hj, fun _ => ⟨hp, hcp, ?_⟩⟩
      · intro n
        refine ⟨contDiffOn_const, fun _ _ => norm_one, ?_⟩
        intro i x _
        simp only [d, fderiv_const_apply, _root_.zero_apply,
          zero_add, mul_one, one_mul]
      · exact Filter.Eventually.of_forall fun z n i =>
          ((add_comm (B i z) (A n i z - B i z)).trans (sub_add_cancel (A n i z) (B i z))).symm
  obtain ⟨C₁, Y, pert, hC, hY, hcont, him, hhigh, hj, hpert⟩ := hfields
  refine the_final_late_chart_needs_just_the_actual_gauge_change_of_the_connection
    S hG hν hOrder i L t R α haxis hvalid ht hα hball hDomain
    y' B' x₀ hbase hPhys ρQ split U hU hx hUB 1 zero_lt_one unitBox
    ε hε G₁ ρ B hG₁ hpos hρ hB hG₀ hρ₀ hflat C₁ b finProdFinEquiv hC
    Y A a ?_ hρpos hcont him W hVW hWU hfull Yend νY aBase b' N Φ σ j
    (ENNReal.ofReal (K ^ 2)) π₀ frame vrow c hΦ hσ haΦ hN hD hc ε₀ he
    hhigh hj s hs hsU pert hpert hW enc raw gRead henc hread hχ hframe
    ha hπ hnorm hsafe ?_ hMatrix hbad
  · intro n
    obtain ⟨hsm, hunit, heq⟩ := hY n
    obtain ⟨hweak, hasd, hcontinuous⟩ := hphys n
    exact ⟨hsm, hunit, hweak, hasd, hcontinuous, heq⟩
  · intro n
    obtain ⟨w, Rend, hw, heq, hbound, htest⟩ := htable n
    exact ⟨w, Rend, hw, heq, hbound.trans (enlargeCost K (Dend n) hK), htest⟩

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
        (x₀ : Completion.Ambient disk),
        base i = x₀ →
        (∀ n, ASDDomains.PhysicalRealization E J S.atlas g μ A₀ D₀ 1 k (fun _ => 1) (y' n) (B' n)) →
        ∀ (ρQ : Quaternion ℝ →L[ℝ] Matrix2),
  ∀ (split : E4 ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin 2) × ℂ)),
    let normal := fun x : E4 => (WithLp.ofLp (split x)).2
    let Z := {x : E4 | normal x = 0}
    ∀ (U : Set E4), IsOpen U → (0 : E4) ∈ U → U ⊆ Ball →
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
      ∀ (A : ℕ → Fin 4 → E4 → Quaternion ℝ)
        (a : ℕ → Fin 4 → Fin 4 → E4 → Quaternion ℝ),
      let V := U \ Z
      let μV := volume.restrict V
      (∀ n,
          (∀ O : Set E4, IsOpen O → IsCompact (closure O) → closure O ⊆ V →
            ∀ i j, MemLp (a n i j) 2 (volume.restrict O) ∧
              weakSixLocalDirection O (A n j) (a n i j) i) ∧
          (∀ᵐ x ∂μV, ∀ k : Fin 3,
            curv (a n) (A n) x (pairFirst (firstPairs k)) (pairSecond (firstPairs k)) +
              ε • (∑ q : Fin 6, physicalHodgeCoefficient (G₁ x) (firstPairs k) q •
                curv (a n) (A n) x (pairFirst q) (pairSecond q)) = 0) ∧
          (∀ i, ContinuousOn (A n i) V)) →
      (∀ x ∈ U, 0 < ρ x) →
      (∀ i z, z ∈ U → (B i z).re = 0) →
      ∀ W : Set E4, V ⊆ W → W ⊆ U → volume.restrict V = volume.restrict U →
    ∀ (Yend : Type) [MeasurableSpace Yend] (νY : Measure Yend)
      (aBase : ℕ) (b' : ℕ → ℝ) (N Φ σ j : ℕ → ℕ)
      (π₀ : ℕ → E4 → ℝ × Yend) (frame : E4 → Quat ≃ₗᵢ[ℝ] Quat)
      (vrow : ℕ × ℕ → ℝ × Yend → Quat × PiLp 2 (fun _ : Fin 4 => Quat))
      (c : ℕ → ℝ),
      StrictMono Φ → StrictMono σ → (∀ i, aBase ≤ Φ i) →
      (∀ n, n + (n + 1) + 12 + (n + 1)^6 ≤ N n) →
      let dIdx := Φ ∘ σ
      let v := fun n => vrow (aBase, dIdx n)
      let a₀ := fun _ : ℕ => (aBase : ℝ)
      let b₀ := fun n => b' (dIdx n)
      let m₀ := fun n => ((volume : Measure ℝ).restrict (Icc (a₀ n) (b₀ n))).prod νY
      let Dend := fun n => ∫ p in {p : ℝ × Yend | |p.1 - (j n : ℝ)| ≤ 2}, ‖(v n p).2‖ ^ 2 ∂(m₀ n)
      ∀ K : ℝ, 0 ≤ K →
      let obs := fun n u => frame u ((v n (π₀ n u)).1)
      Tendsto Dend atTop (𝓝 0) →
      Tendsto (fun n => (c n)^2 * Dend n) atTop (𝓝 0) →
    ∀ ε₀ : ℝ, ε₀ = 1 ∨ ε₀ = -1 →
      let Z₁ := Lp Quat 2 μV
      let g₀ := fun (i j : Fin 4) (x : E4) => ρ x * (G₁ x)⁻¹ j i
      let len := fun n => dIdx n + 1
      let j₀ := fun n => N (dIdx n) - len n - 3
      (((∀ n, j n < j₀ n) ∧
        ∃ (C₁ : Fin 4 → ℕ → E4 → Quat) (Y : ℕ → E4 → Quat),
          (∀ i, StrongReadAt 3 (0 : E4) (C₁ i)) ∧
          (∀ n, ContDiffOn ℝ 1 (Y n) U ∧ (∀ x ∈ U, ‖Y n x‖ = 1) ∧
            ∀ i x, x ∈ V → d i (Y n) x + C₁ i n x * Y n x = Y n x * A n i x) ∧
          (∀ n i, ContinuousOn (C₁ i n) U) ∧
          (∀ n i z, z ∈ U → (C₁ i n z).re = 0)) ∨
        ((∀ n, j₀ n ≤ j n ∧ j n < j₀ n + len n ∧ c n = (len n : ℝ)) ∧
          (∀ i, StrongReadAt 3 (0 : E4) (fun n => A n i)) ∧
          (∀ n i, ContinuousOn (A n i) U ∧ ∀ x ∈ U, (A n i x).re = 0) ∧
          (∀ i, StrongReadAt 3 (0 : E4) (fun n z => A n i z - B i z)) ∧
          (∀ i, StrongReadAt 3 (0 : E4) (fun n z => c n • (A n i z - B i z))))) →
      ∀ s : E4 → ℝ, ContDiffOn ℝ ∞ s U →
      MapsTo s U (Ioo (5 / 2 : ℝ) (129 / 32)) →
      let θ := fun t : ℝ => tailCutoff (25 / 2) (4 * t)
      let qOrig := fun (m : ℕ) (t : ℝ) =>
        (∑ k ∈ Finset.range (m + 1), θ (t - (((N m - (m + 1) - 3 : ℕ) : ℝ) + (k : ℝ)) + 3)) /
          ((m + 1 : ℕ) : ℝ)
      let q := fun n z => qOrig (dIdx n) (s z + (j n : ℝ) - 3)
      IsOpen W →
      ∀ (enc : ℝ × Yend → E4) (raw g : ℕ × ℕ → E4 → Quat),
      let χ := fun n z => enc (π₀ n z)
      (∀ n p, raw n (enc p) = (vrow n p).1) →
      (∀ n : ℕ × ℕ,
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
      (∀ n, aBase + 2 ≤ j n ∧ j n + 4 ≤ N (dIdx n)) →
      (∀ n z, z ∈ W → (π₀ n z).1 = s z + (j n : ℝ) - 3) →
      (∀ n ≥ aBase, ∀ k : ℕ, aBase + 1 ≤ k → k + 3 ≤ N n →
        ∀ t : ℝ, (k : ℝ) ≤ t → t ≤ (k : ℝ) + 1 → ∀ y : Yend,
          ‖g (aBase, n) (enc (t, y))‖ ≤ 2) →
      (∀ i, ∀ t : ℝ, (aBase : ℝ) + 1 ≤ t → ∀ y : Yend,
        let w := g (aBase, Φ i) (enc (t, y))
        let Q := qOrig (Φ i) t
        5 / 32 ≤ ‖(1 - Q) • (ε₀ • w) + Q • (1 : Quaternion ℝ)‖ ^ 2) →
      (∀ n, ∃ (w : Z₁) (Rend : Fin 4 → Z₁),
        ((⇑(w) =ᵐ[μV] obs n) ∧
        (∑ i, (eLpNorm (⇑(Rend i)) 2 (volume.restrict U)).toReal) = (∑ i, ‖Rend i‖) ∧
        (∑ i, ‖Rend i‖) ≤ K * Real.sqrt (Dend n) ∧
        (∀ φ : E4 → Quat,
          ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ V →
          let u := fun i => D (A n) B i φ
          (∀ i, MemLp (u i) 2 μV) ∧
          (∀ i, (∫ x, ⟪Rend i x, φ x⟫_ℝ ∂μV) +
            (∫ x, ⟪w x, u i x⟫_ℝ ∂μV) = 0) ∧
          Integrable (fun z => ∑ i, ∑ j, g₀ i j z * ⟪Rend i z, u j z⟫_ℝ) μV ∧
          (∫ x, ∑ i, ∑ j, g₀ i j x * ⟪Rend i x, u j x⟫_ℝ ∂μV) = 0))) →
      let W₀ := fun n z => ε₀ • frame z (g (aBase, dIdx n) (χ n z))
      let V₀ := fun n z => (1 - q n z) • W₀ n z + q n z • (1 : Quat)
      let P₀ := fun n z => ‖V₀ n z‖⁻¹ • V₀ n z
      (∀ n, ∀ᵐ z ∂volume.restrict V,
        DifferentiableAt ℝ (P₀ n) z → ‖P₀ n z‖ = 1 →
        ∀ l : Fin 4, matrixRead (T i (B' n) (α z) (fun _ => t • L (e l))) =
          ρQ (c n • (-((d l (P₀ n) z + B l z * P₀ n z - P₀ n z * A n l z) * star (P₀ n z))))) →
      (∀ ρ : ℕ → ℕ, StrictMono ρ →
          ∀ Z : Set (Completion.Ambient disk), x₀ ∈ interior Z →
            ¬ (∀ j : Fin (k+1), ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m n : ℕ,
              N ≤ m → N ≤ n →
              eLpNorm (fun p => (y' (ρ m)).val j p - (y' (ρ n)).val j p)
                2 (μ.restrict ((fun p : P => p.val) ⁻¹' Z)) < ENNReal.ofReal ε)) → False := the_early_gauge_or_the_late_scaled_perturbation_alone_suffices.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTheActualEarlyGaugeOrLateScaledPerturbationSufficesForTheSameEscape
