import KnotHolonomy.ProofExecution20261113.OriginalTheActualEarlyGaugeOrLateScaledPerturbationSufficesForTheSameEscape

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
open OriginalTheActualEarlyGaugeOrLateScaledPerturbationSufficesForTheSameEscape

namespace KnotHolonomy.ProofExecution20261113.OriginalOnlyThePhysicalHeightOnThePuncturedWindowEntersTheContradiction

universe u

private theorem heightGerm {V W : Set E4} {s s' : E4 → ℝ}
    (hVW : V ⊆ W) (hW : IsOpen W) (heq : EqOn s' s W)
    (Q : E4 → ℝ → Quat) :
    ∀ᵐ z ∂volume.restrict V, (fun x => Q x (s' x)) =ᶠ[𝓝 z] (fun x => Q x (s x)) := by
  apply ae_restrict_of_ae_restrict_of_subset hVW
  filter_upwards [ae_restrict_mem hW.measurableSet] with z hz
  filter_upwards [hW.mem_nhds hz] with x hx
  exact congrArg (Q x) (heq hx)

private theorem physicalJet {z : E4} {P' P : E4 → Quat}
    (h : P' =ᶠ[𝓝 z] P) (hd : DifferentiableAt ℝ P z) (hu : ‖P z‖ = 1) :
    DifferentiableAt ℝ P' z ∧ ‖P' z‖ = 1 ∧ P' z = P z ∧
      ∀ l : Fin 4, fderiv ℝ P' z (EuclideanSpace.single l (1 : ℝ)) =
        fderiv ℝ P z (EuclideanSpace.single l (1 : ℝ)) := by
  have hv : P' z = P z := h.eq_of_nhds
  refine ⟨hd.congr_of_eventuallyEq h, hv.symm ▸ hu, hv, ?_⟩
  intro l
  rw [h.fderiv_eq]

theorem only_the_physical_height_on_the_punctured_window_enters_the_contradiction :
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
      ∀ (s s' : E4 → ℝ), EqOn s' s W → ContDiffOn ℝ ∞ s U →
      MapsTo s U (Ioo (5 / 2 : ℝ) (129 / 32)) →
      let θ := fun t : ℝ => tailCutoff (25 / 2) (4 * t)
      let qOrig := fun (m : ℕ) (t : ℝ) =>
        (∑ k ∈ Finset.range (m + 1), θ (t - (((N m - (m + 1) - 3 : ℕ) : ℝ) + (k : ℝ)) + 3)) /
          ((m + 1 : ℕ) : ℝ)
      let q := fun n z => qOrig (dIdx n) (s' z + (j n : ℝ) - 3)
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
      (∀ n z, z ∈ W → (π₀ n z).1 = s' z + (j n : ℝ) - 3) →
      (∀ n ≥ aBase, ∀ k : ℕ, aBase + 1 ≤ k → k + 3 ≤ N n →
        ∀ t : ℝ, (k : ℝ) ≤ t → t ≤ (k : ℝ) + 1 → ∀ y : Yend,
          1 / 2 ≤ ‖g (aBase, n) (enc (t, y))‖ ∧ ‖g (aBase, n) (enc (t, y))‖ ≤ 2) →
      (∀ i,
        let Q := qOrig (Φ i)
        let H := fun t y => (1 - Q t) • (ε₀ • g (aBase, Φ i) (enc (t, y))) + Q t • (1 : Quat)
        let p := fun t y => ‖H t y‖⁻¹ • H t y
        ContDiff ℝ ∞ Q ∧
        (∀ t : ℝ, (aBase : ℝ) + 1 ≤ t → ∀ y : Yend,
          5 / 32 ≤ ‖H t y‖ ^ 2 ∧ ‖H t y‖ ≤ 2 ∧ ‖p t y‖ = 1)) →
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
    len j₀ hcase s s' heq hs hsU θ qOrig q hW enc raw gRead
    _ henc hread hχ hframe ha hπ hnorm hsafe htable W₀ V₀ P₀ hMatrix hbad
  have htime : ∀ n z, z ∈ W → (π₀ n z).1 = s z + (j n : ℝ) - 3 := by
    intro n z hz
    rw [hπ n z hz, heq hz]
  refine the_early_gauge_or_the_late_scaled_perturbation_alone_suffices
    S hG hν hOrder i L t R α haxis hvalid ht hα hball hDomain
    y' B' x₀ hbase hPhys ρQ split U hU hx hUB
    ε hε G₁ ρ B hG₁ hpos hρ hB hG₀ hρ₀ hflat A a hphys hρpos hBim
    W hVW hWU hfull Yend νY aBase b' N Φ σ j π₀ frame vrow c
    hΦ hσ haΦ hN K hK hD hc ε₀ he hcase
    s hs hsU hW enc raw gRead henc hread hχ hframe ha htime
    (fun n hn k hk hk' t ht ht' y => (hnorm n hn k hk hk' t ht ht' y).2)
    (fun m t ht y => ((hsafe m).2 t ht y).1)
    htable ?_ hbad
  intro n
  let blend := fun (x : E4) (r : ℝ) =>
    let w := qOrig (dIdx n) (r + (j n : ℝ) - 3)
    (1 - w) • W₀ n x + w • (1 : Quat)
  let Q := fun x r => ‖blend x r‖⁻¹ • blend x r
  let Ps := fun x => Q x (s x)
  have hloc : ∀ᵐ z ∂volume.restrict V, P₀ n =ᶠ[𝓝 z] Ps :=
    heightGerm hVW hW heq Q
  filter_upwards [hloc, hMatrix n] with z hnear htest
  intro hd hu l
  obtain ⟨hd', hu', hv, hj⟩ := physicalJet hnear hd hu
  have hslot : d l (P₀ n) z = d l Ps z := hj l
  have h := htest hd' hu' l
  rw [hslot, hv] at h
  exact h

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
      ∀ (s s' : E4 → ℝ), EqOn s' s W → ContDiffOn ℝ ∞ s U →
      MapsTo s U (Ioo (5 / 2 : ℝ) (129 / 32)) →
      let θ := fun t : ℝ => tailCutoff (25 / 2) (4 * t)
      let qOrig := fun (m : ℕ) (t : ℝ) =>
        (∑ k ∈ Finset.range (m + 1), θ (t - (((N m - (m + 1) - 3 : ℕ) : ℝ) + (k : ℝ)) + 3)) /
          ((m + 1 : ℕ) : ℝ)
      let q := fun n z => qOrig (dIdx n) (s' z + (j n : ℝ) - 3)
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
      (∀ n z, z ∈ W → (π₀ n z).1 = s' z + (j n : ℝ) - 3) →
      (∀ n ≥ aBase, ∀ k : ℕ, aBase + 1 ≤ k → k + 3 ≤ N n →
        ∀ t : ℝ, (k : ℝ) ≤ t → t ≤ (k : ℝ) + 1 → ∀ y : Yend,
          1 / 2 ≤ ‖g (aBase, n) (enc (t, y))‖ ∧ ‖g (aBase, n) (enc (t, y))‖ ≤ 2) →
      (∀ i,
        let Q := qOrig (Φ i)
        let H := fun t y => (1 - Q t) • (ε₀ • g (aBase, Φ i) (enc (t, y))) + Q t • (1 : Quat)
        let p := fun t y => ‖H t y‖⁻¹ • H t y
        ContDiff ℝ ∞ Q ∧
        (∀ t : ℝ, (aBase : ℝ) + 1 ≤ t → ∀ y : Yend,
          5 / 32 ≤ ‖H t y‖ ^ 2 ∧ ‖H t y‖ ≤ 2 ∧ ‖p t y‖ = 1)) →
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
                2 (μ.restrict ((fun p : P => p.val) ⁻¹' Z)) < ENNReal.ofReal ε)) → False := only_the_physical_height_on_the_punctured_window_enters_the_contradiction.{u}

end KnotHolonomy.ProofExecution20261113.OriginalOnlyThePhysicalHeightOnThePuncturedWindowEntersTheContradiction
