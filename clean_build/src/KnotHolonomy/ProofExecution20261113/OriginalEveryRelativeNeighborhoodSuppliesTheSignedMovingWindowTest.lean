import KnotHolonomy.ProofExecution20261113.OriginalTheOneSignedPhysicalCenterCanBeConsumedOnTheFixedMiddleBand
import Pro002Resume.OriginalEndJointRankOneCoefficients

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 159000
set_option maxHeartbeats 1510000000
set_option synthInstance.maxHeartbeats 5000000
set_option synthInstance.maxSize 8100
set_option linter.style.haveILetI false

open Set Filter MeasureTheory Function Bundle Manifold
open scoped _root_.Topology EuclideanSpace Manifold BigOperators ContDiff InnerProductSpace Classical Matrix Matrix.Norms.Elementwise
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development KnotHolonomy.Dots.Development.ImmersedCobordism
open SphereIntegration SingularAnalysis ManifoldConnections GaugeGeometry
open KnotHolonomy.Analysis.SU2AngularConnection
open KnotHolonomy.FullContracts20261013 ASDSectors
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open OriginalASDDataToCoulombQuotient OriginalASDLinearizationToNativeFredholm
open OriginalThreeNativeWeakCurvaturesReadOneActualFiniteEndStrip
open OriginalThreeNativeWeakCurvaturesSplitOverTheirActualUncutEnds
open Pro002Resume.OriginalEndSmoothMap Pro002Resume.OriginalEndMapDerivative
open Pro002Resume.OriginalEndJointNativeDirections
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (bracket matrixRead)
open OriginalASDRegularSourcePRO002OrdinaryAffineMeasure
open OriginalASDRegularSourcePRO002OrdinaryAnchoredHomRead
open OriginalASDRegularSourcePRO002RealizationNativeSubmodules
open OriginalRegularAndBranchedGermsTransportTheSamePhysicalRowsAndAllSectionValues (SameOriginalChartRows)
open CovariantSobolev CobordismPerturbations
open OriginalASDRegularSourcePRO002NativeEndFiberRead
open Pro002Resume.OriginalEndJointRankOneCoefficients
open scoped ENNReal
open OriginalFullWeakCurvatureDeterminesOnePhysicalWindowAtEveryBasePoint (SameFullPhysicalInput)
local notation "E4" => AffineSpace4
open OriginalDeckConnectionHasItsActualSmallEnergyCoulombGauge (integerDeck)
open OriginalUnweightedCoreCurvaturesConvergeOnTheirActualSignedEndPieces
open KnotHolonomy.Analysis.SU2BoundaryPlane (SU2)
open KnotHolonomy.FullContracts20261013.FloerConstruction.SmoothFlat
open OriginalFullPerturbedBodyHasItsActualEnergyControl
open KnotHolonomy.FullContracts20261013.ASDGeometry (pairFirst pairSecond)
open FourCoordinatePhysicalHodgeCoefficients (physicalHodgeCoefficient)
open OriginalCoulombGaugeHasItsActualFourCoordinateRows (Gram)
open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (Ball)
open OriginalLocalWeakSixJetsHaveTheirActualSupportedApproximation (weakSixLocalDirection)
open OriginalFiniteDimensionalGaugeReadingsKeepEveryStrongLocalWordUnderTheActualSmoothProducts (StrongReadAt)
open OriginalTheOneSignedPhysicalCenterCanBeConsumedOnTheFixedMiddleBand
local notation "Quat" => Quaternion ℝ

local notation "ℍᵣ" => Quaternion ℝ

namespace KnotHolonomy.ProofExecution20261113.OriginalEveryRelativeNeighborhoodSuppliesTheSignedMovingWindowTest

universe u

private theorem select_vanishing_samples (P : ℕ → E4 → Prop)
    (h : ∀ δ : ℝ, 0 < δ → ∀ᶠ n in atTop,
      ∃ z ∈ Metric.closedBall (0 : E4) δ, P n z) :
    ∃ z : ℕ → E4, Tendsto z atTop (𝓝 0) ∧ ∀ᶠ n in atTop, P n (z n) := by
  let A := fun n => {z : E4 | P n z}
  let r := fun n : ℕ => 1 / ((n : ℝ) + 1)
  have hr : Tendsto r atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have pick : ∀ n, ∃ z : E4, (A n).Nonempty →
      P n z ∧ dist 0 z < Metric.infDist 0 (A n) + r n := by
    intro n
    by_cases hn : (A n).Nonempty
    · have hrn : 0 < r n := by unfold r; positivity
      obtain ⟨z, hz, hd⟩ := (Metric.infDist_lt_iff hn).mp
        (lt_add_of_pos_right (Metric.infDist 0 (A n)) hrn)
      exact ⟨z, fun _ => ⟨hz, hd⟩⟩
    · exact ⟨0, fun ha => (hn ha).elim⟩
  choose z hz using pick
  refine ⟨z, Metric.tendsto_nhds.mpr ?_, ?_⟩
  · intro δ hδ
    filter_upwards [h (δ / 2) (half_pos hδ), hr.eventually_lt_const (half_pos hδ)]
      with n hn hrn
    obtain ⟨w, hw, hp⟩ := hn
    have hw' : dist 0 w ≤ δ / 2 := by rw [dist_comm]; exact Metric.mem_closedBall.mp hw
    have hdist := Metric.infDist_le_dist_of_mem (x := (0 : E4)) (show w ∈ A n from hp)
    rw [dist_comm]
    exact ((hz n ⟨w, hp⟩).2.trans_le
      (add_le_add (hdist.trans hw') (le_of_lt hrn))).trans_eq (add_halves δ)
  · filter_upwards [h 1 zero_lt_one] with n hn
    obtain ⟨w, _, hp⟩ := hn
    exact (hz n ⟨w, hp⟩).1

theorem every_relative_neighborhood_supplies_the_signed_moving_window_test :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
      (S : ASDSetup.Raw.{u} disk ν omega),
    letI := S.completion.ambientT2
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI : MeasurableSpace (NativeP S) := borel _
    let P := NativeP S
    let Bundle₀ := S.bundle
    let J := S.adjoint
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    let H := ASDAdjoint.CovariantTensor Bundle₀ 1
    let Phys := fun (x : S.Configuration) (h : H) =>
      ASDDomains.PhysicalRealization Bundle₀ J S.atlas S.metricData.metric S.measure
        S.reference.val.val S.nativeAdjoint 1 (S.order - 1) (fun _ => 1) x h
    let G := S.completion
    let I := P ⊕ Completion.Surface disk
    let chartAt := fun s => (S.atlas.charts s).chart
    let base := fun i : I => Sum.elim (fun a : P => a.val) (Completion.surfaceMap disk) i
    let ctr := fun i : I => Sum.elim (fun a : P => extChartAt (𝓡 4) a a)
      (fun s => (chartAt s).chart.symm (Completion.surfaceMap disk s)) i
    let trivAt := fun a : P => trivializationAt ASDAdjoint.AdjointModel (ASDAdjoint.Fiber S.bundle) a
    let valid := fun i : I => Sum.elim
      (fun a : P => (extChartAt (𝓡 4) a).target ∩
        ((extChartAt (𝓡 4) a).symm ⁻¹' (trivAt a).baseSet))
      (fun s => ASDGeometry.uniformizingSource G ν (chartAt s)) i
    let Amb := Completion.Ambient disk
    let X := Model 4
    ∀ hG : S.GeometryConditions, S.BoundaryIsFlat → 1 < ν →
    ∀ (e : Bool) (ψ : Matrix2 →L[ℝ] Quaternion ℝ),
      (∀ A : Matrix2, ψ A =
        (⟨(A 0 0).re, (A 0 0).im, (A 0 1).re, (A 0 1).im⟩ : Quaternion ℝ)) →
    let Y := EndBase K e
    ∀ Good : H → ℝ → ℝ → ℝ → (ℝ × Y → Quaternion ℝ × PiLp 2 (fun _ : Fin 4 => Quaternion ℝ)) → Prop,
    (∀ (c : NativeEndCylinder K e ≃ₜ ↥(nativeEndRegion S.completion e)),
      ActualUncutEndRead S e c →
      let j := fun x : NativeEndCylinder K e => (c x).val
      let dEnd := endTimeProduct K e
      let Uend := nativeEndRegion S.completion e
      ∃ θ : NativeP S → ℝ × EndBase K e,
        Measurable θ ∧ (∀ x, θ (j x) = dEnd x) ∧
        IsOpen Uend ∧ ContinuousOn θ Uend ∧
      let m := ASDGeometry.openEndMap (d := disk) e
      let X₀ := ↥(Set.Icc (3 : ℝ) 4) × EndBase K e
      let Y₀ := ↥(Set.Icc (3 : ℝ) 4) × UnitS3
      let ι := fun x : X₀ => ((x.1, x.2.val) : Y₀)
      let Fend : Y₀ → Amb := fun y =>
        m (y.2, ⟨y.1.val, lt_of_lt_of_le (by norm_num : (0 : ℝ) < 3) y.1.property.1⟩)
      let _u : X₀ → P := fun x =>
        (c (x.2, ⟨x.1.val, lt_of_lt_of_le (by norm_num : (1 : ℝ) < 3) x.1.property.1⟩)).val
      ∀ p : Y₀, p ∈ closure (Set.range ι) →
        actualCompletedHeight disk (Fend p) ∈ Set.Icc (3 : ℝ) 4 ∧
        Fend p ∈ Set.range m ∧
        ∀ i : I, base i = Fend p →
        ∀ (L : X ≃L[ℝ] X) (t R : ℝ) (α : X ≃ₜ X),
          (∀ s, i = .inr s → ASDGeometry.normalProjection (ctr i) = 0) →
          0 < R →
          Metric.closedBall (ctr i) R ⊆ valid i →
          0 < t → (∀ z, α z = L (L.symm (ctr i) + t • z)) →
          α '' Metric.closedBall (0 : X) 1 ⊆ Metric.ball (ctr i) R →
          let charts := fun s => S.atlas.charts s
          let coord := fun a : P => extChartAt (𝓡 4) a
          let c₀ := ctr i
          let Ω := Metric.ball c₀ R
          let _Wphys : Set P := Sum.elim
            (fun a : P => (coord a).source ∩ ((coord a) ⁻¹' Ω))
            (fun s => {p : P | p.val ∈ (charts s).chart.chart.target ∧
              dist ((charts s).chart.chart.symm p.val) c₀ < R}) i
          let D := Sum.elim (fun a : P => (coord a).target)
            (fun s => ASDAdjoint.OffAxisSource (G := G) ν (charts s).chart) i
          let _d := Sum.elim (fun a : P => AdjointCoordinateDensity.density G S.metricData.metric a)
            (fun s => actualNormalizedCoverDensity ν (S.metricData.surfaceMetrics s)
              (S.metricData.normalConnections s)) i

          let ord := fun j : P ⊕ Completion.Surface disk => Sum.elim (fun _ => 1) (fun _ => ν) j
          let above := fun (j : P ⊕ Completion.Surface disk) (z : Model 4) (q : P) =>
            Sum.elim (fun a : P => (coord a).symm z = q)
              (fun s => ∃ hz : z ∈ ASDAdjoint.OffAxisSource (G := G) ν (charts s).chart,
                ASDAdjoint.coverPoint ν (charts s).chart ⟨z, hz⟩ = q) j
          (∀ k z, α (integerDeck (ord i) k z) = c₀ + integerDeck (ord i) k (α z - c₀)) →
          let mid := {p : P |
            (p.val ∈ Set.range (ASDGeometry.openEndMap (d := disk) e) ∧
              1 < actualCompletedHeight disk p.val) ∧
            5 / 2 < actualCompletedHeight disk p.val ∧
            actualCompletedHeight disk p.val < 129 / 32}
          (∀ z ∈ Metric.closedBall (0 : Model 4) 1, ∀ p, above i (α z) p → p ∈ mid) →
          ∀ T : Set (Model 4), IsOpen T → 0 ∈ T → T ⊆ Metric.closedBall 0 (1 / 4) →
          t < 1 →
        let F := ℝ × Model 3
        let st := fun y : Y =>
          stereographic' 3 (ASDGeometry.endKnot (K := K) e (1 : Circle)) y.val
        let eᵢ := fun i : Fin 4 => EuclideanSpace.single i (1 : ℝ)
        ∀ (y : ℕ → S.Configuration) (Fraw : ℕ → ASDClosedGraph.TwoForm S.bundle)
          (sgn : ℝ) (g : E4 → Matrix (Fin 4) (Fin 4) ℝ)
          (A : ℕ → Fin 4 → E4 → ASDAdjoint.AdjointModel)
          (D₀ : ℕ → Fin 4 → Fin 4 → E4 → ASDAdjoint.AdjointModel),
        SameFullPhysicalInput S y Fraw hG i R sgn g A D₀ →
          let P₀ := Matrix.of (fun i j : Fin 4 => (L (eᵢ j)) i)
          let Glocal := fun z => P₀ᵀ * (g (α z) * P₀)
          Glocal 0 = 1 → ContDiffOn ℝ ∞ Glocal T → (∀ z ∈ T, (Glocal z).PosDef) →
              SameOriginalChartRows S y i R A →
          let Z₀ := {z : Model 4 | ASDGeometry.normalProjection z = 0}
          ∃ density : E4 → ℝ, density 0 = 1 ∧
            ContDiffOn ℝ ∞ density T ∧ (∀ z ∈ T, 0 < density z) ∧
            ∃ C : ℝ≥0∞, C ≠ (⊤ : ℝ≥0∞) ∧
                ∃ split : X ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin 2) × ℂ),
                  let Z := {z : X | (WithLp.ofLp (split z)).2 = 0}
                  Z = Z₀ ∧ volume Z = 0 ∧
                  ∃ ρ : ℝ, 0 < ρ ∧
                    let U := Metric.ball (0 : X) ρ
                    let V := U \ Z
                    let W := U ∩ α ⁻¹' D
                    U ⊆ T ∧
                    IsOpen V ∧ IsOpen W ∧ V ⊆ W ∧ W ⊆ U ∧
                    volume.restrict V = volume.restrict U ∧
                    ∀ t₀ : ℕ → ℕ, (∀ n, 3 ≤ t₀ n) →
                    let a := fun n => (t₀ n : ℝ) - 1
                    let b := fun n => (t₀ n : ℝ) + 2
              let s := fun n => ((t₀ n - 3 : ℕ) : ℝ)
              ∀ f : ℕ → P → P,
              (∀ n, ContMDiffOn (𝓡 4) (𝓡 4) ∞ (f n) Uend) →
              (∀ n (z : UnitS3 × Completion.PositiveTime), 1 < z.2.val →
                ∀ hz : ASDGeometry.openEndMap (d := disk) e z ∉ Set.range (Completion.surfaceMap disk),
                  (f n (ASDGeometry.endPoint S.completion e z hz)).val =
                    ASDGeometry.openEndMap (d := disk) e
                      (originalCylinderTimeShift (s n) (Nat.cast_nonneg _) z)) →
              ∀ (ρ₀ : Quaternion ℝ →L[ℝ] Matrix2),
                (∀ q : Quaternion ℝ,
                  ρ₀ q 0 0 = (q.re : ℂ) + (q.imI : ℂ) * Complex.I ∧
                  ρ₀ q 0 1 = (q.imJ : ℂ) + (q.imK : ℂ) * Complex.I ∧
                  ρ₀ q 1 0 = -star (ρ₀ q 0 1) ∧ ρ₀ q 1 1 = star (ρ₀ q 0 0)) →
              ∀ F₀ : ℕ → Fin 4 → E4 → ASDAdjoint.AdjointModel,
                (∀ n, ∀ᵐ z ∂(volume.restrict (Metric.closedBall 0 (1 / 4))), ∀ j,
                  F₀ n j z = t • ∑ k : Fin 4, (L (eᵢ j)).ofLp k • A n k (α z)) →
              let band := {p : P | p ∈ Uend ∧ 5 / 2 < actualCompletedHeight disk p.val ∧
                actualCompletedHeight disk p.val < 129 / 32}
              ∀ B A₁ : ℕ → H, (∀ n, Phys (y n) (B n)) →
                (∀ n, ∀ p ∈ band, B n p =
                  originalActualAdjointTensorPullback S.bundle S.adjoint e (f n) (A₁ n) p) →
                let Aq := fun n j z => ψ (ASDAdjoint.modelMatrix (F₀ n j z))
                (∀ n i, ContinuousOn (Aq n i) T) →
                let dir := fun (j : Fin 4) (f : E4 → Quaternion ℝ) z => fderiv ℝ f z (eᵢ j)
                ∃ (Bc : Fin 4 → E4 → Quaternion ℝ)
                  (frame : E4 → Quaternion ℝ ≃ₗᵢ[ℝ] Quaternion ℝ)
                  (π₀ : ℕ → E4 → ℝ × Y),
                  let χ := fun (n : ℕ) (z : E4) => ((π₀ n z).1, st (π₀ n z).2)
                  (∀ j, ContDiffOn ℝ ∞ (Bc j) T ∧ ∀ z, (Bc j z).re = 0) ∧
                  (∀ z ∈ T, ∀ j k,
                    dir j (Bc k) z - dir k (Bc j) z + Bc j z * Bc k z - Bc k z * Bc j z = 0) ∧
                  (∀ n, ∀ z ∈ W, ∀ J : E4 ≃L[ℝ] F,
                    ContDiffAt ℝ 1 (J.symm ∘ χ n) z ∧
                      (fderiv ℝ (J.symm ∘ χ n) z).IsInvertible) ∧
                  (∀ x : Quaternion ℝ, ContinuousOn (fun z => frame z x) W) ∧
                  (∀ n, MapsTo (π₀ n) W (Ioo (a n) (b n) ×ˢ univ)) ∧
                    (∀ z ∈ W, frame z 1 = 1) ∧
                    (∀ δ : ℝ, 0 < δ → ∃ H : Set Y₀, IsOpen H ∧ p ∈ H ∧
                      ∀ x : X₀, ι x ∈ H →
                        ∃ z ∈ Metric.closedBall (0 : E4) δ, z ∈ W ∧
                          ∀ n, π₀ n z = (x.1.val + s n, x.2)) ∧
                  (∃ M : E4 → Matrix (Fin 4) (Fin 4) ℝ,
                    (∀ z ∈ W, ∀ j, ∑ k, (M z k j) ^ 2 ≤ (2 : ℝ) ^ 2) ∧
                    (∀ z ∈ W, (M z)ᵀ * M z = t ^ 2 • Glocal z) ∧
                    letI : ∀ q : P, NormedAddCommGroup (Bundle₀.Fiber q) :=
                      fun q => ASDSectors.FramedSU2Bundle.normedFiber Bundle₀ q
                    letI : ∀ q : P, InnerProductSpace ℂ (Bundle₀.Fiber q) :=
                      fun q => ASDSectors.FramedSU2Bundle.hermitianFiber Bundle₀ q
                    letI : ∀ q : P, NormedSpace ℝ (Bundle₀.Fiber q) :=
                      fun q => ASDSectors.FramedSU2Bundle.realNormedFiber Bundle₀ q
                    letI : ∀ q : P, IsScalarTower ℝ ℂ (Bundle₀.Fiber q) :=
                      fun q => ASDSectors.FramedSU2Bundle.scalarTower Bundle₀ q
                    letI : ∀ q : P, FiniteDimensional ℂ (Bundle₀.Fiber q) :=
                      fun q => ASDAdjoint.fiberFiniteDimensional Bundle₀ q
                    letI : ∀ q : P, CompleteSpace (Bundle₀.Fiber q) :=
                      fun q => ASDAdjoint.fiberCompleteSpace Bundle₀ q
                    letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber Bundle₀ q) :=
                      fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (Bundle₀.Fiber q)))
                    letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber Bundle₀ q) :=
                      fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (Bundle₀.Fiber q)))
                    letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber Bundle₀ q) :=
                      fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (Bundle₀.Fiber q)))
                    let toQ := ψ.comp SU2HilbertTrace.toMatrix
                    let pos (t : ℝ) : Completion.PositiveTime :=
                      ⟨max 1 t, zero_lt_one.trans_le (le_max_left 1 t)⟩
                    let row (T : ASDAdjoint.CovariantTensor Bundle₀ 1) (p : ℝ × Y) :=
                      actualEndRankOneCoefficients Bundle₀ e (ν : ℝ) 1 T (p.2, pos p.1)
                    let Xend (T : ASDAdjoint.CovariantTensor Bundle₀ 1) (p : ℝ × Y) :
                        PiLp 2 (fun _ : Fin 4 => Quaternion ℝ) :=
                      WithLp.toLp 2 (fun i : Fin 4 => toQ (row T p i))
                    (∀ᵐ z ∂volume.restrict W, ∀ n j,
                      Aq n j z - Bc j z =
                        ∑ k, M z k j • frame z (Xend (A₁ n) (π₀ n z) k))) ∧
                  ∀ (n : ℕ) (a₀ b₀ err : ℝ) (v : ℝ × Y → Quaternion ℝ × PiLp 2 (fun _ : Fin 4 => Quaternion ℝ)),
                    Good (A₁ n) a₀ b₀ err v → a₀ ≤ a n → b n ≤ b₀ →
                    let τ := volume.restrict V
                    let m₀ := ((volume : Measure ℝ).restrict (Icc a₀ b₀)).prod (endBaseVolume K ν e)
                    let Z₁ := Lp ℍᵣ 2 τ
                    (∃ W₁ b' : Z₁, ∃ R : Fin 4 → Z₁,
                    (∀ i, MemLp (⇑(R i)) 2 τ) ∧ MemLp (⇑W₁) 2 τ ∧
                    (⇑W₁ =ᵐ[τ] fun u => frame u ((v (π₀ n u)).1)) ∧
                    (∀ᵐ z ∂τ, ‖b' z‖ = 1) ∧
                    ‖W₁ - b'‖ ^ 2 ≤ C.toReal * (125 * err) ∧
                    (∑ i, (eLpNorm (⇑(R i)) 2 (volume.restrict U)).toReal) ≤
                      16 * (2 : ℝ) * C.toReal ^ (1 / 2 : ℝ) * Real.sqrt (25 * err) ∧
                    (∑ i, (eLpNorm (⇑(R i)) 2 (volume.restrict U)).toReal) = (∑ i, ‖R i‖) ∧
                    (∑ i, ‖R i‖) ≤ 16 * (2 : ℝ) * C.toReal ^ (1 / 2 : ℝ) *
                      Real.sqrt (∫ p in {p : ℝ × Y | |p.1 - (t₀ n : ℝ)| ≤ 2}, ‖(v p).2‖ ^ 2 ∂m₀) ∧
                    ((∀ᵐ z ∂τ, b₀ - 6 ≤ (π₀ n z).1) →
                      (1 + b₀ - a₀) * ‖W₁ - b'‖ ^ 2 ≤ C.toReal * (216 * Real.exp 6 * err)) ∧
                    (∀ n₂ N₂ : ℕ, a₀ ≤ (n₂ : ℝ) → n₂ + (n₂ + 1) + 12 + (n₂ + 1) ^ 6 ≤ N₂ →
                      (N₂ : ℝ) - 1 < b₀ → N₂ - (n₂ + 1) - 3 ≤ t₀ n → t₀ n < N₂ - 3 →
                      let L : ℝ := ↑(n₂ + 1 : ℕ)
                      L * (∑ i, ‖(L ^ 2) • R i‖) ≤ 16 * (2 : ℝ) * C.toReal ^ (1 / 2 : ℝ) *
                        Real.sqrt (25 * err)) ∧
                    ∀ φ : E4 → ℍᵣ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ V →
                    let u := fun i z => fderiv ℝ φ z (eᵢ i) + Bc i z * φ z - φ z * Aq n i z
                    let g₁ := fun i j z => density z * (Glocal z)⁻¹ j i
                    (∀ i, MemLp (u i) 2 τ) ∧
                    (∀ i, (∫ x, ⟪R i x, φ x⟫_ℝ ∂τ) + (∫ x, ⟪W₁ x, u i x⟫_ℝ ∂τ) = 0) ∧
                    Integrable (fun z => ∑ i, ∑ j, g₁ i j z * ⟪R i z, u j z⟫_ℝ) τ ∧
                    (∫ z, ∑ i, ∑ j, g₁ i j z * ⟪R i z, u j z⟫_ℝ ∂τ) = 0)) →
    ∀ (c : NativeEndCylinder K e ≃ₜ ↥(nativeEndRegion S.completion e)),
      ActualUncutEndRead S e c →
      let Uend := nativeEndRegion S.completion e
      let μ₀ := S.measure
      let plus := ASDClosedGraph.selfDualPart Bundle₀ S.metricData.metric
      let m := ASDGeometry.openEndMap (d := disk) e
      let Ω := {q : Completion.Ambient disk | q ∈ Set.range m ∧
        5 / 2 < actualCompletedHeight disk q ∧ actualCompletedHeight disk q < 129 / 32}
      IsOpen Ω →
      let Ω₀ := {q : P | q.val ∈ Ω}
      ∀ (y : ℕ → S.Configuration) (F : ℕ → ASDClosedGraph.TwoForm Bundle₀)
        (f : ℕ → Lp ActualReadVector 2 μ₀) (E₀ : ℝ),
        0 ≤ E₀ → E₀ < 4 * Real.pi^2 →
        (∀ n, sameNativeWeakCurvature S (y n) (F n)) →
        (∀ n, (fun q => f n q) =ᵐ[μ₀] readOriginalFullCurvature S (F n)) →
        (∀ n, ∀ Q ⊆ Ω₀, (∫ q in Q, ‖f n q‖ ^ 2 / 2 ∂μ₀) ≤ E₀) →
        (∀ n, ∀ᵐ q ∂μ₀, q ∈ Ω₀ → readOriginalFullCurvature S (plus (F n)) q = 0) →
        (∀ n, ∀ Q ⊆ Ω₀, (ν : ℝ) * (∫ q in Q, ‖f n q‖ ^ 2 / 2 ∂μ₀) ≤ E₀) →
      ∀ t₀ : ℕ → ℕ, (∀ n, 3 ≤ t₀ n) →
      let a := fun n => (t₀ n : ℝ) - 1
      let b := fun n => (t₀ n : ℝ) + 2
      let s := fun n => ((t₀ n - 3 : ℕ) : ℝ)
      ∀ fshift : ℕ → P → P,
      (∀ n, ContMDiffOn (𝓡 4) (𝓡 4) ∞ (fshift n) Uend) →
      (∀ n (z : UnitS3 × Completion.PositiveTime), 1 < z.2.val →
        ∀ hz : ASDGeometry.openEndMap (d := disk) e z ∉ Set.range (Completion.surfaceMap disk),
          (fshift n (ASDGeometry.endPoint S.completion e z hz)).val =
            ASDGeometry.openEndMap (d := disk) e
              (originalCylinderTimeShift (s n) (Nat.cast_nonneg _) z)) →
      let band := {p : P | p ∈ Uend ∧ 5 / 2 < actualCompletedHeight disk p.val ∧
        actualCompletedHeight disk p.val < 129 / 32}
      ∀ B A₁ : ℕ → H, (∀ n, Phys (y n) (B n)) →
        (∀ n, ∀ p ∈ band, B n p =
          originalActualAdjointTensorPullback S.bundle S.adjoint e (fshift n) (A₁ n) p) →
      ∀ (a₀ b₀ err : ℕ → ℝ) (v : ℕ → ℝ × Y → Quaternion ℝ × PiLp 2 (fun _ : Fin 4 => Quaternion ℝ)),
        (∀ n, Good (A₁ n) (a₀ n) (b₀ n) (err n) (v n)) →
        (∀ n, a₀ n ≤ a n ∧ b n ≤ b₀ n) →
      let X₀ := ↥(Set.Icc (3 : ℝ) 4) × EndBase K e
      ∀ (x₀ : ℕ → X₀) (J₀ : E4 ≃L[ℝ] (ℝ × Model 3)),
      let st := fun y : Y =>
        stereographic' 3 (ASDGeometry.endKnot (K := K) e (1 : Circle)) y.val
      let enc := fun w : ℝ × Y => J₀.symm (w.1, st w.2)
      ∃ s' : ℕ → ℕ, StrictMono s' ∧
      ∃ (split : E4 ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin 2) × ℂ)),
        let normal := fun x : E4 => (WithLp.ofLp (split x)).2
        let Z := {x : E4 | normal x = 0}
        ∃ (U T : Set E4), IsOpen U ∧ (0 : E4) ∈ U ∧ U ⊆ T ∧ T ⊆ Ball ∧
        ∃ R₀ : ℝ, 0 < R₀ ∧
        Metric.closedBall (0 : E4) R₀ ⊆
          {x : E4 | ∀ i : Fin 4, x.ofLp i ∈ Set.Ioo (-Real.pi) Real.pi} ∧
        ∃ ε : ℝ, |ε| = 1 ∧
        ∃ (H : E4 → Gram) (ρ : E4 → ℝ) (B : Fin 4 → E4 → Quaternion ℝ),
          ContDiffOn ℝ ∞ H T ∧ (∀ x ∈ T, (H x).PosDef) ∧
          ContDiffOn ℝ ∞ ρ T ∧ (∀ x ∈ T, 0 < ρ x) ∧
          (∀ i, ContDiffOn ℝ ∞ (B i) T) ∧ (∀ i z, z ∈ T → (B i z).re = 0) ∧
          H 0 = 1 ∧ ρ 0 = 1 ∧
          let d := fun (i : Fin 4) (v : E4 → Quaternion ℝ) (x : E4) =>
            fderiv ℝ v x (EuclideanSpace.single i (1 : ℝ))
          let D := fun (A : Fin 4 → E4 → Quaternion ℝ)
            (i : Fin 4) (v : E4 → Quaternion ℝ) x =>
              d i v x + B i x * v x - v x * A i x
          (∀ x ∈ T, ∀ i j,
            d i (B j) x - d j (B i) x + B i x * B j x - B j x * B i x = 0) ∧
          ∃ (C : Fin 4 → ℕ → E4 → Quaternion ℝ)
            (Aq : ℕ → Fin 4 → E4 → Quaternion ℝ) (Yg : ℕ → E4 → Quaternion ℝ),
          (∀ j, StrongReadAt 3 0 (C j)) ∧
          (∀ n j, ContinuousOn (Aq n j) T ∧ ContinuousOn (C j n) T ∧
            ∀ z ∈ T, (C j n z).re = 0) ∧
          (∀ n, ContDiffOn ℝ 1 (Yg n) T ∧ ∀ z ∈ T,
            ‖Yg n z‖ = 1 ∧ ∀ j, d j (Yg n) z + C j n z * Yg n z = Yg n z * Aq n j z) ∧
          (∀ n, ∃ a : Fin 4 → Fin 4 → E4 → Quaternion ℝ,
            let R := fun z i j =>
              a i j z - a j i z + Aq n i z * Aq n j z - Aq n j z * Aq n i z
            (∀ O : Set E4, IsOpen O → O ⊆ T →
              ∀ i j, MemLp (a i j) 2 (volume.restrict O) ∧
                weakSixLocalDirection O (Aq n j) (a i j) i) ∧
            (∀ᵐ z ∂(volume.restrict T), ∀ p : Fin 6,
              R z (pairFirst p) (pairSecond p) +
                ε • (∑ q : Fin 6, physicalHodgeCoefficient (H z) p q •
                  R z (pairFirst q) (pairSecond q)) = 0)) ∧
          let V := U \ Z
          let μ := (volume : Measure E4).restrict V
          μ = volume.restrict U ∧
          ∃ (W : Set E4) (π₁ : ℕ → E4 → ℝ × EndBase K e) (frame : E4 → Quat ≃ₗᵢ[ℝ] Quat),
            IsOpen W ∧ V ⊆ W ∧ W ⊆ U ∧
            (∀ n, ∀ z ∈ W, ContDiffAt ℝ 1 (enc ∘ π₁ n) z ∧
              (fderiv ℝ (enc ∘ π₁ n) z).IsInvertible) ∧
            (∀ u : Quat, ContinuousOn (fun z => frame z u) W) ∧
            (∃ z : ℕ → E4, Tendsto z atTop (𝓝 0) ∧
              ∀ᶠ n in atTop, z n ∈ W ∧
                ((x₀ (s' n)).1.val + s (s' n), (x₀ (s' n)).2) = π₁ n (z n)) ∧
            ∃ c : ℝ≥0∞, c ≠ (⊤ : ℝ≥0∞) ∧
            (∀ n, MapsTo (π₁ n) V (Ioo (a (s' n)) (b (s' n)) ×ˢ univ)) ∧
            let E := err ∘ s'
            ∀ n, ∃ W₁ b' : Lp Quat 2 μ, ∃ R : Fin 4 → Lp Quat 2 μ,
              (⇑W₁ =ᵐ[μ] fun z => frame z (v (s' n) (π₁ n z)).1) ∧
              (∀ᵐ z ∂μ, ‖b' z‖ = 1) ∧
              ‖W₁ - b'‖ ^ 2 ≤ c.toReal * (125 * E n) ∧
              (∑ i, (eLpNorm (⇑(R i)) 2 (volume.restrict U)).toReal) ≤
                16 * 2 * c.toReal ^ (1 / 2 : ℝ) * Real.sqrt (25 * E n) ∧
              let m₀ := ((volume : Measure ℝ).restrict (Icc (a₀ (s' n)) (b₀ (s' n)))).prod
                (endBaseVolume K ν e)
              (∑ i, (eLpNorm (⇑(R i)) 2 (volume.restrict U)).toReal) = (∑ i, ‖R i‖) ∧
              (∑ i, ‖R i‖) ≤ 16 * (2 : ℝ) * c.toReal ^ (1 / 2 : ℝ) *
                Real.sqrt (∫ p in {p : ℝ × Y | |p.1 - (t₀ (s' n) : ℝ)| ≤ 2}, ‖(v (s' n) p).2‖ ^ 2 ∂m₀) ∧
              ((∀ᵐ z ∂μ, b₀ (s' n) - 6 ≤ (π₁ n z).1) →
                (1 + b₀ (s' n) - a₀ (s' n)) * ‖W₁ - b'‖ ^ 2 ≤ c.toReal * (216 * Real.exp 6 * E n)) ∧
              (∀ n₂ N₂ : ℕ, a₀ (s' n) ≤ (n₂ : ℝ) → n₂ + (n₂ + 1) + 12 + (n₂ + 1) ^ 6 ≤ N₂ →
                (N₂ : ℝ) - 1 < b₀ (s' n) → N₂ - (n₂ + 1) - 3 ≤ t₀ (s' n) → t₀ (s' n) < N₂ - 3 →
                let L : ℝ := ↑(n₂ + 1 : ℕ)
                L * (∑ i, ‖(L ^ 2) • R i‖) ≤ 16 * (2 : ℝ) * c.toReal ^ (1 / 2 : ℝ) *
                  Real.sqrt (25 * E n)) ∧
              ∀ φ : E4 → Quat, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ V →
              (∀ i, MemLp (D (Aq n) i φ) 2 μ) ∧
              (∀ i, (∫ x, ⟪R i x, φ x⟫_ℝ ∂μ) +
                (∫ x, ⟪W₁ x, D (Aq n) i φ x⟫_ℝ ∂μ) = 0) ∧
              Integrable (fun x => ∑ i, ∑ j, (ρ x * (H x)⁻¹ j i) *
                ⟪R i x, D (Aq n) j φ x⟫_ℝ) μ ∧
              (∫ x, ∑ i, ∑ j, (ρ x * (H x)⁻¹ j i) *
                ⟪R i x, D (Aq n) j φ x⟫_ℝ ∂μ) = 0 := by
  intro K disk ν omega S
  letI := S.completion.ambientT2
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI : MeasurableSpace (NativeP S) := borel _
  intro P Bundle₀ J
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  intro H Phys G I chartAt base ctr trivAt valid Amb X hG _hflat hν e ψ hψ Y Good hchoose
    c hc Uend μ₀ plus m Ω hΩ Ω₀ y F f E₀ hE hsmall hy hf hmass hself hweighted
    t₀ ht₀ a b s fshift hsmooth hshift band B A₁ hB hpull a₀ b₀ err v hgood hle
    X₀ x₀ J₀ st enc
  obtain ⟨_θ, _, _, _, _, chooseCenter⟩ := hchoose c hc
  let Y₀ := ↥(Set.Icc (3 : ℝ) 4) × UnitS3
  let ι := fun x : X₀ => ((x.1, x.2.val) : Y₀)
  obtain ⟨p, _, σ, hσ, hlim⟩ :=
    (isCompact_univ : IsCompact (Set.univ : Set Y₀)).tendsto_subseq
      (x := ι ∘ x₀) (fun _ => Set.mem_univ _)
  have hpcl : p ∈ closure (Set.range ι) :=
    mem_closure_of_tendsto hlim (Eventually.of_forall fun n => ⟨x₀ (σ n), rfl⟩)
  obtain ⟨hheight, hrange, windows⟩ := chooseCenter p hpcl
  let Fend : Y₀ → Completion.Ambient disk := fun w =>
    m (w.2, ⟨w.1.val, lt_of_lt_of_le (by norm_num : (0 : ℝ) < 3) w.1.property.1⟩)
  have hp : Fend p ∈ Ω :=
    ⟨hrange, lt_of_lt_of_le (by norm_num : (5 : ℝ) / 2 < 3) hheight.1,
      lt_of_le_of_lt hheight.2 (by norm_num : (4 : ℝ) < 129 / 32)⟩
  -- Choose the signed chart at the physical limit of this particular sequence.
  obtain ⟨i, hi, L, t, R, α, haxis, hR, hvalid, ht, hα, hball, hdeck, hmid,
      T, hopen, hzero, hT, ht₁, sgn, g, A, D₀, hraw, hId, hGlocal, hpd, hrows,
      ρ₀, F₀, hρ₀, hF₀, hAq, σ', hσ', hTB, R₀, hR₀, hbox, ε, hε, C, Yg,
      hstrong, hcont, hgauge, hasd⟩ :=
    the_one_signed_physical_center_can_be_consumed_on_the_fixed_middle_band
      S hG (Nat.zero_lt_one.trans hν) e ψ hψ hΩ y F f E₀ hE hsmall hy hf hmass hself
      hweighted (Fend p) hp σ hσ
  obtain ⟨density, hone, hdensity, hpositive, c₁, hc₁, split, _, _, ρ, hρ, hUT,
      _, hw, hvw, hwu, hμ, slabs⟩ :=
    windows i hi L t R α haxis hR hvalid ht hα hball hdeck hmid T hopen hzero hT ht₁
      y F sgn g A D₀ hraw hId hGlocal hpd hrows
  obtain ⟨Bc, frame, π₀, hBc, hflatB, hπ, hframe, hmap, _, hsample, _, htest⟩ :=
    slabs t₀ ht₀ fshift hsmooth hshift ρ₀ hρ₀ F₀ hF₀ B A₁ hB hpull hAq
  let s' := σ ∘ σ'
  have hs' : StrictMono s' := hσ.comp hσ'
  let eᵢ := fun i : Fin 4 => EuclideanSpace.single i (1 : ℝ)
  let P₀ := Matrix.of (fun i j : Fin 4 => (L (eᵢ j)) i)
  let Glocal := fun z => P₀ᵀ * (g (α z) * P₀)
  let Aq := fun (n : ℕ) j z => ψ (ASDAdjoint.modelMatrix (F₀ (s' n) j z))
  let U := Metric.ball (0 : E4) ρ
  let charts := fun s => S.atlas.charts s
  let Dsrc := Sum.elim (fun a : P => (extChartAt (𝓡 4) a).target)
    (fun s => ASDAdjoint.OffAxisSource (G := G) ν (charts s).chart) i
  let W := U ∩ α ⁻¹' Dsrc
  let π₁ := fun n => π₀ (s' n)
  have hnear : Tendsto (fun n => ι (x₀ (s' n))) atTop (𝓝 p) :=
    hlim.comp hσ'.tendsto_atTop
  obtain ⟨z, hz, heval⟩ := select_vanishing_samples
    (fun n w => w ∈ W ∧ ((x₀ (s' n)).1.val + s (s' n), (x₀ (s' n)).2) = π₁ n w)
    (by
      intro δ hδ
      obtain ⟨O, hO, hpO, hlift⟩ := hsample δ hδ
      filter_upwards [hnear.eventually (hO.mem_nhds hpO)] with n hn
      obtain ⟨w, hw, hwW, hwπ⟩ := hlift (x₀ (s' n)) hn
      exact ⟨w, hw, hwW, (hwπ (s' n)).symm⟩)
  refine ⟨s', hs', split, ?_⟩
  intro normal Z
  refine ⟨U, T, Metric.isOpen_ball, Metric.mem_ball_self hρ, hUT, hTB, R₀, hR₀,
    hbox, ε, hε, Glocal, density, Bc, hGlocal, hpd, hdensity, hpositive,
    fun j => (hBc j).1, fun j z _ => (hBc j).2 z, hId, hone, ?_⟩
  intro d D
  refine ⟨hflatB, C, Aq, Yg, hstrong, hcont, hgauge, hasd, ?_⟩
  intro V μ
  refine ⟨hμ, W, π₁, frame, hw, hvw, hwu, fun n z hz => hπ (s' n) z hz J₀, hframe,
    ⟨z, hz, heval⟩, c₁, hc₁, fun n => (hmap (s' n)).mono_left hvw, ?_⟩
  intro E n
  obtain ⟨W₁, b', R', _, _, hW₁, hb', hdiff, hbound, hlocal⟩ :=
    htest (s' n) (a₀ (s' n)) (b₀ (s' n)) (err (s' n)) (v (s' n))
      (hgood (s' n)) (hle (s' n)).1 (hle (s' n)).2
  exact ⟨W₁, b', R', hW₁, hb', hdiff, hbound, hlocal⟩

private theorem checkedExpected :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
      (S : ASDSetup.Raw.{u} disk ν omega),
    letI := S.completion.ambientT2
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI : MeasurableSpace (NativeP S) := borel _
    let P := NativeP S
    let Bundle₀ := S.bundle
    let J := S.adjoint
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    let H := ASDAdjoint.CovariantTensor Bundle₀ 1
    let Phys := fun (x : S.Configuration) (h : H) =>
      ASDDomains.PhysicalRealization Bundle₀ J S.atlas S.metricData.metric S.measure
        S.reference.val.val S.nativeAdjoint 1 (S.order - 1) (fun _ => 1) x h
    let G := S.completion
    let I := P ⊕ Completion.Surface disk
    let chartAt := fun s => (S.atlas.charts s).chart
    let base := fun i : I => Sum.elim (fun a : P => a.val) (Completion.surfaceMap disk) i
    let ctr := fun i : I => Sum.elim (fun a : P => extChartAt (𝓡 4) a a)
      (fun s => (chartAt s).chart.symm (Completion.surfaceMap disk s)) i
    let trivAt := fun a : P => trivializationAt ASDAdjoint.AdjointModel (ASDAdjoint.Fiber S.bundle) a
    let valid := fun i : I => Sum.elim
      (fun a : P => (extChartAt (𝓡 4) a).target ∩
        ((extChartAt (𝓡 4) a).symm ⁻¹' (trivAt a).baseSet))
      (fun s => ASDGeometry.uniformizingSource G ν (chartAt s)) i
    let Amb := Completion.Ambient disk
    let X := Model 4
    ∀ hG : S.GeometryConditions, S.BoundaryIsFlat → 1 < ν →
    ∀ (e : Bool) (ψ : Matrix2 →L[ℝ] Quaternion ℝ),
      (∀ A : Matrix2, ψ A =
        (⟨(A 0 0).re, (A 0 0).im, (A 0 1).re, (A 0 1).im⟩ : Quaternion ℝ)) →
    let Y := EndBase K e
    ∀ Good : H → ℝ → ℝ → ℝ → (ℝ × Y → Quaternion ℝ × PiLp 2 (fun _ : Fin 4 => Quaternion ℝ)) → Prop,
    (∀ (c : NativeEndCylinder K e ≃ₜ ↥(nativeEndRegion S.completion e)),
      ActualUncutEndRead S e c →
      let j := fun x : NativeEndCylinder K e => (c x).val
      let dEnd := endTimeProduct K e
      let Uend := nativeEndRegion S.completion e
      ∃ θ : NativeP S → ℝ × EndBase K e,
        Measurable θ ∧ (∀ x, θ (j x) = dEnd x) ∧
        IsOpen Uend ∧ ContinuousOn θ Uend ∧
      let m := ASDGeometry.openEndMap (d := disk) e
      let X₀ := ↥(Set.Icc (3 : ℝ) 4) × EndBase K e
      let Y₀ := ↥(Set.Icc (3 : ℝ) 4) × UnitS3
      let ι := fun x : X₀ => ((x.1, x.2.val) : Y₀)
      let Fend : Y₀ → Amb := fun y =>
        m (y.2, ⟨y.1.val, lt_of_lt_of_le (by norm_num : (0 : ℝ) < 3) y.1.property.1⟩)
      let _u : X₀ → P := fun x =>
        (c (x.2, ⟨x.1.val, lt_of_lt_of_le (by norm_num : (1 : ℝ) < 3) x.1.property.1⟩)).val
      ∀ p : Y₀, p ∈ closure (Set.range ι) →
        actualCompletedHeight disk (Fend p) ∈ Set.Icc (3 : ℝ) 4 ∧
        Fend p ∈ Set.range m ∧
        ∀ i : I, base i = Fend p →
        ∀ (L : X ≃L[ℝ] X) (t R : ℝ) (α : X ≃ₜ X),
          (∀ s, i = .inr s → ASDGeometry.normalProjection (ctr i) = 0) →
          0 < R →
          Metric.closedBall (ctr i) R ⊆ valid i →
          0 < t → (∀ z, α z = L (L.symm (ctr i) + t • z)) →
          α '' Metric.closedBall (0 : X) 1 ⊆ Metric.ball (ctr i) R →
          let charts := fun s => S.atlas.charts s
          let coord := fun a : P => extChartAt (𝓡 4) a
          let c₀ := ctr i
          let Ω := Metric.ball c₀ R
          let _Wphys : Set P := Sum.elim
            (fun a : P => (coord a).source ∩ ((coord a) ⁻¹' Ω))
            (fun s => {p : P | p.val ∈ (charts s).chart.chart.target ∧
              dist ((charts s).chart.chart.symm p.val) c₀ < R}) i
          let D := Sum.elim (fun a : P => (coord a).target)
            (fun s => ASDAdjoint.OffAxisSource (G := G) ν (charts s).chart) i
          let _d := Sum.elim (fun a : P => AdjointCoordinateDensity.density G S.metricData.metric a)
            (fun s => actualNormalizedCoverDensity ν (S.metricData.surfaceMetrics s)
              (S.metricData.normalConnections s)) i

          let ord := fun j : P ⊕ Completion.Surface disk => Sum.elim (fun _ => 1) (fun _ => ν) j
          let above := fun (j : P ⊕ Completion.Surface disk) (z : Model 4) (q : P) =>
            Sum.elim (fun a : P => (coord a).symm z = q)
              (fun s => ∃ hz : z ∈ ASDAdjoint.OffAxisSource (G := G) ν (charts s).chart,
                ASDAdjoint.coverPoint ν (charts s).chart ⟨z, hz⟩ = q) j
          (∀ k z, α (integerDeck (ord i) k z) = c₀ + integerDeck (ord i) k (α z - c₀)) →
          let mid := {p : P |
            (p.val ∈ Set.range (ASDGeometry.openEndMap (d := disk) e) ∧
              1 < actualCompletedHeight disk p.val) ∧
            5 / 2 < actualCompletedHeight disk p.val ∧
            actualCompletedHeight disk p.val < 129 / 32}
          (∀ z ∈ Metric.closedBall (0 : Model 4) 1, ∀ p, above i (α z) p → p ∈ mid) →
          ∀ T : Set (Model 4), IsOpen T → 0 ∈ T → T ⊆ Metric.closedBall 0 (1 / 4) →
          t < 1 →
        let F := ℝ × Model 3
        let st := fun y : Y =>
          stereographic' 3 (ASDGeometry.endKnot (K := K) e (1 : Circle)) y.val
        let eᵢ := fun i : Fin 4 => EuclideanSpace.single i (1 : ℝ)
        ∀ (y : ℕ → S.Configuration) (Fraw : ℕ → ASDClosedGraph.TwoForm S.bundle)
          (sgn : ℝ) (g : E4 → Matrix (Fin 4) (Fin 4) ℝ)
          (A : ℕ → Fin 4 → E4 → ASDAdjoint.AdjointModel)
          (D₀ : ℕ → Fin 4 → Fin 4 → E4 → ASDAdjoint.AdjointModel),
        SameFullPhysicalInput S y Fraw hG i R sgn g A D₀ →
          let P₀ := Matrix.of (fun i j : Fin 4 => (L (eᵢ j)) i)
          let Glocal := fun z => P₀ᵀ * (g (α z) * P₀)
          Glocal 0 = 1 → ContDiffOn ℝ ∞ Glocal T → (∀ z ∈ T, (Glocal z).PosDef) →
              SameOriginalChartRows S y i R A →
          let Z₀ := {z : Model 4 | ASDGeometry.normalProjection z = 0}
          ∃ density : E4 → ℝ, density 0 = 1 ∧
            ContDiffOn ℝ ∞ density T ∧ (∀ z ∈ T, 0 < density z) ∧
            ∃ C : ℝ≥0∞, C ≠ (⊤ : ℝ≥0∞) ∧
                ∃ split : X ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin 2) × ℂ),
                  let Z := {z : X | (WithLp.ofLp (split z)).2 = 0}
                  Z = Z₀ ∧ volume Z = 0 ∧
                  ∃ ρ : ℝ, 0 < ρ ∧
                    let U := Metric.ball (0 : X) ρ
                    let V := U \ Z
                    let W := U ∩ α ⁻¹' D
                    U ⊆ T ∧
                    IsOpen V ∧ IsOpen W ∧ V ⊆ W ∧ W ⊆ U ∧
                    volume.restrict V = volume.restrict U ∧
                    ∀ t₀ : ℕ → ℕ, (∀ n, 3 ≤ t₀ n) →
                    let a := fun n => (t₀ n : ℝ) - 1
                    let b := fun n => (t₀ n : ℝ) + 2
              let s := fun n => ((t₀ n - 3 : ℕ) : ℝ)
              ∀ f : ℕ → P → P,
              (∀ n, ContMDiffOn (𝓡 4) (𝓡 4) ∞ (f n) Uend) →
              (∀ n (z : UnitS3 × Completion.PositiveTime), 1 < z.2.val →
                ∀ hz : ASDGeometry.openEndMap (d := disk) e z ∉ Set.range (Completion.surfaceMap disk),
                  (f n (ASDGeometry.endPoint S.completion e z hz)).val =
                    ASDGeometry.openEndMap (d := disk) e
                      (originalCylinderTimeShift (s n) (Nat.cast_nonneg _) z)) →
              ∀ (ρ₀ : Quaternion ℝ →L[ℝ] Matrix2),
                (∀ q : Quaternion ℝ,
                  ρ₀ q 0 0 = (q.re : ℂ) + (q.imI : ℂ) * Complex.I ∧
                  ρ₀ q 0 1 = (q.imJ : ℂ) + (q.imK : ℂ) * Complex.I ∧
                  ρ₀ q 1 0 = -star (ρ₀ q 0 1) ∧ ρ₀ q 1 1 = star (ρ₀ q 0 0)) →
              ∀ F₀ : ℕ → Fin 4 → E4 → ASDAdjoint.AdjointModel,
                (∀ n, ∀ᵐ z ∂(volume.restrict (Metric.closedBall 0 (1 / 4))), ∀ j,
                  F₀ n j z = t • ∑ k : Fin 4, (L (eᵢ j)).ofLp k • A n k (α z)) →
              let band := {p : P | p ∈ Uend ∧ 5 / 2 < actualCompletedHeight disk p.val ∧
                actualCompletedHeight disk p.val < 129 / 32}
              ∀ B A₁ : ℕ → H, (∀ n, Phys (y n) (B n)) →
                (∀ n, ∀ p ∈ band, B n p =
                  originalActualAdjointTensorPullback S.bundle S.adjoint e (f n) (A₁ n) p) →
                let Aq := fun n j z => ψ (ASDAdjoint.modelMatrix (F₀ n j z))
                (∀ n i, ContinuousOn (Aq n i) T) →
                let dir := fun (j : Fin 4) (f : E4 → Quaternion ℝ) z => fderiv ℝ f z (eᵢ j)
                ∃ (Bc : Fin 4 → E4 → Quaternion ℝ)
                  (frame : E4 → Quaternion ℝ ≃ₗᵢ[ℝ] Quaternion ℝ)
                  (π₀ : ℕ → E4 → ℝ × Y),
                  let χ := fun (n : ℕ) (z : E4) => ((π₀ n z).1, st (π₀ n z).2)
                  (∀ j, ContDiffOn ℝ ∞ (Bc j) T ∧ ∀ z, (Bc j z).re = 0) ∧
                  (∀ z ∈ T, ∀ j k,
                    dir j (Bc k) z - dir k (Bc j) z + Bc j z * Bc k z - Bc k z * Bc j z = 0) ∧
                  (∀ n, ∀ z ∈ W, ∀ J : E4 ≃L[ℝ] F,
                    ContDiffAt ℝ 1 (J.symm ∘ χ n) z ∧
                      (fderiv ℝ (J.symm ∘ χ n) z).IsInvertible) ∧
                  (∀ x : Quaternion ℝ, ContinuousOn (fun z => frame z x) W) ∧
                  (∀ n, MapsTo (π₀ n) W (Ioo (a n) (b n) ×ˢ univ)) ∧
                    (∀ z ∈ W, frame z 1 = 1) ∧
                    (∀ δ : ℝ, 0 < δ → ∃ H : Set Y₀, IsOpen H ∧ p ∈ H ∧
                      ∀ x : X₀, ι x ∈ H →
                        ∃ z ∈ Metric.closedBall (0 : E4) δ, z ∈ W ∧
                          ∀ n, π₀ n z = (x.1.val + s n, x.2)) ∧
                  (∃ M : E4 → Matrix (Fin 4) (Fin 4) ℝ,
                    (∀ z ∈ W, ∀ j, ∑ k, (M z k j) ^ 2 ≤ (2 : ℝ) ^ 2) ∧
                    (∀ z ∈ W, (M z)ᵀ * M z = t ^ 2 • Glocal z) ∧
                    letI : ∀ q : P, NormedAddCommGroup (Bundle₀.Fiber q) :=
                      fun q => ASDSectors.FramedSU2Bundle.normedFiber Bundle₀ q
                    letI : ∀ q : P, InnerProductSpace ℂ (Bundle₀.Fiber q) :=
                      fun q => ASDSectors.FramedSU2Bundle.hermitianFiber Bundle₀ q
                    letI : ∀ q : P, NormedSpace ℝ (Bundle₀.Fiber q) :=
                      fun q => ASDSectors.FramedSU2Bundle.realNormedFiber Bundle₀ q
                    letI : ∀ q : P, IsScalarTower ℝ ℂ (Bundle₀.Fiber q) :=
                      fun q => ASDSectors.FramedSU2Bundle.scalarTower Bundle₀ q
                    letI : ∀ q : P, FiniteDimensional ℂ (Bundle₀.Fiber q) :=
                      fun q => ASDAdjoint.fiberFiniteDimensional Bundle₀ q
                    letI : ∀ q : P, CompleteSpace (Bundle₀.Fiber q) :=
                      fun q => ASDAdjoint.fiberCompleteSpace Bundle₀ q
                    letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber Bundle₀ q) :=
                      fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (Bundle₀.Fiber q)))
                    letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber Bundle₀ q) :=
                      fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (Bundle₀.Fiber q)))
                    letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber Bundle₀ q) :=
                      fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (Bundle₀.Fiber q)))
                    let toQ := ψ.comp SU2HilbertTrace.toMatrix
                    let pos (t : ℝ) : Completion.PositiveTime :=
                      ⟨max 1 t, zero_lt_one.trans_le (le_max_left 1 t)⟩
                    let row (T : ASDAdjoint.CovariantTensor Bundle₀ 1) (p : ℝ × Y) :=
                      actualEndRankOneCoefficients Bundle₀ e (ν : ℝ) 1 T (p.2, pos p.1)
                    let Xend (T : ASDAdjoint.CovariantTensor Bundle₀ 1) (p : ℝ × Y) :
                        PiLp 2 (fun _ : Fin 4 => Quaternion ℝ) :=
                      WithLp.toLp 2 (fun i : Fin 4 => toQ (row T p i))
                    (∀ᵐ z ∂volume.restrict W, ∀ n j,
                      Aq n j z - Bc j z =
                        ∑ k, M z k j • frame z (Xend (A₁ n) (π₀ n z) k))) ∧
                  ∀ (n : ℕ) (a₀ b₀ err : ℝ) (v : ℝ × Y → Quaternion ℝ × PiLp 2 (fun _ : Fin 4 => Quaternion ℝ)),
                    Good (A₁ n) a₀ b₀ err v → a₀ ≤ a n → b n ≤ b₀ →
                    let τ := volume.restrict V
                    let m₀ := ((volume : Measure ℝ).restrict (Icc a₀ b₀)).prod (endBaseVolume K ν e)
                    let Z₁ := Lp ℍᵣ 2 τ
                    (∃ W₁ b' : Z₁, ∃ R : Fin 4 → Z₁,
                    (∀ i, MemLp (⇑(R i)) 2 τ) ∧ MemLp (⇑W₁) 2 τ ∧
                    (⇑W₁ =ᵐ[τ] fun u => frame u ((v (π₀ n u)).1)) ∧
                    (∀ᵐ z ∂τ, ‖b' z‖ = 1) ∧
                    ‖W₁ - b'‖ ^ 2 ≤ C.toReal * (125 * err) ∧
                    (∑ i, (eLpNorm (⇑(R i)) 2 (volume.restrict U)).toReal) ≤
                      16 * (2 : ℝ) * C.toReal ^ (1 / 2 : ℝ) * Real.sqrt (25 * err) ∧
                    (∑ i, (eLpNorm (⇑(R i)) 2 (volume.restrict U)).toReal) = (∑ i, ‖R i‖) ∧
                    (∑ i, ‖R i‖) ≤ 16 * (2 : ℝ) * C.toReal ^ (1 / 2 : ℝ) *
                      Real.sqrt (∫ p in {p : ℝ × Y | |p.1 - (t₀ n : ℝ)| ≤ 2}, ‖(v p).2‖ ^ 2 ∂m₀) ∧
                    ((∀ᵐ z ∂τ, b₀ - 6 ≤ (π₀ n z).1) →
                      (1 + b₀ - a₀) * ‖W₁ - b'‖ ^ 2 ≤ C.toReal * (216 * Real.exp 6 * err)) ∧
                    (∀ n₂ N₂ : ℕ, a₀ ≤ (n₂ : ℝ) → n₂ + (n₂ + 1) + 12 + (n₂ + 1) ^ 6 ≤ N₂ →
                      (N₂ : ℝ) - 1 < b₀ → N₂ - (n₂ + 1) - 3 ≤ t₀ n → t₀ n < N₂ - 3 →
                      let L : ℝ := ↑(n₂ + 1 : ℕ)
                      L * (∑ i, ‖(L ^ 2) • R i‖) ≤ 16 * (2 : ℝ) * C.toReal ^ (1 / 2 : ℝ) *
                        Real.sqrt (25 * err)) ∧
                    ∀ φ : E4 → ℍᵣ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ V →
                    let u := fun i z => fderiv ℝ φ z (eᵢ i) + Bc i z * φ z - φ z * Aq n i z
                    let g₁ := fun i j z => density z * (Glocal z)⁻¹ j i
                    (∀ i, MemLp (u i) 2 τ) ∧
                    (∀ i, (∫ x, ⟪R i x, φ x⟫_ℝ ∂τ) + (∫ x, ⟪W₁ x, u i x⟫_ℝ ∂τ) = 0) ∧
                    Integrable (fun z => ∑ i, ∑ j, g₁ i j z * ⟪R i z, u j z⟫_ℝ) τ ∧
                    (∫ z, ∑ i, ∑ j, g₁ i j z * ⟪R i z, u j z⟫_ℝ ∂τ) = 0)) →
    ∀ (c : NativeEndCylinder K e ≃ₜ ↥(nativeEndRegion S.completion e)),
      ActualUncutEndRead S e c →
      let Uend := nativeEndRegion S.completion e
      let μ₀ := S.measure
      let plus := ASDClosedGraph.selfDualPart Bundle₀ S.metricData.metric
      let m := ASDGeometry.openEndMap (d := disk) e
      let Ω := {q : Completion.Ambient disk | q ∈ Set.range m ∧
        5 / 2 < actualCompletedHeight disk q ∧ actualCompletedHeight disk q < 129 / 32}
      IsOpen Ω →
      let Ω₀ := {q : P | q.val ∈ Ω}
      ∀ (y : ℕ → S.Configuration) (F : ℕ → ASDClosedGraph.TwoForm Bundle₀)
        (f : ℕ → Lp ActualReadVector 2 μ₀) (E₀ : ℝ),
        0 ≤ E₀ → E₀ < 4 * Real.pi^2 →
        (∀ n, sameNativeWeakCurvature S (y n) (F n)) →
        (∀ n, (fun q => f n q) =ᵐ[μ₀] readOriginalFullCurvature S (F n)) →
        (∀ n, ∀ Q ⊆ Ω₀, (∫ q in Q, ‖f n q‖ ^ 2 / 2 ∂μ₀) ≤ E₀) →
        (∀ n, ∀ᵐ q ∂μ₀, q ∈ Ω₀ → readOriginalFullCurvature S (plus (F n)) q = 0) →
        (∀ n, ∀ Q ⊆ Ω₀, (ν : ℝ) * (∫ q in Q, ‖f n q‖ ^ 2 / 2 ∂μ₀) ≤ E₀) →
      ∀ t₀ : ℕ → ℕ, (∀ n, 3 ≤ t₀ n) →
      let a := fun n => (t₀ n : ℝ) - 1
      let b := fun n => (t₀ n : ℝ) + 2
      let s := fun n => ((t₀ n - 3 : ℕ) : ℝ)
      ∀ fshift : ℕ → P → P,
      (∀ n, ContMDiffOn (𝓡 4) (𝓡 4) ∞ (fshift n) Uend) →
      (∀ n (z : UnitS3 × Completion.PositiveTime), 1 < z.2.val →
        ∀ hz : ASDGeometry.openEndMap (d := disk) e z ∉ Set.range (Completion.surfaceMap disk),
          (fshift n (ASDGeometry.endPoint S.completion e z hz)).val =
            ASDGeometry.openEndMap (d := disk) e
              (originalCylinderTimeShift (s n) (Nat.cast_nonneg _) z)) →
      let band := {p : P | p ∈ Uend ∧ 5 / 2 < actualCompletedHeight disk p.val ∧
        actualCompletedHeight disk p.val < 129 / 32}
      ∀ B A₁ : ℕ → H, (∀ n, Phys (y n) (B n)) →
        (∀ n, ∀ p ∈ band, B n p =
          originalActualAdjointTensorPullback S.bundle S.adjoint e (fshift n) (A₁ n) p) →
      ∀ (a₀ b₀ err : ℕ → ℝ) (v : ℕ → ℝ × Y → Quaternion ℝ × PiLp 2 (fun _ : Fin 4 => Quaternion ℝ)),
        (∀ n, Good (A₁ n) (a₀ n) (b₀ n) (err n) (v n)) →
        (∀ n, a₀ n ≤ a n ∧ b n ≤ b₀ n) →
      let X₀ := ↥(Set.Icc (3 : ℝ) 4) × EndBase K e
      ∀ (x₀ : ℕ → X₀) (J₀ : E4 ≃L[ℝ] (ℝ × Model 3)),
      let st := fun y : Y =>
        stereographic' 3 (ASDGeometry.endKnot (K := K) e (1 : Circle)) y.val
      let enc := fun w : ℝ × Y => J₀.symm (w.1, st w.2)
      ∃ s' : ℕ → ℕ, StrictMono s' ∧
      ∃ (split : E4 ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin 2) × ℂ)),
        let normal := fun x : E4 => (WithLp.ofLp (split x)).2
        let Z := {x : E4 | normal x = 0}
        ∃ (U T : Set E4), IsOpen U ∧ (0 : E4) ∈ U ∧ U ⊆ T ∧ T ⊆ Ball ∧
        ∃ R₀ : ℝ, 0 < R₀ ∧
        Metric.closedBall (0 : E4) R₀ ⊆
          {x : E4 | ∀ i : Fin 4, x.ofLp i ∈ Set.Ioo (-Real.pi) Real.pi} ∧
        ∃ ε : ℝ, |ε| = 1 ∧
        ∃ (H : E4 → Gram) (ρ : E4 → ℝ) (B : Fin 4 → E4 → Quaternion ℝ),
          ContDiffOn ℝ ∞ H T ∧ (∀ x ∈ T, (H x).PosDef) ∧
          ContDiffOn ℝ ∞ ρ T ∧ (∀ x ∈ T, 0 < ρ x) ∧
          (∀ i, ContDiffOn ℝ ∞ (B i) T) ∧ (∀ i z, z ∈ T → (B i z).re = 0) ∧
          H 0 = 1 ∧ ρ 0 = 1 ∧
          let d := fun (i : Fin 4) (v : E4 → Quaternion ℝ) (x : E4) =>
            fderiv ℝ v x (EuclideanSpace.single i (1 : ℝ))
          let D := fun (A : Fin 4 → E4 → Quaternion ℝ)
            (i : Fin 4) (v : E4 → Quaternion ℝ) x =>
              d i v x + B i x * v x - v x * A i x
          (∀ x ∈ T, ∀ i j,
            d i (B j) x - d j (B i) x + B i x * B j x - B j x * B i x = 0) ∧
          ∃ (C : Fin 4 → ℕ → E4 → Quaternion ℝ)
            (Aq : ℕ → Fin 4 → E4 → Quaternion ℝ) (Yg : ℕ → E4 → Quaternion ℝ),
          (∀ j, StrongReadAt 3 0 (C j)) ∧
          (∀ n j, ContinuousOn (Aq n j) T ∧ ContinuousOn (C j n) T ∧
            ∀ z ∈ T, (C j n z).re = 0) ∧
          (∀ n, ContDiffOn ℝ 1 (Yg n) T ∧ ∀ z ∈ T,
            ‖Yg n z‖ = 1 ∧ ∀ j, d j (Yg n) z + C j n z * Yg n z = Yg n z * Aq n j z) ∧
          (∀ n, ∃ a : Fin 4 → Fin 4 → E4 → Quaternion ℝ,
            let R := fun z i j =>
              a i j z - a j i z + Aq n i z * Aq n j z - Aq n j z * Aq n i z
            (∀ O : Set E4, IsOpen O → O ⊆ T →
              ∀ i j, MemLp (a i j) 2 (volume.restrict O) ∧
                weakSixLocalDirection O (Aq n j) (a i j) i) ∧
            (∀ᵐ z ∂(volume.restrict T), ∀ p : Fin 6,
              R z (pairFirst p) (pairSecond p) +
                ε • (∑ q : Fin 6, physicalHodgeCoefficient (H z) p q •
                  R z (pairFirst q) (pairSecond q)) = 0)) ∧
          let V := U \ Z
          let μ := (volume : Measure E4).restrict V
          μ = volume.restrict U ∧
          ∃ (W : Set E4) (π₁ : ℕ → E4 → ℝ × EndBase K e) (frame : E4 → Quat ≃ₗᵢ[ℝ] Quat),
            IsOpen W ∧ V ⊆ W ∧ W ⊆ U ∧
            (∀ n, ∀ z ∈ W, ContDiffAt ℝ 1 (enc ∘ π₁ n) z ∧
              (fderiv ℝ (enc ∘ π₁ n) z).IsInvertible) ∧
            (∀ u : Quat, ContinuousOn (fun z => frame z u) W) ∧
            (∃ z : ℕ → E4, Tendsto z atTop (𝓝 0) ∧
              ∀ᶠ n in atTop, z n ∈ W ∧
                ((x₀ (s' n)).1.val + s (s' n), (x₀ (s' n)).2) = π₁ n (z n)) ∧
            ∃ c : ℝ≥0∞, c ≠ (⊤ : ℝ≥0∞) ∧
            (∀ n, MapsTo (π₁ n) V (Ioo (a (s' n)) (b (s' n)) ×ˢ univ)) ∧
            let E := err ∘ s'
            ∀ n, ∃ W₁ b' : Lp Quat 2 μ, ∃ R : Fin 4 → Lp Quat 2 μ,
              (⇑W₁ =ᵐ[μ] fun z => frame z (v (s' n) (π₁ n z)).1) ∧
              (∀ᵐ z ∂μ, ‖b' z‖ = 1) ∧
              ‖W₁ - b'‖ ^ 2 ≤ c.toReal * (125 * E n) ∧
              (∑ i, (eLpNorm (⇑(R i)) 2 (volume.restrict U)).toReal) ≤
                16 * 2 * c.toReal ^ (1 / 2 : ℝ) * Real.sqrt (25 * E n) ∧
              let m₀ := ((volume : Measure ℝ).restrict (Icc (a₀ (s' n)) (b₀ (s' n)))).prod
                (endBaseVolume K ν e)
              (∑ i, (eLpNorm (⇑(R i)) 2 (volume.restrict U)).toReal) = (∑ i, ‖R i‖) ∧
              (∑ i, ‖R i‖) ≤ 16 * (2 : ℝ) * c.toReal ^ (1 / 2 : ℝ) *
                Real.sqrt (∫ p in {p : ℝ × Y | |p.1 - (t₀ (s' n) : ℝ)| ≤ 2}, ‖(v (s' n) p).2‖ ^ 2 ∂m₀) ∧
              ((∀ᵐ z ∂μ, b₀ (s' n) - 6 ≤ (π₁ n z).1) →
                (1 + b₀ (s' n) - a₀ (s' n)) * ‖W₁ - b'‖ ^ 2 ≤ c.toReal * (216 * Real.exp 6 * E n)) ∧
              (∀ n₂ N₂ : ℕ, a₀ (s' n) ≤ (n₂ : ℝ) → n₂ + (n₂ + 1) + 12 + (n₂ + 1) ^ 6 ≤ N₂ →
                (N₂ : ℝ) - 1 < b₀ (s' n) → N₂ - (n₂ + 1) - 3 ≤ t₀ (s' n) → t₀ (s' n) < N₂ - 3 →
                let L : ℝ := ↑(n₂ + 1 : ℕ)
                L * (∑ i, ‖(L ^ 2) • R i‖) ≤ 16 * (2 : ℝ) * c.toReal ^ (1 / 2 : ℝ) *
                  Real.sqrt (25 * E n)) ∧
              ∀ φ : E4 → Quat, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ V →
              (∀ i, MemLp (D (Aq n) i φ) 2 μ) ∧
              (∀ i, (∫ x, ⟪R i x, φ x⟫_ℝ ∂μ) +
                (∫ x, ⟪W₁ x, D (Aq n) i φ x⟫_ℝ ∂μ) = 0) ∧
              Integrable (fun x => ∑ i, ∑ j, (ρ x * (H x)⁻¹ j i) *
                ⟪R i x, D (Aq n) j φ x⟫_ℝ) μ ∧
              (∫ x, ∑ i, ∑ j, (ρ x * (H x)⁻¹ j i) *
                ⟪R i x, D (Aq n) j φ x⟫_ℝ ∂μ) = 0 := every_relative_neighborhood_supplies_the_signed_moving_window_test.{u}

end KnotHolonomy.ProofExecution20261113.OriginalEveryRelativeNeighborhoodSuppliesTheSignedMovingWindowTest
