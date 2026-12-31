import KnotHolonomy.ProofExecution20261113.OriginalEveryShiftedEndColumnHasItsActualRankOneValue
import KnotHolonomy.ProofExecution20261113.OriginalOnePhysicalSequenceAndEveryActualCostUseIdenticalFlatCoordinates
import KnotHolonomy.ProofExecution20261113.OriginalTheSameShiftedColumnReconstructsBothActualGaugeEquations

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 132000
set_option maxHeartbeats 1100000000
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
open OriginalASDRegularSourcePRO002NativeEndMetricFrame
open OriginalThreeNativeWeakCurvaturesReadOneActualFiniteEndStrip
open OriginalThreeNativeWeakCurvaturesSplitOverTheirActualUncutEnds
open Pro002Resume.OriginalEndSmoothMap Pro002Resume.OriginalEndMapDerivative
open Pro002Resume.OriginalEndJointNativeDirections
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (bracket matrixRead)
open OriginalASDRegularSourcePRO002OrdinaryAffineMeasure
open OriginalASDRegularSourcePRO002OrdinaryAnchoredHomRead
open OriginalASDRegularSourcePRO002RealizationNativeSubmodules
open OriginalRegularAndBranchedGermsTransportTheSamePhysicalRowsAndAllSectionValues (SameOriginalChartRows)
open OriginalNativeRealizationsAndTheirReferenceRowsAgreeOnTheActualCover
open CovariantSobolev CobordismPerturbations
open OriginalASDRegularSourcePRO002NativeEndFiberRead
open OriginalASDNativeAdjointEndDerivativeUsesTheSameBoundaryHilbertConnection
open OriginalASDRegularSourcePRO002NativeEndJointNorm
open Pro002Resume.OriginalEndJointRankOneCoefficients
open OriginalEveryShiftedEndColumnHasItsActualRankOneValue
open OriginalOnePhysicalSequenceAndEveryActualCostUseIdenticalFlatCoordinates
open OriginalTheSameShiftedColumnReconstructsBothActualGaugeEquations

namespace KnotHolonomy.ProofExecution20261113.OriginalTheSameMovingWindowReadsTheTwoFieldsAndTheScaledCost

universe u

private theorem read_scaled_column (s : ℝ) (v : ASDAdjoint.AdjointModel) :
    matrixRead (s • v) = s • matrixRead v := by
  ext i j
  simp [matrixRead, ASDAdjoint.modelMatrix, ASDAdjoint.AdjointFiber.toEnd]

theorem the_same_moving_window_reads_the_two_fields_and_the_scaled_cost :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion
    letI := G.ambientT2
    letI := G.ambientCharts
    letI := G.ambientManifold
    let P := ASDGeometry.Complement G
    letI : MeasurableSpace P := borel _
    let Bundle₀ := S.bundle
    let J := S.adjoint
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    let μ := S.measure
    let g := S.metricData.metric
    let _b := ASDDomains.coefficientBasis
    let A₀ := S.reference.val.val
    let D₀ := S.nativeAdjoint
    let k := S.order - 1
    let V := ASDAdjoint.AdjointModel
    let X := Model 4
    let I := P ⊕ Completion.Surface disk
    let C := fun s => S.atlas.charts s
    let χ := fun a : P => extChartAt (𝓡 4) a
    let ctr := fun i : I => Sum.elim (fun a : P => χ a a)
      (fun s => (C s).chart.chart.symm (Completion.surfaceMap disk s)) i
    let _valid := fun i : I => Sum.elim (fun a => AdjointTensorChartReadout.chartDomain Bundle₀ J a)
      (fun s => ASDGeometry.uniformizingSource G ν (C s).chart) i
    let basis := S4StereographicMetric.basis
    let H := ASDAdjoint.CovariantTensor Bundle₀ 1
    let Phys := fun (x : S.Configuration) (h : H) =>
      ASDDomains.PhysicalRealization Bundle₀ J S.atlas g μ A₀ D₀ 1 k (fun _ => 1) x h
    let read := fun (i : I) (h : H) (z : X) => Sum.elim
      (fun a : P => (continuousMultilinearCurryFin1 ℝ X V).symm (anchoredHomRead V a h z))
      (fun s => originalActualOffAxisCoverTensor Bundle₀ J (C s) 1 h z) i
    let above := fun (i : I) (z : X) (q : P) =>
      Sum.elim (fun a : P => (χ a).symm z = q)
        (fun s => ∃ hz : z ∈ ASDAdjoint.OffAxisSource (G := G) ν (C s).chart,
          ASDAdjoint.coverPoint ν (C s).chart ⟨z, hz⟩ = q) i
    let triv := fun a : P => trivializationAt V (ASDAdjoint.Fiber Bundle₀) a
    let obs := fun i : I => Sum.elim
      (fun (a : P) (v : ASDAdjoint.Section Bundle₀) (z : Model 4) =>
        (triv a).continuousLinearMapAt ℝ ((χ a).symm z) (v ((χ a).symm z)))
      (fun (s : Completion.Surface disk) (v : ASDAdjoint.Section Bundle₀) (z : Model 4) =>
        if h : z ∈ ASDAdjoint.OffAxisSource (G := G) ν (C s).chart then
          (C s).fiberIsometry ⟨z,h⟩ (v (ASDAdjoint.coverPoint ν (C s).chart ⟨z,h⟩)) else 0) i
    let _Frame := fun (i : I) (y : Model 4) (p : P) (A : Bundle₀.Fiber p ≃ₗᵢ[ℂ] SU2Model) =>
      ∀ (γ : ASDAdjoint.Section Bundle₀) (v : Bundle₀.Fiber p),
        ASDAdjoint.AdjointFiber.toEnd SU2Model (obs i γ y) (A v) =
          A (ASDAdjoint.AdjointFiber.toEnd (Bundle₀.Fiber p) (γ p) v)
    S.GeometryConditions → S.BoundaryIsFlat → 0 < ν →
    ∀ (x : ℕ → S.Configuration) (i : I) (R : ℝ) (A : ℕ → Fin 4 → X → V),
      let center := ctr i
      let W := Metric.ball center R
      SameOriginalChartRows S x i R A →
      ∀ (T : Set X) (L Pscale : X ≃L[ℝ] X) (t : ℝ),
        let α := actualAffineCoordinateEquiv center Pscale
        IsOpen T → α '' T ⊆ W →
        (∀ a j : Fin 4, (Pscale (basis j)).ofLp a = t * (L (basis j)).ofLp a) →
        (∀ z ∈ T, ∀ q : P, above i (α z) q →
          ∃ (side : Bool) (p : UnitS3 × Completion.PositiveTime),
            1 < p.2.val ∧ ASDGeometry.openEndMap (d := disk) side p = q.val) →
        ∀ (ρ : Quaternion ℝ →L[ℝ] Matrix2) (φ : Matrix2 →L[ℝ] Quaternion ℝ),
          (∀ q : Quaternion ℝ,
            ρ q 0 0 = (q.re : ℂ) + (q.imI : ℂ) * Complex.I ∧
            ρ q 0 1 = (q.imJ : ℂ) + (q.imK : ℂ) * Complex.I ∧
            ρ q 1 0 = -star (ρ q 0 1) ∧ ρ q 1 1 = star (ρ q 0 0)) →
          (∀ A : Matrix2, φ A =
            (⟨(A 0 0).re, (A 0 0).im, (A 0 1).re, (A 0 1).im⟩ : Quaternion ℝ)) →
        ∀ F₀ : ℕ → Fin 4 → X → V,
          (∀ n, ∀ᵐ z ∂(volume.restrict T), ∀ j,
            F₀ n j z = t • ∑ k : Fin 4, (L (basis j)).ofLp k • A n k (α z)) →
    ∀ (e : Bool) (c : NativeEndCylinder K e ≃ₜ ↥(nativeEndRegion S.completion e)),
    ActualUncutEndRead S e c →
    ∀ θ : NativeP S → ℝ × EndBase K e,
    (∀ x, θ (c x).val = endTimeProduct K e x) →
    let Y := EndBase K e
    let F := ℝ × Model 3
    let Iend := 𝓘(ℝ, F)
    let σ := fun y : Y =>
      stereographic' 3 (ASDGeometry.endKnot (K := K) e (1 : Circle)) y.val
    let Fcols : Fin 4 → Y → F :=
      Fin.cons (fun _ => (1, 0)) (fun k y =>
        (0, mfderiv (𝓡 3) (𝓡 3) σ y
          (patchedConeFrame (ASDGeometry.endKnot (K := K) e) (ν : ℝ) 1 y k)))
    let U := nativeEndRegion G e
    let χend := fun q : NativeP S => ((θ q).1, σ (θ q).2)
    let dχend : NativeP S → Model 4 →L[ℝ] F :=
      fun q => mfderiv (𝓡 4) Iend χend q
    let Fₖ := fun q i => (dχend q).inverse (Fcols i (θ q).2)
    let R' := originalActualAdjointEndCoefficientLinear S.bundle e
    let Cend := S.boundary e
    let v₀ := fun y : Y => patchedConeFrame (ASDGeometry.endKnot (K := K) e) (ν : ℝ) 1 y
    let b₀ : Fin 4 → ℝ × Y → SU2HilbertTrace.HilbertSU2 :=
      Fin.cons (fun _ => 0) (fun j p => SU2HilbertTrace.toActual.symm
        (GaugeGeometry.tangentFormToSU2 (𝓡 3) Cend.val Cend.property.1 p.2 (v₀ p.2 j)))
    ∀ q₀ : X → P,
      Sum.elim (fun a : P => q₀ = (χ a).symm)
        (fun s => ∀ z : ASDAdjoint.OffAxisSource (G := G) ν (C s).chart,
          q₀ z.val = ASDAdjoint.coverPoint ν (C s).chart z) i →
      let D := Sum.elim (fun a : P => (χ a).target)
        (fun s => ASDAdjoint.OffAxisSource (G := G) ν (C s).chart) i
      let d := fun y => (mfderiv 𝓘(ℝ, X) (𝓡 4) q₀ y).comp
        (NormedSpace.fromTangentSpace (𝕜 := ℝ) y).symm.toContinuousLinearMap
      ∀ O : Set X, O ⊆ T → IsOpen O → α '' O ⊆ D →
        let Q₀ := q₀ ∘ α
        ∀ (M : X → Matrix (Fin 4) (Fin 4) ℝ),
          MapsTo Q₀ O U →
          ∀ w : X → Fin 4 → X,
            (∀ z ∈ O, ∀ j,
              w z j = t • ∑ k : Fin 4, (L (basis j)).ofLp k • d (α z) (basis k) ∧
              w z j = ∑ k, M z k j • Fₖ (Q₀ z) k) →
            let dir := fun (j : Fin 4) (f : X → Quaternion ℝ) z => fderiv ℝ f z (basis j)
            ∀ Q : X → P, Measure.QuasiMeasurePreserving Q (volume.restrict O) S.measure →
              Set.EqOn Q Q₀ O →
              ∀ B : ℕ → H, (∀ n, Phys (x n) (B n)) →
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
                let η := φ.comp SU2HilbertTrace.toMatrix
                let r (t : ℝ) : Completion.PositiveTime :=
                  ⟨max 1 t, zero_lt_one.trans_le (le_max_left 1 t)⟩
                let row (T : ASDAdjoint.CovariantTensor Bundle₀ 1) (p : ℝ × Y) :=
                  actualEndRankOneCoefficients Bundle₀ e (ν : ℝ) 1 T (p.2, r p.1)
                let Xend (T : ASDAdjoint.CovariantTensor Bundle₀ 1) (p : ℝ × Y) :
                    PiLp 2 (fun _ : Fin 4 => Quaternion ℝ) :=
                  WithLp.toLp 2 (fun i : Fin 4 => η (row T p i))
                let B' := fun k p => η (b₀ k p)
                let A' := fun (A : ASDAdjoint.CovariantTensor Bundle₀ 1) k p => B' k p + Xend A p k
                ∀ (f : ℕ → P → P) (π₀ : ℕ → X → ℝ × Y) (A₁ Z Ycost : ℕ → H) (c₁ : ℕ → ℝ),
                  (∀ n, ∀ z ∈ O,
                    let p := Q₀ z
                    f n p ∈ U ∧ θ (f n p) = π₀ n z ∧ (π₀ n z).2 = (θ p).2 ∧
                    ∀ (A₂ : H) j, R' p (originalActualAdjointTensorPullback S.bundle S.adjoint e
                        (f n) A₂ p ![w z j]) =
                      ∑ k, M z k j • R' (f n p) (A₂ (f n p) ![Fₖ (f n p) k])) →
                  (∀ n, ∀ᵐ z ∂volume.restrict O,
                    B n (Q₀ z) = originalActualAdjointTensorPullback S.bundle S.adjoint e
                      (f n) (A₁ n) (Q₀ z)) →
                  (∀ n, ∀ᵐ z ∂volume.restrict O,
                    Ycost n (Q₀ z) = c₁ n • originalActualAdjointTensorPullback S.bundle S.adjoint e
                      (f n) (Z n) (Q₀ z)) →
                    ∃ (Bc : Fin 4 → X → Quaternion ℝ)
                      (frame : X → Quaternion ℝ ≃ₗᵢ[ℝ] Quaternion ℝ) (C₀ : Fin 4 → X → Quaternion ℝ),
                      (∀ j, ContDiffOn ℝ ∞ (Bc j) T ∧ ∀ z, (Bc j z).re = 0) ∧
                      (∀ z ∈ T, ∀ j k,
                        dir j (Bc k) z - dir k (Bc j) z + Bc j z * Bc k z - Bc k z * Bc j z = 0) ∧
                      ContDiffOn ℝ ∞ (fun z => (frame z).toContinuousLinearEquiv.toContinuousLinearMap) O ∧
                      (∀ x, ContDiffOn ℝ 1 (fun z => frame z x) O) ∧
                      (∀ z ∈ O, ∀ x y, frame z (x * y) = frame z x * frame z y) ∧
                      (∀ z ∈ O, ∀ x j, fderiv ℝ (fun w => frame w x) z (basis j) =
                        frame z x * C₀ j z - C₀ j z * frame z x) ∧
                      (∀ z ∈ O, frame z 1 = 1) ∧
                      ∀ n, ∀ᵐ z ∂volume.restrict O, ∀ j,
                        C₀ j z + (∑ k, M z k j • frame z (B' k (π₀ n z))) = Bc j z ∧
                        C₀ j z + (∑ k, M z k j • frame z (A' (A₁ n) k (π₀ n z))) =
                          φ (matrixRead (F₀ n j z)) ∧
                        ρ (∑ k, M z k j • frame z (c₁ n • Xend (Z n) (π₀ n z) k)) =
                          matrixRead (read i (Ycost n) (α z) (fun _ => Pscale (basis j))) := by
  intro K disk ν omega S G
  let _ := G.ambientT2
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  intro P
  let _ : MeasurableSpace P := borel _
  intro Bundle₀ J
  let _ := J.fiberBundle
  let _ := J.vectorBundle
  let _ := J.smoothBundle
  intro μ g b A₀ D₀ k V X I C χ ctr valid basis H Phys read above triv obs Frame
    hG hflat hνnat x i R A center W hrows T L Pscale t α hT hα hscale hend
    ρ φ hρ hφ F₀ hF e c hc θ hθ Y F Iend proj Fcols U χend dχend Fₖ R' Cend v₀ b₀
    q₀ hq D d O hOT hO hD Q₀ M hMaps w hw dir Q hQ hQ₀ B hB
  let _ : ∀ q : P, NormedAddCommGroup (Bundle₀.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber Bundle₀ q
  let _ : ∀ q : P, InnerProductSpace ℂ (Bundle₀.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber Bundle₀ q
  let _ : ∀ q : P, NormedSpace ℝ (Bundle₀.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber Bundle₀ q
  let _ : ∀ q : P, IsScalarTower ℝ ℂ (Bundle₀.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower Bundle₀ q
  let _ : ∀ q : P, FiniteDimensional ℂ (Bundle₀.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional Bundle₀ q
  let _ : ∀ q : P, CompleteSpace (Bundle₀.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace Bundle₀ q
  let _ : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber Bundle₀ q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (Bundle₀.Fiber q)))
  let _ : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber Bundle₀ q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (Bundle₀.Fiber q)))
  let _ : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber Bundle₀ q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (Bundle₀.Fiber q)))
  intro η r row Xend B' A' f π₀ A₁ Z Ycost c₁ hpoint hpull hcost
  obtain ⟨Bc, frame, C₀, hBc, hcurv, hsmooth, heval, hmul, hderiv, hone, hread, hseq⟩ :=
    one_physical_sequence_and_every_actual_cost_use_identical_flat_coordinates
      S hG hflat hνnat x i R A hrows T L Pscale t hT hα hscale hend ρ φ hρ hφ F₀ hF
      e c hc θ hθ q₀ hq O hOT hO hD M hMaps w hw Q hQ hQ₀ B hB
  refine ⟨Bc, frame, C₀, hBc, hcurv, hsmooth, heval, hmul, hderiv, hone, ?_⟩
  intro n
  have hν : 0 < (ν : ℝ) := by exact_mod_cast hνnat
  have hpair := the_same_shifted_column_reconstructs_both_actual_gauge_equations
    S hG hν e φ hφ c hc θ hθ O Q₀ (f n) (π₀ n) w M (A₁ n) (B n)
    Bc C₀ frame (F₀ n) hO (fun z hz => by
      obtain ⟨hu, he, hs, hall⟩ := hpoint n z hz
      exact ⟨hu, he, hs, hall (A₁ n)⟩) (hpull n) (hseq n)
  have hcolumns := (every_shifted_end_column_has_its_actual_rank_one_value
    S hG hν e φ hφ c hc θ hθ).2
  filter_upwards [ae_restrict_mem hO.measurableSet, hpair, hcost n] with z hz hfields hy
  intro j
  refine ⟨(hfields j).1, (hfields j).2, ?_⟩
  obtain ⟨hu, he, _, hall⟩ := hpoint n z hz
  let p := Q₀ z
  let Dcol : Fin 4 → V := fun k =>
    R' (f n p) (Z n (f n p) ![Fₖ (f n p) k])
  have hslot : R' p (Ycost n p ![w z j]) = ∑ k, M z k j • (c₁ n • Dcol k) := by
    change R' (Q₀ z) (Ycost n (Q₀ z) ![w z j]) = _
    rw [hy]
    change R' p (c₁ n • originalActualAdjointTensorPullback S.bundle S.adjoint e
      (f n) (Z n) p ![w z j]) = _
    have hraw : R' p (originalActualAdjointTensorPullback S.bundle S.adjoint e
        (f n) (Z n) p ![w z j]) = ∑ k, M z k j • Dcol k := hall (Z n) j
    rw [map_smul (R' p), hraw, Finset.smul_sum]
    exact Finset.sum_congr rfl fun k _ => smul_comm (c₁ n) (M z k j) (Dcol k)
  refine Eq.trans ?_ (hread z hz j (Ycost n) (fun k => c₁ n • Dcol k) hslot)
  apply congrArg ρ
  refine Finset.sum_congr rfl ?_
  intro k _
  have hcol : Xend (Z n) (π₀ n z) k = φ (matrixRead (Dcol k)) :=
    (congrArg (fun y => Xend (Z n) y k) he.symm).trans
      (((hcolumns (f n p) hu).2 (Z n) k).1)
  change M z k j • frame z (c₁ n • Xend (Z n) (π₀ n z) k) =
    M z k j • frame z (φ (matrixRead (c₁ n • Dcol k)))
  rw [hcol, read_scaled_column, map_smul φ]

private theorem checkedExpected :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion
    letI := G.ambientT2
    letI := G.ambientCharts
    letI := G.ambientManifold
    let P := ASDGeometry.Complement G
    letI : MeasurableSpace P := borel _
    let Bundle₀ := S.bundle
    let J := S.adjoint
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    let μ := S.measure
    let g := S.metricData.metric
    let _b := ASDDomains.coefficientBasis
    let A₀ := S.reference.val.val
    let D₀ := S.nativeAdjoint
    let k := S.order - 1
    let V := ASDAdjoint.AdjointModel
    let X := Model 4
    let I := P ⊕ Completion.Surface disk
    let C := fun s => S.atlas.charts s
    let χ := fun a : P => extChartAt (𝓡 4) a
    let ctr := fun i : I => Sum.elim (fun a : P => χ a a)
      (fun s => (C s).chart.chart.symm (Completion.surfaceMap disk s)) i
    let _valid := fun i : I => Sum.elim (fun a => AdjointTensorChartReadout.chartDomain Bundle₀ J a)
      (fun s => ASDGeometry.uniformizingSource G ν (C s).chart) i
    let basis := S4StereographicMetric.basis
    let H := ASDAdjoint.CovariantTensor Bundle₀ 1
    let Phys := fun (x : S.Configuration) (h : H) =>
      ASDDomains.PhysicalRealization Bundle₀ J S.atlas g μ A₀ D₀ 1 k (fun _ => 1) x h
    let read := fun (i : I) (h : H) (z : X) => Sum.elim
      (fun a : P => (continuousMultilinearCurryFin1 ℝ X V).symm (anchoredHomRead V a h z))
      (fun s => originalActualOffAxisCoverTensor Bundle₀ J (C s) 1 h z) i
    let above := fun (i : I) (z : X) (q : P) =>
      Sum.elim (fun a : P => (χ a).symm z = q)
        (fun s => ∃ hz : z ∈ ASDAdjoint.OffAxisSource (G := G) ν (C s).chart,
          ASDAdjoint.coverPoint ν (C s).chart ⟨z, hz⟩ = q) i
    let triv := fun a : P => trivializationAt V (ASDAdjoint.Fiber Bundle₀) a
    let obs := fun i : I => Sum.elim
      (fun (a : P) (v : ASDAdjoint.Section Bundle₀) (z : Model 4) =>
        (triv a).continuousLinearMapAt ℝ ((χ a).symm z) (v ((χ a).symm z)))
      (fun (s : Completion.Surface disk) (v : ASDAdjoint.Section Bundle₀) (z : Model 4) =>
        if h : z ∈ ASDAdjoint.OffAxisSource (G := G) ν (C s).chart then
          (C s).fiberIsometry ⟨z,h⟩ (v (ASDAdjoint.coverPoint ν (C s).chart ⟨z,h⟩)) else 0) i
    let _Frame := fun (i : I) (y : Model 4) (p : P) (A : Bundle₀.Fiber p ≃ₗᵢ[ℂ] SU2Model) =>
      ∀ (γ : ASDAdjoint.Section Bundle₀) (v : Bundle₀.Fiber p),
        ASDAdjoint.AdjointFiber.toEnd SU2Model (obs i γ y) (A v) =
          A (ASDAdjoint.AdjointFiber.toEnd (Bundle₀.Fiber p) (γ p) v)
    S.GeometryConditions → S.BoundaryIsFlat → 0 < ν →
    ∀ (x : ℕ → S.Configuration) (i : I) (R : ℝ) (A : ℕ → Fin 4 → X → V),
      let center := ctr i
      let W := Metric.ball center R
      SameOriginalChartRows S x i R A →
      ∀ (T : Set X) (L Pscale : X ≃L[ℝ] X) (t : ℝ),
        let α := actualAffineCoordinateEquiv center Pscale
        IsOpen T → α '' T ⊆ W →
        (∀ a j : Fin 4, (Pscale (basis j)).ofLp a = t * (L (basis j)).ofLp a) →
        (∀ z ∈ T, ∀ q : P, above i (α z) q →
          ∃ (side : Bool) (p : UnitS3 × Completion.PositiveTime),
            1 < p.2.val ∧ ASDGeometry.openEndMap (d := disk) side p = q.val) →
        ∀ (ρ : Quaternion ℝ →L[ℝ] Matrix2) (φ : Matrix2 →L[ℝ] Quaternion ℝ),
          (∀ q : Quaternion ℝ,
            ρ q 0 0 = (q.re : ℂ) + (q.imI : ℂ) * Complex.I ∧
            ρ q 0 1 = (q.imJ : ℂ) + (q.imK : ℂ) * Complex.I ∧
            ρ q 1 0 = -star (ρ q 0 1) ∧ ρ q 1 1 = star (ρ q 0 0)) →
          (∀ A : Matrix2, φ A =
            (⟨(A 0 0).re, (A 0 0).im, (A 0 1).re, (A 0 1).im⟩ : Quaternion ℝ)) →
        ∀ F₀ : ℕ → Fin 4 → X → V,
          (∀ n, ∀ᵐ z ∂(volume.restrict T), ∀ j,
            F₀ n j z = t • ∑ k : Fin 4, (L (basis j)).ofLp k • A n k (α z)) →
    ∀ (e : Bool) (c : NativeEndCylinder K e ≃ₜ ↥(nativeEndRegion S.completion e)),
    ActualUncutEndRead S e c →
    ∀ θ : NativeP S → ℝ × EndBase K e,
    (∀ x, θ (c x).val = endTimeProduct K e x) →
    let Y := EndBase K e
    let F := ℝ × Model 3
    let Iend := 𝓘(ℝ, F)
    let σ := fun y : Y =>
      stereographic' 3 (ASDGeometry.endKnot (K := K) e (1 : Circle)) y.val
    let Fcols : Fin 4 → Y → F :=
      Fin.cons (fun _ => (1, 0)) (fun k y =>
        (0, mfderiv (𝓡 3) (𝓡 3) σ y
          (patchedConeFrame (ASDGeometry.endKnot (K := K) e) (ν : ℝ) 1 y k)))
    let U := nativeEndRegion G e
    let χend := fun q : NativeP S => ((θ q).1, σ (θ q).2)
    let dχend : NativeP S → Model 4 →L[ℝ] F :=
      fun q => mfderiv (𝓡 4) Iend χend q
    let Fₖ := fun q i => (dχend q).inverse (Fcols i (θ q).2)
    let R' := originalActualAdjointEndCoefficientLinear S.bundle e
    let Cend := S.boundary e
    let v₀ := fun y : Y => patchedConeFrame (ASDGeometry.endKnot (K := K) e) (ν : ℝ) 1 y
    let b₀ : Fin 4 → ℝ × Y → SU2HilbertTrace.HilbertSU2 :=
      Fin.cons (fun _ => 0) (fun j p => SU2HilbertTrace.toActual.symm
        (GaugeGeometry.tangentFormToSU2 (𝓡 3) Cend.val Cend.property.1 p.2 (v₀ p.2 j)))
    ∀ q₀ : X → P,
      Sum.elim (fun a : P => q₀ = (χ a).symm)
        (fun s => ∀ z : ASDAdjoint.OffAxisSource (G := G) ν (C s).chart,
          q₀ z.val = ASDAdjoint.coverPoint ν (C s).chart z) i →
      let D := Sum.elim (fun a : P => (χ a).target)
        (fun s => ASDAdjoint.OffAxisSource (G := G) ν (C s).chart) i
      let d := fun y => (mfderiv 𝓘(ℝ, X) (𝓡 4) q₀ y).comp
        (NormedSpace.fromTangentSpace (𝕜 := ℝ) y).symm.toContinuousLinearMap
      ∀ O : Set X, O ⊆ T → IsOpen O → α '' O ⊆ D →
        let Q₀ := q₀ ∘ α
        ∀ (M : X → Matrix (Fin 4) (Fin 4) ℝ),
          MapsTo Q₀ O U →
          ∀ w : X → Fin 4 → X,
            (∀ z ∈ O, ∀ j,
              w z j = t • ∑ k : Fin 4, (L (basis j)).ofLp k • d (α z) (basis k) ∧
              w z j = ∑ k, M z k j • Fₖ (Q₀ z) k) →
            let dir := fun (j : Fin 4) (f : X → Quaternion ℝ) z => fderiv ℝ f z (basis j)
            ∀ Q : X → P, Measure.QuasiMeasurePreserving Q (volume.restrict O) S.measure →
              Set.EqOn Q Q₀ O →
              ∀ B : ℕ → H, (∀ n, Phys (x n) (B n)) →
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
                let η := φ.comp SU2HilbertTrace.toMatrix
                let r (t : ℝ) : Completion.PositiveTime :=
                  ⟨max 1 t, zero_lt_one.trans_le (le_max_left 1 t)⟩
                let row (T : ASDAdjoint.CovariantTensor Bundle₀ 1) (p : ℝ × Y) :=
                  actualEndRankOneCoefficients Bundle₀ e (ν : ℝ) 1 T (p.2, r p.1)
                let Xend (T : ASDAdjoint.CovariantTensor Bundle₀ 1) (p : ℝ × Y) :
                    PiLp 2 (fun _ : Fin 4 => Quaternion ℝ) :=
                  WithLp.toLp 2 (fun i : Fin 4 => η (row T p i))
                let B' := fun k p => η (b₀ k p)
                let A' := fun (A : ASDAdjoint.CovariantTensor Bundle₀ 1) k p => B' k p + Xend A p k
                ∀ (f : ℕ → P → P) (π₀ : ℕ → X → ℝ × Y) (A₁ Z Ycost : ℕ → H) (c₁ : ℕ → ℝ),
                  (∀ n, ∀ z ∈ O,
                    let p := Q₀ z
                    f n p ∈ U ∧ θ (f n p) = π₀ n z ∧ (π₀ n z).2 = (θ p).2 ∧
                    ∀ (A₂ : H) j, R' p (originalActualAdjointTensorPullback S.bundle S.adjoint e
                        (f n) A₂ p ![w z j]) =
                      ∑ k, M z k j • R' (f n p) (A₂ (f n p) ![Fₖ (f n p) k])) →
                  (∀ n, ∀ᵐ z ∂volume.restrict O,
                    B n (Q₀ z) = originalActualAdjointTensorPullback S.bundle S.adjoint e
                      (f n) (A₁ n) (Q₀ z)) →
                  (∀ n, ∀ᵐ z ∂volume.restrict O,
                    Ycost n (Q₀ z) = c₁ n • originalActualAdjointTensorPullback S.bundle S.adjoint e
                      (f n) (Z n) (Q₀ z)) →
                    ∃ (Bc : Fin 4 → X → Quaternion ℝ)
                      (frame : X → Quaternion ℝ ≃ₗᵢ[ℝ] Quaternion ℝ) (C₀ : Fin 4 → X → Quaternion ℝ),
                      (∀ j, ContDiffOn ℝ ∞ (Bc j) T ∧ ∀ z, (Bc j z).re = 0) ∧
                      (∀ z ∈ T, ∀ j k,
                        dir j (Bc k) z - dir k (Bc j) z + Bc j z * Bc k z - Bc k z * Bc j z = 0) ∧
                      ContDiffOn ℝ ∞ (fun z => (frame z).toContinuousLinearEquiv.toContinuousLinearMap) O ∧
                      (∀ x, ContDiffOn ℝ 1 (fun z => frame z x) O) ∧
                      (∀ z ∈ O, ∀ x y, frame z (x * y) = frame z x * frame z y) ∧
                      (∀ z ∈ O, ∀ x j, fderiv ℝ (fun w => frame w x) z (basis j) =
                        frame z x * C₀ j z - C₀ j z * frame z x) ∧
                      (∀ z ∈ O, frame z 1 = 1) ∧
                      ∀ n, ∀ᵐ z ∂volume.restrict O, ∀ j,
                        C₀ j z + (∑ k, M z k j • frame z (B' k (π₀ n z))) = Bc j z ∧
                        C₀ j z + (∑ k, M z k j • frame z (A' (A₁ n) k (π₀ n z))) =
                          φ (matrixRead (F₀ n j z)) ∧
                        ρ (∑ k, M z k j • frame z (c₁ n • Xend (Z n) (π₀ n z) k)) =
                          matrixRead (read i (Ycost n) (α z) (fun _ => Pscale (basis j))) := the_same_moving_window_reads_the_two_fields_and_the_scaled_cost.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTheSameMovingWindowReadsTheTwoFieldsAndTheScaledCost
