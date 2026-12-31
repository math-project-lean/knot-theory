import KnotHolonomy.ProofExecution20261113.OriginalOneFlatWindowCarriesEveryActualShiftedConnectionWithTheSameFrame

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
open OriginalOneFlatWindowCarriesEveryActualShiftedConnectionWithTheSameFrame
open CFCMetricReadout PhysicalTangentMetric
open PhysicalTangent

namespace KnotHolonomy.ProofExecution20261113.OriginalOneFixedPhysicalSequenceWorksInAllTheFlatWindowEquations

universe u

private theorem readout_injective :
    ∀ {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
      (E : FramedSU2Bundle.{u} d G) (J : ASDAdjoint.Geometry E),
      letI := G.ambientCharts
      letI := G.ambientManifold
      letI := J.fiberBundle
      letI := J.vectorBundle
      letI := J.smoothBundle
      letI : MeasurableSpace (ASDGeometry.Complement G) := borel _
      ∀ (g : ASDGeometry.Metric G) (q : ASDGeometry.Complement G),
        Function.Injective (originalTensorReadout (V := ASDAdjoint.Fiber E) (p := 1)
          ASDAdjoint.AdjointModel g q ASDDomains.coefficientBasis) := by
  intro K d G E J
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement G) := borel _
  intro g q
  let B : Module.Basis (Fin 4) ℝ (TangentSpace (𝓡 4) q) :=
    (originalMetricONB g q).toBasis.map (toNative g q)
  have hB (i : Fin 4) : B i = CovariantSobolev.metricFrame g q i := by
    simp [B, originalMetricONB_full_value]
  let f := originalFiberIsometry (V := ASDAdjoint.Fiber E)
    ASDAdjoint.AdjointModel q ASDDomains.coefficientBasis
  intro T S h
  apply ContinuousMultilinearMap.toMultilinearMap_injective
  apply Module.Basis.ext_multilinear (fun _ : Fin 1 => B)
  intro a
  apply f.injective
  ext i
  have hi := congrArg (fun z : EuclideanSpace ℝ
    (TensorHSReadout.Index 4 ASDDomains.coefficientDimension 1) => z (a, i)) h
  simpa [f, originalFiberIsometry, originalTensorReadout_full_value, hB] using hi

private theorem same_physical_tensor :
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
    let _V := ASDAdjoint.AdjointModel
    let H := ASDAdjoint.CovariantTensor Bundle₀ 1
    let Phys := fun (x : S.Configuration) (h : H) =>
      ASDDomains.PhysicalRealization Bundle₀ J S.atlas g μ A₀ D₀ 1 k (fun _ => 1) x h
    ∀ (x : S.Configuration) (h B : H),
      Phys x h → Phys x B → ∀ᵐ p ∂μ, h p = B p := by
  intro K disk ν omega S G
  letI := G.ambientT2
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro P
  letI : MeasurableSpace P := borel _
  intro Bundle₀ J
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  intro μ g b A₀ D₀ k V H Phys x h B hh hB
  let read := fun q : P => originalTensorReadout (V := ASDAdjoint.Fiber Bundle₀)
    (p := 1) V g q b
  let coeff := fun T : H => CovariantWeakSobolev.weightedTensor V g b (fun _ => 1) T
  have hread (T : H) (q : P) : coeff T q = read q (T q) := by
    apply PiLp.ext
    intro i
    simp only [coeff, CovariantWeakSobolev.weightedTensor, read,
      originalTensorReadout_full_value, one_mul]
  let target := fun q : P =>
    (1 : ℝ) • (ASDDomains.zeroJet Bundle₀ J S.atlas g μ A₀ D₀ 1 k x) q
  change coeff h =ᵐ[μ] target at hh
  change coeff B =ᵐ[μ] target at hB
  have hc : coeff h =ᵐ[μ] coeff B := hh.trans hB.symm
  filter_upwards [hc] with p hp
  apply readout_injective Bundle₀ J g p
  exact (hread h p).symm.trans (hp.trans (hread B p))

theorem one_fixed_physical_sequence_works_in_all_the_flat_window_equations :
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
    let _read := fun (i : I) (h : H) (z : X) => Sum.elim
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
            let E := fun z k => φ (SU2HilbertTrace.toMatrix
              (b₀ k (θ (Q₀ z))))
            let dir := fun (j : Fin 4) (f : X → Quaternion ℝ) z => fderiv ℝ f z (basis j)
            ∀ Q : X → P, Measure.QuasiMeasurePreserving Q (volume.restrict O) S.measure →
              Set.EqOn Q Q₀ O →
              ∀ B : ℕ → H, (∀ n, Phys (x n) (B n)) →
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
                  ∀ n, ∀ᵐ z ∂volume.restrict O, ∀ j,
                    C₀ j z + (∑ k, M z k j • frame z (E z k)) = Bc j z ∧
                    ∀ X' : Fin 4 → V,
                      R' (Q₀ z) (B n (Q₀ z) ![w z j]) = ∑ k, M z k j • X' k →
                      C₀ j z + (∑ k, M z k j • frame z (E z k + φ (matrixRead (X' k)))) =
                        φ (matrixRead (F₀ n j z)) := by
  intro K disk ν omega S G
  letI := G.ambientT2
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro P
  letI : MeasurableSpace P := borel _
  intro Bundle₀ J
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  intro μ g b A₀ D₀ k V X I C χ ctr valid basis H Phys read above triv obs Frame
    hG hflat hνnat x i R A center W hrows T L Pscale t α hT hα hscale hend
    ρ φ hρ hφ F₀ hF e c hc θ hθ Y F Iend proj Fcols U χend dχend Fₖ R' Cend v₀ b₀
    q₀ hq D d O hOT hO hD Q₀ M hMaps w hw E dir Q hQ hQ₀ B hB
  obtain ⟨Bc, frame, C₀, hBc, hcurv, hsmooth, heval, hmul, hderiv, hseq⟩ :=
    one_flat_window_carries_every_actual_shifted_connection_with_the_same_frame
      S hG hflat hνnat x i R A hrows T L Pscale t hT hα hscale hend ρ φ hρ hφ F₀ hF
      e c hc θ hθ q₀ hq O hOT hO hD 0 M hMaps w hw
  refine ⟨Bc, frame, C₀, hBc, hcurv, hsmooth, heval, hmul, hderiv, ?_⟩
  intro n
  obtain ⟨h, hh, hrow⟩ := hseq n
  have hphysical : ∀ᵐ p ∂μ, h p = B n p :=
    same_physical_tensor S (x n) h (B n) hh (hB n)
  have hlocal : ∀ᵐ z ∂volume.restrict O, h (Q₀ z) = B n (Q₀ z) := by
    filter_upwards [ae_restrict_mem hO.measurableSet, hQ.ae hphysical] with z hz heq
    change h (Q z) = B n (Q z) at heq
    rw [hQ₀ hz] at heq
    exact heq
  filter_upwards [hlocal, hrow] with z heq hz
  intro j
  obtain ⟨hbase, hshift⟩ := hz j
  constructor
  · simpa only [E, add_zero, Prod.mk.eta] using hbase
  · intro X' hX
    rw [← heq] at hX
    simpa only [E, add_zero, Prod.mk.eta] using hshift X' hX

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
    let _read := fun (i : I) (h : H) (z : X) => Sum.elim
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
            let E := fun z k => φ (SU2HilbertTrace.toMatrix
              (b₀ k (θ (Q₀ z))))
            let dir := fun (j : Fin 4) (f : X → Quaternion ℝ) z => fderiv ℝ f z (basis j)
            ∀ Q : X → P, Measure.QuasiMeasurePreserving Q (volume.restrict O) S.measure →
              Set.EqOn Q Q₀ O →
              ∀ B : ℕ → H, (∀ n, Phys (x n) (B n)) →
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
                  ∀ n, ∀ᵐ z ∂volume.restrict O, ∀ j,
                    C₀ j z + (∑ k, M z k j • frame z (E z k)) = Bc j z ∧
                    ∀ X' : Fin 4 → V,
                      R' (Q₀ z) (B n (Q₀ z) ![w z j]) = ∑ k, M z k j • X' k →
                      C₀ j z + (∑ k, M z k j • frame z (E z k + φ (matrixRead (X' k)))) =
                        φ (matrixRead (F₀ n j z)) := one_fixed_physical_sequence_works_in_all_the_flat_window_equations.{u}

end KnotHolonomy.ProofExecution20261113.OriginalOneFixedPhysicalSequenceWorksInAllTheFlatWindowEquations
