import KnotHolonomy.ProofExecution20261113.OriginalEveryPairedPhysicalReadingControlsANeighborhoodOfEachLimitPoint
import KnotHolonomy.ProofExecution20261113.OriginalOnePairedRowSuppliesItsPhysicalCostAndAllTerminalTests
import KnotHolonomy.ProofExecution20261113.OriginalTheWholeRelativeStripLiftsInOneChartAroundEveryLimitPoint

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
open scoped ENNReal
open OriginalFullWeakCurvatureDeterminesOnePhysicalWindowAtEveryBasePoint (SameFullPhysicalInput)
local notation "E4" => AffineSpace4
open OriginalDeckConnectionHasItsActualSmallEnergyCoulombGauge (integerDeck)
open OriginalUnweightedCoreCurvaturesConvergeOnTheirActualSignedEndPieces
open OriginalTheFourEndRowsMeasureExactlyTheSameZeroSlotDifference
open KnotHolonomy.Analysis.SU2BoundaryPlane (SU2)
open KnotHolonomy.FullContracts20261013.FloerConstruction.SmoothFlat
open OriginalFullPerturbedBodyHasItsActualEnergyControl
open OriginalOnePairedRowSuppliesItsPhysicalCostAndAllTerminalTests
open OriginalTheWholeRelativeStripLiftsInOneChartAroundEveryLimitPoint
local notation "ℍᵣ" => Quaternion ℝ

open OriginalEveryPairedPhysicalReadingControlsANeighborhoodOfEachLimitPoint
open private subtract_frame_rows from
  KnotHolonomy.ProofExecution20261113.OriginalEveryPairedPhysicalReadingControlsANeighborhoodOfEachLimitPoint

local notation "E₄" => EuclideanSpace ℝ (Fin 4)
local notation "F₃" => (ℝ × EuclideanSpace ℝ (Fin 3))

namespace KnotHolonomy.ProofExecution20261113.OriginalOnePairedTableKeepsEveryAdmissiblePhysicalChartTest

universe u

private def universalMovingTest {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (e : Bool) (ψ : Matrix2 →L[ℝ] Quaternion ℝ)
    (Good : ASDAdjoint.CovariantTensor S.bundle 1 → ℝ → ℝ → ℝ →
      (ℝ × EndBase K e → Quaternion ℝ × PiLp 2 (fun _ : Fin 4 => Quaternion ℝ)) → Prop) : Prop :=
    let G := S.completion
    let E := S.bundle
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    let P := ASDGeometry.Complement G
    letI : ∀ q : P, NormedAddCommGroup (E.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.normedFiber E q
    letI : ∀ q : P, InnerProductSpace ℂ (E.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.hermitianFiber E q
    letI : ∀ q : P, NormedSpace ℝ (E.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.realNormedFiber E q
    letI : ∀ q : P, IsScalarTower ℝ ℂ (E.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.scalarTower E q
    letI : ∀ q : P, FiniteDimensional ℂ (E.Fiber q) :=
      fun q => ASDAdjoint.fiberFiniteDimensional E q
    letI : ∀ q : P, CompleteSpace (E.Fiber q) :=
      fun q => ASDAdjoint.fiberCompleteSpace E q
    letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber E q) :=
      fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (E.Fiber q)))
    letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber E q) :=
      fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (E.Fiber q)))
    letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber E q) :=
      fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (E.Fiber q)))
    let η := ψ.comp SU2HilbertTrace.toMatrix
    let Y := EndBase K e
    let r (t : ℝ) : Completion.PositiveTime :=
      ⟨max 1 t, zero_lt_one.trans_le (le_max_left 1 t)⟩
    let row (T : ASDAdjoint.CovariantTensor E 1) (p : ℝ × Y) :=
      actualEndRankOneCoefficients E e (ν : ℝ) 1 T (p.2, r p.1)
    let X (T : ASDAdjoint.CovariantTensor E 1) (p : ℝ × Y) :
        PiLp 2 (fun _ : Fin 4 => Quaternion ℝ) :=
      WithLp.toLp 2 (fun i : Fin 4 => η (row T p i))
    letI : MeasurableSpace P := borel P
    let H₁ := ASDAdjoint.CovariantTensor E 1
    let σ := fun y : Y =>
      stereographic' 3 (ASDGeometry.endKnot (K := K) e (1 : Circle)) y.val
    let D₀ : Fin 4 → Y → (ℝ × Model 3) :=
      Fin.cons (fun _ => (1, 0)) (fun k y =>
        (0, mfderiv (𝓡 3) (𝓡 3) σ y
          (patchedConeFrame (ASDGeometry.endKnot (K := K) e) (ν : ℝ) 1 y k)))
    let C₀ := S.boundary e
    let v₀ := fun y : Y => patchedConeFrame (ASDGeometry.endKnot (K := K) e) (ν : ℝ) 1 y
    let b₀ : Fin 4 → ℝ × Y → SU2HilbertTrace.HilbertSU2 :=
      Fin.cons (fun _ => 0) (fun j p => SU2HilbertTrace.toActual.symm
        (GaugeGeometry.tangentFormToSU2 (𝓡 3) C₀.val C₀.property.1 p.2 (v₀ p.2 j)))
    let B' := fun i p => η (b₀ i p)
    let ξ := fun p : ℝ × Y => (p.1, σ p.2)
      ∀ (T : H₁) (a b err : ℝ) (v : ℝ × Y → Quaternion ℝ × PiLp 2 (fun _ : Fin 4 => Quaternion ℝ)), Good T a b err v →
      let m₀ := ((volume : Measure ℝ).restrict (Icc a b)).prod (endBaseVolume K ν e)
      0 ≤ err ∧ MemLp (fun p => (v p).2) 2 m₀ ∧
      (∫ p, (1 + p.1 - a) * ‖(v p).2‖ ^ 2 ∂m₀) ≤ 25 * err ∧
      let μ := endBaseVolume K ν e
      let A' := fun i p => B' i p + X T p i
      ∀ l : ℕ, a ≤ (l : ℝ) - 1 → (l : ℝ) + 2 ≤ b →
      let m₁ := ((volume : Measure ℝ).restrict (Icc ((l : ℝ) - 1) ((l : ℝ) + 2))).prod μ
      ∀ (W' : Set (NativeP S)) (q : E₄ → (NativeP S)) (ξ₀ : (NativeP S) → ℝ × Y)
        (Γ : Type) [Fintype Γ] [Group Γ]
        (b₁ : E₄) (L₀ : E₄ ≃L[ℝ] E₄)
        (D U₁ Z₀ : Set E₄) (O : Γ → E₄ ≃ₜ E₄) (t : ℝ),
        ξ₀ '' W' ⊆ Icc ((l : ℝ) - 1) ((l : ℝ) + 2) ×ˢ Set.univ →
        let V := U₁ \ Z₀
        volume.restrict V = volume.restrict U₁ →
        ∀ W : Set E₄, V ⊆ W → W ⊆ U₁ → IsOpen W →
        let α₁ := actualAffineCoordinateEquiv b₁ L₀
        0 < t →
        α₁ '' W ⊆ D →
        MapsTo (q ∘ α₁) W W' →
        InjOn ξ₀ W' →
        (∀ δ γ y, O δ (O γ y) = O (δ * γ) y) →
        (∀ δ, MapsTo (O δ) D D) →
        (∀ y ∈ D, ∀ z ∈ D, q y = q z ↔ ∃ δ, O δ y = z) →
        let π₀ := ξ₀ ∘ q ∘ α₁
        let κ := fun δ x => α₁.symm (O δ (α₁ x))
        ∀ (W₀ : Set (NativeP S)) (Ω : Set E₄) (d₁ : E₄ → ℝ),
        let D₁ := fun z => ∑ δ, d₁ ((O δ).symm (α₁ z))
        let η₁ := (volume.restrict Ω).withDensity (fun x => ENNReal.ofReal (d₁ x))
        MeasurableSet W' →
        W' ⊆ W₀ →
        Measurable q →
        Measurable ξ₀ →
        (S.measure.restrict W').map ξ₀ = m₁.restrict (ξ₀ '' W') →
        AEMeasurable d₁ (volume.restrict Ω) →
        (∀ᵐ y ∂volume.restrict Ω, 0 ≤ d₁ y) →
        η₁.map q = S.measure.restrict W₀ →
        α₁ '' W ⊆ Ω →
        IsOpen V →
        (∀ δ, MeasurePreserving (O δ) volume volume) →
        (∀ δ, (O δ) '' Ω = Ω) →
        0 < D₁ 0 →
        (∀ᵐ y ∂volume.restrict Ω, y ∈ D) →
        (∀ δ, ContinuousOn (fun z => d₁ ((O δ).symm (α₁ z))) W) →
        ∀ c₁ : ℝ≥0∞,
        let τ := volume.restrict V
        let Z₁ := Lp ℍᵣ 2 τ
        c₁ ≠ (⊤ : ℝ≥0∞) → Measurable π₀ → (volume.restrict W).map π₀ ≤ c₁ • m₁ →
        ∀ (frame : E₄ → ℍᵣ ≃ₗᵢ[ℝ] ℍᵣ) (M : Fin 4 → Fin 4 → E₄ → ℝ),
        ContinuousOn (fun z => (frame z).toContinuousLinearEquiv.toContinuousLinearMap) W →
        (∀ k i, ContinuousOn (M k i) W) →
        (∀ z ∈ W, ∀ i, ∑ k, (M k i z) ^ 2 ≤ (2 : ℝ) ^ 2) →
          let χ := ξ ∘ π₀
          let e₁ := fun i : Fin 4 => EuclideanSpace.single i (1 : ℝ)
          ContDiffOn ℝ ∞ χ W →
          (∀ z ∈ W, ∀ J : E₄ ≃L[ℝ] F₃,
            let ψ₁ := J.symm ∘ χ
            ContDiffAt ℝ 1 ψ₁ z ∧ (fderiv ℝ ψ₁ z).IsInvertible ∧
            fderiv ℝ ψ₁ z = J.symm.toContinuousLinearMap.comp (fderiv ℝ χ z) ∧
            ∀ i, fderiv ℝ ψ₁ z (e₁ i) =
              ∑ k, M k i z • J.symm (D₀ k (π₀ z).2)) →
          ∀ (Ac Bc C₁ : Fin 4 → E₄ → ℍᵣ),
            (∀ x : ℍᵣ, ContDiffOn ℝ 1 (fun z => frame z x) W) →
            (∀ z ∈ W, ∀ x y, frame z (x * y) = frame z x * frame z y) →
            (∀ z ∈ W, ∀ x i, fderiv ℝ (fun w => frame w x) z (e₁ i) =
              frame z x * C₁ i z - C₁ i z * frame z x) →
            (∀ i, ContinuousOn (Ac i) W) → (∀ i, ContinuousOn (Bc i) W) →
            (∀ᵐ z ∂volume.restrict W, ∀ i,
              C₁ i z + (∑ k, M k i z • frame z (B' k (π₀ z))) = Bc i z ∧
              C₁ i z + (∑ k, M k i z • frame z (A' k (π₀ z))) = Ac i z) →
            ∀ (G₁ : E₄ → Matrix (Fin 4) (Fin 4) ℝ),
            let M₀ := fun z => Matrix.of (fun k i => M k i z)
            let H₀ := fun z => (G₁ z)⁻¹
            (∀ z ∈ W, (M₀ z)ᵀ * M₀ z = t ^ 2 • G₁ z) →
            (∀ z ∈ W, (G₁ z).PosDef) →
            ContinuousOn G₁ W →
            (∀ δ, ContDiff ℝ 1 (κ δ)) →
            (∀ δ γ x, κ δ (κ γ x) = κ (δ * γ) x) →
            (∀ x ∈ W, ∀ y ∈ W, χ x = χ y ↔ ∃ δ, κ δ x = y) →
            (∀ x ∈ W, ∃ D' : E₄ ≃L[ℝ] F₃, HasFDerivAt χ (D' : E₄ →L[ℝ] F₃) x) →
            ContinuousOn π₀ W →
            MapsTo π₀ W (Ioo ((l : ℝ) - 1) ((l : ℝ) + 2) ×ˢ Set.univ) →
            ∃ W₁ b' : Z₁, ∃ R : Fin 4 → Z₁,
            (⇑W₁ =ᵐ[τ] fun u => frame u ((v (π₀ u)).1)) ∧
            (∀ᵐ z ∂τ, ‖b' z‖ = 1) ∧
            ‖W₁ - b'‖ ^ 2 ≤ c₁.toReal * (125 * err) ∧
            (∑ i, (eLpNorm (⇑(R i)) 2 (volume.restrict U₁)).toReal) ≤
              16 * (2 : ℝ) * c₁.toReal ^ (1 / 2 : ℝ) * Real.sqrt (25 * err) ∧
            (∑ i, (eLpNorm (⇑(R i)) 2 (volume.restrict U₁)).toReal) = (∑ i, ‖R i‖) ∧
            (∑ i, ‖R i‖) ≤ 16 * (2 : ℝ) * c₁.toReal ^ (1 / 2 : ℝ) *
              Real.sqrt (∫ p in {p : ℝ × Y | |p.1 - (l : ℝ)| ≤ 2}, ‖(v p).2‖ ^ 2 ∂m₀) ∧
            ((∀ᵐ z ∂τ, b - 6 ≤ (π₀ z).1) →
              (1 + b - a) * ‖W₁ - b'‖ ^ 2 ≤ c₁.toReal * (216 * Real.exp 6 * err)) ∧
            (∀ n N₂ : ℕ, a ≤ (n : ℝ) → n + (n + 1) + 12 + (n + 1) ^ 6 ≤ N₂ →
              (N₂ : ℝ) - 1 < b → N₂ - (n + 1) - 3 ≤ l → l < N₂ - 3 →
              let L : ℝ := ↑(n + 1 : ℕ)
              L * (∑ i, ‖(L ^ 2) • R i‖) ≤ 16 * (2 : ℝ) * c₁.toReal ^ (1 / 2 : ℝ) *
                Real.sqrt (25 * err)) ∧
            ∀ φ : E₄ → ℍᵣ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ V →
            let u := fun i z => fderiv ℝ φ z (e₁ i) + Bc i z * φ z - φ z * Ac i z
            let g₁ := fun i j z => D₁ z / D₁ 0 * H₀ z j i
            (∀ i, MemLp (u i) 2 τ) ∧
            (∀ i, (∫ x, ⟪R i x, φ x⟫_ℝ ∂τ) + (∫ x, ⟪W₁ x, u i x⟫_ℝ ∂τ) = 0) ∧
            Integrable (fun z => ∑ i, ∑ j, g₁ i j z * ⟪R i z, u j z⟫_ℝ) τ ∧
            (∫ z, ∑ i, ∑ j, g₁ i j z * ⟪R i z, u j z⟫_ℝ ∂τ) = 0

theorem one_paired_table_keeps_every_admissible_physical_chart_test :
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
    ∃ Good : H → ℝ → ℝ → ℝ → (ℝ × Y → Quaternion ℝ × PiLp 2 (fun _ : Fin 4 => Quaternion ℝ)) → Prop,
     (letI : ∀ q : P, NormedAddCommGroup (Bundle₀.Fiber q) :=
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
      ∀ c : ∀ e : Bool, NativeEndCylinder K e ≃ₜ ↥(nativeEndRegion G e),
      (∀ e, ActualUncutEndRead S e (c e)) →
      ∀ θ : NativeP S → ℝ × EndBase K e,
      (∀ x, θ (c e x).val = endTimeProduct K e x) →
      ∀ (α : CobordismPerturbations.ConnectionCore S)
        (A : ASDConfiguration.SmoothSU2Connection Bundle₀) (F₀ : ASDClosedGraph.TwoForm Bundle₀),
      A.val.val = CobordismPerturbations.coreConnection S α →
      ASDClosedGraph.CurvatureRepresents Bundle₀ A.val.val F₀ →
      let d := fun q : P => ‖readOriginalFullCurvature S F₀ q‖ ^ 2 / (2 : ℝ)
      Integrable d S.measure →
      let rows := fun e (s : ℝ) =>
        ∫ y, d (c e (endTimeCylinder K e (s, y))).val ∂endBaseVolume K ν e
      let cost := fun s => rows false s + rows true s
      let μ := endBaseVolume K ν e
      let U := α.val.val
      CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel U →
      ∀ (a b : ℝ) (ha : 2 < a) (hab : a < b),
      ∀ R₁ : CobordismPerturbations.EndRestrictionOutput S
        (CobordismPerturbations.coreConnection S α),
      ∀ (A₀ : FlatConnection (ASDGeometry.endKnot (K := K) e))
        (g₀ : KnotHolonomy.ProofContracts20261013.ModuliSmoothComplement.Gauge (ASDGeometry.endKnot (K := K) e)),
      KnotHolonomy.ProofContracts20261013.ModuliSmoothComplement.act g₀ (S.boundary e) = A₀.val →
      let hb₁ : 1 < b := lt_trans (by norm_num : (1 : ℝ) < 2) (ha.trans hab)
      let rows := fun y : Y =>
        formRows ν (R₁.connection e ⟨b, zero_lt_one.trans hb₁⟩ hb₁) y - formRows ν A₀.val y
      MemLp rows 2 μ →
      let Z (T : ASDAdjoint.CovariantTensor Bundle₀ 1) (q : P) :=
        CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber Bundle₀)
          (p := 1) ASDAdjoint.AdjointModel S.metricData.metric q
          ASDDomains.coefficientBasis (T q)
      ∀ (x : S.Configuration) (T : ASDAdjoint.CovariantTensor Bundle₀ 1),
        ((fun q => x.val 0 q) =ᵐ[S.measure] Z T) →
      ∀ (y : S.Configuration),
        ((fun q => y.val 0 q) =ᵐ[S.measure] Z U) →
      ∀ (s N c' : ℝ), a ≤ s → b ∈ Ioc s (s + 1) → s ≤ N → 0 ≤ c' →
      IntegrableOn cost (Ioc a (N + 1)) →
      (∀ᵐ t ∂volume.restrict (Ioc a (N + 1)), 0 ≤ cost t) →
      (∫ y, ‖rows y‖ ^ 2 ∂μ) ≤ (2 * c') ^ 2 * (∫ t in Ioc s (s + 1), cost t) →
      let wt := fun t : ℝ => 1 + t - a
      let m := ∫ t in Ioc a (N + 1), (wt t) ^ 3 * cost t
        ∀ (η₀ δ₀ K₀ : ℝ), 0 ≤ η₀ → 0 ≤ δ₀ → 0 ≤ K₀ →
        (N + 2) ^ 4 * δ₀ ≤ η₀ → m ≤ η₀ → dist y x ≤ K₀ * δ₀ → δ₀ ≤ 1 →
        ∃ v : ℝ × Y → Quaternion ℝ × PiLp 2 (fun _ : Fin 4 => Quaternion ℝ), Good T a b ((2 + 4 * (2 * c') ^ 2 + K₀ ^ 2) * η₀) v) ∧
    (let G := S.completion
     let E := S.bundle
     letI := G.ambientCharts
     letI := G.ambientManifold
     letI := S.adjoint.fiberBundle
     letI := S.adjoint.vectorBundle
     letI := S.adjoint.smoothBundle
     let P := ASDGeometry.Complement G
     letI : ∀ q : P, NormedAddCommGroup (E.Fiber q) :=
       fun q => ASDSectors.FramedSU2Bundle.normedFiber E q
     letI : ∀ q : P, InnerProductSpace ℂ (E.Fiber q) :=
       fun q => ASDSectors.FramedSU2Bundle.hermitianFiber E q
     letI : ∀ q : P, NormedSpace ℝ (E.Fiber q) :=
       fun q => ASDSectors.FramedSU2Bundle.realNormedFiber E q
     letI : ∀ q : P, IsScalarTower ℝ ℂ (E.Fiber q) :=
       fun q => ASDSectors.FramedSU2Bundle.scalarTower E q
     letI : ∀ q : P, FiniteDimensional ℂ (E.Fiber q) :=
       fun q => ASDAdjoint.fiberFiniteDimensional E q
     letI : ∀ q : P, CompleteSpace (E.Fiber q) :=
       fun q => ASDAdjoint.fiberCompleteSpace E q
     letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber E q) :=
       fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (E.Fiber q)))
     letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber E q) :=
       fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (E.Fiber q)))
     letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber E q) :=
       fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (E.Fiber q)))
     let η := ψ.comp SU2HilbertTrace.toMatrix
     let Y := EndBase K e
     let r (t : ℝ) : Completion.PositiveTime :=
       ⟨max 1 t, zero_lt_one.trans_le (le_max_left 1 t)⟩
     let row (T : ASDAdjoint.CovariantTensor E 1) (p : ℝ × Y) :=
       actualEndRankOneCoefficients E e (ν : ℝ) 1 T (p.2, r p.1)
     let X (T : ASDAdjoint.CovariantTensor E 1) (p : ℝ × Y) :
         PiLp 2 (fun _ : Fin 4 => Quaternion ℝ) :=
       WithLp.toLp 2 (fun i : Fin 4 => η (row T p i))
     letI : MeasurableSpace P := borel P
     let H₁ := ASDAdjoint.CovariantTensor E 1
     let σ := fun y : Y =>
       stereographic' 3 (ASDGeometry.endKnot (K := K) e (1 : Circle)) y.val
     let D₀ : Fin 4 → Y → (ℝ × Model 3) :=
       Fin.cons (fun _ => (1, 0)) (fun k y =>
         (0, mfderiv (𝓡 3) (𝓡 3) σ y
           (patchedConeFrame (ASDGeometry.endKnot (K := K) e) (ν : ℝ) 1 y k)))
     let C₀ := S.boundary e
     let v₀ := fun y : Y => patchedConeFrame (ASDGeometry.endKnot (K := K) e) (ν : ℝ) 1 y
     let b₀ : Fin 4 → ℝ × Y → SU2HilbertTrace.HilbertSU2 :=
       Fin.cons (fun _ => 0) (fun j p => SU2HilbertTrace.toActual.symm
         (GaugeGeometry.tangentFormToSU2 (𝓡 3) C₀.val C₀.property.1 p.2 (v₀ p.2 j)))
     let B' := fun i p => η (b₀ i p)
     let ξ := fun p : ℝ × Y => (p.1, σ p.2)
       ∀ (T : H₁) (a b err : ℝ) (v : ℝ × Y → Quaternion ℝ × PiLp 2 (fun _ : Fin 4 => Quaternion ℝ)), Good T a b err v →
       let m₀ := ((volume : Measure ℝ).restrict (Icc a b)).prod (endBaseVolume K ν e)
       0 ≤ err ∧ MemLp (fun p => (v p).2) 2 m₀ ∧
       (∫ p, (1 + p.1 - a) * ‖(v p).2‖ ^ 2 ∂m₀) ≤ 25 * err ∧
       let μ := endBaseVolume K ν e
       let A' := fun i p => B' i p + X T p i
       ∀ l : ℕ, a ≤ (l : ℝ) - 1 → (l : ℝ) + 2 ≤ b →
       let m₁ := ((volume : Measure ℝ).restrict (Icc ((l : ℝ) - 1) ((l : ℝ) + 2))).prod μ
       ∀ (W' : Set (NativeP S)) (q : E₄ → (NativeP S)) (ξ₀ : (NativeP S) → ℝ × Y)
         (Γ : Type) [Fintype Γ] [Group Γ]
         (b₁ : E₄) (L₀ : E₄ ≃L[ℝ] E₄)
         (D U₁ Z₀ : Set E₄) (O : Γ → E₄ ≃ₜ E₄) (t : ℝ),
         ξ₀ '' W' ⊆ Icc ((l : ℝ) - 1) ((l : ℝ) + 2) ×ˢ Set.univ →
         let V := U₁ \ Z₀
         volume.restrict V = volume.restrict U₁ →
         ∀ W : Set E₄, V ⊆ W → W ⊆ U₁ → IsOpen W →
         let α₁ := actualAffineCoordinateEquiv b₁ L₀
         0 < t →
         α₁ '' W ⊆ D →
         MapsTo (q ∘ α₁) W W' →
         InjOn ξ₀ W' →
         (∀ δ γ y, O δ (O γ y) = O (δ * γ) y) →
         (∀ δ, MapsTo (O δ) D D) →
         (∀ y ∈ D, ∀ z ∈ D, q y = q z ↔ ∃ δ, O δ y = z) →
         let π₀ := ξ₀ ∘ q ∘ α₁
         let κ := fun δ x => α₁.symm (O δ (α₁ x))
         ∀ (W₀ : Set (NativeP S)) (Ω : Set E₄) (d₁ : E₄ → ℝ),
         let D₁ := fun z => ∑ δ, d₁ ((O δ).symm (α₁ z))
         let η₁ := (volume.restrict Ω).withDensity (fun x => ENNReal.ofReal (d₁ x))
         MeasurableSet W' →
         W' ⊆ W₀ →
         Measurable q →
         Measurable ξ₀ →
         (S.measure.restrict W').map ξ₀ = m₁.restrict (ξ₀ '' W') →
         AEMeasurable d₁ (volume.restrict Ω) →
         (∀ᵐ y ∂volume.restrict Ω, 0 ≤ d₁ y) →
         η₁.map q = S.measure.restrict W₀ →
         α₁ '' W ⊆ Ω →
         IsOpen V →
         (∀ δ, MeasurePreserving (O δ) volume volume) →
         (∀ δ, (O δ) '' Ω = Ω) →
         0 < D₁ 0 →
         (∀ᵐ y ∂volume.restrict Ω, y ∈ D) →
         (∀ δ, ContinuousOn (fun z => d₁ ((O δ).symm (α₁ z))) W) →
         ∀ c₁ : ℝ≥0∞,
         let τ := volume.restrict V
         let Z₁ := Lp ℍᵣ 2 τ
         c₁ ≠ (⊤ : ℝ≥0∞) → Measurable π₀ → (volume.restrict W).map π₀ ≤ c₁ • m₁ →
         ∀ (frame : E₄ → ℍᵣ ≃ₗᵢ[ℝ] ℍᵣ) (M : Fin 4 → Fin 4 → E₄ → ℝ),
         ContinuousOn (fun z => (frame z).toContinuousLinearEquiv.toContinuousLinearMap) W →
         (∀ k i, ContinuousOn (M k i) W) →
         (∀ z ∈ W, ∀ i, ∑ k, (M k i z) ^ 2 ≤ (2 : ℝ) ^ 2) →
           let χ := ξ ∘ π₀
           let e₁ := fun i : Fin 4 => EuclideanSpace.single i (1 : ℝ)
           ContDiffOn ℝ ∞ χ W →
           (∀ z ∈ W, ∀ J : E₄ ≃L[ℝ] F₃,
             let ψ₁ := J.symm ∘ χ
             ContDiffAt ℝ 1 ψ₁ z ∧ (fderiv ℝ ψ₁ z).IsInvertible ∧
             fderiv ℝ ψ₁ z = J.symm.toContinuousLinearMap.comp (fderiv ℝ χ z) ∧
             ∀ i, fderiv ℝ ψ₁ z (e₁ i) =
               ∑ k, M k i z • J.symm (D₀ k (π₀ z).2)) →
           ∀ (Ac Bc C₁ : Fin 4 → E₄ → ℍᵣ),
             (∀ x : ℍᵣ, ContDiffOn ℝ 1 (fun z => frame z x) W) →
             (∀ z ∈ W, ∀ x y, frame z (x * y) = frame z x * frame z y) →
             (∀ z ∈ W, ∀ x i, fderiv ℝ (fun w => frame w x) z (e₁ i) =
               frame z x * C₁ i z - C₁ i z * frame z x) →
             (∀ i, ContinuousOn (Ac i) W) → (∀ i, ContinuousOn (Bc i) W) →
             (∀ᵐ z ∂volume.restrict W, ∀ i,
               C₁ i z + (∑ k, M k i z • frame z (B' k (π₀ z))) = Bc i z ∧
               C₁ i z + (∑ k, M k i z • frame z (A' k (π₀ z))) = Ac i z) →
             ∀ (G₁ : E₄ → Matrix (Fin 4) (Fin 4) ℝ),
             let M₀ := fun z => Matrix.of (fun k i => M k i z)
             let H₀ := fun z => (G₁ z)⁻¹
             (∀ z ∈ W, (M₀ z)ᵀ * M₀ z = t ^ 2 • G₁ z) →
             (∀ z ∈ W, (G₁ z).PosDef) →
             ContinuousOn G₁ W →
             (∀ δ, ContDiff ℝ 1 (κ δ)) →
             (∀ δ γ x, κ δ (κ γ x) = κ (δ * γ) x) →
             (∀ x ∈ W, ∀ y ∈ W, χ x = χ y ↔ ∃ δ, κ δ x = y) →
             (∀ x ∈ W, ∃ D' : E₄ ≃L[ℝ] F₃, HasFDerivAt χ (D' : E₄ →L[ℝ] F₃) x) →
             ContinuousOn π₀ W →
             MapsTo π₀ W (Ioo ((l : ℝ) - 1) ((l : ℝ) + 2) ×ˢ Set.univ) →
             ∃ W₁ b' : Z₁, ∃ R : Fin 4 → Z₁,
             (⇑W₁ =ᵐ[τ] fun u => frame u ((v (π₀ u)).1)) ∧
             (∀ᵐ z ∂τ, ‖b' z‖ = 1) ∧
             ‖W₁ - b'‖ ^ 2 ≤ c₁.toReal * (125 * err) ∧
             (∑ i, (eLpNorm (⇑(R i)) 2 (volume.restrict U₁)).toReal) ≤
               16 * (2 : ℝ) * c₁.toReal ^ (1 / 2 : ℝ) * Real.sqrt (25 * err) ∧
             (∑ i, (eLpNorm (⇑(R i)) 2 (volume.restrict U₁)).toReal) = (∑ i, ‖R i‖) ∧
             (∑ i, ‖R i‖) ≤ 16 * (2 : ℝ) * c₁.toReal ^ (1 / 2 : ℝ) *
               Real.sqrt (∫ p in {p : ℝ × Y | |p.1 - (l : ℝ)| ≤ 2}, ‖(v p).2‖ ^ 2 ∂m₀) ∧
             ((∀ᵐ z ∂τ, b - 6 ≤ (π₀ z).1) →
               (1 + b - a) * ‖W₁ - b'‖ ^ 2 ≤ c₁.toReal * (216 * Real.exp 6 * err)) ∧
             (∀ n N₂ : ℕ, a ≤ (n : ℝ) → n + (n + 1) + 12 + (n + 1) ^ 6 ≤ N₂ →
               (N₂ : ℝ) - 1 < b → N₂ - (n + 1) - 3 ≤ l → l < N₂ - 3 →
               let L : ℝ := ↑(n + 1 : ℕ)
               L * (∑ i, ‖(L ^ 2) • R i‖) ≤ 16 * (2 : ℝ) * c₁.toReal ^ (1 / 2 : ℝ) *
                 Real.sqrt (25 * err)) ∧
             ∀ φ : E₄ → ℍᵣ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ V →
             let u := fun i z => fderiv ℝ φ z (e₁ i) + Bc i z * φ z - φ z * Ac i z
             let g₁ := fun i j z => D₁ z / D₁ 0 * H₀ z j i
             (∀ i, MemLp (u i) 2 τ) ∧
             (∀ i, (∫ x, ⟪R i x, φ x⟫_ℝ ∂τ) + (∫ x, ⟪W₁ x, u i x⟫_ℝ ∂τ) = 0) ∧
             Integrable (fun z => ∑ i, ∑ j, g₁ i j z * ⟪R i z, u j z⟫_ℝ) τ ∧
             (∫ z, ∑ i, ∑ j, g₁ i j z * ⟪R i z, u j z⟫_ℝ ∂τ) = 0) ∧
    ∀ (c : NativeEndCylinder K e ≃ₜ ↥(nativeEndRegion S.completion e)),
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
                  (∀ n, Measurable (π₀ n) ∧
                    Measure.map (π₀ n) (volume.restrict W) ≤
                      C • (((volume : Measure ℝ).restrict (Icc (a n) (b n))).prod (endBaseVolume K ν e))) ∧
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
                    (∫ z, ∑ i, ∑ j, g₁ i j z * ⟪R i z, u j z⟫_ℝ ∂τ) = 0) := by
  intro K disk ν omega S
  let _ := S.completion.ambientT2
  let _ := S.completion.ambientCharts
  let _ := S.completion.ambientManifold
  let _ : MeasurableSpace (NativeP S) := borel _
  intro P Bundle₀ J
  let _ := J.fiberBundle
  let _ := J.vectorBundle
  let _ := J.smoothBundle
  intro H Phys G I chartAt base ctr trivAt valid Amb X hG hflat hν e ψ hψ Y
  have hν' : 0 < (ν : ℝ) := by exact_mod_cast (lt_trans Nat.zero_lt_one hν)
  obtain ⟨Good, hsupply, htest⟩ :=
    one_paired_row_supplies_its_physical_cost_and_all_terminal_tests S hG hν' e ψ hψ
  have hfull : universalMovingTest S e ψ Good := htest
  refine ⟨Good, hsupply, hfull, ?_⟩
  intro c hc j dEnd Uend
  obtain ⟨θ, hm, hθ, hU, hcont, chooseSample⟩ :=
    the_whole_relative_strip_lifts_in_one_chart_around_every_limit_point S hG hflat hν e c hc
  refine ⟨θ, hm, hθ, hU, hcont, ?_⟩
  intro m X₀ Y₀ ι Fend _u p hp
  obtain ⟨hheight, hrange, windows⟩ := chooseSample p hp
  refine ⟨hheight, hrange, ?_⟩
  intro i hi L t R α haxis hR hvalid ht hα hball charts coord c₀ Ω Wphys D d ord
    above hdeck mid hmid T hopen hzero hT ht₁ F st eᵢ y Fraw sgn g A D₀ hraw
    P₀ Glocal hId hsmooth hpd hrows Z₀
  obtain ⟨Pscale, _, heq, himage, _, _, _, _, q₀, q, _, _, hq, hmap,
      hdmeas, hdnn, hDae, Γ, hfin, hgroup, hpres, hΩ, hstable, horbit,
      _, hden, hone, hdensity, hdensityPos, C, hC, split, he, hnull, ρ, hρ,
      hUT, hv, hw, hvw, hwu, _, _, hμv, _, hD, _, _, hslabs⟩ :=
    windows i hi L t R α haxis hR hvalid ht hα hball hdeck hmid T hopen hzero hT ht₁
      y Fraw sgn g A D₀ hraw hId hsmooth hpd hrows
  let _ : Fintype Γ := hfin
  let O := fun γ : Γ => γ.val.1.toHomeomorph
  let D₁ := fun z : Model 4 => ∑ δ : Γ, d ((O δ).symm (α z))
  let density := fun z => D₁ z / D₁ 0
  refine ⟨density, hone, hdensity, hdensityPos, C, hC, split, ?_⟩
  intro Z
  refine ⟨he, hnull, ρ, hρ, ?_⟩
  intro U V W
  refine ⟨hUT, hv, hw, hvw, hwu, hμv, ?_⟩
  intro t₀ ht₀ a b s f hf hshift ρ₀ hρ₀ F₀ hF band B A₁ hB hpull Aq hAq dir
  let Q := q ∘ α
  let π₀ := fun (n : ℕ) (z : E4) => ((θ (Q z)).1 + s n, (θ (Q z)).2)
  obtain ⟨M, hM, hbound, hcolumns, _, Bc, frame, C₀, hBc, hcurv,
      hframe, heval, hmul, hderiv, hcoef, hmeasure, honeFrame, hlift⟩ :=
    hslabs t₀ ht₀ f hf hshift ρ₀ ψ hρ₀ hψ F₀ hF B A₁ hB hpull
  have htargets : ∀ n, MapsTo (π₀ n) W (Ioo (a n) (b n) ×ˢ univ) := by
    intro n
    obtain ⟨_, _, _, _, _, _, _, _, _, htarget, _⟩ := hmeasure n
    exact htarget
  refine ⟨Bc, frame, π₀, ?_⟩
  intro χ
  refine ⟨hBc, hcurv, fun n z hz J => ⟨(hcolumns n z hz J).1, (hcolumns n z hz J).2.1⟩,
    fun x => (heval x).continuousOn, htargets, ?_, honeFrame, hlift, ?_, ?_⟩
  · intro n
    obtain ⟨_, _, _, _, _, _, _, hπmeas, _, _, hπbound, _⟩ := hmeasure n
    exact ⟨hπmeas, hπbound⟩
  · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hmetric, _⟩ := hmeasure 0
    refine ⟨M, hbound, hmetric, ?_⟩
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
    intro toQ pos row Xend
    filter_upwards [hcoef] with z hz
    intro n j
    exact subtract_frame_rows (fun k => M z k j) (frame z) _
      (fun k => Xend (A₁ n) (π₀ n z) k) (C₀ j z) (Aq n j z) (Bc j z)
      (hz n j).1 (hz n j).2
  intro n a₀ b₀ err v hv₀ hleft hright
  let τ := fun p : ℝ × Y => (p.1 + s n, p.2)
  let ξ₀ := τ ∘ θ
  let W' := Wphys ∩ (Uend ∩ ξ₀ ⁻¹' (Icc (a n) (b n) ×ˢ univ))
  have hstrip : ξ₀ '' W' ⊆ Icc (a n) (b n) ×ˢ univ := by
    rintro _ ⟨p, hp, rfl⟩
    exact hp.2.2
  obtain ⟨_, _, hW'meas, hW'sub, hξmeas, hξinj, hQW', hπmeas, hπcont, hπtarget,
      hπbound, hξmap, hχsmooth, _, hχderiv, hmetric, hcontinuous, hdiff, hproduct,
      hfibers, _, _, _, _⟩ := hmeasure n
  have hWT : W ⊆ T := fun _ hz => hUT (hwu hz)
  obtain ⟨_, _, _, hlocal⟩ := htest (A₁ n) a₀ b₀ err v hv₀
  have hwindow := hlocal (t₀ n) hleft hright
    W' q ξ₀ Γ c₀ Pscale D U Z O t hstrip hμv W hvw hwu hw
  subst α
  obtain ⟨W₁, b', R₁, hw₁, hrest⟩ := hwindow ht hD hQW' hξinj hgroup hstable horbit
    Wphys Ω d hW'meas hW'sub hq hξmeas hξmap hdmeas hdnn hmap
    ((Set.image_mono hWT).trans himage) hv hpres hΩ hden hDae hcontinuous
    C hC hπmeas hπbound frame (fun k i z => M z k i) hframe.continuousOn hM hbound
    hχsmooth (hcolumns n) (Aq n) Bc C₀ heval hmul hderiv
    (fun j => (hAq n j).mono hWT) (fun j => (hBc j).1.continuousOn.mono hWT)
    (hcoef.mono (fun _ hz => hz n)) Glocal hmetric
    (fun z hz => hpd z (hWT hz)) (hsmooth.continuousOn.mono hWT)
    hdiff hproduct hfibers hχderiv hπcont hπtarget
  exact ⟨W₁, b', R₁, fun i => Lp.memLp (R₁ i), Lp.memLp W₁, hw₁, hrest⟩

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
    ∃ Good : H → ℝ → ℝ → ℝ → (ℝ × Y → Quaternion ℝ × PiLp 2 (fun _ : Fin 4 => Quaternion ℝ)) → Prop,
     (letI : ∀ q : P, NormedAddCommGroup (Bundle₀.Fiber q) :=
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
      ∀ c : ∀ e : Bool, NativeEndCylinder K e ≃ₜ ↥(nativeEndRegion G e),
      (∀ e, ActualUncutEndRead S e (c e)) →
      ∀ θ : NativeP S → ℝ × EndBase K e,
      (∀ x, θ (c e x).val = endTimeProduct K e x) →
      ∀ (α : CobordismPerturbations.ConnectionCore S)
        (A : ASDConfiguration.SmoothSU2Connection Bundle₀) (F₀ : ASDClosedGraph.TwoForm Bundle₀),
      A.val.val = CobordismPerturbations.coreConnection S α →
      ASDClosedGraph.CurvatureRepresents Bundle₀ A.val.val F₀ →
      let d := fun q : P => ‖readOriginalFullCurvature S F₀ q‖ ^ 2 / (2 : ℝ)
      Integrable d S.measure →
      let rows := fun e (s : ℝ) =>
        ∫ y, d (c e (endTimeCylinder K e (s, y))).val ∂endBaseVolume K ν e
      let cost := fun s => rows false s + rows true s
      let μ := endBaseVolume K ν e
      let U := α.val.val
      CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel U →
      ∀ (a b : ℝ) (ha : 2 < a) (hab : a < b),
      ∀ R₁ : CobordismPerturbations.EndRestrictionOutput S
        (CobordismPerturbations.coreConnection S α),
      ∀ (A₀ : FlatConnection (ASDGeometry.endKnot (K := K) e))
        (g₀ : KnotHolonomy.ProofContracts20261013.ModuliSmoothComplement.Gauge (ASDGeometry.endKnot (K := K) e)),
      KnotHolonomy.ProofContracts20261013.ModuliSmoothComplement.act g₀ (S.boundary e) = A₀.val →
      let hb₁ : 1 < b := lt_trans (by norm_num : (1 : ℝ) < 2) (ha.trans hab)
      let rows := fun y : Y =>
        formRows ν (R₁.connection e ⟨b, zero_lt_one.trans hb₁⟩ hb₁) y - formRows ν A₀.val y
      MemLp rows 2 μ →
      let Z (T : ASDAdjoint.CovariantTensor Bundle₀ 1) (q : P) :=
        CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber Bundle₀)
          (p := 1) ASDAdjoint.AdjointModel S.metricData.metric q
          ASDDomains.coefficientBasis (T q)
      ∀ (x : S.Configuration) (T : ASDAdjoint.CovariantTensor Bundle₀ 1),
        ((fun q => x.val 0 q) =ᵐ[S.measure] Z T) →
      ∀ (y : S.Configuration),
        ((fun q => y.val 0 q) =ᵐ[S.measure] Z U) →
      ∀ (s N c' : ℝ), a ≤ s → b ∈ Ioc s (s + 1) → s ≤ N → 0 ≤ c' →
      IntegrableOn cost (Ioc a (N + 1)) →
      (∀ᵐ t ∂volume.restrict (Ioc a (N + 1)), 0 ≤ cost t) →
      (∫ y, ‖rows y‖ ^ 2 ∂μ) ≤ (2 * c') ^ 2 * (∫ t in Ioc s (s + 1), cost t) →
      let wt := fun t : ℝ => 1 + t - a
      let m := ∫ t in Ioc a (N + 1), (wt t) ^ 3 * cost t
        ∀ (η₀ δ₀ K₀ : ℝ), 0 ≤ η₀ → 0 ≤ δ₀ → 0 ≤ K₀ →
        (N + 2) ^ 4 * δ₀ ≤ η₀ → m ≤ η₀ → dist y x ≤ K₀ * δ₀ → δ₀ ≤ 1 →
        ∃ v : ℝ × Y → Quaternion ℝ × PiLp 2 (fun _ : Fin 4 => Quaternion ℝ), Good T a b ((2 + 4 * (2 * c') ^ 2 + K₀ ^ 2) * η₀) v) ∧
    (let G := S.completion
     let E := S.bundle
     letI := G.ambientCharts
     letI := G.ambientManifold
     letI := S.adjoint.fiberBundle
     letI := S.adjoint.vectorBundle
     letI := S.adjoint.smoothBundle
     let P := ASDGeometry.Complement G
     letI : ∀ q : P, NormedAddCommGroup (E.Fiber q) :=
       fun q => ASDSectors.FramedSU2Bundle.normedFiber E q
     letI : ∀ q : P, InnerProductSpace ℂ (E.Fiber q) :=
       fun q => ASDSectors.FramedSU2Bundle.hermitianFiber E q
     letI : ∀ q : P, NormedSpace ℝ (E.Fiber q) :=
       fun q => ASDSectors.FramedSU2Bundle.realNormedFiber E q
     letI : ∀ q : P, IsScalarTower ℝ ℂ (E.Fiber q) :=
       fun q => ASDSectors.FramedSU2Bundle.scalarTower E q
     letI : ∀ q : P, FiniteDimensional ℂ (E.Fiber q) :=
       fun q => ASDAdjoint.fiberFiniteDimensional E q
     letI : ∀ q : P, CompleteSpace (E.Fiber q) :=
       fun q => ASDAdjoint.fiberCompleteSpace E q
     letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber E q) :=
       fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (E.Fiber q)))
     letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber E q) :=
       fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (E.Fiber q)))
     letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber E q) :=
       fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (E.Fiber q)))
     let η := ψ.comp SU2HilbertTrace.toMatrix
     let Y := EndBase K e
     let r (t : ℝ) : Completion.PositiveTime :=
       ⟨max 1 t, zero_lt_one.trans_le (le_max_left 1 t)⟩
     let row (T : ASDAdjoint.CovariantTensor E 1) (p : ℝ × Y) :=
       actualEndRankOneCoefficients E e (ν : ℝ) 1 T (p.2, r p.1)
     let X (T : ASDAdjoint.CovariantTensor E 1) (p : ℝ × Y) :
         PiLp 2 (fun _ : Fin 4 => Quaternion ℝ) :=
       WithLp.toLp 2 (fun i : Fin 4 => η (row T p i))
     letI : MeasurableSpace P := borel P
     let H₁ := ASDAdjoint.CovariantTensor E 1
     let σ := fun y : Y =>
       stereographic' 3 (ASDGeometry.endKnot (K := K) e (1 : Circle)) y.val
     let D₀ : Fin 4 → Y → (ℝ × Model 3) :=
       Fin.cons (fun _ => (1, 0)) (fun k y =>
         (0, mfderiv (𝓡 3) (𝓡 3) σ y
           (patchedConeFrame (ASDGeometry.endKnot (K := K) e) (ν : ℝ) 1 y k)))
     let C₀ := S.boundary e
     let v₀ := fun y : Y => patchedConeFrame (ASDGeometry.endKnot (K := K) e) (ν : ℝ) 1 y
     let b₀ : Fin 4 → ℝ × Y → SU2HilbertTrace.HilbertSU2 :=
       Fin.cons (fun _ => 0) (fun j p => SU2HilbertTrace.toActual.symm
         (GaugeGeometry.tangentFormToSU2 (𝓡 3) C₀.val C₀.property.1 p.2 (v₀ p.2 j)))
     let B' := fun i p => η (b₀ i p)
     let ξ := fun p : ℝ × Y => (p.1, σ p.2)
       ∀ (T : H₁) (a b err : ℝ) (v : ℝ × Y → Quaternion ℝ × PiLp 2 (fun _ : Fin 4 => Quaternion ℝ)), Good T a b err v →
       let m₀ := ((volume : Measure ℝ).restrict (Icc a b)).prod (endBaseVolume K ν e)
       0 ≤ err ∧ MemLp (fun p => (v p).2) 2 m₀ ∧
       (∫ p, (1 + p.1 - a) * ‖(v p).2‖ ^ 2 ∂m₀) ≤ 25 * err ∧
       let μ := endBaseVolume K ν e
       let A' := fun i p => B' i p + X T p i
       ∀ l : ℕ, a ≤ (l : ℝ) - 1 → (l : ℝ) + 2 ≤ b →
       let m₁ := ((volume : Measure ℝ).restrict (Icc ((l : ℝ) - 1) ((l : ℝ) + 2))).prod μ
       ∀ (W' : Set (NativeP S)) (q : E₄ → (NativeP S)) (ξ₀ : (NativeP S) → ℝ × Y)
         (Γ : Type) [Fintype Γ] [Group Γ]
         (b₁ : E₄) (L₀ : E₄ ≃L[ℝ] E₄)
         (D U₁ Z₀ : Set E₄) (O : Γ → E₄ ≃ₜ E₄) (t : ℝ),
         ξ₀ '' W' ⊆ Icc ((l : ℝ) - 1) ((l : ℝ) + 2) ×ˢ Set.univ →
         let V := U₁ \ Z₀
         volume.restrict V = volume.restrict U₁ →
         ∀ W : Set E₄, V ⊆ W → W ⊆ U₁ → IsOpen W →
         let α₁ := actualAffineCoordinateEquiv b₁ L₀
         0 < t →
         α₁ '' W ⊆ D →
         MapsTo (q ∘ α₁) W W' →
         InjOn ξ₀ W' →
         (∀ δ γ y, O δ (O γ y) = O (δ * γ) y) →
         (∀ δ, MapsTo (O δ) D D) →
         (∀ y ∈ D, ∀ z ∈ D, q y = q z ↔ ∃ δ, O δ y = z) →
         let π₀ := ξ₀ ∘ q ∘ α₁
         let κ := fun δ x => α₁.symm (O δ (α₁ x))
         ∀ (W₀ : Set (NativeP S)) (Ω : Set E₄) (d₁ : E₄ → ℝ),
         let D₁ := fun z => ∑ δ, d₁ ((O δ).symm (α₁ z))
         let η₁ := (volume.restrict Ω).withDensity (fun x => ENNReal.ofReal (d₁ x))
         MeasurableSet W' →
         W' ⊆ W₀ →
         Measurable q →
         Measurable ξ₀ →
         (S.measure.restrict W').map ξ₀ = m₁.restrict (ξ₀ '' W') →
         AEMeasurable d₁ (volume.restrict Ω) →
         (∀ᵐ y ∂volume.restrict Ω, 0 ≤ d₁ y) →
         η₁.map q = S.measure.restrict W₀ →
         α₁ '' W ⊆ Ω →
         IsOpen V →
         (∀ δ, MeasurePreserving (O δ) volume volume) →
         (∀ δ, (O δ) '' Ω = Ω) →
         0 < D₁ 0 →
         (∀ᵐ y ∂volume.restrict Ω, y ∈ D) →
         (∀ δ, ContinuousOn (fun z => d₁ ((O δ).symm (α₁ z))) W) →
         ∀ c₁ : ℝ≥0∞,
         let τ := volume.restrict V
         let Z₁ := Lp ℍᵣ 2 τ
         c₁ ≠ (⊤ : ℝ≥0∞) → Measurable π₀ → (volume.restrict W).map π₀ ≤ c₁ • m₁ →
         ∀ (frame : E₄ → ℍᵣ ≃ₗᵢ[ℝ] ℍᵣ) (M : Fin 4 → Fin 4 → E₄ → ℝ),
         ContinuousOn (fun z => (frame z).toContinuousLinearEquiv.toContinuousLinearMap) W →
         (∀ k i, ContinuousOn (M k i) W) →
         (∀ z ∈ W, ∀ i, ∑ k, (M k i z) ^ 2 ≤ (2 : ℝ) ^ 2) →
           let χ := ξ ∘ π₀
           let e₁ := fun i : Fin 4 => EuclideanSpace.single i (1 : ℝ)
           ContDiffOn ℝ ∞ χ W →
           (∀ z ∈ W, ∀ J : E₄ ≃L[ℝ] F₃,
             let ψ₁ := J.symm ∘ χ
             ContDiffAt ℝ 1 ψ₁ z ∧ (fderiv ℝ ψ₁ z).IsInvertible ∧
             fderiv ℝ ψ₁ z = J.symm.toContinuousLinearMap.comp (fderiv ℝ χ z) ∧
             ∀ i, fderiv ℝ ψ₁ z (e₁ i) =
               ∑ k, M k i z • J.symm (D₀ k (π₀ z).2)) →
           ∀ (Ac Bc C₁ : Fin 4 → E₄ → ℍᵣ),
             (∀ x : ℍᵣ, ContDiffOn ℝ 1 (fun z => frame z x) W) →
             (∀ z ∈ W, ∀ x y, frame z (x * y) = frame z x * frame z y) →
             (∀ z ∈ W, ∀ x i, fderiv ℝ (fun w => frame w x) z (e₁ i) =
               frame z x * C₁ i z - C₁ i z * frame z x) →
             (∀ i, ContinuousOn (Ac i) W) → (∀ i, ContinuousOn (Bc i) W) →
             (∀ᵐ z ∂volume.restrict W, ∀ i,
               C₁ i z + (∑ k, M k i z • frame z (B' k (π₀ z))) = Bc i z ∧
               C₁ i z + (∑ k, M k i z • frame z (A' k (π₀ z))) = Ac i z) →
             ∀ (G₁ : E₄ → Matrix (Fin 4) (Fin 4) ℝ),
             let M₀ := fun z => Matrix.of (fun k i => M k i z)
             let H₀ := fun z => (G₁ z)⁻¹
             (∀ z ∈ W, (M₀ z)ᵀ * M₀ z = t ^ 2 • G₁ z) →
             (∀ z ∈ W, (G₁ z).PosDef) →
             ContinuousOn G₁ W →
             (∀ δ, ContDiff ℝ 1 (κ δ)) →
             (∀ δ γ x, κ δ (κ γ x) = κ (δ * γ) x) →
             (∀ x ∈ W, ∀ y ∈ W, χ x = χ y ↔ ∃ δ, κ δ x = y) →
             (∀ x ∈ W, ∃ D' : E₄ ≃L[ℝ] F₃, HasFDerivAt χ (D' : E₄ →L[ℝ] F₃) x) →
             ContinuousOn π₀ W →
             MapsTo π₀ W (Ioo ((l : ℝ) - 1) ((l : ℝ) + 2) ×ˢ Set.univ) →
             ∃ W₁ b' : Z₁, ∃ R : Fin 4 → Z₁,
             (⇑W₁ =ᵐ[τ] fun u => frame u ((v (π₀ u)).1)) ∧
             (∀ᵐ z ∂τ, ‖b' z‖ = 1) ∧
             ‖W₁ - b'‖ ^ 2 ≤ c₁.toReal * (125 * err) ∧
             (∑ i, (eLpNorm (⇑(R i)) 2 (volume.restrict U₁)).toReal) ≤
               16 * (2 : ℝ) * c₁.toReal ^ (1 / 2 : ℝ) * Real.sqrt (25 * err) ∧
             (∑ i, (eLpNorm (⇑(R i)) 2 (volume.restrict U₁)).toReal) = (∑ i, ‖R i‖) ∧
             (∑ i, ‖R i‖) ≤ 16 * (2 : ℝ) * c₁.toReal ^ (1 / 2 : ℝ) *
               Real.sqrt (∫ p in {p : ℝ × Y | |p.1 - (l : ℝ)| ≤ 2}, ‖(v p).2‖ ^ 2 ∂m₀) ∧
             ((∀ᵐ z ∂τ, b - 6 ≤ (π₀ z).1) →
               (1 + b - a) * ‖W₁ - b'‖ ^ 2 ≤ c₁.toReal * (216 * Real.exp 6 * err)) ∧
             (∀ n N₂ : ℕ, a ≤ (n : ℝ) → n + (n + 1) + 12 + (n + 1) ^ 6 ≤ N₂ →
               (N₂ : ℝ) - 1 < b → N₂ - (n + 1) - 3 ≤ l → l < N₂ - 3 →
               let L : ℝ := ↑(n + 1 : ℕ)
               L * (∑ i, ‖(L ^ 2) • R i‖) ≤ 16 * (2 : ℝ) * c₁.toReal ^ (1 / 2 : ℝ) *
                 Real.sqrt (25 * err)) ∧
             ∀ φ : E₄ → ℍᵣ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ V →
             let u := fun i z => fderiv ℝ φ z (e₁ i) + Bc i z * φ z - φ z * Ac i z
             let g₁ := fun i j z => D₁ z / D₁ 0 * H₀ z j i
             (∀ i, MemLp (u i) 2 τ) ∧
             (∀ i, (∫ x, ⟪R i x, φ x⟫_ℝ ∂τ) + (∫ x, ⟪W₁ x, u i x⟫_ℝ ∂τ) = 0) ∧
             Integrable (fun z => ∑ i, ∑ j, g₁ i j z * ⟪R i z, u j z⟫_ℝ) τ ∧
             (∫ z, ∑ i, ∑ j, g₁ i j z * ⟪R i z, u j z⟫_ℝ ∂τ) = 0) ∧
    ∀ (c : NativeEndCylinder K e ≃ₜ ↥(nativeEndRegion S.completion e)),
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
                  (∀ n, Measurable (π₀ n) ∧
                    Measure.map (π₀ n) (volume.restrict W) ≤
                      C • (((volume : Measure ℝ).restrict (Icc (a n) (b n))).prod (endBaseVolume K ν e))) ∧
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
                    (∫ z, ∑ i, ∑ j, g₁ i j z * ⟪R i z, u j z⟫_ℝ ∂τ) = 0) := one_paired_table_keeps_every_admissible_physical_chart_test.{u}

end KnotHolonomy.ProofExecution20261113.OriginalOnePairedTableKeepsEveryAdmissiblePhysicalChartTest
