import KnotHolonomy.ProofExecution20261113.OriginalOneAndTheSameProjectedRowPaysTheLocalAndTerminalTests

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 159000
set_option maxHeartbeats 380000000
set_option synthInstance.maxHeartbeats 5000000
set_option synthInstance.maxSize 8100
set_option linter.style.haveILetI false

open Set Function Bundle Manifold
open scoped Manifold BigOperators ContDiff InnerProductSpace Matrix Matrix.Norms.Elementwise
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development KnotHolonomy.Dots.Development.ImmersedCobordism
open SphereIntegration SingularAnalysis ManifoldConnections
open KnotHolonomy.Analysis.SU2AngularConnection
open KnotHolonomy.FullContracts20261013 CovariantSobolev ASDSectors CobordismPerturbations
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open OriginalASDDataToCoulombQuotient OriginalASDLinearizationToNativeFredholm
open OriginalASDRegularSourcePRO002NativeEndMetricFrame
open OriginalASDRegularSourcePRO002NativeEndFiberRead
open OriginalThreeNativeWeakCurvaturesReadOneActualFiniteEndStrip
open OriginalASDNativeAdjointEndDerivativeUsesTheSameBoundaryHilbertConnection
open OriginalASDRegularSourcePRO002NativeEndJointNorm
open Pro002Resume.OriginalEndSmoothMap
open Pro002Resume.OriginalEndJointRankOneCoefficients
open OriginalOneFixedQuaternionReadIsIsometricOnAllFourActualEndRows

open Filter MeasureTheory
open scoped _root_.Topology ENNReal
open OriginalThreeNativeWeakCurvaturesSplitOverTheirActualUncutEnds
open OriginalUnweightedCoreCurvaturesConvergeOnTheirActualSignedEndPieces
open OriginalTheFourEndRowsMeasureExactlyTheSameZeroSlotDifference
open scoped EuclideanSpace
open KnotHolonomy.Analysis.SU2BoundaryPlane (SU2)
open KnotHolonomy.FullContracts20261013.FloerConstruction.SmoothFlat
open OriginalFullPerturbedBodyHasItsActualEnergyControl
open OriginalASDRegularSourcePRO002OrdinaryAffineMeasure
open scoped Classical

local notation "E₄" => EuclideanSpace ℝ (Fin 4)
local notation "F₃" => (ℝ × EuclideanSpace ℝ (Fin 3))
local notation "ℍᵣ" => Quaternion ℝ

open OriginalOneAndTheSameProjectedRowPaysTheLocalAndTerminalTests

namespace KnotHolonomy.ProofExecution20261113.OriginalOneFixedPhysicalRepresentativeRetainsTheWindowMassThroughEveryLastRamp

universe u

theorem one_fixed_physical_representative_retains_the_window_mass_through_every_last_ramp :
    ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
      (S : ASDSetup.Raw.{u} disk ν omega) (_hGeom : S.GeometryConditions)
      (_hν : 0 < (ν : ℝ)) (e : Bool) (ψ : Matrix2 →L[ℝ] Quaternion ℝ)
      (_hψ : ∀ A : Matrix2, ψ A =
        (⟨(A 0 0).re, (A 0 0).im, (A 0 1).re, (A 0 1).im⟩ : Quaternion ℝ)),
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
    ∀ c : ∀ e : Bool, NativeEndCylinder K e ≃ₜ ↥(nativeEndRegion G e),
    (∀ e, ActualUncutEndRead S e (c e)) →
    ∀ θ : NativeP S → ℝ × EndBase K e,
    (∀ x, θ (c e x).val = endTimeProduct K e x) →
    ∀ (α : CobordismPerturbations.ConnectionCore S)
      (A : ASDConfiguration.SmoothSU2Connection E) (F₀ : ASDClosedGraph.TwoForm E),
    A.val.val = CobordismPerturbations.coreConnection S α →
    ASDClosedGraph.CurvatureRepresents E A.val.val F₀ →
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
    let _h := (KnotHolonomy.ProofContracts20261013.ModuliSmoothComplement.Gauge.inv g₀).val
    let hb₁ : 1 < b := lt_trans (by norm_num : (1 : ℝ) < 2) (ha.trans hab)
    let rows := fun y : Y =>
      formRows ν (R₁.connection e ⟨b, zero_lt_one.trans hb₁⟩ hb₁) y - formRows ν A₀.val y
    MemLp rows 2 μ →
    let Z (T : ASDAdjoint.CovariantTensor E 1) (q : P) :=
      CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber E)
        (p := 1) ASDAdjoint.AdjointModel S.metricData.metric q
        ASDDomains.coefficientBasis (T q)
    ∀ (x : S.Configuration) (T : ASDAdjoint.CovariantTensor E 1),
      ((fun q => x.val 0 q) =ᵐ[S.measure] Z T) →
    ∀ (y : S.Configuration),
      ((fun q => y.val 0 q) =ᵐ[S.measure] Z U) →
    ∀ (s N c' : ℝ), a ≤ s → b ∈ Ioc s (s + 1) → s ≤ N → 0 ≤ c' →
    IntegrableOn cost (Ioc a (N + 1)) →
    (∀ᵐ t ∂volume.restrict (Ioc a (N + 1)), 0 ≤ cost t) →
    (∫ y, ‖rows y‖ ^ 2 ∂μ) ≤ (2 * c') ^ 2 * (∫ t in Ioc s (s + 1), cost t) →
    let m₀ := ((volume : Measure ℝ).restrict (Icc a b)).prod μ
    let σ := fun y : Y =>
      stereographic' 3 (ASDGeometry.endKnot (K := K) e (1 : Circle)) y.val
    let D₀ : Fin 4 → Y → (ℝ × Model 3) :=
      Fin.cons (fun _ => (1, 0)) (fun k y =>
        (0, mfderiv (𝓡 3) (𝓡 3) σ y
          (patchedConeFrame (ASDGeometry.endKnot (K := K) e) (ν : ℝ) 1 y k)))
    let C₀ := S.boundary e
    let v := fun y : Y => patchedConeFrame (ASDGeometry.endKnot (K := K) e) (ν : ℝ) 1 y
    let b₀ : Fin 4 → ℝ × Y → SU2HilbertTrace.HilbertSU2 :=
      Fin.cons (fun _ => 0) (fun j p => SU2HilbertTrace.toActual.symm
        (GaugeGeometry.tangentFormToSU2 (𝓡 3) C₀.val C₀.property.1 p.2 (v p.2 j)))
    let _B := fun p => SU2HilbertTrace.toMatrix (b₀ 0 p)
    let _A := fun p => SU2HilbertTrace.toMatrix (b₀ 0 p + row T p 0)
    let B' := fun i p => η (b₀ i p)
    let A' := fun i p => B' i p + X T p i
    let H := Lp (Quaternion ℝ) 2 m₀
    let F := PiLp 2 (fun _ : Fin 4 => Quaternion ℝ)
    let Y₁ := Lp F 2 m₀
    let _W := WithLp 2 (H × Y₁)
    let ξ := fun p : ℝ × Y => (p.1, σ p.2)
    let wt := fun t : ℝ => 1 + t - a
    let m := ∫ t in Ioc a (N + 1), (wt t) ^ 3 * cost t
      ∀ (η₀ δ₀ K₀ : ℝ), 0 ≤ η₀ → 0 ≤ δ₀ → 0 ≤ K₀ →
      (N + 2) ^ 4 * δ₀ ≤ η₀ → m ≤ η₀ → dist y x ≤ K₀ * δ₀ → δ₀ ≤ 1 →
      let E := (2 + 4 * (2 * c') ^ 2 + K₀ ^ 2) * η₀
      ∃ w : H, ∃ r : Y₁,
      (∫ p, wt p.1 * ‖r p‖ ^ 2 ∂m₀) ≤ 25 * E ∧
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
            (⇑W₁ =ᵐ[τ] fun u => frame u (w (π₀ u))) ∧
            (∀ᵐ z ∂τ, ‖b' z‖ = 1) ∧
            ‖W₁ - b'‖ ^ 2 ≤ c₁.toReal * (125 * E) ∧
            (∑ i, (eLpNorm (⇑(R i)) 2 (volume.restrict U₁)).toReal) ≤
              16 * (2 : ℝ) * c₁.toReal ^ (1 / 2 : ℝ) * Real.sqrt (25 * E) ∧
            (∑ i, (eLpNorm (⇑(R i)) 2 (volume.restrict U₁)).toReal) = (∑ i, ‖R i‖) ∧
            (∑ i, ‖R i‖) ≤ 16 * (2 : ℝ) * c₁.toReal ^ (1 / 2 : ℝ) *
              Real.sqrt (∫ p in {p : ℝ × Y | |p.1 - (l : ℝ)| ≤ 2}, ‖r p‖ ^ 2 ∂m₀) ∧
            ((∀ᵐ z ∂τ, b - 6 ≤ (π₀ z).1) →
              (1 + b - a) * ‖W₁ - b'‖ ^ 2 ≤ c₁.toReal * (216 * Real.exp 6 * E)) ∧
            (∀ n N₂ : ℕ, a ≤ (n : ℝ) → n + (n + 1) + 12 + (n + 1) ^ 6 ≤ N₂ →
              (N₂ : ℝ) - 1 < b → N₂ - (n + 1) - 3 ≤ l → l < N₂ - 3 →
              let L : ℝ := ↑(n + 1 : ℕ)
              L * (∑ i, ‖(L ^ 2) • R i‖) ≤ 16 * (2 : ℝ) * c₁.toReal ^ (1 / 2 : ℝ) *
                Real.sqrt (25 * E)) ∧
            ∀ φ : E₄ → ℍᵣ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ V →
            let u := fun i z => fderiv ℝ φ z (e₁ i) + Bc i z * φ z - φ z * Ac i z
            let g₁ := fun i j z => D₁ z / D₁ 0 * H₀ z j i
            (∀ i, MemLp (u i) 2 τ) ∧
            (∀ i, (∫ x, ⟪R i x, φ x⟫_ℝ ∂τ) + (∫ x, ⟪W₁ x, u i x⟫_ℝ ∂τ) = 0) ∧
            Integrable (fun z => ∑ i, ∑ j, g₁ i j z * ⟪R i z, u j z⟫_ℝ) τ ∧
            (∫ z, ∑ i, ∑ j, g₁ i j z * ⟪R i z, u j z⟫_ℝ ∂τ) = 0 := by
  intro K disk ν omega S hGeom hν e ψ hψ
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
  refine fun c hc θ hθ α A F₀ hA hF => ?_
  intro d hI sliceRows cost μ U hU a b ha hab R₁ A₀ g₀ hact h hb₁ rows hrows
    Z x T hT y hY s N c' hs hbs hN hc' hint hpos htrace
    m₀ σ D₀ C₀ v b₀ B Aref B' A' H F Y₁ Wbig ξ wt m
    η₀ δ₀ K₀ hη₀ hδ₀ hK₀ hsmall hm hdist hδ _Ecap
  obtain ⟨w, residual, hr, hall⟩ :=
    one_and_the_same_projected_row_pays_the_local_and_terminal_tests
      S hGeom hν e ψ hψ c hc θ hθ α A F₀ hA hF hI hU a b ha hab R₁ A₀ g₀ hact hrows
      x T hT y hY s N c' hs hbs hN hc' hint hpos htrace
      η₀ δ₀ K₀ hη₀ hδ₀ hK₀ hsmall hm hdist hδ
  refine ⟨w, residual, hr, ?_⟩
  intro l hleft hright m₁ W' q ξ₀ Γ _ _ b₁ L₀ D U₁ Z₀ O t hstrip V heq W hvw hwu hw α₁ ht hD hq hinj hgroup hO horbit
    π₀ κ W₀ Ω d₁ D₁ η₁ hW' hsub hmq hmξ hmap hmd hnonneg hη hΩ hV
    hpres hstab hD₁ hregD hcD c₁ τ Z₁ hc₁ hπ hle frame M hframe hM hsq
    χ e₁ hsmooth hcolumns Ac Bc C₁ hreg hmul hcol hAc hBc hcoeff G₁ M₀ Hinv hgram hp hG
    hκ hcomp horbχ hder hcont hinto
  have heqW : τ = volume.restrict W := by
    apply le_antisymm
    · exact Measure.restrict_mono hvw le_rfl
    · exact le_trans (Measure.restrict_mono hwu (le_refl (volume : Measure E₄))) heq.symm.le
  have hleV : τ.map π₀ ≤ c₁ • m₁ := by
    rw [heqW]
    exact hle
  have hcoeffV : ∀ᵐ z ∂τ, ∀ i,
      C₁ i z + (∑ k, M k i z • frame z (B' k (π₀ z))) = Bc i z ∧
      C₁ i z + (∑ k, M k i z • frame z (A' k (π₀ z))) = Ac i z := by
    rw [heqW]
    exact hcoeff
  have hχ : ∀ z ∈ V, ContDiffAt ℝ 1 χ z ∧
      ∀ i, fderiv ℝ χ z (e₁ i) = ∑ k, M k i z • D₀ k (π₀ z).2 := by
    intro z hz
    have hzW := hvw hz
    have hcz : ContDiffAt ℝ ∞ χ z := hsmooth.contDiffAt (hw.mem_nhds hzW)
    refine ⟨hcz.of_le (by simp), ?_⟩
    obtain ⟨D', _⟩ := hder z hzW
    obtain ⟨_, _, hchain, hread⟩ := hcolumns z hzW D'
    intro i
    apply D'.symm.injective
    have hi := hread i
    rw [hchain] at hi
    rw [map_sum]
    simp only [map_smul]
    exact hi
  letI : SFinite μ := by
    dsimp [μ, endBaseVolume]
    infer_instance
  have hsubstrip :
      Icc ((l : ℝ) - 1) ((l : ℝ) + 2) ×ˢ (Set.univ : Set Y) ⊆
        Icc a b ×ˢ Set.univ := by
    intro z hz
    exact ⟨⟨hleft.trans hz.1.1, hz.1.2.trans hright⟩, hz.2⟩
  have hmeas : m₁ ≤ m₀ := by
    unfold m₁ m₀
    rw [Measure.restrict_prod_eq_prod_univ, Measure.restrict_prod_eq_prod_univ]
    exact Measure.restrict_mono hsubstrip le_rfl
  have hsame : m₁.restrict (ξ₀ '' W') = m₀.restrict (ξ₀ '' W') := by
    unfold m₁ m₀
    rw [Measure.restrict_prod_eq_prod_univ, Measure.restrict_prod_eq_prod_univ,
      Measure.restrict_restrict_of_subset hstrip,
      Measure.restrict_restrict_of_subset (hstrip.trans hsubstrip)]
  have hlarge : τ.map π₀ ≤ c₁ • m₀ := by
    refine hleV.trans (Measure.le_iff'.2 ?_)
    intro u
    rw [Measure.smul_apply, Measure.smul_apply]
    change c₁ * m₁ u ≤ c₁ * m₀ u
    exact mul_le_mul_of_nonneg_left (Measure.le_iff'.1 hmeas u) bot_le
  have htime : MapsTo π₀ V (Ioo a b ×ˢ Set.univ) := by
    intro z hz
    have ht' := hinto (hvw hz)
    exact ⟨⟨hleft.trans_lt ht'.1.1, ht'.1.2.trans_le hright⟩, ht'.2⟩
  have hnear : ∀ z ∈ V, |(π₀ z).1 - (l : ℝ)| ≤ 2 := by
    intro z hz
    have ht' : (π₀ z).1 ∈ Ioo ((l : ℝ) - 1) ((l : ℝ) + 2) := (hinto (hvw hz)).1
    exact abs_le.mpr ⟨by linarith only [ht'.1], by linarith only [ht'.2]⟩
  have hae : ∀ᵐ z ∂τ, |(π₀ z).1 - (l : ℝ)| ≤ 2 := by
    filter_upwards [ae_restrict_mem hV.measurableSet] with z hz
    exact hnear z hz
  obtain ⟨W₁, b', R, hW₁, hunit, hd, hmass, hsum, hlocal, hterm, hscale, hWeak⟩ :=
    hall W' q ξ₀ Γ b₁ L₀ D U₁ Z₀ O t heq ht
    ((Set.image_mono hvw).trans hD) (fun _ hz => hq (hvw hz)) hinj hgroup hO horbit
    W₀ Ω d₁ hW' hsub hmq hmξ (hmap.trans hsame) hmd hnonneg hη ((Set.image_mono hvw).trans hΩ)
    hV hpres hstab hD₁ hregD (fun δ => (hcD δ).mono hvw)
    c₁ hc₁ hπ hlarge frame M 2 (by norm_num) (hframe.mono hvw)
    (fun k i => (hM k i).mono hvw) (fun z hz => hsq z (hvw hz))
    (fun z hz => ⟨⟨(htime hz).1.1.le, (htime hz).1.2.le⟩, hχ z hz⟩)
    Ac Bc C₁ (fun x => (hreg x).mono hvw) (fun z hz => hmul z (hvw hz))
    (fun z hz => hcol z (hvw hz)) (fun i => (hAc i).mono hvw)
    (fun i => (hBc i).mono hvw) hcoeffV G₁ (fun z hz => hgram z (hvw hz))
    (fun z hz => hp z (hvw hz)) (hG.mono hvw) hκ hcomp
    (fun x hx y hy => horbχ x (hvw hx) y (hvw hy)) (fun z hz => hder z (hvw hz))
    (hcont.mono hvw) htime (l : ℝ) hae
  exact ⟨W₁, b', R, hW₁, hunit, hd, hmass, hsum, hlocal, hterm,
    fun n N₂ han hsize hend hlo hhi => hscale n N₂ han hsize hend l hlo hhi rfl,
    hWeak⟩

private theorem checkedExpected :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
      (S : ASDSetup.Raw.{u} disk ν omega) (_hGeom : S.GeometryConditions)
      (_hν : 0 < (ν : ℝ)) (e : Bool) (ψ : Matrix2 →L[ℝ] Quaternion ℝ)
      (_hψ : ∀ A : Matrix2, ψ A =
        (⟨(A 0 0).re, (A 0 0).im, (A 0 1).re, (A 0 1).im⟩ : Quaternion ℝ)),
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
    ∀ c : ∀ e : Bool, NativeEndCylinder K e ≃ₜ ↥(nativeEndRegion G e),
    (∀ e, ActualUncutEndRead S e (c e)) →
    ∀ θ : NativeP S → ℝ × EndBase K e,
    (∀ x, θ (c e x).val = endTimeProduct K e x) →
    ∀ (α : CobordismPerturbations.ConnectionCore S)
      (A : ASDConfiguration.SmoothSU2Connection E) (F₀ : ASDClosedGraph.TwoForm E),
    A.val.val = CobordismPerturbations.coreConnection S α →
    ASDClosedGraph.CurvatureRepresents E A.val.val F₀ →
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
    let _h := (KnotHolonomy.ProofContracts20261013.ModuliSmoothComplement.Gauge.inv g₀).val
    let hb₁ : 1 < b := lt_trans (by norm_num : (1 : ℝ) < 2) (ha.trans hab)
    let rows := fun y : Y =>
      formRows ν (R₁.connection e ⟨b, zero_lt_one.trans hb₁⟩ hb₁) y - formRows ν A₀.val y
    MemLp rows 2 μ →
    let Z (T : ASDAdjoint.CovariantTensor E 1) (q : P) :=
      CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber E)
        (p := 1) ASDAdjoint.AdjointModel S.metricData.metric q
        ASDDomains.coefficientBasis (T q)
    ∀ (x : S.Configuration) (T : ASDAdjoint.CovariantTensor E 1),
      ((fun q => x.val 0 q) =ᵐ[S.measure] Z T) →
    ∀ (y : S.Configuration),
      ((fun q => y.val 0 q) =ᵐ[S.measure] Z U) →
    ∀ (s N c' : ℝ), a ≤ s → b ∈ Ioc s (s + 1) → s ≤ N → 0 ≤ c' →
    IntegrableOn cost (Ioc a (N + 1)) →
    (∀ᵐ t ∂volume.restrict (Ioc a (N + 1)), 0 ≤ cost t) →
    (∫ y, ‖rows y‖ ^ 2 ∂μ) ≤ (2 * c') ^ 2 * (∫ t in Ioc s (s + 1), cost t) →
    let m₀ := ((volume : Measure ℝ).restrict (Icc a b)).prod μ
    let σ := fun y : Y =>
      stereographic' 3 (ASDGeometry.endKnot (K := K) e (1 : Circle)) y.val
    let D₀ : Fin 4 → Y → (ℝ × Model 3) :=
      Fin.cons (fun _ => (1, 0)) (fun k y =>
        (0, mfderiv (𝓡 3) (𝓡 3) σ y
          (patchedConeFrame (ASDGeometry.endKnot (K := K) e) (ν : ℝ) 1 y k)))
    let C₀ := S.boundary e
    let v := fun y : Y => patchedConeFrame (ASDGeometry.endKnot (K := K) e) (ν : ℝ) 1 y
    let b₀ : Fin 4 → ℝ × Y → SU2HilbertTrace.HilbertSU2 :=
      Fin.cons (fun _ => 0) (fun j p => SU2HilbertTrace.toActual.symm
        (GaugeGeometry.tangentFormToSU2 (𝓡 3) C₀.val C₀.property.1 p.2 (v p.2 j)))
    let _B := fun p => SU2HilbertTrace.toMatrix (b₀ 0 p)
    let _A := fun p => SU2HilbertTrace.toMatrix (b₀ 0 p + row T p 0)
    let B' := fun i p => η (b₀ i p)
    let A' := fun i p => B' i p + X T p i
    let H := Lp (Quaternion ℝ) 2 m₀
    let F := PiLp 2 (fun _ : Fin 4 => Quaternion ℝ)
    let Y₁ := Lp F 2 m₀
    let _W := WithLp 2 (H × Y₁)
    let ξ := fun p : ℝ × Y => (p.1, σ p.2)
    let wt := fun t : ℝ => 1 + t - a
    let m := ∫ t in Ioc a (N + 1), (wt t) ^ 3 * cost t
      ∀ (η₀ δ₀ K₀ : ℝ), 0 ≤ η₀ → 0 ≤ δ₀ → 0 ≤ K₀ →
      (N + 2) ^ 4 * δ₀ ≤ η₀ → m ≤ η₀ → dist y x ≤ K₀ * δ₀ → δ₀ ≤ 1 →
      let E := (2 + 4 * (2 * c') ^ 2 + K₀ ^ 2) * η₀
      ∃ w : H, ∃ r : Y₁,
      (∫ p, wt p.1 * ‖r p‖ ^ 2 ∂m₀) ≤ 25 * E ∧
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
            (⇑W₁ =ᵐ[τ] fun u => frame u (w (π₀ u))) ∧
            (∀ᵐ z ∂τ, ‖b' z‖ = 1) ∧
            ‖W₁ - b'‖ ^ 2 ≤ c₁.toReal * (125 * E) ∧
            (∑ i, (eLpNorm (⇑(R i)) 2 (volume.restrict U₁)).toReal) ≤
              16 * (2 : ℝ) * c₁.toReal ^ (1 / 2 : ℝ) * Real.sqrt (25 * E) ∧
            (∑ i, (eLpNorm (⇑(R i)) 2 (volume.restrict U₁)).toReal) = (∑ i, ‖R i‖) ∧
            (∑ i, ‖R i‖) ≤ 16 * (2 : ℝ) * c₁.toReal ^ (1 / 2 : ℝ) *
              Real.sqrt (∫ p in {p : ℝ × Y | |p.1 - (l : ℝ)| ≤ 2}, ‖r p‖ ^ 2 ∂m₀) ∧
            ((∀ᵐ z ∂τ, b - 6 ≤ (π₀ z).1) →
              (1 + b - a) * ‖W₁ - b'‖ ^ 2 ≤ c₁.toReal * (216 * Real.exp 6 * E)) ∧
            (∀ n N₂ : ℕ, a ≤ (n : ℝ) → n + (n + 1) + 12 + (n + 1) ^ 6 ≤ N₂ →
              (N₂ : ℝ) - 1 < b → N₂ - (n + 1) - 3 ≤ l → l < N₂ - 3 →
              let L : ℝ := ↑(n + 1 : ℕ)
              L * (∑ i, ‖(L ^ 2) • R i‖) ≤ 16 * (2 : ℝ) * c₁.toReal ^ (1 / 2 : ℝ) *
                Real.sqrt (25 * E)) ∧
            ∀ φ : E₄ → ℍᵣ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ V →
            let u := fun i z => fderiv ℝ φ z (e₁ i) + Bc i z * φ z - φ z * Ac i z
            let g₁ := fun i j z => D₁ z / D₁ 0 * H₀ z j i
            (∀ i, MemLp (u i) 2 τ) ∧
            (∀ i, (∫ x, ⟪R i x, φ x⟫_ℝ ∂τ) + (∫ x, ⟪W₁ x, u i x⟫_ℝ ∂τ) = 0) ∧
            Integrable (fun z => ∑ i, ∑ j, g₁ i j z * ⟪R i z, u j z⟫_ℝ) τ ∧
            (∫ z, ∑ i, ∑ j, g₁ i j z * ⟪R i z, u j z⟫_ℝ ∂τ) = 0 := one_fixed_physical_representative_retains_the_window_mass_through_every_last_ramp.{u}

end KnotHolonomy.ProofExecution20261113.OriginalOneFixedPhysicalRepresentativeRetainsTheWindowMassThroughEveryLastRamp
