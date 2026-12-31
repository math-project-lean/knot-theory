import KnotHolonomy.ProofExecution20261113.OriginalOneOriginalProjectionReceivesTheActualSmoothTimeSolutionAndAllItsTests
import KnotHolonomy.ProofExecution20261113.OriginalOneActualSlabCarriesBothCostsBeforeTheProjection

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
open OriginalOneOriginalProjectionReceivesTheActualSmoothTimeSolutionAndAllItsTests
open OriginalOneActualSlabCarriesBothCostsBeforeTheProjection

local notation "E₄" => EuclideanSpace ℝ (Fin 4)
local notation "F₃" => ℝ × EuclideanSpace ℝ (Fin 3)
local notation "Q" => Quaternion ℝ


namespace KnotHolonomy.ProofExecution20261113.OriginalTheSameGenuineEndRestrictionPaysForTheWholePhysicalProjection

universe u

theorem the_same_genuine_end_restriction_pays_for_the_whole_physical_projection :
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
    let h := (KnotHolonomy.ProofContracts20261013.ModuliSmoothComplement.Gauge.inv g₀).val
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
    let B := fun p => SU2HilbertTrace.toMatrix (b₀ 0 p)
    let A := fun p => SU2HilbertTrace.toMatrix (b₀ 0 p + row T p 0)
    let B' := fun i p => η (b₀ i p)
    let A' := fun i p => B' i p + X T p i
    let H := Lp (Quaternion ℝ) 2 m₀
    let F := PiLp 2 (fun _ : Fin 4 => Quaternion ℝ)
    let Y₁ := Lp F 2 m₀
    let W := WithLp 2 (H × Y₁)
    let ψ₀ := fun C : Matrix2 =>
      (⟨(C 0 0).re, (C 0 0).im, (C 0 1).re, (C 0 1).im⟩ : Quaternion ℝ)
    let Test := fun q : W =>
      ∀ᵐ y ∂μ, ∃ U : ℝ → Quaternion ℝ,
        ContDiff ℝ 1 U ∧ U a = 0 ∧ U b = 0 ∧
        ∀ᵐ t ∂volume.restrict (Icc a b),
          U t = q.fst (t, y) ∧
          q.snd (t, y) 0 =
            deriv U t + ψ₀ (B (t, y)) * U t - U t * ψ₀ (A (t, y))
    let ξ := fun p : ℝ × Y => (p.1, σ p.2)
    let C := fun q : W =>
      ∃ U : (ℝ × EuclideanSpace ℝ (Fin 3)) → Quaternion ℝ,
        (∀ y, ∀ t ∈ Icc a b, ContDiffAt ℝ 1 U (t, σ y)) ∧
        ∀ᵐ p ∂m₀, q.fst p = U (ξ p) ∧ ∀ i, q.snd p i =
          fderiv ℝ U (ξ p) (D₀ i p.2) + B' i p * U (ξ p) - U (ξ p) * A' i p
    let D' := Ioo 2 (b + 1) ×ˢ range σ
    ∃ g : ℝ × Model 3 → SU2,
      let G' := fun z => ψ (g z).val
      ContDiffOn ℝ ∞ G' D' ∧
      (∀ z, ‖G' z‖ = 1) ∧
      (∀ y, g (b, σ y) = h y) ∧
      ∃ L : Fin 4 → ℝ × Model 3 → Quaternion ℝ,
        (∀ t y j, L j (t, σ y) = X U (t, y) j) ∧
        (∀ z ∈ D', fderiv ℝ G' z (1, 0) = G' z * L 0 z) ∧
    ∃ raw : Submodule ℝ W,
      (∀ q ∈ raw, Test q) ∧
    let V := raw.topologicalClosure
    let J := (WithLp.fstL 2 ℝ H Y₁).comp V.subtypeL
    let D := (WithLp.sndL 2 ℝ H Y₁).comp V.subtypeL
    ∃ proj0 : Y₁ →L[ℝ] V,
      proj0.comp D = ContinuousLinearMap.id ℝ V ∧
      ∃ (gLp : H) (f H₀ : Y₁),
      (∀ᵐ p ∂m₀, gLp p = G' (ξ p)) ∧
      (∀ᵐ p ∂m₀, ‖gLp p‖ = 1) ∧
      C (WithLp.toLp 2 (gLp, f)) ∧
      (∀ᵐ p ∂m₀, ∀ i, H₀ p i = gLp p * ((B' i p + X U p i) - A' i p)) ∧
      ‖H₀‖ ≤ dist y x ∧
      let wt := fun t : ℝ => 1 + t - a
      let m := ∫ t in Ioc a (N + 1), (wt t) ^ 3 * cost t
      let w := gLp - J (proj0 f)
      let r := f - D (proj0 f)
      let E₀ := (2 + 4 * (2 * c') ^ 2) * m + (N + 2) ^ 2 * ‖H₀‖ ^ 2
      ∀ (η δ K : ℝ), 0 ≤ η → 0 ≤ δ → 0 ≤ K →
      (N + 2) ^ 4 * δ ≤ η → m ≤ η → dist y x ≤ K * δ → δ ≤ 1 →
      0 ≤ E₀ ∧ E₀ ≤ (2 + 4 * (2 * c') ^ 2 + K ^ 2) * η ∧
      (∫ p, wt p.1 * ‖f p‖ ^ 2 ∂m₀) ≤ 2 * E₀ ∧
      (∫ p, wt p.1 * ‖r p‖ ^ 2 ∂m₀) ≤ 25 * E₀ ∧
      (∀ s : ℝ, (∫ p in {p : ℝ × Y | |p.1 - s| ≤ 2}, ‖w p - gLp p‖ ^ 2 ∂m₀) ≤
        125 * E₀) ∧
      wt b * (∫ p in {p : ℝ × Y | b - 6 ≤ p.1}, ‖w p - gLp p‖ ^ 2 ∂m₀) ≤
        216 * Real.exp 6 * E₀ ∧
      (∀ q : W, Test q → C q →
        (∫ p, ∑ i : Fin 4, ⟪r p i, q.snd p i⟫_ℝ ∂m₀) = 0) ∧
      (∀ (L : H →L[ℝ] ℝ) (K : Y₁ →L[ℝ] ℝ),
        (∀ q, C q → L q.fst = K q.snd) → L w = K r) ∧
      let Z := fun (U : F₃ → Q) (p : ℝ × Y) (i : Fin 4) =>
        fderiv ℝ U (ξ p) (D₀ i p.2) + B' i p * U (ξ p) - U (ξ p) * A' i p
      ∀ (chartMap : E₄ → ℝ × Y) (Γ : Type) [Fintype Γ] [Group Γ] (κ : Γ → E₄ → E₄)
        (V K : Set E₄) (v : E₄ → Q),
      let χ := ξ ∘ chartMap
      IsOpen V → IsCompact K → K ⊆ V → tsupport v ⊆ K →
      ContDiff ℝ 1 v → (∀ δ, ContDiff ℝ 1 (κ δ)) →
      (∀ δ γ x, κ δ (κ γ x) = κ (δ * γ) x) →
      (∀ x ∈ V, ∀ y ∈ V, χ x = χ y ↔ ∃ δ, κ δ x = y) →
      (∀ x ∈ V, ContDiffAt ℝ 1 χ x ∧
        ∃ D : E₄ ≃L[ℝ] F₃, HasFDerivAt χ (D : E₄ →L[ℝ] F₃) x) →
      ∀ L : E₄ → F₃ →L[ℝ] Q, (∀ x ∉ K, L x = 0) →
      (∀ x ∈ V, HasFDerivAt v ((L x).comp (fderiv ℝ χ x)) x) →
      ContinuousOn chartMap K → MapsTo chartMap K (Ioo a b ×ˢ Set.univ) →
      ∃ U : F₃ → Q, ContDiff ℝ 1 U ∧ tsupport U ⊆ χ '' K ∧
        (∀ x ∈ V, U (χ x) = ∑ δ, v (κ δ x)) ∧
        (∀ x ∈ V, fderiv ℝ U (χ x) = ∑ δ, L (κ δ x)) ∧
        let g := fun p => ∑ i : Fin 4, ⟪r p i, Z U p i⟫_ℝ
        Integrable g m₀ ∧ (∫ p, g p ∂m₀) = 0 ∧ (∀ p ∉ chartMap '' K, g p = 0) := by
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
    m₀ σ D₀ C₀ v b₀ B Aref B' A' H F Y₁ W ψ₀ Test ξ C D'
  obtain ⟨τ, _hleft, _hτ, _hκ, _hD, _hL, hX, _hφ, _hsu, g, _hg, hG, hn, hinit, ht,
      hRc, _hcurvC, _hend, hlines, _hρ, hcurv, henergy, _hzero, _hpoint, hb, heq⟩ :=
    one_actual_slab_carries_both_costs_before_the_projection
      S hGeom hν e ψ hψ c hc θ hθ α A F₀ hA hF hI hU a b ha hab R₁ A₀ g₀ hact hrows
  let L := fun (j : Fin 4) (z : ℝ × Model 3) =>
    η (actualEndRankOneCoefficients E e (ν : ℝ) 1 U (τ z.2, r z.1) j)
  refine ⟨g, hG, hn, hinit, L, hX, ht, ?_⟩
  exact one_original_projection_receives_the_actual_smooth_time_solution_and_all_its_tests
    S hGeom hν e ψ hψ (c e) (hc e) θ hθ a b ha x T hT y U hY hab
    L hX g hG hn hRc hb hcurv hlines
    s N c' cost hs hbs hN hc' hint hpos (heq.trans_le htrace) henergy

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
    let h := (KnotHolonomy.ProofContracts20261013.ModuliSmoothComplement.Gauge.inv g₀).val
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
    let B := fun p => SU2HilbertTrace.toMatrix (b₀ 0 p)
    let A := fun p => SU2HilbertTrace.toMatrix (b₀ 0 p + row T p 0)
    let B' := fun i p => η (b₀ i p)
    let A' := fun i p => B' i p + X T p i
    let H := Lp (Quaternion ℝ) 2 m₀
    let F := PiLp 2 (fun _ : Fin 4 => Quaternion ℝ)
    let Y₁ := Lp F 2 m₀
    let W := WithLp 2 (H × Y₁)
    let ψ₀ := fun C : Matrix2 =>
      (⟨(C 0 0).re, (C 0 0).im, (C 0 1).re, (C 0 1).im⟩ : Quaternion ℝ)
    let Test := fun q : W =>
      ∀ᵐ y ∂μ, ∃ U : ℝ → Quaternion ℝ,
        ContDiff ℝ 1 U ∧ U a = 0 ∧ U b = 0 ∧
        ∀ᵐ t ∂volume.restrict (Icc a b),
          U t = q.fst (t, y) ∧
          q.snd (t, y) 0 =
            deriv U t + ψ₀ (B (t, y)) * U t - U t * ψ₀ (A (t, y))
    let ξ := fun p : ℝ × Y => (p.1, σ p.2)
    let C := fun q : W =>
      ∃ U : (ℝ × EuclideanSpace ℝ (Fin 3)) → Quaternion ℝ,
        (∀ y, ∀ t ∈ Icc a b, ContDiffAt ℝ 1 U (t, σ y)) ∧
        ∀ᵐ p ∂m₀, q.fst p = U (ξ p) ∧ ∀ i, q.snd p i =
          fderiv ℝ U (ξ p) (D₀ i p.2) + B' i p * U (ξ p) - U (ξ p) * A' i p
    let D' := Ioo 2 (b + 1) ×ˢ range σ
    ∃ g : ℝ × Model 3 → SU2,
      let G' := fun z => ψ (g z).val
      ContDiffOn ℝ ∞ G' D' ∧
      (∀ z, ‖G' z‖ = 1) ∧
      (∀ y, g (b, σ y) = h y) ∧
      ∃ L : Fin 4 → ℝ × Model 3 → Quaternion ℝ,
        (∀ t y j, L j (t, σ y) = X U (t, y) j) ∧
        (∀ z ∈ D', fderiv ℝ G' z (1, 0) = G' z * L 0 z) ∧
    ∃ raw : Submodule ℝ W,
      (∀ q ∈ raw, Test q) ∧
    let V := raw.topologicalClosure
    let J := (WithLp.fstL 2 ℝ H Y₁).comp V.subtypeL
    let D := (WithLp.sndL 2 ℝ H Y₁).comp V.subtypeL
    ∃ proj0 : Y₁ →L[ℝ] V,
      proj0.comp D = ContinuousLinearMap.id ℝ V ∧
      ∃ (gLp : H) (f H₀ : Y₁),
      (∀ᵐ p ∂m₀, gLp p = G' (ξ p)) ∧
      (∀ᵐ p ∂m₀, ‖gLp p‖ = 1) ∧
      C (WithLp.toLp 2 (gLp, f)) ∧
      (∀ᵐ p ∂m₀, ∀ i, H₀ p i = gLp p * ((B' i p + X U p i) - A' i p)) ∧
      ‖H₀‖ ≤ dist y x ∧
      let wt := fun t : ℝ => 1 + t - a
      let m := ∫ t in Ioc a (N + 1), (wt t) ^ 3 * cost t
      let w := gLp - J (proj0 f)
      let r := f - D (proj0 f)
      let E₀ := (2 + 4 * (2 * c') ^ 2) * m + (N + 2) ^ 2 * ‖H₀‖ ^ 2
      ∀ (η δ K : ℝ), 0 ≤ η → 0 ≤ δ → 0 ≤ K →
      (N + 2) ^ 4 * δ ≤ η → m ≤ η → dist y x ≤ K * δ → δ ≤ 1 →
      0 ≤ E₀ ∧ E₀ ≤ (2 + 4 * (2 * c') ^ 2 + K ^ 2) * η ∧
      (∫ p, wt p.1 * ‖f p‖ ^ 2 ∂m₀) ≤ 2 * E₀ ∧
      (∫ p, wt p.1 * ‖r p‖ ^ 2 ∂m₀) ≤ 25 * E₀ ∧
      (∀ s : ℝ, (∫ p in {p : ℝ × Y | |p.1 - s| ≤ 2}, ‖w p - gLp p‖ ^ 2 ∂m₀) ≤
        125 * E₀) ∧
      wt b * (∫ p in {p : ℝ × Y | b - 6 ≤ p.1}, ‖w p - gLp p‖ ^ 2 ∂m₀) ≤
        216 * Real.exp 6 * E₀ ∧
      (∀ q : W, Test q → C q →
        (∫ p, ∑ i : Fin 4, ⟪r p i, q.snd p i⟫_ℝ ∂m₀) = 0) ∧
      (∀ (L : H →L[ℝ] ℝ) (K : Y₁ →L[ℝ] ℝ),
        (∀ q, C q → L q.fst = K q.snd) → L w = K r) ∧
      let Z := fun (U : F₃ → Q) (p : ℝ × Y) (i : Fin 4) =>
        fderiv ℝ U (ξ p) (D₀ i p.2) + B' i p * U (ξ p) - U (ξ p) * A' i p
      ∀ (chartMap : E₄ → ℝ × Y) (Γ : Type) [Fintype Γ] [Group Γ] (κ : Γ → E₄ → E₄)
        (V K : Set E₄) (v : E₄ → Q),
      let χ := ξ ∘ chartMap
      IsOpen V → IsCompact K → K ⊆ V → tsupport v ⊆ K →
      ContDiff ℝ 1 v → (∀ δ, ContDiff ℝ 1 (κ δ)) →
      (∀ δ γ x, κ δ (κ γ x) = κ (δ * γ) x) →
      (∀ x ∈ V, ∀ y ∈ V, χ x = χ y ↔ ∃ δ, κ δ x = y) →
      (∀ x ∈ V, ContDiffAt ℝ 1 χ x ∧
        ∃ D : E₄ ≃L[ℝ] F₃, HasFDerivAt χ (D : E₄ →L[ℝ] F₃) x) →
      ∀ L : E₄ → F₃ →L[ℝ] Q, (∀ x ∉ K, L x = 0) →
      (∀ x ∈ V, HasFDerivAt v ((L x).comp (fderiv ℝ χ x)) x) →
      ContinuousOn chartMap K → MapsTo chartMap K (Ioo a b ×ˢ Set.univ) →
      ∃ U : F₃ → Q, ContDiff ℝ 1 U ∧ tsupport U ⊆ χ '' K ∧
        (∀ x ∈ V, U (χ x) = ∑ δ, v (κ δ x)) ∧
        (∀ x ∈ V, fderiv ℝ U (χ x) = ∑ δ, L (κ δ x)) ∧
        let g := fun p => ∑ i : Fin 4, ⟪r p i, Z U p i⟫_ℝ
        Integrable g m₀ ∧ (∫ p, g p ∂m₀) = 0 ∧ (∀ p ∉ chartMap '' K, g p = 0) := the_same_genuine_end_restriction_pays_for_the_whole_physical_projection.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTheSameGenuineEndRestrictionPaysForTheWholePhysicalProjection
