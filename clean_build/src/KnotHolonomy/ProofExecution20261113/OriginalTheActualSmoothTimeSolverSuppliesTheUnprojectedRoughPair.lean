import KnotHolonomy.ProofExecution20261113.OriginalTheRoughGraphInputComesBeforeAnyProjectionOfTheSlab
import KnotHolonomy.ProofExecution20261113.OriginalTheActualKnotPoleIsOneSmoothChartForTheWholeOpenCylinder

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
open OriginalTheRoughGraphInputComesBeforeAnyProjectionOfTheSlab
open OriginalTheActualKnotPoleIsOneSmoothChartForTheWholeOpenCylinder
open KnotHolonomy.Analysis.SU2BoundaryPlane (SU2)

namespace KnotHolonomy.ProofExecution20261113.OriginalTheActualSmoothTimeSolverSuppliesTheUnprojectedRoughPair

universe u

theorem the_actual_smooth_time_solver_supplies_the_unprojected_rough_pair :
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
    let Z (T : ASDAdjoint.CovariantTensor E 1) (q : P) :=
      CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber E)
        (p := 1) ASDAdjoint.AdjointModel S.metricData.metric q
        ASDDomains.coefficientBasis (T q)
    ∀ c : NativeEndCylinder K e ≃ₜ ↥(nativeEndRegion G e),
      ActualUncutEndRead S e c →
    ∀ a b : ℝ, 2 < a →
    ∀ (x : S.Configuration) (T : ASDAdjoint.CovariantTensor E 1),
      ((fun q => x.val 0 q) =ᵐ[S.measure] Z T) →
    ∀ (y : S.Configuration) (U : ASDAdjoint.CovariantTensor E 1),
      ((fun q => y.val 0 q) =ᵐ[S.measure] Z U) →
    a < b →
    let μ := endBaseVolume K ν e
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
    let B' := fun i p => η (b₀ i p)
    let A' := fun i p => B' i p + X T p i
    let H := Lp (Quaternion ℝ) 2 m₀
    let F := PiLp 2 (fun _ : Fin 4 => Quaternion ℝ)
    let Y₁ := Lp F 2 m₀
    let W := WithLp 2 (H × Y₁)
    let ξ := fun p : ℝ × Y => (p.1, σ p.2)
    let C := fun q : W =>
      ∃ U : (ℝ × EuclideanSpace ℝ (Fin 3)) → Quaternion ℝ,
        (∀ y, ∀ t ∈ Icc a b, ContDiffAt ℝ 1 U (t, σ y)) ∧
        ∀ᵐ p ∂m₀, q.fst p = U (ξ p) ∧ ∀ i, q.snd p i =
          fderiv ℝ U (ξ p) (D₀ i p.2) + B' i p * U (ξ p) - U (ξ p) * A' i p
    ∀ L : Fin 4 → ℝ × Model 3 → Quaternion ℝ,
    (∀ t y j, L j (t, σ y) = X U (t, y) j) →
    ∀ g : ℝ × Model 3 → SU2,
    let G' := fun z => ψ (g z).val
    ContDiffOn ℝ ∞ G' (Ioo 2 (b + 1) ×ˢ range σ) →
    (∀ z, ‖G' z‖ = 1) →
    let R (p : ℝ × Y) : PiLp 2 (fun _ : Fin 4 => Quaternion ℝ) :=
      WithLp.toLp 2 (fun j =>
        fderiv ℝ G' (ξ p) (D₀ j p.2) + B' j p * G' (ξ p) -
          G' (ξ p) * (B' j p + L j (ξ p)))
    let curv (p : ℝ × Y) : PiLp 2 (fun _ : Fin 4 => Quaternion ℝ) :=
      WithLp.toLp 2 (fun j =>
        fderiv ℝ (L j) (ξ p) (1, 0) - fderiv ℝ (L 0) (ξ p) (D₀ j p.2) +
          L 0 (ξ p) * (B' j p + L j (ξ p)) - (B' j p + L j (ξ p)) * L 0 (ξ p))
    ContinuousOn R (Icc a b ×ˢ univ) →
    MemLp (fun x => R (b, x)) 2 μ → MemLp curv 2 m₀ →
    (∀ x : Y, ∃ (A₁ B₁ : Fin 4 → EuclideanSpace ℝ (Fin 4) → Quaternion ℝ)
      (w : EuclideanSpace ℝ (Fin 4) → Quaternion ℝ)
      (U : Set (EuclideanSpace ℝ (Fin 4))),
      IsOpen U ∧
      (∀ z ∈ U, ∀ j, ContDiffAt ℝ 1 (A₁ j) z) ∧
      (∀ z ∈ U, ∀ j, ContDiffAt ℝ 1 (B₁ j) z) ∧
      (∀ z ∈ U, ContDiffAt ℝ 2 w z) ∧
      let e := fun i : Fin 4 => EuclideanSpace.single i (1 : ℝ)
      let d := fun (i : Fin 4) (φ : EuclideanSpace ℝ (Fin 4) → Quaternion ℝ)
        (y : EuclideanSpace ℝ (Fin 4)) => fderiv ℝ φ y (e i)
      let r := fun j y => d j w y + B₁ j y * w y - w y * A₁ j y
      (∀ y ∈ U, ‖w y‖ = 1) ∧
      (∀ y ∈ U, B₁ 0 y = 0) ∧
      (∀ y ∈ U, ∀ j, d 0 (B₁ j) y = 0) ∧
      (∀ y ∈ U, r 0 y = 0) ∧
      let cost := fun (Z : Fin 4 → EuclideanSpace ℝ (Fin 4) → Quaternion ℝ)
        (y : EuclideanSpace ℝ (Fin 4)) i j =>
        d i (Z j) y - d j (Z i) y + Z i y * Z j y - Z j y * Z i y
      let ℓ := fun t : ℝ => t • e 0
      ∀ t ∈ Icc a b, ℓ t ∈ U ∧ ∀ j : Fin 4,
        R (t, x) j = r j (ℓ t) ∧ curv (t, x) j = cost A₁ (ℓ t) 0 j) →
    ∀ (s N c' : ℝ) (cost : ℝ → ℝ), a ≤ s → b ∈ Ioc s (s + 1) → s ≤ N → 0 ≤ c' →
    IntegrableOn cost (Ioc a (N + 1)) →
    (∀ᵐ t ∂volume.restrict (Ioc a (N + 1)), 0 ≤ cost t) →
    (∫ y, ‖R (b, y)‖ ^ 2 ∂μ) ≤ (2 * c') ^ 2 * (∫ t in Ioc s (s + 1), cost t) →
    (∀ᵐ t ∂volume.restrict (Icc a b), (∫ y, ‖curv (t, y)‖ ^ 2 ∂μ) ≤ 2 * cost t) →
    ∃ hR : MemLp R 2 m₀, ∃ (g : H) (f : Y₁),
      (∀ᵐ p ∂m₀, g p = G' (ξ p)) ∧
      (∀ᵐ p ∂m₀, ‖g p‖ = 1) ∧
      C (WithLp.toLp 2 (g, f)) ∧
      (∀ᵐ p ∂m₀, ∀ i, R p i = f p i - g p * ((B' i p + X U p i) - A' i p)) ∧
      ‖f - hR.toLp R‖ ≤ dist y x := by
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
  let Z (T : ASDAdjoint.CovariantTensor E 1) (q : P) :=
    CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber E)
      (p := 1) ASDAdjoint.AdjointModel S.metricData.metric q
      ASDDomains.coefficientBasis (T q)
  refine fun c hc a b ha x T hT y U hU hab => ?_
  change (fun q => x.val 0 q) =ᵐ[S.measure] Z T at hT
  change (fun q => y.val 0 q) =ᵐ[S.measure] Z U at hU
  intro μ m₀ σ D₀ C₀ v b₀ B' A' H F Y₁ W ξ C
    L hX g G' hG hn R curv hRc hb hcurv hlines
    s N c' cost hs hbs hN hc' hint hpos htrace henergy
  have hchart :=
    the_actual_knot_pole_is_one_smooth_chart_for_the_whole_open_cylinder G e
  have hopen : IsOpen (Ioo 2 (b + 1) ×ˢ range σ) :=
    isOpen_Ioo.prod hchart.2.1
  have hσ : Continuous σ := hchart.2.2.1.continuous
  have hξ : Continuous ξ := continuous_fst.prodMk (hσ.comp continuous_snd)
  have hmem (t : ℝ) (ht : t ∈ Icc a b) (y : Y) :
      (t, σ y) ∈ Ioo 2 (b + 1) ×ˢ range σ :=
    ⟨⟨ha.trans_le ht.1, ht.2.trans_lt (lt_add_one b)⟩, ⟨y, rfl⟩⟩
  have hdiff : ∀ y, ∀ t ∈ Icc a b, ContDiffAt ℝ 1 G' (t, σ y) := by
    intro y t ht
    exact (hG.contDiffAt (hopen.mem_nhds (hmem t ht y))).of_le (by simp)
  have hcomp : ContinuousOn (fun p : ℝ × Y => G' (ξ p)) (Icc a b ×ˢ univ) :=
    hG.continuousOn.comp hξ.continuousOn (fun p hp => hmem p.1 hp.1 p.2)
  have hrow : ∀ p i, R p i = fderiv ℝ G' (ξ p) (D₀ i p.2) +
      B' i p * G' (ξ p) - G' (ξ p) * (B' i p + X U p i) := by
    intro p i
    have he : L i (ξ p) = X U p i := hX p.1 p.2 i
    exact congrArg (fun z => fderiv ℝ G' (ξ p) (D₀ i p.2) +
      B' i p * G' (ξ p) - G' (ξ p) * (B' i p + z)) he
  exact the_rough_graph_input_comes_before_any_projection_of_the_slab
    S hGeom hν e ψ hψ c hc a b ha x T hT y U hU hab
    G' hdiff hcomp hn R curv hrow hRc hb hcurv (Eventually.of_forall hlines)
    s N c' cost hs hbs hN hc' hint hpos htrace henergy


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
    let Z (T : ASDAdjoint.CovariantTensor E 1) (q : P) :=
      CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber E)
        (p := 1) ASDAdjoint.AdjointModel S.metricData.metric q
        ASDDomains.coefficientBasis (T q)
    ∀ c : NativeEndCylinder K e ≃ₜ ↥(nativeEndRegion G e),
      ActualUncutEndRead S e c →
    ∀ a b : ℝ, 2 < a →
    ∀ (x : S.Configuration) (T : ASDAdjoint.CovariantTensor E 1),
      ((fun q => x.val 0 q) =ᵐ[S.measure] Z T) →
    ∀ (y : S.Configuration) (U : ASDAdjoint.CovariantTensor E 1),
      ((fun q => y.val 0 q) =ᵐ[S.measure] Z U) →
    a < b →
    let μ := endBaseVolume K ν e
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
    let B' := fun i p => η (b₀ i p)
    let A' := fun i p => B' i p + X T p i
    let H := Lp (Quaternion ℝ) 2 m₀
    let F := PiLp 2 (fun _ : Fin 4 => Quaternion ℝ)
    let Y₁ := Lp F 2 m₀
    let W := WithLp 2 (H × Y₁)
    let ξ := fun p : ℝ × Y => (p.1, σ p.2)
    let C := fun q : W =>
      ∃ U : (ℝ × EuclideanSpace ℝ (Fin 3)) → Quaternion ℝ,
        (∀ y, ∀ t ∈ Icc a b, ContDiffAt ℝ 1 U (t, σ y)) ∧
        ∀ᵐ p ∂m₀, q.fst p = U (ξ p) ∧ ∀ i, q.snd p i =
          fderiv ℝ U (ξ p) (D₀ i p.2) + B' i p * U (ξ p) - U (ξ p) * A' i p
    ∀ L : Fin 4 → ℝ × Model 3 → Quaternion ℝ,
    (∀ t y j, L j (t, σ y) = X U (t, y) j) →
    ∀ g : ℝ × Model 3 → SU2,
    let G' := fun z => ψ (g z).val
    ContDiffOn ℝ ∞ G' (Ioo 2 (b + 1) ×ˢ range σ) →
    (∀ z, ‖G' z‖ = 1) →
    let R (p : ℝ × Y) : PiLp 2 (fun _ : Fin 4 => Quaternion ℝ) :=
      WithLp.toLp 2 (fun j =>
        fderiv ℝ G' (ξ p) (D₀ j p.2) + B' j p * G' (ξ p) -
          G' (ξ p) * (B' j p + L j (ξ p)))
    let curv (p : ℝ × Y) : PiLp 2 (fun _ : Fin 4 => Quaternion ℝ) :=
      WithLp.toLp 2 (fun j =>
        fderiv ℝ (L j) (ξ p) (1, 0) - fderiv ℝ (L 0) (ξ p) (D₀ j p.2) +
          L 0 (ξ p) * (B' j p + L j (ξ p)) - (B' j p + L j (ξ p)) * L 0 (ξ p))
    ContinuousOn R (Icc a b ×ˢ univ) →
    MemLp (fun x => R (b, x)) 2 μ → MemLp curv 2 m₀ →
    (∀ x : Y, ∃ (A₁ B₁ : Fin 4 → EuclideanSpace ℝ (Fin 4) → Quaternion ℝ)
      (w : EuclideanSpace ℝ (Fin 4) → Quaternion ℝ)
      (U : Set (EuclideanSpace ℝ (Fin 4))),
      IsOpen U ∧
      (∀ z ∈ U, ∀ j, ContDiffAt ℝ 1 (A₁ j) z) ∧
      (∀ z ∈ U, ∀ j, ContDiffAt ℝ 1 (B₁ j) z) ∧
      (∀ z ∈ U, ContDiffAt ℝ 2 w z) ∧
      let e := fun i : Fin 4 => EuclideanSpace.single i (1 : ℝ)
      let d := fun (i : Fin 4) (φ : EuclideanSpace ℝ (Fin 4) → Quaternion ℝ)
        (y : EuclideanSpace ℝ (Fin 4)) => fderiv ℝ φ y (e i)
      let r := fun j y => d j w y + B₁ j y * w y - w y * A₁ j y
      (∀ y ∈ U, ‖w y‖ = 1) ∧
      (∀ y ∈ U, B₁ 0 y = 0) ∧
      (∀ y ∈ U, ∀ j, d 0 (B₁ j) y = 0) ∧
      (∀ y ∈ U, r 0 y = 0) ∧
      let cost := fun (Z : Fin 4 → EuclideanSpace ℝ (Fin 4) → Quaternion ℝ)
        (y : EuclideanSpace ℝ (Fin 4)) i j =>
        d i (Z j) y - d j (Z i) y + Z i y * Z j y - Z j y * Z i y
      let ℓ := fun t : ℝ => t • e 0
      ∀ t ∈ Icc a b, ℓ t ∈ U ∧ ∀ j : Fin 4,
        R (t, x) j = r j (ℓ t) ∧ curv (t, x) j = cost A₁ (ℓ t) 0 j) →
    ∀ (s N c' : ℝ) (cost : ℝ → ℝ), a ≤ s → b ∈ Ioc s (s + 1) → s ≤ N → 0 ≤ c' →
    IntegrableOn cost (Ioc a (N + 1)) →
    (∀ᵐ t ∂volume.restrict (Ioc a (N + 1)), 0 ≤ cost t) →
    (∫ y, ‖R (b, y)‖ ^ 2 ∂μ) ≤ (2 * c') ^ 2 * (∫ t in Ioc s (s + 1), cost t) →
    (∀ᵐ t ∂volume.restrict (Icc a b), (∫ y, ‖curv (t, y)‖ ^ 2 ∂μ) ≤ 2 * cost t) →
    ∃ hR : MemLp R 2 m₀, ∃ (g : H) (f : Y₁),
      (∀ᵐ p ∂m₀, g p = G' (ξ p)) ∧
      (∀ᵐ p ∂m₀, ‖g p‖ = 1) ∧
      C (WithLp.toLp 2 (g, f)) ∧
      (∀ᵐ p ∂m₀, ∀ i, R p i = f p i - g p * ((B' i p + X U p i) - A' i p)) ∧
      ‖f - hR.toLp R‖ ≤ dist y x := the_actual_smooth_time_solver_supplies_the_unprojected_rough_pair.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTheActualSmoothTimeSolverSuppliesTheUnprojectedRoughPair
