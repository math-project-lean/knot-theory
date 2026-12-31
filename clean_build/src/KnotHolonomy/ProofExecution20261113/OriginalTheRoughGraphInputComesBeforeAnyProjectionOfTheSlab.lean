import KnotHolonomy.ProofExecution20261113.OriginalBothActualCylinderDirectionsHaveTheOneStaticBoundaryReadingAndSampleError
import KnotHolonomy.ProofExecution20261113.OriginalOneCubicMomentControlsTheTerminalSliceAndTheSameSlab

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
open OriginalBothActualCylinderDirectionsHaveTheOneStaticBoundaryReadingAndSampleError
open OriginalOneCubicMomentControlsTheTerminalSliceAndTheSameSlab

namespace KnotHolonomy.ProofExecution20261113.OriginalTheRoughGraphInputComesBeforeAnyProjectionOfTheSlab

universe u

private theorem slabMeasurable
    {Z : Type*} [MeasurableSpace Z] [TopologicalSpace Z]
    [SecondCountableTopology Z] [OpensMeasurableSpace Z]
    {V : Type*} [NormedAddCommGroup V]
    (μ : Measure Z) [IsFiniteMeasure μ] (a b : ℝ)
    (f : ℝ × Z → V) (hf : ContinuousOn f (Icc a b ×ˢ univ)) :
    AEStronglyMeasurable f (((volume : Measure ℝ).restrict (Icc a b)).prod μ) := by
  rw [Measure.restrict_prod_eq_prod_univ]
  exact hf.aestronglyMeasurable (measurableSet_Icc.prod MeasurableSet.univ)

/-- Lift the actual unit field using only the finite slab and its continuity there. -/
private theorem liftUnitField
    {Z : Type*} [MeasurableSpace Z] [TopologicalSpace Z]
    [SecondCountableTopology Z] [OpensMeasurableSpace Z]
    (μ : Measure Z) [IsFiniteMeasure μ] (a b : ℝ)
    (g₀ : ℝ × Z → Quaternion ℝ) (hc : ContinuousOn g₀ (Icc a b ×ˢ univ))
    (hn : ∀ p, ‖g₀ p‖ = 1) :
    let m := ((volume : Measure ℝ).restrict (Icc a b)).prod μ
    ∃ g : Lp (Quaternion ℝ) 2 m, (∀ᵐ p ∂m, g p = g₀ p) ∧
      (∀ᵐ p ∂m, ‖g p‖ = 1) := by
  intro m
  letI : IsFiniteMeasure ((volume : Measure ℝ).restrict (Icc a b)) :=
    isFiniteMeasure_restrict.mpr (isCompact_Icc.measure_lt_top (μ := volume)).ne
  have hm : MemLp g₀ 2 m :=
    MemLp.of_bound (slabMeasurable μ a b g₀ hc) 1
      (Eventually.of_forall fun p => (hn p).le)
  refine ⟨hm.toLp g₀, hm.coeFn_toLp, ?_⟩
  filter_upwards [hm.coeFn_toLp] with p hp
  rw [hp, hn]

/-- At each point multiply the difference on the left by the same field.
The order matters for the quaternionic rows. -/
private theorem recoverRow (D B G V A : Quaternion ℝ) :
    (D + B * G - G * V) + G * (V - A) = D + B * G - G * A := by
  rw [mul_sub]
  abel

/-- The sum uses one representative of the residual and the error supplied
by the distance estimate. Both identities hold on the same full measure set. -/
private theorem restoreRows
    {Z : Type*} [MeasurableSpace Z] (m : Measure Z)
    (g : Lp (Quaternion ℝ) 2 m) (g₀ : Z → Quaternion ℝ)
    (hg : ∀ᵐ p ∂m, g p = g₀ p)
    (D B V A : Fin 4 → Z → Quaternion ℝ)
    (R : Z → PiLp 2 (fun _ : Fin 4 => Quaternion ℝ)) (hR : MemLp R 2 m)
    (hrow : ∀ p i, R p i = D i p + B i p * g₀ p - g₀ p * V i p)
    (H₁ : Lp (PiLp 2 (fun _ : Fin 4 => Quaternion ℝ)) 2 m)
    (hH : ∀ᵐ p ∂m, ∀ i, H₁ p i = g p * (V i p - A i p)) :
    let f := hR.toLp R + H₁
    ∀ᵐ p ∂m, ∀ i,
      f p i = D i p + B i p * g₀ p - g₀ p * A i p ∧
      R p i = f p i - g p * (V i p - A i p) := by
  intro f
  filter_upwards [Lp.coeFn_add (hR.toLp R) H₁, hR.coeFn_toLp, hg, hH]
    with p hadd hr heq herror
  intro i
  have hsum : f p i = R p i + H₁ p i := by
    change (hR.toLp R + H₁) p = (hR.toLp R) p + H₁ p at hadd
    change (hR.toLp R) p = R p at hr
    change (hR.toLp R + H₁) p i = _
    rw [hadd, hr, PiLp.add_apply]
  constructor
  · rw [hsum, herror i, heq, hrow p i]
    exact recoverRow _ _ _ _ _
  · rw [hsum, herror i, add_sub_cancel_right]

/-- The endpoint and curvature estimates give the slab residual directly.
Only the zero test is used to obtain the correction from the sample distance. -/
theorem the_rough_graph_input_comes_before_any_projection_of_the_slab :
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
    ∀ G' : ℝ × Model 3 → Quaternion ℝ,
    (∀ y, ∀ t ∈ Icc a b, ContDiffAt ℝ 1 G' (t, σ y)) →
    ContinuousOn (fun p : ℝ × Y => G' (ξ p)) (Icc a b ×ˢ univ) →
    (∀ z, ‖G' z‖ = 1) →
    ∀ R curv : ℝ × Y → F,
    (∀ p i, R p i = fderiv ℝ G' (ξ p) (D₀ i p.2) +
      B' i p * G' (ξ p) - G' (ξ p) * (B' i p + X U p i)) →
    ContinuousOn R (Icc a b ×ˢ univ) →
    MemLp (fun x => R (b, x)) 2 μ → MemLp curv 2 m₀ →
    (∀ᵐ x ∂μ, ∃ (A₁ B₁ : Fin 4 → EuclideanSpace ℝ (Fin 4) → Quaternion ℝ)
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
    G' hdiff hcont hunit R curv hrow hRc hb hcurv hlines
    s N c' cost hs hbs hN hc' hint hpos htrace henergy
  letI : IsFiniteMeasure μ := patchedConeMeasure_isFinite _ hν
  let g₀ := fun p : ℝ × Y => G' (ξ p)
  obtain ⟨g, heq, hg⟩ :=
    liftUnitField μ a b g₀ hcont (fun p => hunit (ξ p))
  have hmeas : AEStronglyMeasurable R m₀ := slabMeasurable μ a b R hRc
  have hR : MemLp R 2 m₀ :=
    (one_cubic_moment_controls_the_terminal_slice_and_the_same_slab
      Y μ a b hab R curv hmeas hb hcurv hlines
      s N c' cost hs hbs hN hc' hint hpos htrace henergy).1
  let V := fun i p => B' i p + X U p i
  let Rneg : ℝ × Y → F := fun p =>
    WithLp.toLp 2 (fun i => 0 - g p * (V i p - A' i p))
  have hneg : ∀ᵐ p ∂m₀, ∀ i,
      Rneg p i = (0 : Y₁) p i - g p * (V i p - A' i p) := by
    filter_upwards [Lp.coeFn_zero F 2 m₀] with p hp
    intro i
    have hz : (0 : Y₁) p = (0 : F) := hp
    exact congrArg (fun z : F => z i - g p * (V i p - A' i p)) hz.symm
  obtain ⟨_, _, _, _, _, herror⟩ :=
    both_actual_cylinder_directions_have_the_one_static_boundary_reading_and_sample_error
      S hGeom hν e ψ hψ
  have ha₁ : 1 < a := lt_trans (by norm_num : (1 : ℝ) < 2) ha
  obtain ⟨H₁, hH, hdist, _, _⟩ :=
    herror c hc a b ha₁ x T hT y U hU g hg 0 Rneg hneg
  let f : Y₁ := hR.toLp R + H₁
  let D := fun i (p : ℝ × Y) => fderiv ℝ G' (ξ p) (D₀ i p.2)
  have hboth := restoreRows m₀ g g₀ heq D B' V A' R hR hrow H₁ hH
  refine ⟨hR, g, f, heq, hg, ?_, ?_, ?_⟩
  · refine ⟨G', hdiff, ?_⟩
    filter_upwards [heq, hboth] with p hp hrows
    exact ⟨hp, fun i => (hrows i).1⟩
  · filter_upwards [hboth] with p hp
    exact fun i => (hp i).2
  · change ‖(hR.toLp R + H₁) - hR.toLp R‖ ≤ dist y x
    rw [add_sub_cancel_left]
    exact hdist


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
    ∀ G' : ℝ × Model 3 → Quaternion ℝ,
    (∀ y, ∀ t ∈ Icc a b, ContDiffAt ℝ 1 G' (t, σ y)) →
    ContinuousOn (fun p : ℝ × Y => G' (ξ p)) (Icc a b ×ˢ univ) →
    (∀ z, ‖G' z‖ = 1) →
    ∀ R curv : ℝ × Y → F,
    (∀ p i, R p i = fderiv ℝ G' (ξ p) (D₀ i p.2) +
      B' i p * G' (ξ p) - G' (ξ p) * (B' i p + X U p i)) →
    ContinuousOn R (Icc a b ×ˢ univ) →
    MemLp (fun x => R (b, x)) 2 μ → MemLp curv 2 m₀ →
    (∀ᵐ x ∂μ, ∃ (A₁ B₁ : Fin 4 → EuclideanSpace ℝ (Fin 4) → Quaternion ℝ)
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
      ‖f - hR.toLp R‖ ≤ dist y x := the_rough_graph_input_comes_before_any_projection_of_the_slab.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTheRoughGraphInputComesBeforeAnyProjectionOfTheSlab
