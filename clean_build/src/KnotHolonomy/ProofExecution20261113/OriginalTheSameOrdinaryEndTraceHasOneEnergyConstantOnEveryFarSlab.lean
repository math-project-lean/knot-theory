import KnotHolonomy.ProofExecution20261113.OriginalTheOrdinaryEndTraceDerivativeIsControlledByTheRawSlabCurvature
import KnotHolonomy.ProofExecution20261113.OriginalSignedTubeHasUniformPhysicalCurvatureEnergy
import KnotHolonomy.ProofExecution20261113.OriginalSignedCartanCurvatureHasItsNativeEnergy

noncomputable section

open Set Filter Function Manifold Bundle Matrix MeasureTheory
open scoped Topology Manifold ContDiff Matrix Matrix.Norms.Elementwise ENNReal
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry KnotHolonomy.FullContracts20261013.ASDSectors
open KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.FloerPerturbations
open KnotHolonomy.FullContracts20261013.CovariantSobolev
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development.BoundaryTransport
open KnotHolonomy.Dots.Development.GaugeGeometry KnotHolonomy.Dots.Development.ManifoldConnections
open KnotHolonomy.Dots.Development.ReferenceConnection
open KnotHolonomy.Dots.Development.HolonomyPerturbation
open KnotHolonomy.ProofExecution20261113
open OriginalASDLinearizationToNativeFredholm
open OriginalThreeNativeWeakCurvaturesReadOneActualFiniteEndStrip
open OriginalThreeNativeWeakCurvaturesSplitOverTheirActualUncutEnds
open OriginalUnweightedCoreCurvaturesConvergeOnTheirActualSignedEndPieces
open OriginalPhysicalSignedAtomTubeHasItsPriorTwoVelocityComparison
open OriginalUnclockedEndTubeHasItsGeometricCartanCurvature
open KnotHolonomy.FullContracts20261013.CobordismPerturbations (EndRestrictionOutput)

attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology
attribute [local instance] LieRing.ofAssociativeRing

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 180000000
set_option maxRecDepth 60000
set_option synthInstance.maxSize 7000
set_option synthInstance.maxHeartbeats 3500000

open OriginalTheOrdinaryEndTraceDerivativeIsControlledByTheRawSlabCurvature
open OriginalSignedTubeHasUniformPhysicalCurvatureEnergy

namespace KnotHolonomy.ProofExecution20261113.OriginalTheSameOrdinaryEndTraceHasOneEnergyConstantOnEveryFarSlab

universe u

open private readoutNorm readoutNorm_nonneg ae_inside_unit_disk from
  KnotHolonomy.ProofExecution20261113.OriginalSignedCartanCurvatureHasItsNativeEnergy

/-- Change the index of the restriction by equality of the two actual
connections. Its entire family of spatial connections is preserved. -/
private theorem same_restriction
    {K : Representative} {d : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} d ν omega) {A B : S.bundle.NativeConnection}
    (h : B = A) (R : EndRestrictionOutput S A) :
    ∃ R' : EndRestrictionOutput S B, R'.connection = R.connection := by
  subst B
  exact ⟨R,rfl⟩

/-- The estimate is only needed inside the open disk. Separate the two
restricted integrals so no pointwise derivative at the circle is used.
The upper bound need not be finite. -/
private theorem square_on_slab
    (f : ℝ × ℂ → ℝ) (raw : ℝ → ℝ × ℂ → ℝ≥0∞)
    (l u : ℝ) (hl : 2 ≤ l)
    (L C : ℝ) (hL : 0 ≤ L) (mass : ℝ≥0∞)
    (hPoint : ∀ y : ℝ × ℂ, 1 < y.1 ∧ ‖y.2‖ < 1 →
      ENNReal.ofReal ‖fderiv ℝ f y (1,0)‖ ≤
        ENNReal.ofReal L * (∫⁻ s in Icc (0:ℝ) 1, raw s y))
    (hSlab :
      (∫⁻ t in Icc l u, ∫⁻ z in Metric.closedBall (0 : ℂ) 1,
        (∫⁻ s in Icc (0:ℝ) 1, raw s (t,z)) ^ (2 : ℕ)) ≤ ENNReal.ofReal C * mass) :
    (∫⁻ t in Icc l u, ∫⁻ z in Metric.closedBall (0 : ℂ) 1,
      (ENNReal.ofReal ‖fderiv ℝ f (t,z) (1,0)‖) ^ (2 : ℕ)) ≤
      ENNReal.ofReal (L ^ 2 * C) * mass := by
  let K := ENNReal.ofReal L
  let g := fun y : ℝ × ℂ => ∫⁻ s in Icc (0:ℝ) 1, raw s y
  have hFin : K ^ (2 : ℕ) ≠ ⊤ := by
    rw [show K = ENNReal.ofReal L from rfl, ← ENNReal.ofReal_pow hL]
    exact ENNReal.ofReal_ne_top
  have hDisk (t : ℝ) (ht : t ∈ Icc l u) :
      (∫⁻ z in Metric.closedBall (0 : ℂ) 1,
        (ENNReal.ofReal ‖fderiv ℝ f (t,z) (1,0)‖) ^ (2 : ℕ)) ≤
      K ^ (2 : ℕ) * (∫⁻ z in Metric.closedBall (0 : ℂ) 1, g (t,z) ^ (2 : ℕ)) := by
    have ht₁ : 1 < t := (by norm_num : (1:ℝ) < 2).trans_le (hl.trans ht.1)
    rw [← lintegral_const_mul' _ _ hFin]
    apply lintegral_mono_ae
    filter_upwards [ae_inside_unit_disk] with z hz
    rw [← mul_pow]
    exact pow_le_pow_left' (hPoint (t,z) ⟨ht₁,hz⟩) 2
  have hOuter :
      (∫⁻ t in Icc l u, ∫⁻ z in Metric.closedBall (0 : ℂ) 1,
        (ENNReal.ofReal ‖fderiv ℝ f (t,z) (1,0)‖) ^ (2 : ℕ)) ≤
      K ^ (2 : ℕ) * (∫⁻ t in Icc l u, ∫⁻ z in Metric.closedBall (0 : ℂ) 1,
        g (t,z) ^ (2 : ℕ)) := by
    rw [← lintegral_const_mul' _ _ hFin]
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    exact hDisk t ht
  refine hOuter.trans ((mul_le_mul_of_nonneg_left hSlab (by positivity)).trans_eq ?_)
  rw [← mul_assoc]
  congr 1
  rw [show K = ENNReal.ofReal L from rfl,
    ← ENNReal.ofReal_pow hL, ← ENNReal.ofReal_mul (sq_nonneg _)]

/-- Fix one uncut chart family before the generator, then choose a single
constant for the slot before the core, prototype, restriction and slab.
The time derivative is the ordinary one of the original core's trace. -/
theorem the_same_ordinary_end_trace_has_one_energy_constant_on_every_far_slab :
  ∀ {K : Representative} {d : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
      (S : ASDSetup.Raw.{u} d ν omega), S.GeometryConditions → (ν : ℝ) ≠ 0 →
    let P := NativeP S
    letI := S.completion.ambientT2
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    letI : MeasurableSpace P := borel P
    ∃ c : ∀ e : Bool, NativeEndCylinder K e ≃ₜ ↥(nativeEndRegion S.completion e),
      (∀ e, ActualUncutEndRead S e (c e)) ∧
      ∀ (e : Bool) (G : IntrinsicGenerator (ASDGeometry.endKnot (K := K) e))
        (i : Fin G.arity),
      ∃ C : ℝ, 0 ≤ C ∧
        ∀ (a : ActualCore S) (A : ASDConfiguration.SmoothSU2Connection S.bundle)
          (F : ASDClosedGraph.TwoForm S.bundle),
          sameNativeSmoothPrototype S a A F →
        ∀ (R : EndRestrictionOutput S (CobordismPerturbations.coreConnection S a)),
        let Y₀ := ℝ × ℂ
        let V : Set Y₀ := {y | 1 < y.1 ∧ ‖y.2‖ < 1}
        let R₀ : Y₀ → SmoothConnection (ASDGeometry.endKnot (K := K) e) := fun y =>
          if h : 1 < y.1 then R.connection e ⟨y.1,zero_lt_one.trans h⟩ h else S.boundary e
        let native : Y₀ → Matrix2 := fun y =>
          if hz : ‖y.2‖ ≤ 1 then (intrinsicHolonomyTuple G (R₀ y) y.2 hz i : Matrix2) else 0
        let traceRead : Y₀ → ℝ := fun y => realMatrixTraceCLM (native y)
        (∀ y ∈ V,
          DifferentiableAt ℝ traceRead y ∧
          ContinuousAt traceRead y ∧
          HasDerivAt (fun t : ℝ => traceRead (t,y.2)) (fderiv ℝ traceRead y (1,0)) y.1) ∧
        ∀ (l u : ℝ), 2 ≤ l → l ≤ u →
          let W : Set P := (fun x : NativeEndCylinder K e => (c e x).val) ''
            {x | x.2.val ∈ Icc l u}
          (∫⁻ t in Icc l u, ∫⁻ z in Metric.closedBall (0 : ℂ) 1,
            (ENNReal.ofReal ‖fderiv ℝ traceRead (t,z) (1,0)‖) ^ (2 : ℕ)) ≤
            ENNReal.ofReal C *
              ∫⁻ q in W, (ENNReal.ofReal ‖readOriginalFullCurvature S F q‖) ^ (2 : ℕ) ∂S.measure := by
  classical
  intro K d ν omega S hG hν P
  let _ := S.completion.ambientT2
  let _ := S.completion.ambientCharts
  let _ := S.completion.ambientManifold
  let _ := S.adjoint.fiberBundle
  let _ := S.adjoint.vectorBundle
  let _ := S.adjoint.smoothBundle
  let _ : MeasurableSpace P := borel P
  obtain ⟨c,hc,hPrior⟩ :=
    the_same_signed_tube_has_one_physical_L2_energy_constant_on_all_far_slabs S hG hν
  refine ⟨c,hc,?_⟩
  intro e G i
  obtain ⟨C,hC,hEnergy⟩ := hPrior e G i
  let L : ℝ := 16 * readoutNorm
  have hL : 0 ≤ L := mul_nonneg (by norm_num) readoutNorm_nonneg
  refine ⟨L ^ 2 * C, mul_nonneg (sq_nonneg _) hC,?_⟩
  intro a A F hProto R Y₀ V R₀ native traceRead
  let X := ℝ × Y₀
  let I := 𝓘(ℝ, X)
  let Q : X → P := fun x =>
    (c e (endTimeCylinder K e (x.2.1,G.tori.q i (x.1,x.2.2)))).val
  let raw : ℝ → Y₀ → ℝ≥0∞ := fun s y =>
    let T := mfderiv I (𝓡 4) Q (s,y)
    ENNReal.ofReal ‖F (Q (s,y)) ![T (1,0),T (0,(1,0))]‖
  -- Work with the given R, including its values off any particular slab.
  have hA : A.val.val = CobordismPerturbations.coreConnection S a := hProto.1
  obtain ⟨R',hR'⟩ := same_restriction S hA R
  have hTrace :
      ∀ y ∈ V,
        DifferentiableAt ℝ traceRead y ∧
        ContinuousAt traceRead y ∧
        HasDerivAt (fun t : ℝ => traceRead (t,y.2)) (fderiv ℝ traceRead y (1,0)) y.1 ∧
        ENNReal.ofReal ‖fderiv ℝ traceRead y (1,0)‖ ≤
          ENNReal.ofReal L * (∫⁻ s in Icc (0:ℝ) 1, raw s y) := by
    have hm :=
      the_ordinary_end_trace_derivative_is_controlled_by_the_raw_slab_curvature
        S hG hν e (c e) (hc e) G i A R' F hProto.2.1
    dsimp only at hm
    rw [hR'] at hm
    exact hm
  refine ⟨?_,?_⟩
  · intro y hy
    exact ⟨(hTrace y hy).1,(hTrace y hy).2.1,(hTrace y hy).2.2.1⟩
  intro l u hl _hlu W
  let mass : ℝ≥0∞ :=
    ∫⁻ q in W, (ENNReal.ofReal ‖readOriginalFullCurvature S F q‖) ^ (2 : ℕ) ∂S.measure
  refine square_on_slab traceRead raw l u hl L C hL mass
    (fun y hy => (hTrace y hy).2.2.2) ?_
  -- Use a constant unit clock, with no negative part. Both its value
  -- and its argument have to be fixed to recover the unscaled slots.
  let clock : ℝ × ℂ → ℝ := fun _ => 1
  let v : ℝ × ℂ → ℝ × ℂ := fun _ => (1,0)
  have hClock : Measurable clock := measurable_const
  have hRange (y : ℝ × ℂ) (_ : ‖y.2‖ ≤ 1) : clock y ∈ Icc (-(0:ℝ)) 1 :=
    ⟨by norm_num [clock],le_rfl⟩
  have hv (y : ℝ × ℂ) : ‖v y‖ ≤ 1 := by simp [v,Prod.norm_def]
  have hSmooth :
      SmoothTensor ASDAdjoint.AdjointModel (fun q => (F q).toContinuousMultilinearMap) ∨
      ∃ (b : ActualCore S) (A₀ : ASDConfiguration.SmoothSU2Connection S.bundle),
        sameNativeSmoothPrototype S b A₀ F :=
    .inr ⟨a,A,hProto⟩
  have hRaw := (hEnergy l u hl F hSmooth 0 le_rfl zero_le_one clock hClock hRange v hv).2
  change (∫⁻ t in Icc l u, ∫⁻ z in Metric.closedBall (0 : ℂ) 1,
      (∫⁻ s in Icc (0:ℝ) 1, raw (1*s) (t,z)) ^ (2 : ℕ)) ≤
    ENNReal.ofReal C * mass at hRaw
  simpa only [one_mul] using hRaw

private theorem checkedExpected :
  ∀ {K : Representative} {d : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
      (S : ASDSetup.Raw.{u} d ν omega), S.GeometryConditions → (ν : ℝ) ≠ 0 →
    let P := NativeP S
    letI := S.completion.ambientT2
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    letI : MeasurableSpace P := borel P
    ∃ c : ∀ e : Bool, NativeEndCylinder K e ≃ₜ ↥(nativeEndRegion S.completion e),
      (∀ e, ActualUncutEndRead S e (c e)) ∧
      ∀ (e : Bool) (G : IntrinsicGenerator (ASDGeometry.endKnot (K := K) e))
        (i : Fin G.arity),
      ∃ C : ℝ, 0 ≤ C ∧
        ∀ (a : ActualCore S) (A : ASDConfiguration.SmoothSU2Connection S.bundle)
          (F : ASDClosedGraph.TwoForm S.bundle),
          sameNativeSmoothPrototype S a A F →
        ∀ (R : EndRestrictionOutput S (CobordismPerturbations.coreConnection S a)),
        let Y₀ := ℝ × ℂ
        let V : Set Y₀ := {y | 1 < y.1 ∧ ‖y.2‖ < 1}
        let R₀ : Y₀ → SmoothConnection (ASDGeometry.endKnot (K := K) e) := fun y =>
          if h : 1 < y.1 then R.connection e ⟨y.1,zero_lt_one.trans h⟩ h else S.boundary e
        let native : Y₀ → Matrix2 := fun y =>
          if hz : ‖y.2‖ ≤ 1 then (intrinsicHolonomyTuple G (R₀ y) y.2 hz i : Matrix2) else 0
        let traceRead : Y₀ → ℝ := fun y => realMatrixTraceCLM (native y)
        (∀ y ∈ V,
          DifferentiableAt ℝ traceRead y ∧
          ContinuousAt traceRead y ∧
          HasDerivAt (fun t : ℝ => traceRead (t,y.2)) (fderiv ℝ traceRead y (1,0)) y.1) ∧
        ∀ (l u : ℝ), 2 ≤ l → l ≤ u →
          let W : Set P := (fun x : NativeEndCylinder K e => (c e x).val) ''
            {x | x.2.val ∈ Icc l u}
          (∫⁻ t in Icc l u, ∫⁻ z in Metric.closedBall (0 : ℂ) 1,
            (ENNReal.ofReal ‖fderiv ℝ traceRead (t,z) (1,0)‖) ^ (2 : ℕ)) ≤
            ENNReal.ofReal C *
              ∫⁻ q in W, (ENNReal.ofReal ‖readOriginalFullCurvature S F q‖) ^ (2 : ℕ) ∂S.measure := the_same_ordinary_end_trace_has_one_energy_constant_on_every_far_slab.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTheSameOrdinaryEndTraceHasOneEnergyConstantOnEveryFarSlab
