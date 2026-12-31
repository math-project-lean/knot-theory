import KnotHolonomy.ProofExecution20261113.OriginalFullNativeEndHolonomyTraceHasItsOrdinaryCurvatureDerivative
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

open OriginalFullNativeEndHolonomyTraceHasItsOrdinaryCurvatureDerivative

open private readoutNorm from
  KnotHolonomy.ProofExecution20261113.OriginalSignedCartanCurvatureHasItsNativeEnergy

namespace KnotHolonomy.ProofExecution20261113.OriginalTheOrdinaryEndTraceDerivativeIsControlledByTheRawSlabCurvature

universe u

open private restrictedFrame from
  KnotHolonomy.ProofExecution20261113.SmoothSU2ReferenceConstruction

open private opMatrix unitaryMatrixFrame matrixReadout readoutNorm_nonneg
  matrix_read_comparison from
  KnotHolonomy.ProofExecution20261113.OriginalSignedCartanCurvatureHasItsNativeEnergy

/-- Turn the ordinary interval integral into a closed-interval upper bound.
The resulting estimate does not require a measurability hypothesis on the
native curvature read, whose fiber changes along the loop. -/
private theorem interval_norm_le_closed_integral (k : ℝ → Matrix2) :
    ENNReal.ofReal (∫ s in (0:ℝ)..1, ‖k s‖) ≤
      ∫⁻ s in Icc (0:ℝ) 1, ENNReal.ofReal ‖k s‖ := by
  let f := fun s => ‖k s‖
  rw [intervalIntegral.integral_of_le zero_le_one]
  by_cases hi : IntegrableOn f (Ioc (0:ℝ) 1)
  · have hn : ∀ᵐ s ∂((volume : Measure ℝ).restrict (Ioc (0:ℝ) 1)), 0 ≤ f s :=
      Eventually.of_forall fun _ => norm_nonneg _
    rw [ofReal_integral_eq_lintegral_ofReal hi hn]
    exact lintegral_mono'
      (Measure.restrict_mono_set (volume : Measure ℝ) Ioc_subset_Icc_self) le_rfl
  · rw [integral_undef hi, ENNReal.ofReal_zero]
    exact bot_le

/-- Factor out the operator norm only after passing to the nonnegative
integral. The comparison on the right can take the value infinity. -/
private theorem integrated_readout_bound
    (b : ℝ) (k : ℝ → Matrix2) (g : ℝ → ℝ≥0∞)
    (hTrace : ‖b‖ ≤ 16 * (∫ s in (0:ℝ)..1, ‖k s‖))
    (hRead : ∀ s, ENNReal.ofReal ‖k s‖ ≤ ENNReal.ofReal readoutNorm * g s) :
    ENNReal.ofReal ‖b‖ ≤
      ENNReal.ofReal (16 * readoutNorm) * (∫⁻ s in Icc (0:ℝ) 1, g s) := by
  have h16 : (0:ℝ) ≤ 16 := by norm_num
  calc
    _ ≤ ENNReal.ofReal (16 * (∫ s in (0:ℝ)..1, ‖k s‖)) :=
      ENNReal.ofReal_le_ofReal hTrace
    _ ≤ ENNReal.ofReal 16 * (∫⁻ s in Icc (0:ℝ) 1, ENNReal.ofReal ‖k s‖) := by
      rw [ENNReal.ofReal_mul h16]
      exact mul_le_mul_of_nonneg_left (interval_norm_le_closed_integral k) (by positivity)
    _ ≤ ENNReal.ofReal 16 *
        (∫⁻ s in Icc (0:ℝ) 1, ENNReal.ofReal readoutNorm * g s) :=
      mul_le_mul_of_nonneg_left (lintegral_mono hRead) (by positivity)
    _ = _ := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        ← mul_assoc, ENNReal.ofReal_mul h16]

/-- Express the actual end coefficient as an isometry at this one point.
The unitary element is the one in the frame identity for the very same
coefficient that supplies the geometric Cartan formula. -/
private theorem fixed_end_matrix_read
    {K : Representative} {d : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} d ν omega) (e : Bool) (p : NativeP S)
    (D : Matrix2) (hD : D ∈ SU2)
    (hFrame : ∀ w, opMatrix D (restrictedFrame S.bundle p p w) =
      ASDReference.endCoefficient S.bundle e p w)
    (T : ASDAdjoint.Fiber S.bundle p) (M : Matrix2)
    (hCartan : ∀ w, opMatrix M (ASDReference.endCoefficient S.bundle e p w) =
      ASDReference.endCoefficient S.bundle e p (ASDAdjoint.AdjointFiber.toEnd _ T w)) :
    ENNReal.ofReal ‖M‖ ≤ ENNReal.ofReal readoutNorm * ENNReal.ofReal ‖T‖ := by
  let J : S.bundle.Fiber p ≃ₗᵢ[ℂ] SU2Model :=
    (restrictedFrame S.bundle p p).trans (unitaryMatrixFrame ⟨D,hD⟩)
  have hJ (w : S.bundle.Fiber p) :
      J w = ASDReference.endCoefficient S.bundle e p w :=
    hFrame w
  have hAction (w : S.bundle.Fiber p) :
      opMatrix M (J w) = J (ASDAdjoint.AdjointFiber.toEnd _ T w) := by
    rw [hJ w, hJ (ASDAdjoint.AdjointFiber.toEnd _ T w)]
    exact hCartan w
  rw [← ENNReal.ofReal_mul readoutNorm_nonneg]
  exact ENNReal.ofReal_le_ofReal (matrix_read_comparison S.bundle p J T M hAction)

/-- The time direction of the joint differential really is the ordinary
one-variable derivative for a fixed disk coordinate. -/
private theorem ordinary_time_line
    (f : ℝ × ℂ → ℝ) (y : ℝ × ℂ) (hf : DifferentiableAt ℝ f y) :
    HasDerivAt (fun t : ℝ => f (t,y.2)) (fderiv ℝ f y (1,0)) y.1 := by
  let line : ℝ → ℝ × ℂ := fun t => (t,y.2)
  have hline : HasDerivAt line (1,0) y.1 :=
    (hasDerivAt_id' y.1).prodMk (hasDerivAt_const y.1 y.2)
  have hAt : HasFDerivAt f (fderiv ℝ f y) (line y.1) := hf.hasFDerivAt
  exact hAt.comp_hasDerivAt y.1 hline

/-- For the given uncut chart and the given actual restriction, use the
ordinary trace of the full native holonomy. The two slots in the estimate
are the loop tangent and the unscaled cylinder time tangent, in that order. -/
theorem the_ordinary_end_trace_derivative_is_controlled_by_the_raw_slab_curvature :
  ∀ {K : Representative} {d : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
      (S : ASDSetup.Raw.{u} d ν omega), S.GeometryConditions → (ν : ℝ) ≠ 0 →
    letI := S.completion.ambientT2
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    ∀ (e : Bool) (c : NativeEndCylinder K e ≃ₜ ↥(nativeEndRegion S.completion e)),
      ActualUncutEndRead S e c →
    ∀ (G : IntrinsicGenerator (ASDGeometry.endKnot (K := K) e)) (i : Fin G.arity)
      (A : ASDConfiguration.SmoothSU2Connection S.bundle)
      (R : EndRestrictionOutput S A.val.val) (F : ASDClosedGraph.TwoForm S.bundle),
      ASDClosedGraph.CurvatureRepresents S.bundle A.val.val F →
    let Y₀ := ℝ × ℂ
    let X := ℝ × Y₀
    let I := 𝓘(ℝ, X)
    let V : Set Y₀ := {y | 1 < y.1 ∧ ‖y.2‖ < 1}
    let Q : X → NativeP S :=
      fun x => (c (endTimeCylinder K e (x.2.1,G.tori.q i (x.1,x.2.2)))).val
    let R₀ : Y₀ → SmoothConnection (ASDGeometry.endKnot (K := K) e) := fun y =>
      if h : 1 < y.1 then R.connection e ⟨y.1,zero_lt_one.trans h⟩ h else S.boundary e
    let native : Y₀ → Matrix2 := fun y =>
      if hz : ‖y.2‖ ≤ 1 then (intrinsicHolonomyTuple G (R₀ y) y.2 hz i : Matrix2) else 0
    let traceRead : Y₀ → ℝ := fun y => realMatrixTraceCLM (native y)
    let raw : ℝ → Y₀ → ℝ≥0∞ := fun s y =>
      let T := mfderiv I (𝓡 4) Q (s,y)
      ENNReal.ofReal ‖F (Q (s,y)) ![T (1,0),T (0,(1,0))]‖
    ∀ y ∈ V,
      DifferentiableAt ℝ traceRead y ∧
      ContinuousAt traceRead y ∧
      HasDerivAt (fun t : ℝ => traceRead (t,y.2)) (fderiv ℝ traceRead y (1,0)) y.1 ∧
      ENNReal.ofReal ‖fderiv ℝ traceRead y (1,0)‖ ≤
        ENNReal.ofReal (16 * readoutNorm) * (∫⁻ s in Icc (0:ℝ) 1, raw s y) := by
  classical
  intro K d ν omega S hG hν
  let _ := S.completion.ambientT2
  let _ := S.completion.ambientCharts
  let _ := S.completion.ambientManifold
  intro e c hc G i A R F hRep Y₀ X I V Q R₀ native traceRead raw
  let O : Set X := Set.univ ×ˢ V
  obtain ⟨D,B,_,_,_,hFrame,_,_,hCartan,_,hTrace⟩ :=
    the_full_original_end_loop_has_one_periodic_coefficient_and_ordinary_trace_curvature_derivative
      S hG hν e c hc G i A R F hRep
  intro y hy
  let v : Y₀ := (1,0)
  let k := fun s : ℝ => matrixFormCurvature B (s,y) (1,0) (0,v)
  have hActual := hTrace y hy v
  have hDiff : DifferentiableAt ℝ traceRead y := hActual.2.2.2.1.differentiableAt
  have hOrdinary : ‖fderiv ℝ traceRead y v‖ ≤ 16 * (∫ s in (0:ℝ)..1, ‖k s‖) :=
    hActual.2.2.2.2.2
  refine ⟨hDiff,hDiff.continuousAt,ordinary_time_line traceRead y hDiff,?_⟩
  refine integrated_readout_bound (fderiv ℝ traceRead y v) k (fun s => raw s y)
    hOrdinary ?_
  intro s
  have hx : (s,y) ∈ O := ⟨Set.mem_univ _,hy⟩
  let p := Q (s,y)
  let T := mfderiv I (𝓡 4) Q (s,y)
  let mixed : ASDAdjoint.Fiber S.bundle p := F p ![T (1,0),T (0,v)]
  have hD := hFrame (s,y) hx p
  have hAct (w : S.bundle.Fiber p) :
      opMatrix (k s) (ASDReference.endCoefficient S.bundle e p w) =
        ASDReference.endCoefficient S.bundle e p
          (ASDAdjoint.AdjointFiber.toEnd _ mixed w) :=
    hCartan (s,y) hx (1,0) (0,v) w
  exact fixed_end_matrix_read S e p (D p p) hD.1 hD.2 mixed (k s) hAct

private theorem checkedExpected :
  ∀ {K : Representative} {d : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
      (S : ASDSetup.Raw.{u} d ν omega), S.GeometryConditions → (ν : ℝ) ≠ 0 →
    letI := S.completion.ambientT2
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    ∀ (e : Bool) (c : NativeEndCylinder K e ≃ₜ ↥(nativeEndRegion S.completion e)),
      ActualUncutEndRead S e c →
    ∀ (G : IntrinsicGenerator (ASDGeometry.endKnot (K := K) e)) (i : Fin G.arity)
      (A : ASDConfiguration.SmoothSU2Connection S.bundle)
      (R : EndRestrictionOutput S A.val.val) (F : ASDClosedGraph.TwoForm S.bundle),
      ASDClosedGraph.CurvatureRepresents S.bundle A.val.val F →
    let Y₀ := ℝ × ℂ
    let X := ℝ × Y₀
    let I := 𝓘(ℝ, X)
    let V : Set Y₀ := {y | 1 < y.1 ∧ ‖y.2‖ < 1}
    let Q : X → NativeP S :=
      fun x => (c (endTimeCylinder K e (x.2.1,G.tori.q i (x.1,x.2.2)))).val
    let R₀ : Y₀ → SmoothConnection (ASDGeometry.endKnot (K := K) e) := fun y =>
      if h : 1 < y.1 then R.connection e ⟨y.1,zero_lt_one.trans h⟩ h else S.boundary e
    let native : Y₀ → Matrix2 := fun y =>
      if hz : ‖y.2‖ ≤ 1 then (intrinsicHolonomyTuple G (R₀ y) y.2 hz i : Matrix2) else 0
    let traceRead : Y₀ → ℝ := fun y => realMatrixTraceCLM (native y)
    let raw : ℝ → Y₀ → ℝ≥0∞ := fun s y =>
      let T := mfderiv I (𝓡 4) Q (s,y)
      ENNReal.ofReal ‖F (Q (s,y)) ![T (1,0),T (0,(1,0))]‖
    ∀ y ∈ V,
      DifferentiableAt ℝ traceRead y ∧
      ContinuousAt traceRead y ∧
      HasDerivAt (fun t : ℝ => traceRead (t,y.2)) (fderiv ℝ traceRead y (1,0)) y.1 ∧
      ENNReal.ofReal ‖fderiv ℝ traceRead y (1,0)‖ ≤
        ENNReal.ofReal (16 * readoutNorm) * (∫⁻ s in Icc (0:ℝ) 1, raw s y) := the_ordinary_end_trace_derivative_is_controlled_by_the_raw_slab_curvature.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTheOrdinaryEndTraceDerivativeIsControlledByTheRawSlabCurvature
