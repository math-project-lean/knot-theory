import KnotHolonomy.ProofExecution20261113.OriginalEveryInteriorEndDiskReadsTheSameTimeIntegratedTraceChange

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

open OriginalEveryInteriorEndDiskReadsTheSameTimeIntegratedTraceChange

namespace KnotHolonomy.ProofExecution20261113.OriginalTheTimeTraceGapCostsOnlyTheSquareRootOfNativeEnergy

universe u

/-- Convert the bound on the nonnegative integral into the real
second moment. The upper bound is finite before applying toReal. -/
private theorem real_second_moment
    (μ : Measure (ℝ × ℂ)) (D : ℝ × ℂ → ℝ)
    (hm : Measurable D) (hn : ∀ y, 0 ≤ D y)
    (B : ℝ) (hB : 0 ≤ B)
    (hq : (∫⁻ y, (ENNReal.ofReal (D y)) ^ (2 : ℕ) ∂μ) ≤ ENNReal.ofReal B) :
    (∫ y, D y ^ (2 : ℕ) ∂μ) ≤ B := by
  have hsq : Measurable (fun y => D y ^ (2 : ℕ)) :=
    hm.pow_const (2 : ℕ)
  have hsq₀ : 0 ≤ᵐ[μ] (fun y => D y ^ (2 : ℕ)) :=
    Eventually.of_forall fun y => sq_nonneg (D y)
  have hConvert :
      (∫⁻ y, ENNReal.ofReal (D y ^ (2 : ℕ)) ∂μ) =
        ∫⁻ y, (ENNReal.ofReal (D y)) ^ (2 : ℕ) ∂μ := by
    apply lintegral_congr
    intro y
    exact ENNReal.ofReal_pow (hn y) 2
  calc
    _ = (∫⁻ y, ENNReal.ofReal (D y ^ (2 : ℕ)) ∂μ).toReal :=
      integral_eq_lintegral_of_nonneg_ae hsq₀ hsq.aestronglyMeasurable
    _ = (∫⁻ y, (ENNReal.ofReal (D y)) ^ (2 : ℕ) ∂μ).toReal :=
      congrArg ENNReal.toReal hConvert
    _ ≤ (ENNReal.ofReal B).toReal :=
      ENNReal.toReal_mono ENNReal.ofReal_ne_top hq
    _ = B := ENNReal.toReal_ofReal hB

/-- Use the constant function one on the product measure. The result
also covers a window with zero length, since the proof never divides
by its measure. -/
private theorem integral_against_one
    (μ : Measure (ℝ × ℂ)) [IsFiniteMeasure μ]
    (D : ℝ × ℂ → ℝ) (hn : ∀ y, 0 ≤ D y) (hLp : MemLp D 2 μ) :
    (∫ y, D y ∂μ) ≤
      Real.sqrt (μ.real univ) * Real.sqrt (∫ y, D y ^ (2 : ℕ) ∂μ) := by
  have hOne : MemLp (fun _ : ℝ × ℂ => (1:ℝ)) (ENNReal.ofReal 2) μ :=
    memLp_const 1
  have hD : MemLp D (ENNReal.ofReal 2) μ := by
    simpa only [ENNReal.ofReal_ofNat] using hLp
  have hOne₀ : 0 ≤ᵐ[μ] (fun _ : ℝ × ℂ => (1:ℝ)) :=
    Eventually.of_forall fun _ => zero_le_one
  have hD₀ : 0 ≤ᵐ[μ] D := Eventually.of_forall hn
  have hHolder := integral_mul_le_Lp_mul_Lq_of_nonneg
    Real.HolderConjugate.two_two hOne₀ hD₀ hOne hD
  have hCS :
      (∫ y, 1 * D y ∂μ) ≤
        Real.sqrt (∫ _ : ℝ × ℂ, (1:ℝ) ^ (2 : ℕ) ∂μ) *
          Real.sqrt (∫ y, D y ^ (2 : ℕ) ∂μ) := by
    simpa only [Real.rpow_two, ← Real.sqrt_eq_rpow] using hHolder
  simpa only [one_mul, one_pow, integral_const, smul_eq_mul, mul_one] using hCS

/-- Compute the mass with precisely the two restricted volumes used for
the time and disk integrals. -/
private theorem restricted_volume
    (l u : ℝ) (hlu : l ≤ u) (E : Set ℂ) :
    ((volume.restrict (Icc l u)).prod (volume.restrict E)).real univ =
      (u-l) * volume.real E := by
  rw [← univ_prod_univ, measureReal_prod_prod,
    measureReal_restrict_apply_univ, measureReal_restrict_apply_univ,
    Real.volume_real_Icc_of_le hlu]

/-- Fubini in the order needed for spatial comparison. The inner
integral is exactly the function used in the comparison on a vertical
line. The real square budget and the mass of the product come from
separate computations. -/
private theorem integrate_over_disk
    (l u : ℝ) (hlu : l ≤ u) (E : Set ℂ) (hE : volume E ≠ ⊤)
    (D : ℝ × ℂ → ℝ) (hn : ∀ y, 0 ≤ D y)
    (B : ℝ)
    (hLp : MemLp D 2 ((volume.restrict (Icc l u)).prod (volume.restrict E)))
    (hB : (∫ y, D y ^ (2 : ℕ)
      ∂(volume.restrict (Icc l u)).prod (volume.restrict E)) ≤ B) :
    let H : ℂ → ℝ := fun z => ∫ t in Icc l u, D (t,z)
    IntegrableOn H E volume ∧
    (∀ z, 0 ≤ H z) ∧
    (∫ z in E, H z) ≤ Real.sqrt ((u-l) * volume.real E) * Real.sqrt B := by
  intro H
  let τ := volume.restrict (Icc l u)
  let σ := volume.restrict E
  let _ : IsFiniteMeasure σ := isFiniteMeasure_restrict.mpr hE
  have hI : Integrable D (τ.prod σ) :=
    hLp.integrable (by norm_num)
  have hH : IntegrableOn H E volume :=
    Integrable.integral_prod_right (μ := τ) (ν := σ) hI
  have hH₀ (z : ℂ) : 0 ≤ H z :=
    integral_nonneg (fun t => hn (t,z))
  have hFubini : (∫ z in E, H z) = ∫ y, D y ∂τ.prod σ :=
    (integral_prod_symm (μ := τ) (ν := σ) D hI).symm
  have hMass : (τ.prod σ).real univ = (u-l) * volume.real E :=
    restricted_volume l u hlu E
  refine ⟨hH,hH₀,?_⟩
  calc
    _ = ∫ y, D y ∂τ.prod σ := hFubini
    _ ≤ Real.sqrt ((τ.prod σ).real univ) *
        Real.sqrt (∫ y, D y ^ (2 : ℕ) ∂τ.prod σ) :=
      integral_against_one (τ.prod σ) D hn hLp
    _ ≤ Real.sqrt ((τ.prod σ).real univ) * Real.sqrt B :=
      mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hB) (Real.sqrt_nonneg _)
    _ = Real.sqrt ((u-l) * volume.real E) * Real.sqrt B := by
      rw [hMass]

/-- One integrable function on the fixed half disk bounds every time
gap of the original trace. Its integral costs at most the square root
of the product volume times the square root of the slot energy budget.
The chart and constant precede all choices of core, restriction, window
and upper bound. -/
theorem the_time_trace_gap_costs_only_the_square_root_of_native_energy :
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
        let R₀ : Y₀ → SmoothConnection (ASDGeometry.endKnot (K := K) e) := fun y =>
          if h : 1 < y.1 then R.connection e ⟨y.1,zero_lt_one.trans h⟩ h else S.boundary e
        let native : Y₀ → Matrix2 := fun y =>
          if hz : ‖y.2‖ ≤ 1 then (intrinsicHolonomyTuple G (R₀ y) y.2 hz i : Matrix2) else 0
        let traceRead : Y₀ → ℝ := fun y => realMatrixTraceCLM (native y)
        ∀ (l u : ℝ), 2 ≤ l → l ≤ u →
          let W : Set P := (fun x : NativeEndCylinder K e => (c e x).val) ''
            {x | x.2.val ∈ Icc l u}
          ∀ e₀ : ℝ, 0 ≤ e₀ →
            (∫⁻ q in W, (ENNReal.ofReal ‖readOriginalFullCurvature S F q‖) ^ (2 : ℕ)
              ∂S.measure) ≤ ENNReal.ofReal e₀ →
          let E := Metric.closedBall (0 : ℂ) (1/2)
          let D : Y₀ → ℝ := fun y => ‖fderiv ℝ traceRead y (1,0)‖
          let H : ℂ → ℝ := fun z => ∫ t in Icc l u, D (t,z)
          IntegrableOn H E volume ∧
          (∀ z, 0 ≤ H z) ∧
          (∀ᵐ z ∂volume.restrict E, ∀ t₁ ∈ Icc l u, ∀ t₂ ∈ Icc l u,
            |traceRead (t₁,z) - traceRead (t₂,z)| ≤ H z) ∧
          (∫ z in E, H z) ≤ Real.sqrt ((u-l) * volume.real E) * Real.sqrt (C * e₀) := by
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
    every_interior_end_disk_reads_the_same_time_integrated_trace_change S hG hν
  refine ⟨c,hc,?_⟩
  intro e G i
  obtain ⟨C,hC,hSlot⟩ := hPrior e G i
  refine ⟨C,hC,?_⟩
  intro a A F hProto R Y₀ R₀ native traceRead l u hl hlu W e₀ he₀ hMass E D H
  let μ := (volume.restrict (Icc l u)).prod (volume.restrict E)
  have hWindow :
      Measurable D ∧
      (∫⁻ y, (ENNReal.ofReal (D y)) ^ (2 : ℕ) ∂μ) ≤ ENNReal.ofReal (C * e₀) ∧
      MemLp D 2 μ ∧
      ∀ᵐ z ∂volume.restrict E,
        IntegrableOn (fun t => D (t,z)) (Icc l u) volume ∧
        ∀ t₁ ∈ Icc l u, ∀ t₂ ∈ Icc l u,
          |traceRead (t₁,z) - traceRead (t₂,z)| ≤ H z :=
    hSlot a A F hProto R l u hl hlu e₀ he₀ hMass
  obtain ⟨hm,hSquare,hLp,hLines⟩ := hWindow
  have hn : ∀ y, 0 ≤ D y := fun y => norm_nonneg (fderiv ℝ traceRead y (1,0))
  have hB : (∫ y, D y ^ (2 : ℕ) ∂μ) ≤ C * e₀ :=
    real_second_moment μ D hm hn (C * e₀) (mul_nonneg hC he₀) hSquare
  have hE : volume E ≠ ⊤ := measure_closedBall_lt_top.ne
  obtain ⟨hH,hH₀,hBound⟩ :=
    integrate_over_disk l u hlu E hE D hn (C * e₀) hLp hB
  refine ⟨hH,hH₀,?_,hBound⟩
  filter_upwards [hLines] with z hz
  exact hz.2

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
        let R₀ : Y₀ → SmoothConnection (ASDGeometry.endKnot (K := K) e) := fun y =>
          if h : 1 < y.1 then R.connection e ⟨y.1,zero_lt_one.trans h⟩ h else S.boundary e
        let native : Y₀ → Matrix2 := fun y =>
          if hz : ‖y.2‖ ≤ 1 then (intrinsicHolonomyTuple G (R₀ y) y.2 hz i : Matrix2) else 0
        let traceRead : Y₀ → ℝ := fun y => realMatrixTraceCLM (native y)
        ∀ (l u : ℝ), 2 ≤ l → l ≤ u →
          let W : Set P := (fun x : NativeEndCylinder K e => (c e x).val) ''
            {x | x.2.val ∈ Icc l u}
          ∀ e₀ : ℝ, 0 ≤ e₀ →
            (∫⁻ q in W, (ENNReal.ofReal ‖readOriginalFullCurvature S F q‖) ^ (2 : ℕ)
              ∂S.measure) ≤ ENNReal.ofReal e₀ →
          let E := Metric.closedBall (0 : ℂ) (1/2)
          let D : Y₀ → ℝ := fun y => ‖fderiv ℝ traceRead y (1,0)‖
          let H : ℂ → ℝ := fun z => ∫ t in Icc l u, D (t,z)
          IntegrableOn H E volume ∧
          (∀ z, 0 ≤ H z) ∧
          (∀ᵐ z ∂volume.restrict E, ∀ t₁ ∈ Icc l u, ∀ t₂ ∈ Icc l u,
            |traceRead (t₁,z) - traceRead (t₂,z)| ≤ H z) ∧
          (∫ z in E, H z) ≤ Real.sqrt ((u-l) * volume.real E) * Real.sqrt (C * e₀) := the_time_trace_gap_costs_only_the_square_root_of_native_energy.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTheTimeTraceGapCostsOnlyTheSquareRootOfNativeEnergy
