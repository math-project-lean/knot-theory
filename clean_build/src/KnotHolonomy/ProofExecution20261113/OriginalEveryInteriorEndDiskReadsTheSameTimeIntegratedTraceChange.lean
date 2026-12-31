import KnotHolonomy.ProofExecution20261113.OriginalTheSameOrdinaryEndTraceHasOneEnergyConstantOnEveryFarSlab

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

open OriginalTheSameOrdinaryEndTraceHasOneEnergyConstantOnEveryFarSlab

namespace KnotHolonomy.ProofExecution20261113.OriginalEveryInteriorEndDiskReadsTheSameTimeIntegratedTraceChange

universe u

/-- Restrict only the spatial factor. The energy on the right still refers
to the entire native slab. No derivative at the unit circle is required. -/
private theorem restrict_square_to_disk
    (D : ℝ × ℂ → ℝ) (hm : Measurable D)
    (l u : ℝ) (E : Set ℂ) (hE : E ⊆ Metric.closedBall (0 : ℂ) 1)
    (C e₀ : ℝ) (hC : 0 ≤ C) (mass : ℝ≥0∞) (hMass : mass ≤ ENNReal.ofReal e₀)
    (hPrior :
      (∫⁻ t in Icc l u, ∫⁻ z in Metric.closedBall (0 : ℂ) 1,
        (ENNReal.ofReal (D (t,z))) ^ (2 : ℕ)) ≤ ENNReal.ofReal C * mass) :
    (∫⁻ y, (ENNReal.ofReal (D y)) ^ (2 : ℕ)
        ∂(volume.restrict (Icc l u)).prod (volume.restrict E)) ≤
      ENNReal.ofReal (C * e₀) := by
  let q := fun y => (ENNReal.ofReal (D y)) ^ (2 : ℕ)
  have hq : Measurable q := hm.ennreal_ofReal.pow_const (2 : ℕ)
  have hInner (t : ℝ) :
      (∫⁻ z in E, q (t,z)) ≤ ∫⁻ z in Metric.closedBall (0 : ℂ) 1, q (t,z) :=
    lintegral_mono' (Measure.restrict_mono_set volume hE) le_rfl
  calc
    _ = ∫⁻ t in Icc l u, ∫⁻ z in E, q (t,z) :=
      lintegral_prod q hq.aemeasurable
    _ ≤ ∫⁻ t in Icc l u, ∫⁻ z in Metric.closedBall (0 : ℂ) 1, q (t,z) :=
      lintegral_mono hInner
    _ ≤ ENNReal.ofReal C * mass := hPrior
    _ ≤ ENNReal.ofReal C * ENNReal.ofReal e₀ :=
      mul_le_mul_of_nonneg_left hMass (by positivity)
    _ = ENNReal.ofReal (C * e₀) := (ENNReal.ofReal_mul hC).symm

/-- Finiteness of the nonnegative square integral yields the actual
Bochner square integrability of the very same measurable function. -/
private theorem square_memLp
    (μ : Measure (ℝ × ℂ)) (D : ℝ × ℂ → ℝ)
    (hm : Measurable D) (hn : ∀ y, 0 ≤ D y)
    (B : ℝ) (hB : (∫⁻ y, (ENNReal.ofReal (D y)) ^ (2 : ℕ) ∂μ) ≤ ENNReal.ofReal B) :
    MemLp D 2 μ := by
  have hq : Measurable (fun y => D y ^ (2 : ℕ)) := hm.pow_const (2 : ℕ)
  have hq₀ : 0 ≤ᵐ[μ] (fun y => D y ^ (2 : ℕ)) :=
    Eventually.of_forall fun y => sq_nonneg (D y)
  apply (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).2
  refine ⟨hq.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal hq₀).2 ?_⟩
  calc
    _ = ∫⁻ y, (ENNReal.ofReal (D y)) ^ (2 : ℕ) ∂μ := by
      apply lintegral_congr
      intro y
      exact ENNReal.ofReal_pow (hn y) _
    _ ≤ ENNReal.ofReal B := hB
    _ < ⊤ := ENNReal.ofReal_lt_top

/-- On a single vertical line the signed derivative is integrable
because its norm is integrable. Integrate from the second time to the
first, then enlarge the unordered interval to the original window. -/
private theorem compare_two_times
    (f g : ℝ → ℝ) (l u : ℝ)
    (hg : Measurable g)
    (hd : ∀ t ∈ Icc l u, HasDerivAt f (g t) t)
    (hi : IntegrableOn (fun t => ‖g t‖) (Icc l u) volume)
    (t₁ : ℝ) (h₁ : t₁ ∈ Icc l u) (t₂ : ℝ) (h₂ : t₂ ∈ Icc l u) :
    |f t₁ - f t₂| ≤ ∫ t in Icc l u, ‖g t‖ := by
  have hsub : uIcc t₂ t₁ ⊆ Icc l u := uIcc_subset_Icc h₂ h₁
  have hsub' : uIoc t₂ t₁ ⊆ Icc l u := uIoc_subset_uIcc.trans hsub
  have hi' : IntegrableOn g (Icc l u) volume :=
    (integrable_norm_iff hg.aestronglyMeasurable).1 hi
  have hint : IntervalIntegrable g volume t₂ t₁ :=
    intervalIntegrable_iff.mpr (hi'.mono_set hsub')
  have hFTC : (∫ t in t₂..t₁, g t) = f t₁ - f t₂ :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t ht => hd t (hsub ht)) hint
  calc
    _ = ‖∫ t in t₂..t₁, g t‖ := by rw [hFTC, Real.norm_eq_abs]
    _ ≤ ∫ t in uIoc t₂ t₁, ‖g t‖ :=
      intervalIntegral.norm_integral_le_integral_norm_uIoc
    _ ≤ ∫ t in Icc l u, ‖g t‖ :=
      setIntegral_mono_set hi (Eventually.of_forall fun t => norm_nonneg (g t))
        (Eventually.of_forall fun _ ht => hsub' ht)

/-- Choose the exceptional set only once, before choosing any times.
The smaller *closed* disk remains inside the open differentiability
region even at its boundary. -/
private theorem compare_all_times_on_disk
    (f : ℝ × ℂ → ℝ) (l u : ℝ) (hl : 2 ≤ l)
    (hd : ∀ y : ℝ × ℂ, 1 < y.1 ∧ ‖y.2‖ < 1 →
      HasDerivAt (fun t : ℝ => f (t,y.2)) (fderiv ℝ f y (1,0)) y.1)
    (hLp : MemLp (fun y => ‖fderiv ℝ f y (1,0)‖) 2
      ((volume.restrict (Icc l u)).prod
        (volume.restrict (Metric.closedBall (0 : ℂ) (1/2))))) :
    ∀ᵐ z ∂volume.restrict (Metric.closedBall (0 : ℂ) (1/2)),
      IntegrableOn (fun t => ‖fderiv ℝ f (t,z) (1,0)‖) (Icc l u) volume ∧
      ∀ t₁ ∈ Icc l u, ∀ t₂ ∈ Icc l u,
        |f (t₁,z) - f (t₂,z)| ≤ ∫ t in Icc l u, ‖fderiv ℝ f (t,z) (1,0)‖ := by
  let E := Metric.closedBall (0 : ℂ) (1/2)
  let _ : IsFiniteMeasure (volume.restrict E) :=
    isFiniteMeasure_restrict.mpr measure_closedBall_lt_top.ne
  let g := fun y : ℝ × ℂ => fderiv ℝ f y (1,0)
  have hg : Measurable g := measurable_fderiv_apply_const ℝ f (1,0)
  let μ := (volume.restrict (Icc l u)).prod (volume.restrict E)
  have hI : Integrable (fun y => ‖g y‖) μ :=
    hLp.integrable (by norm_num)
  have hSlices : ∀ᵐ z ∂volume.restrict E,
      IntegrableOn (fun t => ‖g (t,z)‖) (Icc l u) volume :=
    Integrable.prod_left_ae (μ := volume.restrict (Icc l u))
      (ν := volume.restrict E) (f := fun y => ‖g y‖) hI
  have hmE : MeasurableSet E := measurableSet_closedBall
  filter_upwards [hSlices, ae_restrict_mem hmE] with z hi hz
  have hz' : ‖z‖ ≤ (1:ℝ)/2 := by
    simpa only [E, Metric.mem_closedBall, dist_zero_right] using hz
  have hz₁ : ‖z‖ < 1 := hz'.trans_lt (by norm_num)
  have hg' : Measurable (fun t : ℝ => g (t,z)) :=
    hg.comp measurable_prodMk_right
  have hline : ∀ t ∈ Icc l u, HasDerivAt (fun s : ℝ => f (s,z)) (g (t,z)) t := by
    intro t ht
    have ht₁ : 1 < t := (by norm_num : (1:ℝ) < 2).trans_le (hl.trans ht.1)
    exact hd (t,z) ⟨ht₁,hz₁⟩
  refine ⟨hi,?_⟩
  intro t₁ ht₁ t₂ ht₂
  exact compare_two_times (fun s => f (s,z)) (fun t => g (t,z))
    l u hg' hline hi t₁ ht₁ t₂ ht₂

/-- The uncut charts and the slot constant are fixed before the core,
its smooth prototype, the restriction, the time window and the budget.
A single full-measure subset of the interior disk works for every pair
of times in that window. -/
theorem every_interior_end_disk_reads_the_same_time_integrated_trace_change :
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
          let μ := (volume.restrict (Icc l u)).prod (volume.restrict E)
          Measurable D ∧
          (∫⁻ y, (ENNReal.ofReal (D y)) ^ (2 : ℕ) ∂μ) ≤ ENNReal.ofReal (C * e₀) ∧
          MemLp D 2 μ ∧
          ∀ᵐ z ∂volume.restrict E,
            IntegrableOn (fun t => D (t,z)) (Icc l u) volume ∧
            ∀ t₁ ∈ Icc l u, ∀ t₂ ∈ Icc l u,
              |traceRead (t₁,z) - traceRead (t₂,z)| ≤ ∫ t in Icc l u, D (t,z) := by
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
    the_same_ordinary_end_trace_has_one_energy_constant_on_every_far_slab S hG hν
  refine ⟨c,hc,?_⟩
  intro e G i
  obtain ⟨C,hC,hSlot⟩ := hPrior e G i
  refine ⟨C,hC,?_⟩
  intro a A F hProto R Y₀ R₀ native traceRead l u hl hlu W e₀ _he₀ hMass E D μ
  have hRead := hSlot a A F hProto R
  have hd : ∀ y : ℝ × ℂ, 1 < y.1 ∧ ‖y.2‖ < 1 →
      HasDerivAt (fun t : ℝ => traceRead (t,y.2)) (fderiv ℝ traceRead y (1,0)) y.1 :=
    fun y hy => (hRead.1 y hy).2.2
  let mass := ∫⁻ q in W,
    (ENNReal.ofReal ‖readOriginalFullCurvature S F q‖) ^ (2 : ℕ) ∂S.measure
  have hUnit :
      (∫⁻ t in Icc l u, ∫⁻ z in Metric.closedBall (0 : ℂ) 1,
        (ENNReal.ofReal (D (t,z))) ^ (2 : ℕ)) ≤ ENNReal.ofReal C * mass :=
    hRead.2 l u hl hlu
  have hE : E ⊆ Metric.closedBall (0 : ℂ) 1 :=
    Metric.closedBall_subset_closedBall (by norm_num)
  have hm : Measurable D :=
    (measurable_fderiv_apply_const ℝ traceRead (1,0)).norm
  have hSquare :
      (∫⁻ y, (ENNReal.ofReal (D y)) ^ (2 : ℕ) ∂μ) ≤ ENNReal.ofReal (C * e₀) :=
    restrict_square_to_disk D hm l u E hE C e₀ hC mass hMass hUnit
  have hD : ∀ y, 0 ≤ D y := fun y => norm_nonneg (fderiv ℝ traceRead y (1,0))
  have hLp : MemLp D 2 μ :=
    square_memLp μ D hm hD (C * e₀) hSquare
  refine ⟨hm,hSquare,hLp,?_⟩
  exact compare_all_times_on_disk traceRead l u hl hd hLp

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
          let μ := (volume.restrict (Icc l u)).prod (volume.restrict E)
          Measurable D ∧
          (∫⁻ y, (ENNReal.ofReal (D y)) ^ (2 : ℕ) ∂μ) ≤ ENNReal.ofReal (C * e₀) ∧
          MemLp D 2 μ ∧
          ∀ᵐ z ∂volume.restrict E,
            IntegrableOn (fun t => D (t,z)) (Icc l u) volume ∧
            ∀ t₁ ∈ Icc l u, ∀ t₂ ∈ Icc l u,
              |traceRead (t₁,z) - traceRead (t₂,z)| ≤ ∫ t in Icc l u, D (t,z) := every_interior_end_disk_reads_the_same_time_integrated_trace_change.{u}

end KnotHolonomy.ProofExecution20261113.OriginalEveryInteriorEndDiskReadsTheSameTimeIntegratedTraceChange
