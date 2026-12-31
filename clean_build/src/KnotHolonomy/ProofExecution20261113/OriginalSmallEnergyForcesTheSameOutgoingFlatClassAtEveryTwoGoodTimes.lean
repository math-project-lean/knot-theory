import KnotHolonomy.ProofExecution20261113.OriginalOneOutgoingDiskSeparatesBothActualFlatGaugeOrbits
import KnotHolonomy.ProofExecution20261113.OriginalTheTimeTraceGapCostsOnlyTheSquareRootOfNativeEnergy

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

open Set Filter Function Manifold Bundle MeasureTheory
open scoped Topology Manifold ContDiff Matrix Matrix.Norms.Elementwise ENNReal NNReal
open KnotHolonomy.Dots.Interface KnotHolonomy.Family
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development.BoundaryTransport
open KnotHolonomy.Dots.Development.FlatCorrespondence
open KnotHolonomy.Dots.Development.HolonomyPerturbation
open KnotHolonomy.Dots.Development.ManifoldConnections
open KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Dots.Development.ReferenceConnection
open KnotHolonomy.FullContracts20261013.FloerPerturbations
open KnotHolonomy.FullContracts20261013.FloerConstruction.SmoothFlat
open KnotHolonomy.ProofContracts20261013.ModuliSmoothComplement (Gauge act)
open KnotHolonomy.ProofExecution20261021.SourceOriginalCollarGaugeNormalization
open KnotHolonomy.ProofExecution20261021.SourceOriginalRepresentationComparison
open KnotHolonomy.ProofExecution20261113
open OriginalFullPerturbedBodyHasItsActualEnergyControl

attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology

open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.ASDSectors
open KnotHolonomy.FullContracts20261013.CovariantSobolev
open KnotHolonomy.FullContracts20261013.CobordismPerturbations (EndRestrictionOutput)
open OriginalASDLinearizationToNativeFredholm
open OriginalThreeNativeWeakCurvaturesReadOneActualFiniteEndStrip
open OriginalThreeNativeWeakCurvaturesSplitOverTheirActualUncutEnds
open OriginalUnweightedCoreCurvaturesConvergeOnTheirActualSignedEndPieces
open OriginalTheTimeTraceGapCostsOnlyTheSquareRootOfNativeEnergy
open OriginalOneOutgoingDiskSeparatesBothActualFlatGaugeOrbits

attribute [local instance] LieRing.ofAssociativeRing

namespace KnotHolonomy.ProofExecution20261113.OriginalSmallEnergyForcesTheSameOutgoingFlatClassAtEveryTwoGoodTimes

universe u

/-- The integrated time derivative is estimated on a strip of width at
most two. No positive lower bound for its width is needed. -/
private theorem width_bound
    (l u v C energy I : ℝ) (hw : u ≤ l + 2) (hv : 0 ≤ v) (hC : 0 ≤ C)
    (hi : I ≤ Real.sqrt ((u-l) * v) * Real.sqrt (C * energy)) :
    I ≤ (Real.sqrt (2 * v) * Real.sqrt C) * Real.sqrt energy := by
  have hlen : u - l ≤ 2 := by linarith
  have hroot : Real.sqrt ((u-l) * v) ≤ Real.sqrt (2 * v) :=
    Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right hlen hv)
  calc
    _ ≤ Real.sqrt ((u-l) * v) * Real.sqrt (C * energy) := hi
    _ ≤ Real.sqrt (2 * v) * Real.sqrt (C * energy) :=
      mul_le_mul_of_nonneg_right hroot (Real.sqrt_nonneg _)
    _ = _ := by rw [Real.sqrt_mul hC, mul_assoc]

/-- A strictly positive denominator follows from the spatial term even
when the temporal curvature coefficient vanishes. -/
private theorem coefficient_positive
    (v b C L : ℝ) (hv : 0 < v) (hb : 0 < b) (hL : 0 < L) :
    0 < 32 * b * Real.sqrt v * L + Real.sqrt (2 * v) * Real.sqrt C := by
  have hspatial : 0 < 32 * b * Real.sqrt v * L :=
    mul_pos (mul_pos (mul_pos (by norm_num) hb) (Real.sqrt_pos.mpr hv)) hL
  exact add_pos_of_pos_of_nonneg hspatial (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))

/-- Combine two physical row errors with the time integral of the same
trace. The two real numbers r and s will be the actual L² norms. -/
private theorem combined_error
    (v b C L energy r s I : ℝ) (hb : 0 < b)
    (hI : I ≤ (Real.sqrt (2 * v) * Real.sqrt C) * Real.sqrt energy)
    (hr : r ≤ L * Real.sqrt energy) (hs : s ≤ L * Real.sqrt energy) :
    16 * b * Real.sqrt v * (r + s) + I ≤
      (32 * b * Real.sqrt v * L + Real.sqrt (2 * v) * Real.sqrt C) *
        Real.sqrt energy := by
  have hcoef : 0 ≤ 16 * b * Real.sqrt v :=
    mul_nonneg (mul_nonneg (by norm_num) hb.le) (Real.sqrt_nonneg v)
  calc
    _ ≤ 16 * b * Real.sqrt v * (L * Real.sqrt energy + L * Real.sqrt energy) +
        (Real.sqrt (2 * v) * Real.sqrt C) * Real.sqrt energy :=
      add_le_add (mul_le_mul_of_nonneg_left (add_le_add hr hs) hcoef) hI
    _ = _ := by ring

private theorem positive_gap_costs_energy
    (q D energy : ℝ) (hq : 0 < q) (hD : 0 < D) (he : 0 ≤ energy)
    (h : q ≤ D * Real.sqrt energy) :
    (q / D)^2 ≤ energy := by
  have hdiv : q / D ≤ Real.sqrt energy := by
    apply (div_le_iff₀ hD).2
    rw [mul_comm]
    exact h
  calc
    _ ≤ (Real.sqrt energy)^2 :=
      pow_le_pow_left₀ (div_pos hq hD).le hdiv 2
    _ = energy := Real.sq_sqrt he

/-- Choose the threshold before choosing the prototype, window, energy,
times or comparison gauges. The estimate also covers zero energy. -/
private theorem uniform_threshold
    (v b Δ C L : ℝ) (hv : 0 < v) (hb : 0 < b) (hd : 0 < Δ)
    (hC : 0 ≤ C) (hL : 0 < L) :
    ∃ ε : ℝ, 0 < ε ∧
    ∀ (l u energy r s I : ℝ), u ≤ l + 2 → 0 ≤ energy → energy < ε →
      I ≤ Real.sqrt ((u-l) * v) * Real.sqrt (C * energy) →
      r ≤ L * Real.sqrt energy → s ≤ L * Real.sqrt energy →
      ¬ Δ * v ≤ 16 * b * Real.sqrt v * (r + s) + I := by
  let D := 32 * b * Real.sqrt v * L + Real.sqrt (2 * v) * Real.sqrt C
  have hD : 0 < D := coefficient_positive v b C L hv hb hL
  have hq := mul_pos hd hv
  refine ⟨(Δ * v / D)^2, pow_pos (div_pos hq hD) 2, ?_⟩
  intro l u energy r s I hw he hsmall hi hr hs hsep
  have hI := width_bound l u v C energy I hw hv.le hC hi
  have hbound : Δ * v ≤ D * Real.sqrt energy :=
    hsep.trans (combined_error v b C L energy r s I hb hI hr hs)
  exact hsmall.not_ge (positive_gap_costs_energy (Δ * v) D energy hq hD he hbound)

/-- The auxiliary trace is extended off the actual end and off the unit
disk. At the selected point both guards take their original branches. -/
private theorem actual_slot_at_time
    {K : Representative} (G : IntrinsicGenerator K) (i : Fin G.arity)
    (Aout : ∀ t : ℝ, 1 < t → SmoothConnection K) (B : SmoothConnection K)
    (t : ℝ) (ht : 1 < t) (z : ℂ) (hz : ‖z‖ ≤ 1) :
    let R₀ : ℝ × ℂ → SmoothConnection K := fun y =>
      if h : 1 < y.1 then Aout y.1 h else B
    let native : ℝ × ℂ → Matrix2 := fun y =>
      if h : ‖y.2‖ ≤ 1 then (intrinsicHolonomyTuple G (R₀ y) y.2 h i : Matrix2) else 0
    realMatrixTraceCLM (native (t,z)) =
      (Matrix.trace (intrinsicHolonomyTuple G (Aout t ht) z hz i : Matrix2)).re := by
  intro R₀ native
  change realMatrixTraceCLM
    (if h : ‖z‖ ≤ 1 then (intrinsicHolonomyTuple G
      (if h' : 1 < t then Aout t h' else B) z h i : Matrix2) else 0) = _
  rw [dite_eq_left hz, dite_eq_left ht, realMatrixTraceCLM_apply]

private theorem half_disk_inside :
    ∀ᵐ z ∂volume.restrict (Metric.closedBall (0 : ℂ) (1/2)), ‖z‖ ≤ 1 := by
  have hmem : ∀ᵐ z ∂volume.restrict (Metric.closedBall (0 : ℂ) (1/2)),
      z ∈ Metric.closedBall (0 : ℂ) (1/2) :=
    ae_restrict_mem measurableSet_closedBall
  filter_upwards [hmem] with z hz
  have hhalf : ‖z‖ ≤ 1/2 := by
    simpa only [Metric.mem_closedBall, dist_zero_right] using hz
  exact hhalf.trans (by norm_num)

/-- Take the two actual times on the common full-measure set of good
lines. Neither line regularity nor measurability of the endpoint trace
is added as a hypothesis of the final result. -/
private theorem actual_time_pair
    {K : Representative} (G : IntrinsicGenerator K) (i : Fin G.arity)
    (Aout : ∀ t : ℝ, 1 < t → SmoothConnection K) (B : SmoothConnection K)
    (l u t₁ t₂ : ℝ) (ht₁ : t₁ ∈ Icc l u) (ht₂ : t₂ ∈ Icc l u)
    (h₁ : 1 < t₁) (h₂ : 1 < t₂) (H : ℂ → ℝ) :
    let E := Metric.closedBall (0 : ℂ) (1/2)
    let R₀ : ℝ × ℂ → SmoothConnection K := fun y =>
      if h : 1 < y.1 then Aout y.1 h else B
    let native : ℝ × ℂ → Matrix2 := fun y =>
      if h : ‖y.2‖ ≤ 1 then (intrinsicHolonomyTuple G (R₀ y) y.2 h i : Matrix2) else 0
    let traceRead : ℝ × ℂ → ℝ := fun y => realMatrixTraceCLM (native y)
    (∀ᵐ z ∂volume.restrict E, ∀ t ∈ Icc l u, ∀ s ∈ Icc l u,
      |traceRead (t,z) - traceRead (s,z)| ≤ H z) →
    ∀ᵐ z ∂volume.restrict E, ∃ hz : ‖z‖ ≤ 1,
      |(Matrix.trace (intrinsicHolonomyTuple G (Aout t₁ h₁) z hz i : Matrix2)).re -
       (Matrix.trace (intrinsicHolonomyTuple G (Aout t₂ h₂) z hz i : Matrix2)).re| ≤ H z := by
  intro E R₀ native traceRead hread
  filter_upwards [hread, half_disk_inside] with z hz hd
  refine ⟨hd, ?_⟩
  have he₁ : traceRead (t₁,z) =
      (Matrix.trace (intrinsicHolonomyTuple G (Aout t₁ h₁) z hd i : Matrix2)).re :=
    actual_slot_at_time G i Aout B t₁ h₁ z hd
  have he₂ : traceRead (t₂,z) =
      (Matrix.trace (intrinsicHolonomyTuple G (Aout t₂ h₂) z hd i : Matrix2)).re :=
    actual_slot_at_time G i Aout B t₂ h₂ z hd
  rw [← he₁, ← he₂]
  exact hz t₁ ht₁ t₂ ht₂

/-- A single cylinder and a single energy threshold work for all smooth
prototypes and both times. The two flat approximations may be presented
in independent gauges. -/
theorem small_energy_forces_the_same_outgoing_flat_class_at_every_two_good_times :
  ∀ (m : ℕ) (hm : 2 ≤ m) (x : ParameterInterval m), x ∈ spectralParameters m →
  ∀ (ν ell : ℕ), 0 < (ν : ℝ) → (ν : ℝ) * x.val = (ell : ℝ) →
  let K := OrientedDoubleTwistEmbedding.actualRepresentative m
  ∀ R F₀ : FlatConnection K,
    R.val.val = (referenceB m hm x.val).form →
    F₀.val.val = (residueB m hm (oldResidue m x)).form →
    ∀ {d : ImmersedDisk K} (S : ASDSetup.Raw.{u} d ν x.val), S.GeometryConditions →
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
      ∀ L : ℝ, 0 < L → ∃ ε : ℝ, 0 < ε ∧
      ∀ (a : ActualCore S) (A : ASDConfiguration.SmoothSU2Connection S.bundle)
        (F : ASDClosedGraph.TwoForm S.bundle),
        sameNativeSmoothPrototype S a A F →
      ∀ (R₁ : EndRestrictionOutput S (CobordismPerturbations.coreConnection S a)),
      let Aout : ∀ t : ℝ, 1 < t → SmoothConnection K := fun t ht =>
        R₁.connection true ⟨t, zero_lt_one.trans ht⟩ ht
      ∀ (l u : ℝ) (hl : 2 ≤ l), l ≤ u → u ≤ l + 2 →
        let W : Set P := (fun y : NativeEndCylinder K true => (c true y).val) ''
          {y | y.2.val ∈ Icc l u}
        ∀ energy : ℝ, 0 ≤ energy → energy < ε →
          (∫⁻ q in W, (ENNReal.ofReal ‖readOriginalFullCurvature S F q‖) ^ (2 : ℕ)
            ∂S.measure) ≤ ENNReal.ofReal energy →
        ∀ (t₁ : ℝ) (ht₁ : t₁ ∈ Icc l u) (t₂ : ℝ) (ht₂ : t₂ ∈ Icc l u),
        let h₁ : 1 < t₁ := lt_of_lt_of_le (by norm_num : (1 : ℝ) < 2) (hl.trans ht₁.1)
        let h₂ : 1 < t₂ := lt_of_lt_of_le (by norm_num : (1 : ℝ) < 2) (hl.trans ht₂.1)
        let A₁ := Aout t₁ h₁
        let A₂ := Aout t₂ h₂
        ∀ (J₁ J₂ A₀₁ A₀₂ : FlatConnection K) (g₁ g₂ : Gauge K),
          (J₁ = R ∨ J₁ = F₀) → (J₂ = R ∨ J₂ = F₀) →
          act g₁ J₁.val = A₀₁.val → act g₂ J₂.val = A₀₂.val →
        ∀ a₁ a₂ : Lp Triples 2 (patchedConeMeasure K (ν : ℝ)),
          (∀ᵐ y ∂patchedConeMeasure K (ν : ℝ),
            a₁ y = formRows ν A₁ y - formRows ν A₀₁.val y) →
          (∀ᵐ y ∂patchedConeMeasure K (ν : ℝ),
            a₂ y = formRows ν A₂ y - formRows ν A₀₂.val y) →
          ‖a₁‖ ≤ L * Real.sqrt energy → ‖a₂‖ ≤ L * Real.sqrt energy →
          J₁ = J₂ := by
  classical
  intro m hm x hx ν ell hν hell K R F₀ hR hF d S hG P
  let _ := S.completion.ambientT2
  let _ := S.completion.ambientCharts
  let _ := S.completion.ambientManifold
  let _ := S.adjoint.fiberBundle
  let _ := S.adjoint.vectorBundle
  let _ := S.adjoint.smoothBundle
  let _ : MeasurableSpace P := borel P
  let E := Metric.closedBall (0 : ℂ) (1/2)
  obtain ⟨hv, G, i, b, Δ, hb, hΔ, _, _, hcompare⟩ :=
    one_outgoing_disk_separates_both_actual_flat_gauge_orbits
      m hm x hx ν ell hν hell R F₀ hR hF
  obtain ⟨c, hc, htime⟩ :=
    the_time_trace_gap_costs_only_the_square_root_of_native_energy S hG hν.ne'
  obtain ⟨C, hC, hslot⟩ := htime true G i
  refine ⟨c, hc, ?_⟩
  intro L hL
  obtain ⟨ε, hε, hsmall⟩ :=
    uniform_threshold (volume.real E) b Δ C L hv hb hΔ hC hL
  refine ⟨ε, hε, ?_⟩
  intro a A F hProto R₁ Aout l u hl hlu hw W energy he hlt hmass
  let R₀ : ℝ × ℂ → SmoothConnection K := fun y =>
    if h : 1 < y.1 then Aout y.1 h else S.boundary true
  let native : ℝ × ℂ → Matrix2 := fun y =>
    if hz : ‖y.2‖ ≤ 1 then (intrinsicHolonomyTuple G (R₀ y) y.2 hz i : Matrix2) else 0
  let traceRead : ℝ × ℂ → ℝ := fun y => realMatrixTraceCLM (native y)
  let D : ℝ × ℂ → ℝ := fun y => ‖fderiv ℝ traceRead y (1,0)‖
  let H : ℂ → ℝ := fun z => ∫ t in Icc l u, D (t,z)
  have hwindow :
      IntegrableOn H E volume ∧
      (∀ z, 0 ≤ H z) ∧
      (∀ᵐ z ∂volume.restrict E, ∀ t₁ ∈ Icc l u, ∀ t₂ ∈ Icc l u,
        |traceRead (t₁,z) - traceRead (t₂,z)| ≤ H z) ∧
      (∫ z in E, H z) ≤ Real.sqrt ((u-l) * volume.real E) * Real.sqrt (C * energy) :=
    hslot a A F hProto R₁ l u hl hlu energy he hmass
  obtain ⟨hint, _, hpoint, hcost⟩ := hwindow
  intro t₁ ht₁ t₂ ht₂ h₁ h₂ A₁ A₂
  have hmove := actual_time_pair G i Aout (S.boundary true) l u t₁ t₂
    ht₁ ht₂ h₁ h₂ H hpoint
  intro J₁ J₂ A₀₁ A₀₂ g₁ g₂ hJ₁ hJ₂ hg₁ hg₂ a₁ a₂ ha₁ ha₂ hr hs
  by_contra hne
  have hsep := hcompare A₁ A₂ J₁ J₂ A₀₁ A₀₂ g₁ g₂ hJ₁ hJ₂ hg₁ hg₂
    a₁ a₂ ha₁ ha₂ H hint hmove hne
  exact hsmall l u energy ‖a₁‖ ‖a₂‖ (∫ z in E, H z) hw he hlt hcost hr hs hsep

private theorem checkedExpected :
  ∀ (m : ℕ) (hm : 2 ≤ m) (x : ParameterInterval m), x ∈ spectralParameters m →
  ∀ (ν ell : ℕ), 0 < (ν : ℝ) → (ν : ℝ) * x.val = (ell : ℝ) →
  let K := OrientedDoubleTwistEmbedding.actualRepresentative m
  ∀ R F₀ : FlatConnection K,
    R.val.val = (referenceB m hm x.val).form →
    F₀.val.val = (residueB m hm (oldResidue m x)).form →
    ∀ {d : ImmersedDisk K} (S : ASDSetup.Raw.{u} d ν x.val), S.GeometryConditions →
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
      ∀ L : ℝ, 0 < L → ∃ ε : ℝ, 0 < ε ∧
      ∀ (a : ActualCore S) (A : ASDConfiguration.SmoothSU2Connection S.bundle)
        (F : ASDClosedGraph.TwoForm S.bundle),
        sameNativeSmoothPrototype S a A F →
      ∀ (R₁ : EndRestrictionOutput S (CobordismPerturbations.coreConnection S a)),
      let Aout : ∀ t : ℝ, 1 < t → SmoothConnection K := fun t ht =>
        R₁.connection true ⟨t, zero_lt_one.trans ht⟩ ht
      ∀ (l u : ℝ) (hl : 2 ≤ l), l ≤ u → u ≤ l + 2 →
        let W : Set P := (fun y : NativeEndCylinder K true => (c true y).val) ''
          {y | y.2.val ∈ Icc l u}
        ∀ energy : ℝ, 0 ≤ energy → energy < ε →
          (∫⁻ q in W, (ENNReal.ofReal ‖readOriginalFullCurvature S F q‖) ^ (2 : ℕ)
            ∂S.measure) ≤ ENNReal.ofReal energy →
        ∀ (t₁ : ℝ) (ht₁ : t₁ ∈ Icc l u) (t₂ : ℝ) (ht₂ : t₂ ∈ Icc l u),
        let h₁ : 1 < t₁ := lt_of_lt_of_le (by norm_num : (1 : ℝ) < 2) (hl.trans ht₁.1)
        let h₂ : 1 < t₂ := lt_of_lt_of_le (by norm_num : (1 : ℝ) < 2) (hl.trans ht₂.1)
        let A₁ := Aout t₁ h₁
        let A₂ := Aout t₂ h₂
        ∀ (J₁ J₂ A₀₁ A₀₂ : FlatConnection K) (g₁ g₂ : Gauge K),
          (J₁ = R ∨ J₁ = F₀) → (J₂ = R ∨ J₂ = F₀) →
          act g₁ J₁.val = A₀₁.val → act g₂ J₂.val = A₀₂.val →
        ∀ a₁ a₂ : Lp Triples 2 (patchedConeMeasure K (ν : ℝ)),
          (∀ᵐ y ∂patchedConeMeasure K (ν : ℝ),
            a₁ y = formRows ν A₁ y - formRows ν A₀₁.val y) →
          (∀ᵐ y ∂patchedConeMeasure K (ν : ℝ),
            a₂ y = formRows ν A₂ y - formRows ν A₀₂.val y) →
          ‖a₁‖ ≤ L * Real.sqrt energy → ‖a₂‖ ≤ L * Real.sqrt energy →
          J₁ = J₂ := small_energy_forces_the_same_outgoing_flat_class_at_every_two_good_times.{u}

end KnotHolonomy.ProofExecution20261113.OriginalSmallEnergyForcesTheSameOutgoingFlatClassAtEveryTwoGoodTimes
