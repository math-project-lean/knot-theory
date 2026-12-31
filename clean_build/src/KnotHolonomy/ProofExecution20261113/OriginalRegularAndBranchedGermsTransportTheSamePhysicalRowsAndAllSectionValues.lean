import KnotHolonomy.ProofExecution20261113.OriginalAffineLiftPairsKeepTheirActualValueAndGaugeLawAtEveryScale
import KnotHolonomy.ProofExecution20261113.OriginalTwoOrdinaryWindowsReadTheirActualPhysicalSequenceInOneFrame
import KnotHolonomy.ProofExecution20261113.OriginalMixedPhysicalBranchesHaveTheActualSignedAffineLawForEverySample
import KnotHolonomy.ProofExecution20261113.OriginalTwoCenteredChartsHaveTheSameActualAffineShiftForTheWholeSequence

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Set Filter Function MeasureTheory Manifold Bundle Module
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors
open KnotHolonomy.Dots.Development.ImmersedCobordism
open scoped _root_.Topology ContDiff Manifold BigOperators Bundle ENNReal NNReal InnerProductSpace
open KnotHolonomy.ProofExecution20261113
open OriginalUnitBallDilationPreservesItsActualFormFiberNorms (V)
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (bracket matrixRead)
open KnotHolonomy.Analysis.SU2AngularConnection (Matrix2)
open OriginalASDDataToCoulombQuotient OriginalASDLinearizationToNativeFredholm
open OriginalAffineLiftPairsKeepTheirActualValueAndGaugeLawAtEveryScale
open scoped Matrix Matrix.Norms.Elementwise Classical
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 21000
set_option maxHeartbeats 37000000
set_option synthInstance.maxHeartbeats 1500000
open OriginalTwoOrdinaryWindowsReadTheirActualPhysicalSequenceInOneFrame
open OriginalMixedPhysicalBranchesHaveTheActualSignedAffineLawForEverySample
open OriginalTwoCenteredChartsHaveTheSameActualAffineShiftForTheWholeSequence
def KnotHolonomy.ProofExecution20261113.OriginalRegularAndBranchedGermsTransportTheSamePhysicalRowsAndAllSectionValues.SameOriginalChartRows.{u}
    {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega)
    (x : ℕ → S.Configuration) (i : ASDGeometry.Complement S.completion ⊕ Completion.Surface disk)
    (R : ℝ) (A : ℕ → Fin 4 → Model 4 → V) : Prop :=
    let G := S.completion
    letI := G.ambientT2
    letI := G.ambientCharts
    letI := G.ambientManifold
    let E := S.bundle
    let J := S.adjoint
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    let P := ASDGeometry.Complement G
    letI : MeasurableSpace P := borel _
    let I := P ⊕ Completion.Surface disk
    let C := fun s => S.atlas.charts s
    let χ := fun a : P => extChartAt (𝓡 4) a
    let T := fun a : P => trivializationAt V (ASDAdjoint.Fiber E) a
    let ctr := fun i : I => Sum.elim (fun a : P => χ a a)
      (fun s => (C s).chart.chart.symm (Completion.surfaceMap disk s)) i
    let e := S4StereographicMetric.basis
    let b := ASDDomains.coefficientBasis
    let U := fun a : P => (χ a).target ∩ ((χ a).symm ⁻¹' (T a).baseSet)
    let c := ctr i
    let phys := fun n H => ASDDomains.PhysicalRealization E J S.atlas S.metricData.metric
      S.measure S.reference.val.val S.nativeAdjoint 1 (S.order - 1) (fun _ => 1) (x n) H
    0 < R ∧ Sum.elim
      (fun a : P =>
        Metric.closedBall c R ⊆ U a ∧
        ∃ (r : Fin 4 → Model 4 → V) (h : ℕ → ASDAdjoint.CovariantTensor E 1),
          (∀ n, phys n (h n)) ∧
          (∀ j, ContDiffOn ℝ ∞ (r j) (U a)) ∧
          (∀ z ∈ U a, ∀ j (k l : Fin ASDDomains.coefficientDimension),
            b.repr (bracket (r j z) (b l)) k =
              CovariantWeakSobolev.connectionCoefficient V S.nativeAdjoint.val b a j k l z) ∧
          A = fun n j z => r j z +
            ∑ l, CovariantWeakSobolev.tensorCoefficient V b (h n) a ![j] l z • b l)
      (fun s : Completion.Surface disk =>
        ASDGeometry.normalProjection c = 0 ∧
        Metric.closedBall c R ⊆ ASDGeometry.uniformizingSource G ν (C s).chart ∧
        ∀ n, ∃ (H : ASDAdjoint.CovariantTensor E 1)
          (Y : Model 4 → Model 4 →L[ℝ] V →L[ℝ] V) (Z : (V →L[ℝ] V) →L[ℝ] V),
          phys n H ∧ ASDAdjoint.CoverConnectionCondition E (C s) J S.reference.val.val S.nativeAdjoint Y ∧
          Function.LeftInverse Z bracket ∧
          (∀ j z, z ∈ Metric.ball c R → bracket (Z (Y z (e j))) = Y z (e j)) ∧
          A n = fun j z => Z (Y z (e j)) + originalActualOffAxisCoverTensor E J (C s) 1 H z ![e j]) i

namespace KnotHolonomy.ProofExecution20261113.OriginalRegularAndBranchedGermsTransportTheSamePhysicalRowsAndAllSectionValues

universe u

private theorem ordinary_pair :
  ∀ {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion
    letI := G.ambientT2
    letI := G.ambientCharts
    letI := G.ambientManifold
    let E := S.bundle
    let J := S.adjoint
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    let P := ASDGeometry.Complement G
    letI : MeasurableSpace P := borel _
    let I := P ⊕ Completion.Surface disk
    let C := fun s => S.atlas.charts s
    let χ := fun a : P => extChartAt (𝓡 4) a
    let T := fun a : P => trivializationAt V (ASDAdjoint.Fiber E) a
    let ctr := fun i : I => Sum.elim (fun a : P => χ a a)
      (fun s => (C s).chart.chart.symm (Completion.surfaceMap disk s)) i
    let proj := fun i : I => Sum.elim (fun (a : P) (z : Model 4) => ((χ a).symm z).val)
      (fun s => ASDGeometry.uniformizingMap G ν (C s).chart) i
    let obs := fun i : I => Sum.elim
      (fun (a : P) (v : ASDAdjoint.Section E) (z : Model 4) =>
        (T a).continuousLinearMapAt ℝ ((χ a).symm z) (v ((χ a).symm z)))
      (fun (s : Completion.Surface disk) (v : ASDAdjoint.Section E) (z : Model 4) =>
        if h : z ∈ ASDAdjoint.OffAxisSource (G := G) ν (C s).chart then
          (C s).fiberIsometry ⟨z,h⟩ (v (ASDAdjoint.coverPoint ν (C s).chart ⟨z,h⟩)) else 0) i
    S.GeometryConditions →
    ∀ (x : ℕ → S.Configuration) (a b : P) (R R' : ℝ) (A B : ℕ → Fin 4 → Model 4 → V),
      let i : I := .inl a
      let j : I := .inl b
      let Ω := Metric.ball (ctr i) R
      let Ω' := Metric.ball (ctr j) R'
      SameOriginalChartRows S x i R A → SameOriginalChartRows S x j R' B →
      ∀ z ∈ Ω, ∀ w ∈ Ω', proj i z = proj j w →
        ∃ (F : OpenPartialHomeomorph (Model 4) (Model 4))
          (τ : Model 4 → V ≃ₗᵢ[ℝ] V) (r : Fin 4 → Model 4 → V),
          z ∈ F.source ∧ F z = w ∧ SamePhysicalOverlap (proj i) (proj j) (obs i) (obs j) Ω Ω' A B F τ r := by
  intro Knot disk ν omega S G
  let := G.ambientT2
  let := G.ambientCharts
  let := G.ambientManifold
  intro E J
  let := J.fiberBundle
  let := J.vectorBundle
  let := J.smoothBundle
  intro P
  letI : MeasurableSpace P := borel _
  intro I C χ T ctr proj obs hG x a b R R' A B i j Ω Ω'
  intro hA hB z hz w hw heq
  obtain ⟨_, ha, r, H, hH, hr, hcoeff, hrow⟩ := hA
  obtain ⟨_, hb, r', H', hH', hr', hcoeff', hrow'⟩ := hB
  subst A
  subst B
  have hU : Ω ⊆ (χ a).target ∩ ((χ a).symm ⁻¹' (T a).baseSet) :=
    Metric.ball_subset_closedBall.trans ha
  have hU' : Ω' ⊆ (χ b).target ∩ ((χ b).symm ⁻¹' (T b).baseSet) :=
    Metric.ball_subset_closedBall.trans hb
  have hw' : w ∈ (χ b).target := (hU' hw).1
  have hpoint : (χ a).symm z = (χ b).symm w := Subtype.ext heq
  have hsrc : (χ a).symm z ∈ (χ b).source := by
    rw [hpoint]
    exact (χ b).map_target hw'
  have himage : χ b ((χ a).symm z) = w := by
    rw [hpoint]
    exact (χ b).right_inv hw'
  have hmem : χ b ((χ a).symm z) ∈ Ω' := himage.symm ▸ hw
  obtain ⟨F, τ, shift, hzF, _, _, hF, hinv, hτ, hs, hvalues, hrows⟩ :=
    the_same_ordinary_branch_transports_every_actual_connection_of_the_original_sequence_on_each_compact_subset
      S hG x H H' hH hH' a b r r' Ω Ω' z
      Metric.isOpen_ball hU Metric.isOpen_ball hU' hz hsrc hmem
      ⟨hr, hcoeff⟩ ⟨hr', hcoeff'⟩
  have hmatch : F z = w := (hvalues z hzF).2.1.trans himage
  refine ⟨F, τ, shift, hzF, hmatch, hF, hinv, hτ, hs, ?_, ?_⟩
  · intro y hy
    obtain ⟨hp, _, hframe, _, _⟩ := hvalues y hy
    refine ⟨congrArg Subtype.val hp.symm, ?_⟩
    intro v
    let read := fun q : P => (T b).continuousLinearMapAt ℝ q (v q)
    exact (hframe (v ((χ a).symm y))).trans
      (congrArg (fun q => τ y (read q)) hp.symm)
  · intro K hK _ hKF _
    filter_upwards [hrows K hK hKF, ae_restrict_mem hK.measurableSet] with y hrowY hy
    obtain ⟨_, _, _, hunitary, hderiv⟩ := hvalues y (hKF hy)
    exact ⟨hunitary, hderiv, hrowY⟩

private theorem mixed_pair :
  ∀ {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion
    letI := G.ambientT2
    letI := G.ambientCharts
    letI := G.ambientManifold
    let E := S.bundle
    let J := S.adjoint
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    let P := ASDGeometry.Complement G
    letI : MeasurableSpace P := borel _
    let I := P ⊕ Completion.Surface disk
    let C := fun s => S.atlas.charts s
    let χ := fun a : P => extChartAt (𝓡 4) a
    let T := fun a : P => trivializationAt V (ASDAdjoint.Fiber E) a
    let ctr := fun i : I => Sum.elim (fun a : P => χ a a)
      (fun s => (C s).chart.chart.symm (Completion.surfaceMap disk s)) i
    let proj := fun i : I => Sum.elim (fun (a : P) (z : Model 4) => ((χ a).symm z).val)
      (fun s => ASDGeometry.uniformizingMap G ν (C s).chart) i
    let obs := fun i : I => Sum.elim
      (fun (a : P) (v : ASDAdjoint.Section E) (z : Model 4) =>
        (T a).continuousLinearMapAt ℝ ((χ a).symm z) (v ((χ a).symm z)))
      (fun (s : Completion.Surface disk) (v : ASDAdjoint.Section E) (z : Model 4) =>
        if h : z ∈ ASDAdjoint.OffAxisSource (G := G) ν (C s).chart then
          (C s).fiberIsometry ⟨z,h⟩ (v (ASDAdjoint.coverPoint ν (C s).chart ⟨z,h⟩)) else 0) i
    S.GeometryConditions →
    ∀ (x : ℕ → S.Configuration) (s : Completion.Surface disk) (a : P) (R R' : ℝ) (A B : ℕ → Fin 4 → Model 4 → V),
      let i : I := .inr s
      let j : I := .inl a
      let Ω := Metric.ball (ctr i) R
      let Ω' := Metric.ball (ctr j) R'
      SameOriginalChartRows S x i R A → SameOriginalChartRows S x j R' B →
      ∀ z ∈ Ω, ∀ w ∈ Ω', proj i z = proj j w →
        ∃ (F : OpenPartialHomeomorph (Model 4) (Model 4))
          (τ : Model 4 → V ≃ₗᵢ[ℝ] V) (r : Fin 4 → Model 4 → V),
          z ∈ F.source ∧ F z = w ∧ SamePhysicalOverlap (proj i) (proj j) (obs i) (obs j) Ω Ω' A B F τ r := by
  intro Knot disk ν omega S G
  let := G.ambientT2
  let := G.ambientCharts
  let := G.ambientManifold
  intro E J
  let := J.fiberBundle
  let := J.vectorBundle
  let := J.smoothBundle
  intro P
  letI : MeasurableSpace P := borel _
  intro I C χ T ctr proj obs hG x s a R R' A B i j Ω Ω'
  intro hA hB z hz w hw heq
  obtain ⟨hR, hnormal, hclosed, hcover⟩ := hA
  obtain ⟨_, ha, r, H, hH, hr, hcoeff, hrow⟩ := hB
  subst B
  let D := ASDAdjoint.OffAxisSource (G := G) ν (C s).chart
  let p := ASDAdjoint.coverPoint ν (C s).chart
  have hU : Ω' ⊆ (χ a).target ∩ ((χ a).symm ⁻¹' (T a).baseSet) :=
    Metric.ball_subset_closedBall.trans ha
  have hw' : w ∈ (χ a).target := (hU hw).1
  have hzD : z ∈ D := by
    refine ⟨hclosed (Metric.ball_subset_closedBall hz), ?_⟩
    change ASDGeometry.uniformizingMap G ν (C s).chart z =
      ((χ a).symm w).val at heq
    rw [heq]
    exact ((χ a).symm w).property
  let z₀ : ↥D := ⟨z, hzD⟩
  have hpoint : p z₀ = (χ a).symm w := Subtype.ext heq
  have hsrc : p z₀ ∈ (χ a).source := by
    rw [hpoint]
    exact (χ a).map_target hw'
  have himage : χ a (p z₀) = w := by
    rw [hpoint]
    exact (χ a).right_inv hw'
  have hmem : χ a (p z₀) ∈ Ω' := himage.symm ▸ hw
  obtain ⟨F, τ, shift, hzF, hFD, _, hF, hinv, hτ, hs, hvalues, hunitary, hderiv, hrows⟩ :=
    one_regular_cover_branch_transports_the_actual_connections_of_the_entire_sequence_to_the_ordinary_frame
      S hG s a (ctr i) R x A H r Ω Ω'
      hnormal hR hclosed hcover hH z₀ Metric.isOpen_ball (Subset.refl _)
      Metric.isOpen_ball hU hz hsrc hmem ⟨hr, hcoeff⟩
  have hmatch : F z = w := (hvalues z₀ hzF).2.1.trans himage
  refine ⟨F, τ, shift, hzF, hmatch, hF, hinv, hτ, hs, ?_, ?_⟩
  · intro y hy
    have hyD : y ∈ D := (hFD hy).1
    let y₀ : ↥D := ⟨y, hyD⟩
    obtain ⟨hp, _, hframe⟩ := hvalues y₀ hy
    refine ⟨congrArg Subtype.val hp.symm, ?_⟩
    intro v
    let read := fun q : P => (T a).continuousLinearMapAt ℝ q (v q)
    change (if h : y ∈ D then (C s).fiberIsometry ⟨y,h⟩ (v (p ⟨y,h⟩))
      else 0) = τ y (read ((χ a).symm (F y)))
    rw [dite_eq_left hyD]
    exact (hframe (v (p y₀))).trans (congrArg (fun q => τ y (read q)) hp.symm)
  · intro K hK _ hKF _
    filter_upwards [ae_mono (Measure.restrict_mono hKF le_rfl) hrows,
      ae_restrict_mem hK.measurableSet] with y hrowY hy
    exact ⟨hunitary y (hKF hy), hderiv y (hKF hy), hrowY⟩

private theorem centered_pair :
  ∀ {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion
    letI := G.ambientT2
    letI := G.ambientCharts
    letI := G.ambientManifold
    let E := S.bundle
    let J := S.adjoint
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    let P := ASDGeometry.Complement G
    letI : MeasurableSpace P := borel _
    let I := P ⊕ Completion.Surface disk
    let C := fun s => S.atlas.charts s
    let χ := fun a : P => extChartAt (𝓡 4) a
    let T := fun a : P => trivializationAt V (ASDAdjoint.Fiber E) a
    let ctr := fun i : I => Sum.elim (fun a : P => χ a a)
      (fun s => (C s).chart.chart.symm (Completion.surfaceMap disk s)) i
    let proj := fun i : I => Sum.elim (fun (a : P) (z : Model 4) => ((χ a).symm z).val)
      (fun s => ASDGeometry.uniformizingMap G ν (C s).chart) i
    let obs := fun i : I => Sum.elim
      (fun (a : P) (v : ASDAdjoint.Section E) (z : Model 4) =>
        (T a).continuousLinearMapAt ℝ ((χ a).symm z) (v ((χ a).symm z)))
      (fun (s : Completion.Surface disk) (v : ASDAdjoint.Section E) (z : Model 4) =>
        if h : z ∈ ASDAdjoint.OffAxisSource (G := G) ν (C s).chart then
          (C s).fiberIsometry ⟨z,h⟩ (v (ASDAdjoint.coverPoint ν (C s).chart ⟨z,h⟩)) else 0) i
    S.GeometryConditions →
    ∀ (x : ℕ → S.Configuration) (s t : Completion.Surface disk) (R R' : ℝ) (A B : ℕ → Fin 4 → Model 4 → V),
      let i : I := .inr s
      let j : I := .inr t
      let Ω := Metric.ball (ctr i) R
      let Ω' := Metric.ball (ctr j) R'
      SameOriginalChartRows S x i R A → SameOriginalChartRows S x j R' B →
      ∀ z ∈ Ω, ∀ w ∈ Ω', proj i z = proj j w →
        ∃ (F : OpenPartialHomeomorph (Model 4) (Model 4))
          (τ : Model 4 → V ≃ₗᵢ[ℝ] V) (r : Fin 4 → Model 4 → V),
          z ∈ F.source ∧ F z = w ∧ SamePhysicalOverlap (proj i) (proj j) (obs i) (obs j) Ω Ω' A B F τ r := by
  intro Knot disk ν omega S G
  let := G.ambientT2
  let := G.ambientCharts
  let := G.ambientManifold
  intro E J
  let := J.fiberBundle
  let := J.vectorBundle
  let := J.smoothBundle
  intro P
  letI : MeasurableSpace P := borel _
  intro I C χ T ctr proj obs hG x s t R R' A B i j Ω Ω'
  intro hA hB z hz w hw heq
  obtain ⟨hR, hnormal, hclosed, hcover⟩ := hA
  obtain ⟨hR', hnormal', hclosed', hcover'⟩ := hB
  obtain ⟨F, hzF, hmatch⟩ :=
    S.atlas.overlap s t z w (hclosed (Metric.ball_subset_closedBall hz))
      (hclosed' (Metric.ball_subset_closedBall hw)) heq
  obtain ⟨r, hr, hrows⟩ :=
    one_smooth_reference_shift_and_the_same_physical_isometry_work_for_the_entire_sequence_on_each_overlap
      S hG s t (ctr i) (ctr j) R R' x A B
      hnormal hR hclosed hnormal' hR' hclosed' hcover hcover' F
  refine ⟨F.change, fun y => (F.linear y).symm, r, hzF, hmatch,
    F.smooth, F.smooth_inverse, F.linear_inverse_smooth, hr, ?_, ?_⟩
  · intro y hy
    have hbase := F.base_agreement y hy
    refine ⟨hbase.symm, ?_⟩
    intro v
    let D := ASDAdjoint.OffAxisSource (G := G) ν (C s).chart
    let D' := ASDAdjoint.OffAxisSource (G := G) ν (C t).chart
    let p := ASDAdjoint.coverPoint ν (C s).chart
    let q := ASDAdjoint.coverPoint ν (C t).chart
    change (if h : y ∈ D then (C s).fiberIsometry ⟨y,h⟩ (v (p ⟨y,h⟩))
      else 0) = (F.linear y).symm
        (if h : F.change y ∈ D' then (C t).fiberIsometry ⟨F.change y,h⟩
          (v (q ⟨F.change y,h⟩)) else 0)
    by_cases hyD : y ∈ D
    · have hyD' : F.change y ∈ D' := by
        refine ⟨F.target_subset (F.change.map_source hy), ?_⟩
        rw [hbase]
        exact hyD.2
      rw [dite_eq_left hyD, dite_eq_left hyD']
      let a : ↥D := ⟨y,hyD⟩
      let b : ↥D' := ⟨F.change y,hyD'⟩
      have hp : q b = p a := Subtype.ext hbase
      have transport (m n : P) (h : m = n) :
          (h ▸ v m : ASDAdjoint.Fiber E n) = v n := by
        cases h
        rfl
      have hframe := F.actual_transition a b hy rfl hp (v (p a))
      have hforward : F.linear y ((C s).fiberIsometry a (v (p a))) =
          (C t).fiberIsometry b (v (q b)) :=
        hframe.trans (congrArg ((C t).fiberIsometry b) (transport _ _ hp.symm))
      exact ((F.linear y).symm_apply_apply ((C s).fiberIsometry a (v (p a)))).symm.trans
        (congrArg (F.linear y).symm hforward)
    · have hyD' : F.change y ∉ D' := by
        intro hb
        apply hyD
        refine ⟨F.source_subset hy, ?_⟩
        rw [← hbase]
        exact hb.2
      rw [dite_eq_right hyD, dite_eq_right hyD', map_zero]
  · intro K hK hKΩ hKF htarget
    exact hrows K hK.measurableSet hKΩ hKF htarget

theorem the_three_original_chart_pairs_have_their_actual_physical_germ_and_transport_every_adjoint_section :
  ∀ {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion
    letI := G.ambientT2
    letI := G.ambientCharts
    letI := G.ambientManifold
    let E := S.bundle
    let J := S.adjoint
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    let P := ASDGeometry.Complement G
    letI : MeasurableSpace P := borel _
    let I := P ⊕ Completion.Surface disk
    let C := fun s => S.atlas.charts s
    let χ := fun a : P => extChartAt (𝓡 4) a
    let T := fun a : P => trivializationAt V (ASDAdjoint.Fiber E) a
    let ctr := fun i : I => Sum.elim (fun a : P => χ a a)
      (fun s => (C s).chart.chart.symm (Completion.surfaceMap disk s)) i
    let proj := fun i : I => Sum.elim (fun (a : P) (z : Model 4) => ((χ a).symm z).val)
      (fun s => ASDGeometry.uniformizingMap G ν (C s).chart) i
    let obs := fun i : I => Sum.elim
      (fun (a : P) (v : ASDAdjoint.Section E) (z : Model 4) =>
        (T a).continuousLinearMapAt ℝ ((χ a).symm z) (v ((χ a).symm z)))
      (fun (s : Completion.Surface disk) (v : ASDAdjoint.Section E) (z : Model 4) =>
        if h : z ∈ ASDAdjoint.OffAxisSource (G := G) ν (C s).chart then
          (C s).fiberIsometry ⟨z,h⟩ (v (ASDAdjoint.coverPoint ν (C s).chart ⟨z,h⟩)) else 0) i
    S.GeometryConditions →
    ∀ (x : ℕ → S.Configuration) (i j : I) (R R' : ℝ) (A B : ℕ → Fin 4 → Model 4 → V),
      let Ω := Metric.ball (ctr i) R
      let Ω' := Metric.ball (ctr j) R'
      SameOriginalChartRows S x i R A → SameOriginalChartRows S x j R' B →
      (∀ a : P, i = .inl a → ∃ b : P, j = .inl b) →
      ∀ z ∈ Ω, ∀ w ∈ Ω', proj i z = proj j w →
        ∃ (F : OpenPartialHomeomorph (Model 4) (Model 4))
          (τ : Model 4 → V ≃ₗᵢ[ℝ] V) (r : Fin 4 → Model 4 → V),
          z ∈ F.source ∧ F z = w ∧ SamePhysicalOverlap (proj i) (proj j) (obs i) (obs j) Ω Ω' A B F τ r := by
  intro Knot disk ν omega S G
  let := G.ambientT2
  let := G.ambientCharts
  let := G.ambientManifold
  intro E J
  let := J.fiberBundle
  let := J.vectorBundle
  let := J.smoothBundle
  intro P
  letI : MeasurableSpace P := borel _
  intro I C χ T ctr proj obs hG x i j R R' A B Ω Ω'
  intro hA hB horient z hz w hw heq
  cases i with
  | inl a =>
    obtain ⟨b, rfl⟩ := horient a rfl
    exact ordinary_pair S hG x a b R R' A B hA hB z hz w hw heq
  | inr s =>
    cases j with
    | inl a =>
      exact mixed_pair S hG x s a R R' A B hA hB z hz w hw heq
    | inr t =>
      exact centered_pair S hG x s t R R' A B hA hB z hz w hw heq

end KnotHolonomy.ProofExecution20261113.OriginalRegularAndBranchedGermsTransportTheSamePhysicalRowsAndAllSectionValues
