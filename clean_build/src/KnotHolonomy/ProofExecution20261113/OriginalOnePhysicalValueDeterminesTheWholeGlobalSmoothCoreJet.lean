import KnotHolonomy.ProofExecution20261113.OriginalEveryBodyCutUsesTheSameSmoothLiftInEveryClosedSourceSpace
import KnotHolonomy.ProofExecution20261113.OriginalEqualityOnAnyOpenSetDeterminesEveryUnweightedSlotAndAllFourActualOperatorReads

noncomputable section

open Set Filter Function MeasureTheory Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.FullContracts20261013.ASDSectors
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofExecution20261113
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal InnerProductSpace

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 300000
set_option maxHeartbeats 14000000
set_option linter.style.haveILetI false

open KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm
open KnotHolonomy.Dots.Development.SingularAnalysis
open KnotHolonomy.ProofExecution20261113.OriginalEveryBodyCutUsesTheSameSmoothLiftInEveryClosedSourceSpace
open KnotHolonomy.ProofExecution20261113.OriginalEqualityOnAnyOpenSetDeterminesEveryUnweightedSlotAndAllFourActualOperatorReads

namespace KnotHolonomy.ProofExecution20261113.OriginalOnePhysicalValueDeterminesTheWholeGlobalSmoothCoreJet

universe u

/-- A fixed exceptional set suffices for the countable family of inner plateaux. -/
private theorem exhaust_by_height
    {P : Type*} [TopologicalSpace P] [MeasurableSpace P] [BorelSpace P]
    (μ : Measure P) (H : P → ℝ) (hH : Continuous H) {Y : Type*} (f g : P → Y)
    (hloc : ∀ n : ℕ, f =ᵐ[μ.restrict {q | H q < (n : ℝ) + 2}] g) :
    f =ᵐ[μ] g := by
  have hEach (n : ℕ) : ∀ᵐ q ∂μ, H q < (n : ℝ) + 2 → f q = g q := by
    have ho : IsOpen {q | H q < (n : ℝ) + 2} :=
      isOpen_lt hH continuous_const
    exact (ae_restrict_iff' ho.measurableSet).mp (hloc n)
  filter_upwards [ae_all_iff.mpr hEach] with q hq
  obtain ⟨N, hN⟩ := exists_nat_gt (H q)
  exact hq N (hN.trans (lt_add_of_pos_right _ (by norm_num)))

/-- The source carrier is exactly the original Sobolev jet set. Transport
both vectors without altering their coordinates or the restricted measure. -/
private theorem transfer_open_slots :
∀ {K : Representative} {d : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} d ν omega),
  let G := S.completion
  let P := ASDGeometry.Complement G
  let E := S.bundle
  let J := S.adjoint
  let g := S.metricData.metric
  let A := S.reference
  let D := S.nativeAdjoint
  let μ := S.measure
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.ambientT2
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  letI : MeasurableSpace P := borel P
  S.GeometryConditions →
  ∀ (k : ℕ) (SX : Submodule ℝ (ASDLinearization.SourceSpace μ k)),
    (SX : Set _) = ASDLinearization.SourceSet E J S.atlas g μ A D k →
    ∀ (x y : SX) (U : Set P), IsOpen U →
      (⇑(x.val 0) =ᵐ[μ.restrict U] ⇑(y.val 0)) →
      ∀ i : Fin (k + 1), ⇑(x.val i) =ᵐ[μ.restrict U] ⇑(y.val i) := by
  intro K d ν omega S G P E J g A D μ
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.ambientT2
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  letI : MeasurableSpace P := borel P
  intro hGeom k SX hSX x y U hU hxy
  have hmem (v : SX) : v.val ∈ ASDLinearization.SourceSet E J S.atlas g μ A D k := by
    rw [← hSX]
    exact v.property
  let X : ASDDomains.Sobolev E J S.atlas g μ A.val.val D 1 k := ⟨x.val, hmem x⟩
  let Y : ASDDomains.Sobolev E J S.atlas g μ A.val.val D 1 k := ⟨y.val, hmem y⟩
  exact (the_open_physical_value_in_its_four_true_metric_directions_determines_every_native_jet_on_that_same_set
    S hGeom U hU).1 1 k X Y hxy

/-- At order zero the unweighted row reads the tensor itself. -/
private theorem unweighted_zero
    {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
    (E : FramedSU2Bundle.{u} d G) (J : ASDAdjoint.Geometry E)
    (g : ASDGeometry.Metric G) (A : E.NativeConnection)
    (D : ASDAdjoint.NativeAdjointConnection E J A)
    (T : ASDAdjoint.CovariantTensor E 1) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    ∀ q : ASDGeometry.Complement G,
      CovariantSobolev.weightedJet ASDAdjoint.AdjointModel g D.val
        ASDDomains.coefficientBasis (fun _ => 1) T 0 q =
      CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber E) (p := 1)
        ASDAdjoint.AdjointModel g q ASDDomains.coefficientBasis (T q) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  intro q
  exact (LiteralJetReadout.weightedJet_eq_smul_originalTensorReadout
    ASDAdjoint.AdjointModel g D.val ASDDomains.coefficientBasis (fun _ => 1)
    T 0 q (T q) (by
      funext v
      change T q (fun i => FiberBundle.extend (Model 4) (v i) q) = T q v
      exact congrArg (T q) (funext fun i => FiberBundle.extend_apply_self _ _))).trans (one_smul ℝ _)

/-- The ambient source vector provides the finite norm proofs. The resulting
core has the prescribed tensor as its literal underlying value. -/
private theorem core_of_identified_rows :
∀ {K : Representative} {d : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} d ν omega),
  let G := S.completion
  let P := ASDGeometry.Complement G
  let E := S.bundle
  let J := S.adjoint
  let g := S.metricData.metric
  let A := S.reference
  let D := S.nativeAdjoint
  let μ := S.measure
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.ambientT2
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  letI : MeasurableSpace P := borel P
  ∀ T : ASDAdjoint.CovariantTensor E 1,
    CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T →
    ASDAdjoint.OrbifoldSmoothTensor E S.atlas 1 T →
    let row := fun j : ℕ =>
      CovariantSobolev.weightedJet ASDAdjoint.AdjointModel g D.val
        ASDDomains.coefficientBasis (fun _ => 1) T j
    ∀ (k : ℕ) (x : ASDLinearization.SourceSpace μ k),
      (∀ i : Fin (k + 1), ⇑(x i) =ᵐ[μ] row i.val) →
        (∀ i : Fin (k + 1), (⇑(x i) =ᵐ[μ] row i.val) ∧ MemLp (row i.val) 2 μ) ∧
        ∃ b : ASDDomains.OrbifoldCore E J S.atlas g μ A.val.val D 1 k,
          b.val.val = T ∧ ASDDomains.jetMap E J S.atlas g μ A.val.val D 1 k b = x := by
  intro K d ν omega S G P E J g A D μ
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.ambientT2
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  letI : MeasurableSpace P := borel P
  intro T hT hOrb row k x hRows
  have hMem (i : Fin (k + 1)) : MemLp (row i.val) 2 μ :=
    (memLp_congr_ae (hRows i)).mp (Lp.memLp (x i))
  let b : ASDDomains.OrbifoldCore E J S.atlas g μ A.val.val D 1 k :=
    ⟨⟨T, hT, hMem⟩, hOrb⟩
  refine ⟨fun i => ⟨hRows i, hMem i⟩, b, rfl, ?_⟩
  apply PiLp.ext
  intro i
  apply Lp.ext
  exact (hMem i).coeFn_toLp.trans (hRows i).symm

/-- One physical read determines every row, even when the tensor has
unbounded support. The body cuts are used only on their open plateaux. -/
theorem one_physical_value_determines_the_whole_global_smooth_core_jet :
∀ {K : Representative} {d : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} d ν omega),
  let G := S.completion
  let P := ASDGeometry.Complement G
  let E := S.bundle
  let J := S.adjoint
  let g := S.metricData.metric
  let A := S.reference
  let D := S.nativeAdjoint
  let μ := S.measure
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.ambientT2
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  letI : MeasurableSpace P := borel P
  0 < ν → S.GeometryConditions →
  let F := ASDAdjoint.AdjointModel
  let W := ASDAdjoint.Fiber E
  let Z := Model 4
  let Tan := TangentSpace (𝓡 4) (M := P)
  let FiberMap := F →L[ℝ] F
  let TangentMap := Z →L[ℝ] Z
  (∀ a : P,
    @Measurable P FiberMap (borel P) (borel FiberMap)
      (fun q => ((trivializationAt F W q).continuousLinearMapAt ℝ q).comp
        ((trivializationAt F W a).symmL ℝ q)) ∧
    @Measurable P FiberMap (borel P) (borel FiberMap)
      (fun q => ((trivializationAt F W a).continuousLinearMapAt ℝ q).comp
        ((trivializationAt F W q).symmL ℝ q)) ∧
    @Measurable P TangentMap (borel P) (borel TangentMap)
      (fun q => ((trivializationAt Z Tan q).continuousLinearMapAt ℝ q).comp
        ((trivializationAt Z Tan a).symmL ℝ q)) ∧
    @Measurable P TangentMap (borel P) (borel TangentMap)
      (fun q => ((trivializationAt Z Tan a).continuousLinearMapAt ℝ q).comp
        ((trivializationAt Z Tan q).symmL ℝ q))) →
  ∀ (T : ASDAdjoint.CovariantTensor E 1),
    CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T →
    ASDAdjoint.OrbifoldSmoothTensor E S.atlas 1 T →
    let val := fun q : P =>
      CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber E) (p := 1)
        ASDAdjoint.AdjointModel g q ASDDomains.coefficientBasis (T q)
    let row := fun j : ℕ =>
      CovariantSobolev.weightedJet ASDAdjoint.AdjointModel g D.val
        ASDDomains.coefficientBasis (fun _ => 1) T j
    ∀ (k : ℕ) (SX : Submodule ℝ (ASDLinearization.SourceSpace μ k)),
      (SX : Set _) = ASDLinearization.SourceSet E J S.atlas g μ A D k →
      ∀ x : SX, (⇑(x.val 0) =ᵐ[μ] val) →
        (∀ i : Fin (k + 1), (⇑(x.val i) =ᵐ[μ] row i.val) ∧ MemLp (row i.val) 2 μ) ∧
        ∃ b : ASDDomains.OrbifoldCore E J S.atlas g μ A.val.val D 1 k,
          b.val.val = T ∧ ASDDomains.jetMap E J S.atlas g μ A.val.val D 1 k b = x.val := by
  intro K d ν omega S G P E J g A D μ
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.ambientT2
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  letI : MeasurableSpace P := borel P
  letI : BorelSpace P := ⟨rfl⟩
  intro hν hGeom _F _W _Z _Tan _FiberMap _TangentMap hBorel T hT hOrb val row
    k SX hSX x hx
  have hLift : ∀ s : Completion.Surface d,
      let C := S.atlas.charts s
      ∃ f : Model 4 → (Model 4 [×1]→L[ℝ] ASDAdjoint.AdjointModel),
        ContDiffOn ℝ ∞ f (ASDGeometry.uniformizingSource G ν C.chart) ∧
        ∀ (z : ASDAdjoint.OffAxisSource ν C.chart) (v : Fin 1 → Model 4),
          f z.val v = C.fiberIsometry z (T (ASDAdjoint.coverPoint ν C.chart z)
            (fun i => ASDAdjoint.coverTangent ν C.chart z (v i))) := by
    intro s
    obtain ⟨f, hf, hread, _⟩ := hOrb s
    exact ⟨f, hf, hread⟩
  have hCuts := (every_body_cut_uses_the_same_smooth_lift_in_every_closed_source_space
    S hν hGeom hBorel T hT hLift).2 k SX hSX
  have hZero : ⇑(x.val 0) =ᵐ[μ] row 0 := by
    filter_upwards [hx] with q hq
    exact hq.trans (unweighted_zero E J g A.val.val D T q).symm
  let H : P → ℝ := fun q => actualCompletedHeight d q.val
  have hH : Continuous H :=
    (actualCompletedHeight_continuous d).comp continuous_subtype_val
  let U := fun n : ℕ => {q : P | H q < (n : ℝ) + 2}
  have hLocal (n : ℕ) (i : Fin (k + 1)) :
      ⇑(x.val i) =ᵐ[μ.restrict (U n)] row i.val := by
    have hOpen : IsOpen (U n) := isOpen_lt hH continuous_const
    obtain ⟨y, hy, hPlateau⟩ := hCuts n
    have hRead (j : Fin (k + 1)) :
        ⇑(y.val j) =ᵐ[μ.restrict (U n)] row j.val := by
      apply (ae_restrict_iff' hOpen.measurableSet).mpr
      filter_upwards [hy j] with q hq
      intro hqU
      exact hq.trans (hPlateau j q hqU)
    have hxU : ⇑(x.val 0) =ᵐ[μ.restrict (U n)] row 0 :=
      ae_restrict_of_ae hZero
    have hxy : ⇑(x.val 0) =ᵐ[μ.restrict (U n)] ⇑(y.val 0) :=
      hxU.trans (hRead 0).symm
    exact (transfer_open_slots S hGeom k SX hSX x y (U n) hOpen hxy i).trans (hRead i)
  apply core_of_identified_rows S T hT hOrb k x.val
  intro i
  exact exhaust_by_height μ H hH (x.val i) (row i.val) (fun n => hLocal n i)

private theorem checkedExpected :
  ∀ {K : Representative} {d : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} d ν omega),
  let G := S.completion
  let P := ASDGeometry.Complement G
  let E := S.bundle
  let J := S.adjoint
  let g := S.metricData.metric
  let A := S.reference
  let D := S.nativeAdjoint
  let μ := S.measure
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.ambientT2
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  letI : MeasurableSpace P := borel P
  0 < ν → S.GeometryConditions →
  let F := ASDAdjoint.AdjointModel
  let W := ASDAdjoint.Fiber E
  let Z := Model 4
  let Tan := TangentSpace (𝓡 4) (M := P)
  let FiberMap := F →L[ℝ] F
  let TangentMap := Z →L[ℝ] Z
  (∀ a : P,
    @Measurable P FiberMap (borel P) (borel FiberMap)
      (fun q => ((trivializationAt F W q).continuousLinearMapAt ℝ q).comp
        ((trivializationAt F W a).symmL ℝ q)) ∧
    @Measurable P FiberMap (borel P) (borel FiberMap)
      (fun q => ((trivializationAt F W a).continuousLinearMapAt ℝ q).comp
        ((trivializationAt F W q).symmL ℝ q)) ∧
    @Measurable P TangentMap (borel P) (borel TangentMap)
      (fun q => ((trivializationAt Z Tan q).continuousLinearMapAt ℝ q).comp
        ((trivializationAt Z Tan a).symmL ℝ q)) ∧
    @Measurable P TangentMap (borel P) (borel TangentMap)
      (fun q => ((trivializationAt Z Tan a).continuousLinearMapAt ℝ q).comp
        ((trivializationAt Z Tan q).symmL ℝ q))) →
  ∀ (T : ASDAdjoint.CovariantTensor E 1),
    CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T →
    ASDAdjoint.OrbifoldSmoothTensor E S.atlas 1 T →
    let val := fun q : P =>
      CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber E) (p := 1)
        ASDAdjoint.AdjointModel g q ASDDomains.coefficientBasis (T q)
    let row := fun j : ℕ =>
      CovariantSobolev.weightedJet ASDAdjoint.AdjointModel g D.val
        ASDDomains.coefficientBasis (fun _ => 1) T j
    ∀ (k : ℕ) (SX : Submodule ℝ (ASDLinearization.SourceSpace μ k)),
      (SX : Set _) = ASDLinearization.SourceSet E J S.atlas g μ A D k →
      ∀ x : SX, (⇑(x.val 0) =ᵐ[μ] val) →
        (∀ i : Fin (k + 1), (⇑(x.val i) =ᵐ[μ] row i.val) ∧ MemLp (row i.val) 2 μ) ∧
        ∃ b : ASDDomains.OrbifoldCore E J S.atlas g μ A.val.val D 1 k,
          b.val.val = T ∧ ASDDomains.jetMap E J S.atlas g μ A.val.val D 1 k b = x.val := one_physical_value_determines_the_whole_global_smooth_core_jet.{u}

end KnotHolonomy.ProofExecution20261113.OriginalOnePhysicalValueDeterminesTheWholeGlobalSmoothCoreJet
