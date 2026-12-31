import KnotHolonomy.ProofExecution20261113.OriginalTheRealizedReferenceHasThoseRowsOnItsActualDenseCore
import KnotHolonomy.ProofExecution20261113.OriginalTheOneHigherTargetReadsTheActualWeightedQuadraticTerm
import KnotHolonomy.ProofExecution20261113.OriginalTheOneLowSolutionAndItsSameTargetLiftEveryPhysicalOrder

noncomputable section
open Set Function Filter MeasureTheory Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open OriginalASDDataToCoulombQuotient
open OriginalASDRegularSourcePRO002RealizationNativeSubmodules
open OriginalASDLinearizationToNativeFredholm
open OriginalASDRegularSourcePRO002RealizationDifferentialRows
open OriginalASDRegularSourcePRO002RealizationHigherWeightCore
open scoped Topology ContDiff Manifold ENNReal NNReal BigOperators
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 300000
set_option maxHeartbeats 120000000

open private preferredOrientationSign from
  KnotHolonomy.ProofExecution20261113.OriginalASDFrozenConnectionHasTheSameCompactNativeGraphDifference

open OriginalTheRealizedReferenceHasThoseRowsOnItsActualDenseCore
open OriginalEqualityOnAnyOpenSetDeterminesEveryUnweightedSlotAndAllFourActualOperatorReads

namespace KnotHolonomy.ProofExecution20261113.OriginalTheExteriorZeroRowIsTheProjectionOfTheFirstWeightedJet

universe u

/-- Use a common subsequence for the two L² reads. Continuity is needed
only in the finite dimensional variable at each fixed point. -/
private theorem passAlongDenseGraph
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {Z : Type*} [MetricSpace Z] {D : Set Z} (hd : Dense D)
    (A B : Z → Lp V 2 μ) (hA : Continuous A) (hB : Continuous B)
    (φ : Ω → ℝ) (L : Ω → V → V) (hL : ∀ q, Continuous (L q))
    (h : ∀ x ∈ D, ∀ᵐ q ∂μ, φ q • A x q = L q (B x q)) :
    ∀ z, ∀ᵐ q ∂μ, φ q • A z q = L q (B z q) := by
  intro z
  obtain ⟨x, hx, hz⟩ := mem_closure_iff_seq_limit.mp (hd z)
  have ha : Tendsto (fun n => A (x n)) atTop (𝓝 (A z)) :=
    (hA.tendsto z).comp hz
  obtain ⟨τ, hτ, h₁⟩ := (tendstoInMeasure_of_tendsto_Lp ha).exists_seq_tendsto_ae
  have hb : Tendsto (fun n => B (x (τ n))) atTop (𝓝 (B z)) :=
    (hB.tendsto z).comp (hz.comp hτ.tendsto_atTop)
  obtain ⟨σ, hσ, h₂⟩ := (tendstoInMeasure_of_tendsto_Lp hb).exists_seq_tendsto_ae
  have hh : ∀ᵐ q ∂μ, ∀ n, φ q • A (x n) q = L q (B (x n) q) :=
    ae_all_iff.mpr (fun n => h _ (hx n))
  filter_upwards [h₁, h₂, hh] with q h₁q h₂q hq
  have ha' : Tendsto (fun n => A (x (τ (σ n))) q) atTop (𝓝 (A z q)) :=
    h₁q.comp hσ.tendsto_atTop
  have hb' : Tendsto (fun n => L q (B (x (τ (σ n))) q)) atTop (𝓝 (L q (B z q))) :=
    ((hL q).tendsto _).comp h₂q
  have hleft : Tendsto (fun n => φ q • A (x (τ (σ n))) q) atTop (𝓝 (φ q • A z q)) :=
    tendsto_const_nhds.smul ha'
  exact tendsto_nhds_unique (hleft.congr (fun n => hq (τ (σ n)))) hb'

/-- Apply zero-slot uniqueness at the full original order. -/
private theorem sameSlot :
    ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (_hGeom : S.GeometryConditions),
    let G := S.completion;
    let P := ASDGeometry.Complement G;
    letI := G.ambientCharts;
    letI := G.ambientManifold;
    letI := S.adjoint.fiberBundle;
    letI := S.adjoint.vectorBundle;
    letI := S.adjoint.smoothBundle;
    letI : MeasurableSpace P := borel P;
    ∀ (m : ℕ) (a b : originalNativeSobolevSubmodule S 1 m),
      (∀ᵐ q ∂S.measure, a.val 0 q = b.val 0 q) →
      ∀ i : Fin (m+1), a.val i = b.val i := by
  intro K disk ν omega S hGeom G P
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ := S.adjoint.fiberBundle
  let _ := S.adjoint.vectorBundle
  let _ := S.adjoint.smoothBundle
  let _ : MeasurableSpace P := borel P
  intro m a b h i
  let enc := fun (x : originalNativeSobolevSubmodule S 1 m) =>
    (⟨x.val, by
      rw [← originalNativeSobolevSubmodule_has_exactly_the_original_carrier S 1 m]
      exact x.property⟩ : ASDDomains.Sobolev S.bundle S.adjoint S.atlas S.metricData.metric
        S.measure S.reference.val.val S.nativeAdjoint 1 m)
  have hz : ∀ᵐ q ∂S.measure.restrict Set.univ, a.val 0 q = b.val 0 q := by
    rw [Measure.restrict_univ]
    exact h
  have hi : ∀ᵐ q ∂S.measure.restrict Set.univ, a.val i q = b.val i q :=
    (the_open_physical_value_in_its_four_true_metric_directions_determines_every_native_jet_on_that_same_set
      S hGeom Set.univ isOpen_univ).1 1 m (enc a) (enc b) hz i
  rw [Measure.restrict_univ] at hi
  exact Lp.ext hi

/-- At slot one the rank is literally two. -/
private theorem firstCoreRead :
    ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion;
    let P := ASDGeometry.Complement G;
    letI := G.ambientCharts;
    letI := G.ambientManifold;
    letI := S.adjoint.fiberBundle;
    letI := S.adjoint.vectorBundle;
    letI := S.adjoint.smoothBundle;
    letI : MeasurableSpace P := borel P;
    let E := S.bundle;
    let J := S.adjoint;
    let g := S.metricData.metric;
    let μ := S.measure;
    let D := S.nativeAdjoint;
    ∀ (m : ℕ) (hm : 4 ≤ m),
    let i : Fin (m+1) := ⟨1, by omega⟩;
    ∀ (c : ASDLinearization.InputCore E J S.atlas g μ S.reference D m)
      (T : ASDAdjoint.CovariantTensor E 2),
      (∀ q t, T q t = CovariantSobolev.jetAt ASDAdjoint.AdjointModel g D.val c.val.val 1 q t) →
      ∀ᵐ q ∂μ,
        (ASDDomains.jetMap E J S.atlas g μ S.reference.val.val D 1 m c) i q =
          CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel
            g q ASDDomains.coefficientBasis (T q) := by
  intro K disk ν omega S G P
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ := S.adjoint.fiberBundle
  let _ := S.adjoint.vectorBundle
  let _ := S.adjoint.smoothBundle
  let _ : MeasurableSpace P := borel P
  intro E J g μ D m hm i c T hT
  have hr : ∀ᵐ q ∂μ,
      (ASDDomains.jetMap E J S.atlas g μ S.reference.val.val D 1 m c) i q =
        CovariantSobolev.weightedJet ASDAdjoint.AdjointModel g D.val
          ASDDomains.coefficientBasis (fun _ => 1) c.val.val 1 q :=
    (c.val.property.2 i).coeFn_toLp
  filter_upwards [hr] with q hq
  refine hq.trans ?_
  exact (LiteralJetReadout.weightedJet_eq_smul_originalTensorReadout
    ASDAdjoint.AdjointModel g D.val ASDDomains.coefficientBasis (fun _ => 1)
    c.val.val 1 q (T q) (funext fun t => (hT q t).symm)).trans (one_smul ℝ _)

theorem the_exterior_zero_row_is_the_projection_of_the_first_weighted_jet :
    ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (_hGeom : S.GeometryConditions),
    let G := S.completion;
    let P := ASDGeometry.Complement G;
    letI := G.ambientCharts;
    letI := G.ambientManifold;
    letI := S.adjoint.fiberBundle;
    letI := S.adjoint.vectorBundle;
    letI := S.adjoint.smoothBundle;
    letI : MeasurableSpace P := borel P;
    ∀ (isR : Bool → Prop),
      KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions S isR →
      ∀ (endRegion : Bool → Set P),
        (∀ e, IsOpen (endRegion e)) →
        (∀ e q, q ∈ endRegion e ↔
          ∃ (z : KnotHolonomy.Dots.Development.ImmersedCobordism.UnitS3 × Completion.PositiveTime)
            (hz : ASDGeometry.openEndMap (d := disk) e z ∉ Set.range (Completion.surfaceMap disk)),
            1 < z.2.val ∧ ASDGeometry.endPoint G e z hz = q) →
    ∀ (TY : Submodule ℝ (ASDLinearization.TargetSpace S.measure 1)),
      (TY : Set (ASDLinearization.TargetSpace S.measure 1)) =
        ASDLinearization.TargetSet S.bundle S.adjoint S.atlas S.metricData.metric S.measure
          S.reference S.nativeAdjoint 1 →
    ∀ (IY : Lp (EuclideanSpace ℝ (Fin 12)) 2 S.measure ≃L[ℝ] TY)
      (targetFrame : P → EuclideanSpace ℝ (Fin 12) →ₗᵢ[ℝ] NativePointRows),
      (∀ f : Lp (EuclideanSpace ℝ (Fin 12)) 2 S.measure,
        (fun q => WithLp.toLp 2
          ((WithLp.ofLp (IY f : ASDLinearization.TargetSpace S.measure 1)).1 0 q,
           (WithLp.ofLp (IY f : ASDLinearization.TargetSpace S.measure 1)).2 0 q))
          =ᵐ[S.measure] fun q => targetFrame q (f q)) →
    let m := S.order;
    ∀ hm : 4 ≤ m,
    let φ := S.weight;
    ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ φ → (∀ q, 0 < φ q) →
    let X := fun p k => originalNativeSobolevSubmodule S p k;
    ∀ (Y : Submodule ℝ (ASDLinearization.TargetSpace S.measure m))
      (Pm : X 1 m →L[ℝ] Y),
      ASDLinearization.Realizes S.bundle S.adjoint S.atlas S.metricData.metric S.measure
        S.reference S.nativeAdjoint m φ 0 (X 1 m) Y Pm →
      Dense {z : X 1 m | ∃ y : Y, (z.val, y.val) ∈
        ASDLinearization.CoreGraph S.bundle S.adjoint S.atlas S.metricData.metric S.measure
          S.reference S.nativeAdjoint m φ 0} →
    ∀ M : X 1 m →L[ℝ] X 1 m,
      (∀ x, (fun q => (M x).val 0 q) =ᵐ[S.measure] fun q => φ q • (x.val 0 q)) →
    let i : Fin (m+1) := ⟨1, by omega⟩;
    let L := fun (q : P) (t : NativeCoordinate 2) =>
      (WithLp.ofLp (nativeFirstRows (preferredOrientationSign G q) t)).2;
    ∀ x : X 1 m, ∀ᵐ q ∂S.measure,
      φ q • (WithLp.ofLp (Pm x).val).2 0 q = L q ((M x).val i q) := by
  intro K disk ν omega S hGeom G P
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ := S.adjoint.fiberBundle
  let _ := S.adjoint.vectorBundle
  let _ := S.adjoint.smoothBundle
  let _ : MeasurableSpace P := borel P
  intro isR hRegular endRegion hOpen hEndRegion TY hTY IY targetFrame hTarget
    m hm φ hφ hpos X Y Pm hPm hdense M hM i L
  let A : X 1 m → Lp (NativeCoordinate 2) 2 S.measure :=
    fun x => (WithLp.ofLp (Pm x).val).2 0
  let B : X 1 m → Lp (NativeCoordinate 2) 2 S.measure := fun x => (M x).val i
  have hproj : Continuous (fun v : ASDDomains.JetSpace S.measure 2 (m-1) =>
      (show Lp (NativeCoordinate 2) 2 S.measure from v 0)) :=
    PiLp.continuous_apply 2 _ (0 : Fin ((m-1)+1))
  have hrow : Continuous (fun v : ASDLinearization.TargetSpace S.measure m =>
      (show Lp (NativeCoordinate 2) 2 S.measure from (WithLp.ofLp v).2 0)) :=
    hproj.comp (WithLp.continuous_snd 2 _ _)
  have hA : Continuous A := hrow.comp (continuous_subtype_val.comp Pm.continuous)
  have hslot : Continuous (fun v : ASDDomains.JetSpace S.measure 1 m =>
      (show Lp (NativeCoordinate 2) 2 S.measure from v i)) :=
    PiLp.continuous_apply 2 _ i
  have hB : Continuous B := hslot.comp (continuous_subtype_val.comp M.continuous)
  have hL (q : P) : Continuous (L q) :=
    (WithLp.continuous_snd 2 _ _).comp
      (nativeFirstRows (preferredOrientationSign G q)).continuous
  refine passAlongDenseGraph hdense A B hA hB φ L hL ?_
  intro x hx
  have hX := originalNativeSobolevSubmodule_has_exactly_the_original_carrier S 1 m
  obtain ⟨M', hCore, hM'⟩ :=
    same_regular_weight_acts_on_every_original_completed_source
      S hGeom isR hRegular endRegion hOpen hEndRegion TY hTY IY targetFrame hTarget m
      (X 1 m) hX
  have heq : (M x).val i = (M' x).val i :=
    sameSlot S hGeom m (M x) (M' x) ((hM x).trans (hM' x).symm) i
  obtain ⟨b, hb, hvdata⟩ :=
    the_realized_reference_has_those_rows_on_its_actual_dense_core S hφ hpos Y Pm hPm x hx
  obtain ⟨hv, _, _, _, T, _, hT, hp⟩ := hvdata
  obtain ⟨c, hc, hMc⟩ := hCore b
  have hxcore : x = actualOriginalCoreInSourceSubmodule S m (X 1 m) hX b :=
    Subtype.ext hb
  have hMc' : M' x = actualOriginalCoreInSourceSubmodule S m (X 1 m) hX c :=
    (congrArg M' hxcore).trans hMc
  have hcv : c.val.val = ASDLinearization.physicalVariation S.bundle S.adjoint S.atlas
      S.metricData.metric S.measure S.reference S.nativeAdjoint m φ b :=
    hc.trans (funext hv).symm
  have hTc : ∀ q t, T q t = CovariantSobolev.jetAt ASDAdjoint.AdjointModel
      S.metricData.metric S.nativeAdjoint.val c.val.val 1 q t := by
    rw [hcv]
    exact hT
  have hr := firstCoreRead S m hm c T hTc
  have hBcore : B x = (ASDDomains.jetMap S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference.val.val S.nativeAdjoint 1 m c) i := by
    change (M x).val i = _
    exact heq.trans (congrArg (fun z : X 1 m => z.val i) hMc')
  rw [hBcore]
  filter_upwards [hp, hr] with q hpq hrq
  rw [hrq]
  refine (congrArg (fun t : NativeCoordinate 2 => φ q • t) hpq.2).trans ?_
  refine (smul_inv_smul₀ (hpos q).ne' _).trans ?_
  exact (congrArg (fun z : NativePointRows => (WithLp.ofLp z).2)
    (same_native_first_rows_are_the_actual_trace_and_selfdual_exterior S T q)).symm

private theorem checkedExpected :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (_hGeom : S.GeometryConditions),
    let G := S.completion;
    let P := ASDGeometry.Complement G;
    letI := G.ambientCharts;
    letI := G.ambientManifold;
    letI := S.adjoint.fiberBundle;
    letI := S.adjoint.vectorBundle;
    letI := S.adjoint.smoothBundle;
    letI : MeasurableSpace P := borel P;
    ∀ (isR : Bool → Prop),
      KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions S isR →
      ∀ (endRegion : Bool → Set P),
        (∀ e, IsOpen (endRegion e)) →
        (∀ e q, q ∈ endRegion e ↔
          ∃ (z : KnotHolonomy.Dots.Development.ImmersedCobordism.UnitS3 × Completion.PositiveTime)
            (hz : ASDGeometry.openEndMap (d := disk) e z ∉ Set.range (Completion.surfaceMap disk)),
            1 < z.2.val ∧ ASDGeometry.endPoint G e z hz = q) →
    ∀ (TY : Submodule ℝ (ASDLinearization.TargetSpace S.measure 1)),
      (TY : Set (ASDLinearization.TargetSpace S.measure 1)) =
        ASDLinearization.TargetSet S.bundle S.adjoint S.atlas S.metricData.metric S.measure
          S.reference S.nativeAdjoint 1 →
    ∀ (IY : Lp (EuclideanSpace ℝ (Fin 12)) 2 S.measure ≃L[ℝ] TY)
      (targetFrame : P → EuclideanSpace ℝ (Fin 12) →ₗᵢ[ℝ] NativePointRows),
      (∀ f : Lp (EuclideanSpace ℝ (Fin 12)) 2 S.measure,
        (fun q => WithLp.toLp 2
          ((WithLp.ofLp (IY f : ASDLinearization.TargetSpace S.measure 1)).1 0 q,
           (WithLp.ofLp (IY f : ASDLinearization.TargetSpace S.measure 1)).2 0 q))
          =ᵐ[S.measure] fun q => targetFrame q (f q)) →
    let m := S.order;
    ∀ hm : 4 ≤ m,
    let φ := S.weight;
    ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ φ → (∀ q, 0 < φ q) →
    let X := fun p k => originalNativeSobolevSubmodule S p k;
    ∀ (Y : Submodule ℝ (ASDLinearization.TargetSpace S.measure m))
      (Pm : X 1 m →L[ℝ] Y),
      ASDLinearization.Realizes S.bundle S.adjoint S.atlas S.metricData.metric S.measure
        S.reference S.nativeAdjoint m φ 0 (X 1 m) Y Pm →
      Dense {z : X 1 m | ∃ y : Y, (z.val, y.val) ∈
        ASDLinearization.CoreGraph S.bundle S.adjoint S.atlas S.metricData.metric S.measure
          S.reference S.nativeAdjoint m φ 0} →
    ∀ M : X 1 m →L[ℝ] X 1 m,
      (∀ x, (fun q => (M x).val 0 q) =ᵐ[S.measure] fun q => φ q • (x.val 0 q)) →
    let i : Fin (m+1) := ⟨1, by omega⟩;
    let L := fun (q : P) (t : NativeCoordinate 2) =>
      (WithLp.ofLp (nativeFirstRows (preferredOrientationSign G q) t)).2;
    ∀ x : X 1 m, ∀ᵐ q ∂S.measure,
      φ q • (WithLp.ofLp (Pm x).val).2 0 q = L q ((M x).val i q) := the_exterior_zero_row_is_the_projection_of_the_first_weighted_jet.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTheExteriorZeroRowIsTheProjectionOfTheFirstWeightedJet
