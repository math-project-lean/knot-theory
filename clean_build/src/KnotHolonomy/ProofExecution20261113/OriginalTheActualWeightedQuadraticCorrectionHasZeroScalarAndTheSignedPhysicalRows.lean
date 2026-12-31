import KnotHolonomy.ProofExecution20261113.OriginalTheOneHigherTargetReadsTheActualWeightedQuadraticTerm
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002RealizationDifferentialRows
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002LowRealizations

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
open OriginalTheOneHigherTargetReadsTheActualWeightedQuadraticTerm
open scoped Topology ContDiff Manifold ENNReal NNReal BigOperators
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 300000
set_option maxHeartbeats 90000000

open OriginalASDRegularSourcePRO002RealizationSmoothDifferential
open private preferredOrientationSign from
  KnotHolonomy.ProofExecution20261113.OriginalASDFrozenConnectionHasTheSameCompactNativeGraphDifference

open private tracePart antisymmetricPart from
  KnotHolonomy.ProofExecution20261113.OriginalASDFrozenNativeCutoffHasItsActualTwoCompactCommutatorRows

namespace KnotHolonomy.ProofExecution20261113.OriginalTheActualWeightedQuadraticCorrectionHasZeroScalarAndTheSignedPhysicalRows

universe u

private theorem signedRows
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    ∀ (T : ASDAdjoint.CovariantTensor S.bundle 2) (q : ASDGeometry.Complement S.completion),
      let val := fun (p : ℕ) (U : ASDAdjoint.CovariantTensor S.bundle p) =>
        CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel
          S.metricData.metric q ASDDomains.coefficientBasis (U q)
      let A : ASDClosedGraph.TwoForm S.bundle := fun z => antisymmetricPart (T z)
      nativeFirstRows (preferredOrientationSign S.completion q)
        (CovariantWeakSobolev.weightedTensor ASDAdjoint.AdjointModel
          S.metricData.metric ASDDomains.coefficientBasis (fun _ => 1) T q) =
        WithLp.toLp 2
          (val 0 (-originalScalarMetricTrace S.bundle S.metricData.metric T),
           val 2 (fun z =>
            (ASDClosedGraph.selfDualPart S.bundle S.metricData.metric A z).toContinuousMultilinearMap)) := by
  let := S.completion.ambientCharts
  let := S.completion.ambientManifold
  let := S.adjoint.fiberBundle
  let := S.adjoint.vectorBundle
  let := S.adjoint.smoothBundle
  intro T q val A
  have hw : CovariantWeakSobolev.weightedTensor ASDAdjoint.AdjointModel
      S.metricData.metric ASDDomains.coefficientBasis (fun _ => 1) T q = val 2 T := by
    apply PiLp.ext
    intro i
    exact one_mul _
  rw [hw, ← same_physical_trace_is_negative_original_scalar_trace S T]
  exact same_native_first_rows_are_the_actual_trace_and_selfdual_exterior S T q

private theorem traceOfZeroDiagonal
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    ∀ (d : ASDAdjoint.CovariantTensor S.bundle 2),
      (∀ (q : ASDGeometry.Complement S.completion) (v : TangentSpace (𝓡 4) q),
        d q ![v,v] = 0) →
      originalScalarMetricTrace S.bundle S.metricData.metric d = 0 := by
  let := S.completion.ambientCharts
  let := S.completion.ambientManifold
  intro d hd
  funext q
  apply ContinuousMultilinearMap.ext
  intro w
  change -(∑ i : Fin 4, d q ![CovariantSobolev.metricFrame S.metricData.metric q i,
    CovariantSobolev.metricFrame S.metricData.metric q i]) = 0
  simp only [hd, Finset.sum_const_zero, neg_zero]

theorem the_actual_weighted_quadratic_correction_has_zero_scalar_and_the_signed_physical_rows :
    ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (_hGeom : S.GeometryConditions)
    (_q₀ : ASDGeometry.Complement S.completion),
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
    ∀ (k : ℕ) (_hk : 4 ≤ k),
    let X := fun p k => originalNativeSobolevSubmodule S p k;
    let Tensor := ASDAdjoint.CovariantTensor S.bundle;
    let enc := fun p k (x : X p k) =>
      (⟨x.val,by
        rw [← originalNativeSobolevSubmodule_has_exactly_the_original_carrier S p k]
        exact x.property⟩ : ASDDomains.Sobolev S.bundle S.adjoint S.atlas
          S.metricData.metric S.measure S.reference.val.val S.nativeAdjoint p k);
    let Phys := fun p k (x : X p k) (a : Tensor p) =>
      ASDDomains.PhysicalRealization S.bundle S.adjoint S.atlas S.metricData.metric
        S.measure S.reference.val.val S.nativeAdjoint p k (fun _ => 1) (enc p k x) a;
    ∀ Y : Submodule ℝ (ASDLinearization.TargetSpace S.measure (k+1)),
      (Y : Set (ASDLinearization.TargetSpace S.measure (k+1))) =
        ASDLinearization.TargetSet S.bundle S.adjoint S.atlas S.metricData.metric S.measure
          S.reference S.nativeAdjoint (k+1) →
    ∃ C : X 1 k →L[ℝ] X 1 k →L[ℝ] Y,
    ∃ M : X 1 k →L[ℝ] X 1 k,
      let val := fun (p : ℕ) (T : Tensor p) (q : P) =>
        CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel
          S.metricData.metric q ASDDomains.coefficientBasis (T q);
      let sd := fun (T : Tensor 2) (q : P) =>
        (ASDClosedGraph.selfDualPart S.bundle S.metricData.metric
          (fun z => antisymmetricPart (T z)) q).toContinuousMultilinearMap;
      let Tr := originalScalarMetricTrace S.bundle S.metricData.metric;
      ∀ (x y : X 1 k) (a b : Tensor 1),
        Phys 1 k x a → Phys 1 k y b →
        ∃ c d : Tensor 2,
          (∀ (q : P) (v w : TangentSpace (𝓡 4) q),
            c q ![v,w] = originalAdjointCommutator (S.bundle.Fiber q)
              (a q ![v]) (b q ![w])) ∧
          (∀ (q : P) (v : TangentSpace (𝓡 4) q), d q ![v,v] = 0) ∧
          (∀ (q : P) (v w : TangentSpace (𝓡 4) q),
              d q ![v,w] - d q ![w,v] =
                (2 * S.weight q) • originalAdjointCommutator (S.bundle.Fiber q)
                  (b q ![v]) (b q ![w])) ∧
          Tr d = 0 ∧
          ∀ᵐ q ∂S.measure,
            (WithLp.ofLp (C x y).val).1 0 q = val 0 (-Tr c) q ∧
            (WithLp.ofLp (C x y).val).2 0 q = val 2 (sd c) q ∧
            (WithLp.ofLp (C (M y) y).val).1 0 q = 0 ∧
            (WithLp.ofLp (C (M y) y).val).2 0 q = val 2 (sd d) q := by
  intro K disk ν omega S hGeom q₀ G P
  let := G.ambientCharts
  let := G.ambientManifold
  let := S.adjoint.fiberBundle
  let := S.adjoint.vectorBundle
  let := S.adjoint.smoothBundle
  let : MeasurableSpace P := borel P
  intro isR hRegular endRegion hOpen hEndRegion TY hTY IY targetFrame hTarget
    k hk X Tensor enc Phys Y hY
  obtain ⟨C, M, _, hCM⟩ :=
    the_one_higher_target_reads_the_actual_weighted_quadratic_term
      S hGeom q₀ isR hRegular endRegion hOpen hEndRegion TY hTY IY targetFrame hTarget k hk Y hY
  refine ⟨C, M, ?_⟩
  intro val sd Tr x y a b ha hb
  obtain ⟨⟨c, hc, hrows⟩, d, hdrows, hdiag, hswap⟩ := hCM x y a b ha hb
  have htr : Tr d = 0 := traceOfZeroDiagonal S d hdiag
  refine ⟨c, d, hc, hdiag, hswap, htr, ?_⟩
  filter_upwards [hrows, hdrows] with q hq hq'
  have hpair := hq.trans (signedRows S c q)
  have hpair' := hq'.trans (signedRows S d q)
  have hz : val 0 (-Tr d) q = 0 := by
    rw [htr, neg_zero]
    exact map_zero (CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel
      S.metricData.metric q ASDDomains.coefficientBasis (p := 0) (V := ASDAdjoint.Fiber S.bundle))
  have hd0 : (WithLp.ofLp (C (M y) y).val).1 0 q = val 0 (-Tr d) q :=
    congrArg (fun z : NativePointRows => (WithLp.ofLp z).1) hpair'
  exact ⟨congrArg (fun z : NativePointRows => (WithLp.ofLp z).1) hpair,
    congrArg (fun z : NativePointRows => (WithLp.ofLp z).2) hpair,
    hd0.trans hz, congrArg (fun z : NativePointRows => (WithLp.ofLp z).2) hpair'⟩

private theorem checkedExpected :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (_hGeom : S.GeometryConditions)
    (_q₀ : ASDGeometry.Complement S.completion),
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
    ∀ (k : ℕ) (_hk : 4 ≤ k),
    let X := fun p k => originalNativeSobolevSubmodule S p k;
    let Tensor := ASDAdjoint.CovariantTensor S.bundle;
    let enc := fun p k (x : X p k) =>
      (⟨x.val,by
        rw [← originalNativeSobolevSubmodule_has_exactly_the_original_carrier S p k]
        exact x.property⟩ : ASDDomains.Sobolev S.bundle S.adjoint S.atlas
          S.metricData.metric S.measure S.reference.val.val S.nativeAdjoint p k);
    let Phys := fun p k (x : X p k) (a : Tensor p) =>
      ASDDomains.PhysicalRealization S.bundle S.adjoint S.atlas S.metricData.metric
        S.measure S.reference.val.val S.nativeAdjoint p k (fun _ => 1) (enc p k x) a;
    ∀ Y : Submodule ℝ (ASDLinearization.TargetSpace S.measure (k+1)),
      (Y : Set (ASDLinearization.TargetSpace S.measure (k+1))) =
        ASDLinearization.TargetSet S.bundle S.adjoint S.atlas S.metricData.metric S.measure
          S.reference S.nativeAdjoint (k+1) →
    ∃ C : X 1 k →L[ℝ] X 1 k →L[ℝ] Y,
    ∃ M : X 1 k →L[ℝ] X 1 k,
      let val := fun (p : ℕ) (T : Tensor p) (q : P) =>
        CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel
          S.metricData.metric q ASDDomains.coefficientBasis (T q);
      let sd := fun (T : Tensor 2) (q : P) =>
        (ASDClosedGraph.selfDualPart S.bundle S.metricData.metric
          (fun z => antisymmetricPart (T z)) q).toContinuousMultilinearMap;
      let Tr := originalScalarMetricTrace S.bundle S.metricData.metric;
      ∀ (x y : X 1 k) (a b : Tensor 1),
        Phys 1 k x a → Phys 1 k y b →
        ∃ c d : Tensor 2,
          (∀ (q : P) (v w : TangentSpace (𝓡 4) q),
            c q ![v,w] = originalAdjointCommutator (S.bundle.Fiber q)
              (a q ![v]) (b q ![w])) ∧
          (∀ (q : P) (v : TangentSpace (𝓡 4) q), d q ![v,v] = 0) ∧
          (∀ (q : P) (v w : TangentSpace (𝓡 4) q),
              d q ![v,w] - d q ![w,v] =
                (2 * S.weight q) • originalAdjointCommutator (S.bundle.Fiber q)
                  (b q ![v]) (b q ![w])) ∧
          Tr d = 0 ∧
          ∀ᵐ q ∂S.measure,
            (WithLp.ofLp (C x y).val).1 0 q = val 0 (-Tr c) q ∧
            (WithLp.ofLp (C x y).val).2 0 q = val 2 (sd c) q ∧
            (WithLp.ofLp (C (M y) y).val).1 0 q = 0 ∧
            (WithLp.ofLp (C (M y) y).val).2 0 q = val 2 (sd d) q := the_actual_weighted_quadratic_correction_has_zero_scalar_and_the_signed_physical_rows.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTheActualWeightedQuadraticCorrectionHasZeroScalarAndTheSignedPhysicalRows
