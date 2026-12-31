import KnotHolonomy.ProofExecution20261113.OriginalTheActualWeightedQuadraticCorrectionHasZeroScalarAndTheSignedPhysicalRows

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
open OriginalTheActualWeightedQuadraticCorrectionHasZeroScalarAndTheSignedPhysicalRows
open scoped Topology ContDiff Manifold ENNReal NNReal BigOperators
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 300000
set_option maxHeartbeats 90000000

open private tracePart antisymmetricPart from
  KnotHolonomy.ProofExecution20261113.OriginalASDFrozenNativeCutoffHasItsActualTwoCompactCommutatorRows

namespace KnotHolonomy.ProofExecution20261113.OriginalOneHighRightHandSideHasBothCorrectedPhysicalRows

universe u

private theorem readDifference
    {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω}
    (p : ℕ) (a b c : Lp (NativeCoordinate p) 2 μ) :
    ∀ᵐ q ∂μ, (a - (b + (1 / 2 : ℝ) • c)) q =
      a q - (b q + (1 / 2 : ℝ) • c q) := by
  filter_upwards [Lp.coeFn_sub a (b + (1 / 2 : ℝ) • c),
    Lp.coeFn_add b ((1 / 2 : ℝ) • c), Lp.coeFn_smul (1 / 2 : ℝ) c] with q hs ha hm
  exact hs.trans (congrArg (fun z => a q - z)
    (ha.trans (congrArg (fun z => b q + z) hm)))

theorem one_high_right_hand_side_has_both_corrected_physical_rows :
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
      let val : ∀ p : ℕ, Tensor p → P → NativeCoordinate p := fun p T q =>
        CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel
          S.metricData.metric q ASDDomains.coefficientBasis (T q);
      let sd := fun (T : Tensor 2) (q : P) =>
        (ASDClosedGraph.selfDualPart S.bundle S.metricData.metric
          (fun z => antisymmetricPart (T z)) q).toContinuousMultilinearMap;
      let Tr := originalScalarMetricTrace S.bundle S.metricData.metric;
      ∀ (x y : X 1 k) (a b : Tensor 1),
        Phys 1 k x a → Phys 1 k y b →
        ∀ (b₀ : Y) (r : Lp (NativeCoordinate 0) 2 S.measure),
          (WithLp.ofLp b₀.val).1 0 = -r →
          (WithLp.ofLp b₀.val).2 0 = 0 →
        let u := C (x + (1 / 2 : ℝ) • M y) y;
        let t := b₀ - u;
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
            (WithLp.ofLp t.val).1 0 q = -r q - val 0 (-Tr c) q ∧
            (WithLp.ofLp t.val).2 0 q =
              -(val 2 (sd c) q + (1 / 2 : ℝ) • val 2 (sd d) q) := by
  intro K disk ν omega S hGeom q₀ G P
  let := G.ambientCharts
  let := G.ambientManifold
  let := S.adjoint.fiberBundle
  let := S.adjoint.vectorBundle
  let := S.adjoint.smoothBundle
  let : MeasurableSpace P := borel P
  intro isR hRegular endRegion hOpen hEndRegion TY hTY IY targetFrame hTarget
    k hk X Tensor enc Phys Y hY
  obtain ⟨C, M, hCM⟩ :=
    the_actual_weighted_quadratic_correction_has_zero_scalar_and_the_signed_physical_rows
      S hGeom q₀ isR hRegular endRegion hOpen hEndRegion TY hTY IY targetFrame hTarget k hk Y hY
  refine ⟨C, M, ?_⟩
  intro val sd Tr x y a b ha hb b₀ r h0 h2 u t
  obtain ⟨c, d, hc, hdiag, hswap, htr, hrows⟩ := hCM x y a b ha hb
  refine ⟨c, d, hc, hdiag, hswap, htr, ?_⟩
  have hu : u = C x y + (1 / 2 : ℝ) • C (M y) y := by
    have hcmap : C (x + (1 / 2 : ℝ) • M y) = C x + (1 / 2 : ℝ) • C (M y) :=
      (map_add C x ((1 / 2 : ℝ) • M y)).trans
        (congrArg (fun w => C x + w) (map_smul C (1 / 2 : ℝ) (M y)))
    exact congrArg (fun w : X 1 k →L[ℝ] Y => w y) hcmap
  let R0 : Y → Lp (NativeCoordinate 0) 2 S.measure := fun z => (WithLp.ofLp z.val).1 0
  let R2 : Y → Lp (NativeCoordinate 2) 2 S.measure := fun z => (WithLp.ofLp z.val).2 0
  have ht0 : R0 t = -r - (R0 (C x y) + (1 / 2 : ℝ) • R0 (C (M y) y)) := by
    dsimp only [t]
    rw [hu]
    exact congrArg (fun z : Lp (NativeCoordinate 0) 2 S.measure =>
      z - (R0 (C x y) + (1 / 2 : ℝ) • R0 (C (M y) y))) h0
  have ht2 : R2 t = 0 - (R2 (C x y) + (1 / 2 : ℝ) • R2 (C (M y) y)) := by
    dsimp only [t]
    rw [hu]
    exact congrArg (fun z : Lp (NativeCoordinate 2) 2 S.measure =>
      z - (R2 (C x y) + (1 / 2 : ℝ) • R2 (C (M y) y))) h2
  have hz : ∀ᵐ q ∂S.measure, (0 : Lp (NativeCoordinate 2) 2 S.measure) q = 0 :=
    Lp.coeFn_zero (NativeCoordinate 2) 2 S.measure
  filter_upwards [hrows, Lp.coeFn_neg r, hz,
    readDifference 0 (-r) (R0 (C x y)) (R0 (C (M y) y)),
    readDifference 2 0 (R2 (C x y)) (R2 (C (M y) y))] with q hq hr hzero hs he
  change R0 (C x y) q = val 0 (-Tr c) q ∧ R2 (C x y) q = val 2 (sd c) q ∧
    R0 (C (M y) y) q = 0 ∧ R2 (C (M y) y) q = val 2 (sd d) q at hq
  obtain ⟨hc0, hc2, hd0, hd2⟩ := hq
  change (-r) q = -r q at hr
  change R0 t q = -r q - val 0 (-Tr c) q ∧
    R2 t q = -(val 2 (sd c) q + (1 / 2 : ℝ) • val 2 (sd d) q)
  constructor
  · rw [ht0, hs, hr, hc0, hd0, smul_zero, add_zero]
  · rw [ht2, he, hzero, hc2, hd2, zero_sub]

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
      let val : ∀ p : ℕ, Tensor p → P → NativeCoordinate p := fun p T q =>
        CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel
          S.metricData.metric q ASDDomains.coefficientBasis (T q);
      let sd := fun (T : Tensor 2) (q : P) =>
        (ASDClosedGraph.selfDualPart S.bundle S.metricData.metric
          (fun z => antisymmetricPart (T z)) q).toContinuousMultilinearMap;
      let Tr := originalScalarMetricTrace S.bundle S.metricData.metric;
      ∀ (x y : X 1 k) (a b : Tensor 1),
        Phys 1 k x a → Phys 1 k y b →
        ∀ (b₀ : Y) (r : Lp (NativeCoordinate 0) 2 S.measure),
          (WithLp.ofLp b₀.val).1 0 = -r →
          (WithLp.ofLp b₀.val).2 0 = 0 →
        let u := C (x + (1 / 2 : ℝ) • M y) y;
        let t := b₀ - u;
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
            (WithLp.ofLp t.val).1 0 q = -r q - val 0 (-Tr c) q ∧
            (WithLp.ofLp t.val).2 0 q =
              -(val 2 (sd c) q + (1 / 2 : ℝ) • val 2 (sd d) q) := one_high_right_hand_side_has_both_corrected_physical_rows.{u}

end KnotHolonomy.ProofExecution20261113.OriginalOneHighRightHandSideHasBothCorrectedPhysicalRows
