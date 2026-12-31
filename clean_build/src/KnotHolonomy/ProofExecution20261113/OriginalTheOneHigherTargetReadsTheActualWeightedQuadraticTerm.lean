import KnotHolonomy.ProofExecution20261113.OriginalAnEqualOrderNativeBracketHasItsActualTwoHigherTargetRows
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherWeightOperators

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
open OriginalAnEqualOrderNativeBracketHasItsActualTwoHigherTargetRows
open scoped Topology ContDiff Manifold ENNReal NNReal BigOperators
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 300000
set_option maxHeartbeats 6000000

open private preferredOrientationSign from
  KnotHolonomy.ProofExecution20261113.OriginalASDFrozenConnectionHasTheSameCompactNativeGraphDifference

namespace KnotHolonomy.ProofExecution20261113.OriginalTheOneHigherTargetReadsTheActualWeightedQuadraticTerm

universe u

private theorem scaled_native_one_form_read
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) :
    let G := S.completion;
    let P := ASDGeometry.Complement G;
    letI := G.ambientCharts;
    letI := G.ambientManifold;
    letI := S.adjoint.fiberBundle;
    letI := S.adjoint.vectorBundle;
    letI := S.adjoint.smoothBundle;
    letI : MeasurableSpace P := borel P;
    ∀ (φ : P → ℝ) (b : ASDAdjoint.CovariantTensor S.bundle 1)
      (x z : P → NativeCoordinate 1),
      ((fun q => CovariantWeakSobolev.weightedTensor ASDAdjoint.AdjointModel
        S.metricData.metric ASDDomains.coefficientBasis (fun _ => 1) b q) =ᵐ[S.measure]
          fun q => (1 : ℝ) • x q) →
      (z =ᵐ[S.measure] fun q => φ q • x q) →
      ((fun q => CovariantWeakSobolev.weightedTensor ASDAdjoint.AdjointModel
        S.metricData.metric ASDDomains.coefficientBasis (fun _ => 1)
          (fun t : P => φ t • b t) q) =ᵐ[S.measure] fun q => (1 : ℝ) • z q) := by
  intro G P
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ := S.adjoint.fiberBundle
  let _ := S.adjoint.vectorBundle
  let _ := S.adjoint.smoothBundle
  let _ : MeasurableSpace P := borel P
  intro φ b x z hb hz
  filter_upwards [hb, hz] with q hq hMq
  have hs :
      CovariantWeakSobolev.weightedTensor ASDAdjoint.AdjointModel S.metricData.metric
        ASDDomains.coefficientBasis (fun _ => 1) (fun t : P => φ t • b t) q =
      φ q • CovariantWeakSobolev.weightedTensor ASDAdjoint.AdjointModel
        S.metricData.metric ASDDomains.coefficientBasis (fun _ => 1) b q := by
    apply WithLp.ofLp_injective 2
    funext index
    simp only [CovariantWeakSobolev.weightedTensor, WithLp.ofLp_toLp, WithLp.ofLp_smul,
      Pi.smul_apply, smul_apply, one_mul,
      CovariantSobolev.metricFiberCoefficient, map_smul, Finsupp.smul_apply,
      smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _
  rw [one_smul] at hq
  rw [one_smul]
  exact hs.trans ((congrArg (φ q • ·) hq).trans hMq.symm)

private theorem regular_weight_zero_slot :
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
    ∀ k : ℕ,
    let X := fun p k => originalNativeSobolevSubmodule S p k;
    ∃ M : X 1 k →L[ℝ] X 1 k,
      ∀ x : X 1 k, (fun q => (M x).val 0 q) =ᵐ[S.measure]
        fun q => S.weight q • (x.val 0 q) := by
  intro K disk ν omega S hGeom G P
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ := S.adjoint.fiberBundle
  let _ := S.adjoint.vectorBundle
  let _ := S.adjoint.smoothBundle
  let _ : MeasurableSpace P := borel P
  intro isR hRegular endRegion hOpen hEndRegion TY hTY IY targetFrame hTarget k X
  refine Exists.elim (same_regular_weight_acts_on_every_original_completed_source
    S hGeom isR hRegular endRegion hOpen hEndRegion TY hTY IY targetFrame hTarget k
    (X 1 k) (originalNativeSobolevSubmodule_has_exactly_the_original_carrier S 1 k)) ?_
  intro M h
  exact ⟨M, h.2⟩

private theorem scaled_native_jet :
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
    ∀ k : ℕ,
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
    ∀ (y z : X 1 k) (b : Tensor 1),
      Phys 1 k y b →
      ((fun q => z.val 0 q) =ᵐ[S.measure] fun q => S.weight q • y.val 0 q) →
      Phys 1 k z (fun q => S.weight q • b q) := by
  intro K disk ν omega S G P
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ := S.adjoint.fiberBundle
  let _ := S.adjoint.vectorBundle
  let _ := S.adjoint.smoothBundle
  let _ : MeasurableSpace P := borel P
  intro k X Tensor enc Phys y z b hb hz
  exact scaled_native_one_form_read S S.weight b
    (fun q => y.val 0 q) (fun q => z.val 0 q) hb hz

set_option maxHeartbeats 12000000 in
theorem the_one_higher_target_reads_the_actual_weighted_quadratic_term :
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
      (∀ x : X 1 k, (fun q => (M x).val 0 q) =ᵐ[S.measure]
        fun q => S.weight q • (x.val 0 q)) ∧
      ∀ (x y : X 1 k) (a b : Tensor 1),
        Phys 1 k x a → Phys 1 k y b →
        (∃ c : Tensor 2,
          (∀ (q : P) (v w : TangentSpace (𝓡 4) q),
            c q ![v,w] = originalAdjointCommutator (S.bundle.Fiber q)
              (a q ![v]) (b q ![w])) ∧
          ((fun q => WithLp.toLp 2 ((WithLp.ofLp (C x y).val).1 0 q,
            (WithLp.ofLp (C x y).val).2 0 q)) =ᵐ[S.measure]
              fun q => nativeFirstRows (preferredOrientationSign G q)
                (CovariantWeakSobolev.weightedTensor ASDAdjoint.AdjointModel
                  S.metricData.metric ASDDomains.coefficientBasis (fun _ => 1) c q))) ∧
        ∃ d : Tensor 2,
          ((fun q => WithLp.toLp 2 ((WithLp.ofLp (C (M y) y).val).1 0 q,
            (WithLp.ofLp (C (M y) y).val).2 0 q)) =ᵐ[S.measure]
              fun q => nativeFirstRows (preferredOrientationSign G q)
                (CovariantWeakSobolev.weightedTensor ASDAdjoint.AdjointModel
                  S.metricData.metric ASDDomains.coefficientBasis (fun _ => 1) d q)) ∧
          (∀ (q : P) (v : TangentSpace (𝓡 4) q), d q ![v,v] = 0) ∧
          ∀ (q : P) (v w : TangentSpace (𝓡 4) q),
              d q ![v,w] - d q ![w,v] =
                (2 * S.weight q) • originalAdjointCommutator (S.bundle.Fiber q)
                  (b q ![v]) (b q ![w]) := by
  intro K disk ν omega S hGeom q₀ G P
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ := S.adjoint.fiberBundle
  let _ := S.adjoint.vectorBundle
  let _ := S.adjoint.smoothBundle
  let _ : MeasurableSpace P := borel P
  intro isR hRegular endRegion hOpen hEndRegion TY hTY IY targetFrame hTarget
    k hk X Tensor enc Phys Y hY
  refine Exists.elim (an_equal_order_native_bracket_has_its_actual_two_higher_target_rows
    S hGeom q₀ TY hTY IY targetFrame hTarget k hk Y hY) ?_
  intro C hC
  refine Exists.elim (regular_weight_zero_slot S hGeom isR hRegular endRegion
    hOpen hEndRegion TY hTY IY targetFrame hTarget k) ?_
  intro M hM
  refine ⟨C, M, hM, ?_⟩
  intro x y a b ha hb
  constructor
  · refine Exists.elim (hC x y a b ha hb) ?_
    intro c hc
    exact ⟨c, hc.1, hc.2.1⟩
  · have hMb : Phys 1 k (M y) (fun q => S.weight q • b q) :=
      scaled_native_jet S k y (M y) b hb (hM y)
    refine Exists.elim (hC (M y) y (fun q => S.weight q • b q) b hMb hb) ?_
    intro d hd
    exact ⟨d, hd.2.1, hd.2.2 S.weight rfl⟩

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
      (∀ x : X 1 k, (fun q => (M x).val 0 q) =ᵐ[S.measure]
        fun q => S.weight q • (x.val 0 q)) ∧
      ∀ (x y : X 1 k) (a b : Tensor 1),
        Phys 1 k x a → Phys 1 k y b →
        (∃ c : Tensor 2,
          (∀ (q : P) (v w : TangentSpace (𝓡 4) q),
            c q ![v,w] = originalAdjointCommutator (S.bundle.Fiber q)
              (a q ![v]) (b q ![w])) ∧
          ((fun q => WithLp.toLp 2 ((WithLp.ofLp (C x y).val).1 0 q,
            (WithLp.ofLp (C x y).val).2 0 q)) =ᵐ[S.measure]
              fun q => nativeFirstRows (preferredOrientationSign G q)
                (CovariantWeakSobolev.weightedTensor ASDAdjoint.AdjointModel
                  S.metricData.metric ASDDomains.coefficientBasis (fun _ => 1) c q))) ∧
        ∃ d : Tensor 2,
          ((fun q => WithLp.toLp 2 ((WithLp.ofLp (C (M y) y).val).1 0 q,
            (WithLp.ofLp (C (M y) y).val).2 0 q)) =ᵐ[S.measure]
              fun q => nativeFirstRows (preferredOrientationSign G q)
                (CovariantWeakSobolev.weightedTensor ASDAdjoint.AdjointModel
                  S.metricData.metric ASDDomains.coefficientBasis (fun _ => 1) d q)) ∧
          (∀ (q : P) (v : TangentSpace (𝓡 4) q), d q ![v,v] = 0) ∧
          ∀ (q : P) (v w : TangentSpace (𝓡 4) q),
              d q ![v,w] - d q ![w,v] =
                (2 * S.weight q) • originalAdjointCommutator (S.bundle.Fiber q)
                  (b q ![v]) (b q ![w]) := the_one_higher_target_reads_the_actual_weighted_quadratic_term.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTheOneHigherTargetReadsTheActualWeightedQuadraticTerm
