import KnotHolonomy.ProofExecution20261113.OriginalOneHighRightHandSideHasBothCorrectedPhysicalRows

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
open OriginalOneHighRightHandSideHasBothCorrectedPhysicalRows
open scoped Topology ContDiff Manifold ENNReal NNReal BigOperators
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 300000
set_option maxHeartbeats 90000000

open private antisymmetricPart antisymmetricPart_read from
  KnotHolonomy.ProofExecution20261113.OriginalASDFrozenNativeCutoffHasItsActualTwoCompactCommutatorRows

namespace KnotHolonomy.ProofExecution20261113.OriginalTheTwoCorrectedRowsAreTheActualRestrictionsOfHigherForcing

universe u

/-- Agreement on ordered pairs determines a two-tensor. -/
private theorem ordered_pair_ext :
    ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion
    let P := ASDGeometry.Complement G
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    let Tensor := ASDAdjoint.CovariantTensor S.bundle
    ∀ c c₀ : Tensor 2,
      (∀ (q : P) (v w : TangentSpace (𝓡 4) q), c q ![v,w] = c₀ q ![v,w]) →
      c = c₀ := by
  intro K disk ν omega S G P
  let := G.ambientCharts
  let := G.ambientManifold
  let := S.adjoint.fiberBundle
  let := S.adjoint.vectorBundle
  let := S.adjoint.smoothBundle
  intro Tensor c c₀ h
  funext q
  apply ContinuousMultilinearMap.ext
  intro z
  have hz : z = ![z 0, z 1] := by
    funext i
    fin_cases i <;> rfl
  rw [hz]
  exact h q (z 0) (z 1)

/-- The second correction is only read after antisymmetrization.
Its symmetric part, including its trace, is immaterial. -/
private theorem self_dual_of_swapped_difference :
    ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion
    let P := ASDGeometry.Complement G
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    let Tensor := ASDAdjoint.CovariantTensor S.bundle
    let sd := fun (T : Tensor 2) (q : P) =>
      (ASDClosedGraph.selfDualPart S.bundle S.metricData.metric
        (fun z => antisymmetricPart (T z)) q).toContinuousMultilinearMap
    ∀ d d₀ : Tensor 2,
      (∀ (q : P) (v w : TangentSpace (𝓡 4) q),
        d q ![v,w] - d q ![w,v] = d₀ q ![v,w] - d₀ q ![w,v]) →
      sd d = sd d₀ := by
  intro K disk ν omega S G P
  let := G.ambientCharts
  let := G.ambientManifold
  let := S.adjoint.fiberBundle
  let := S.adjoint.vectorBundle
  let := S.adjoint.smoothBundle
  intro Tensor sd d d₀ h
  have halt : (fun q => antisymmetricPart (d q)) =
      (fun q => antisymmetricPart (d₀ q)) := by
    funext q
    apply ContinuousAlternatingMap.ext
    intro z
    have hz : z = ![z 0, z 1] := by
      funext i
      fin_cases i <;> rfl
    rw [hz, antisymmetricPart_read, antisymmetricPart_read]
    exact h q (z 0) (z 1)
  funext q
  change (ASDClosedGraph.selfDualPart S.bundle S.metricData.metric
    (fun z => antisymmetricPart (d z)) q).toContinuousMultilinearMap =
    (ASDClosedGraph.selfDualPart S.bundle S.metricData.metric
    (fun z => antisymmetricPart (d₀ z)) q).toContinuousMultilinearMap
  rw [halt]

/-- At order zero the sole slot suffices to identify a restriction. -/
private theorem zero_order_restriction_from_one_read :
  ∀ {K : Representative} {d : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} d ν omega),
    let P := ASDGeometry.Complement S.completion
    letI : MeasurableSpace P := borel P
    let μ := S.measure
    ∀ (p k : ℕ) (a : ASDDomains.JetSpace μ p 0) (b : ASDDomains.JetSpace μ p k),
      (⇑(b 0) =ᵐ[μ] ⇑(a 0)) →
      a = actualOriginalJetRestriction S p 0 k (Nat.zero_le k) b := by
  intro K d ν omega S P
  let : MeasurableSpace P := borel P
  intro μ p k a b h
  have hv : actualOriginalJetRestriction S p 0 k (Nat.zero_le k) b 0 = b 0 := by
    rw [actual_original_jet_restriction_value]
    rfl
  apply WithLp.ofLp_injective 2
  funext i
  have hi : i = 0 := Fin.ext (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ i.isLt))
  subst i
  change a 0 = actualOriginalJetRestriction S p 0 k (Nat.zero_le k) b 0
  exact (Lp.ext h.symm).trans hv.symm

/-- Take both witnesses from one and the same higher target. -/
private theorem restrict_target :
    ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion
    let P := ASDGeometry.Complement G
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    letI : MeasurableSpace P := borel P
    ∀ (k : ℕ) (TY : Submodule ℝ (ASDLinearization.TargetSpace S.measure 1))
      (Y : Submodule ℝ (ASDLinearization.TargetSpace S.measure (k+1))),
      (Y : Set (ASDLinearization.TargetSpace S.measure (k+1))) =
        ASDLinearization.TargetSet S.bundle S.adjoint S.atlas S.metricData.metric S.measure
          S.reference S.nativeAdjoint (k+1) →
    ∀ (low : TY) (t : Y),
      (∀ᵐ q ∂S.measure,
        (WithLp.ofLp t.val).1 0 q = (WithLp.ofLp low.val).1 0 q ∧
        (WithLp.ofLp t.val).2 0 q = (WithLp.ofLp low.val).2 0 q) →
        ∃ (f0 : ASDDomains.Sobolev S.bundle S.adjoint S.atlas S.metricData.metric
            S.measure S.reference.val.val S.nativeAdjoint 0 k)
          (f2 : ASDDomains.Sobolev S.bundle S.adjoint S.atlas S.metricData.metric
            S.measure S.reference.val.val S.nativeAdjoint 2 k),
          low.val = WithLp.toLp 2
            (actualOriginalJetRestriction S 0 0 k (Nat.zero_le k) f0.val,
             actualOriginalJetRestriction S 2 0 k (Nat.zero_le k) f2.val) := by
  intro K disk ν omega S G P
  let := G.ambientCharts
  let := G.ambientManifold
  let := S.adjoint.fiberBundle
  let := S.adjoint.vectorBundle
  let := S.adjoint.smoothBundle
  let : MeasurableSpace P := borel P
  intro k TY Y hY low t h
  have ht : t.val ∈ ASDLinearization.TargetSet S.bundle S.adjoint S.atlas
      S.metricData.metric S.measure S.reference S.nativeAdjoint (k+1) := by
    rw [← hY]
    exact t.property
  let f0 : ASDDomains.Sobolev S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference.val.val S.nativeAdjoint 0 k :=
    ⟨(WithLp.ofLp t.val).1,
      actual_original_target_scalar_jet_mem_sobolev_set S (k+1) t.val ht⟩
  let f2 : ASDDomains.Sobolev S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference.val.val S.nativeAdjoint 2 k :=
    ⟨(WithLp.ofLp t.val).2,
      actual_original_target_two_form_jet_mem_sobolev_set S (k+1) t.val ht⟩
  refine ⟨f0, f2, ?_⟩
  apply WithLp.ofLp_injective 2
  apply Prod.ext
  · apply zero_order_restriction_from_one_read S 0 k (WithLp.ofLp low.val).1 f0.val
    filter_upwards [h] with q hq
    exact hq.1
  · apply zero_order_restriction_from_one_read S 2 k (WithLp.ofLp low.val).2 f2.val
    filter_upwards [h] with q hq
    exact hq.2

theorem the_two_corrected_rows_are_the_actual_restrictions_of_higher_forcing :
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
      let val (p : ℕ) (T : Tensor p) (q : P) : NativeCoordinate p :=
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
        ∀ (low : TY) (c₀ d₀ : Tensor 2),
          (∀ (q : P) (v w : TangentSpace (𝓡 4) q),
            c₀ q ![v,w] = originalAdjointCommutator (S.bundle.Fiber q)
              (a q ![v]) (b q ![w])) →
          (∀ (q : P) (v w : TangentSpace (𝓡 4) q),
              d₀ q ![v,w] - d₀ q ![w,v] =
                (2 * S.weight q) • originalAdjointCommutator (S.bundle.Fiber q)
                  (b q ![v]) (b q ![w])) →
          (∀ᵐ q ∂S.measure,
            (WithLp.ofLp low.val).1 0 q = -r q - val 0 (-Tr c₀) q ∧
            (WithLp.ofLp low.val).2 0 q =
              -(val 2 (sd c₀) q + (1 / 2 : ℝ) • val 2 (sd d₀) q)) →
        ∃ (f0 : ASDDomains.Sobolev S.bundle S.adjoint S.atlas S.metricData.metric
            S.measure S.reference.val.val S.nativeAdjoint 0 k)
          (f2 : ASDDomains.Sobolev S.bundle S.adjoint S.atlas S.metricData.metric
            S.measure S.reference.val.val S.nativeAdjoint 2 k),
          low.val = WithLp.toLp 2
            (actualOriginalJetRestriction S 0 0 k (Nat.zero_le k) f0.val,
             actualOriginalJetRestriction S 2 0 k (Nat.zero_le k) f2.val) := by
  intro K disk ν omega S hGeom q₀ G P
  let := G.ambientCharts
  let := G.ambientManifold
  let := S.adjoint.fiberBundle
  let := S.adjoint.vectorBundle
  let := S.adjoint.smoothBundle
  let : MeasurableSpace P := borel P
  intro isR hRegular endRegion hOpen hEndRegion TY hTY IY targetFrame hTarget
    k hk X Tensor enc Phys Y hY
    val sd Tr x y a b ha hb b₀ r h0 h2 low c₀ d₀ hc₀ hd₀ hlow
  obtain ⟨C, M, hCM⟩ :=
    one_high_right_hand_side_has_both_corrected_physical_rows
      S hGeom q₀ isR hRegular endRegion hOpen hEndRegion TY hTY IY targetFrame hTarget k hk Y hY
  let u := C (x + (1 / 2 : ℝ) • M y) y
  let t := b₀ - u
  obtain ⟨c, d, hc, _, hd, _, hrows⟩ := hCM x y a b ha hb b₀ r h0 h2
  have hfirst : c = c₀ :=
    ordered_pair_ext S c c₀ fun q v w => (hc q v w).trans (hc₀ q v w).symm
  have hsecond : sd d = sd d₀ :=
    self_dual_of_swapped_difference S d d₀ fun q v w =>
      (hd q v w).trans (hd₀ q v w).symm
  apply restrict_target S k TY Y hY low t
  filter_upwards [hrows, hlow] with q hq hl
  have hscalar : (WithLp.ofLp t.val).1 0 q = -r q - val 0 (-Tr c) q := hq.1
  have htwo : (WithLp.ofLp t.val).2 0 q =
      -(val 2 (sd c) q + (1 / 2 : ℝ) • val 2 (sd d) q) := hq.2
  rw [hfirst] at hscalar
  rw [hfirst, hsecond] at htwo
  exact ⟨hscalar.trans hl.1.symm, htwo.trans hl.2.symm⟩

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
      let val (p : ℕ) (T : Tensor p) (q : P) : NativeCoordinate p :=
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
        ∀ (low : TY) (c₀ d₀ : Tensor 2),
          (∀ (q : P) (v w : TangentSpace (𝓡 4) q),
            c₀ q ![v,w] = originalAdjointCommutator (S.bundle.Fiber q)
              (a q ![v]) (b q ![w])) →
          (∀ (q : P) (v w : TangentSpace (𝓡 4) q),
              d₀ q ![v,w] - d₀ q ![w,v] =
                (2 * S.weight q) • originalAdjointCommutator (S.bundle.Fiber q)
                  (b q ![v]) (b q ![w])) →
          (∀ᵐ q ∂S.measure,
            (WithLp.ofLp low.val).1 0 q = -r q - val 0 (-Tr c₀) q ∧
            (WithLp.ofLp low.val).2 0 q =
              -(val 2 (sd c₀) q + (1 / 2 : ℝ) • val 2 (sd d₀) q)) →
        ∃ (f0 : ASDDomains.Sobolev S.bundle S.adjoint S.atlas S.metricData.metric
            S.measure S.reference.val.val S.nativeAdjoint 0 k)
          (f2 : ASDDomains.Sobolev S.bundle S.adjoint S.atlas S.metricData.metric
            S.measure S.reference.val.val S.nativeAdjoint 2 k),
          low.val = WithLp.toLp 2
            (actualOriginalJetRestriction S 0 0 k (Nat.zero_le k) f0.val,
             actualOriginalJetRestriction S 2 0 k (Nat.zero_le k) f2.val) := the_two_corrected_rows_are_the_actual_restrictions_of_higher_forcing.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTheTwoCorrectedRowsAreTheActualRestrictionsOfHigherForcing
