import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherNormalizedFirstCore
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherNativeTargetCore
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherNativeProjectionRows
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002RealizationTransport

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm
open scoped Topology ContDiff Manifold BigOperators ENNReal InnerProductSpace
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 300000

section HigherRealizationFragment1
/- Exact original native target return from the actual all-order Hodge rows.
The all-order physical row identity is a named input here, to be supplied by
the same original covariant-jet theorem rather than assumed by SOURCE. -/
open private preferredOrientationSign from
  KnotHolonomy.ProofExecution20261113.OriginalASDFrozenConnectionHasTheSameCompactNativeGraphDifference
open private antisymmetricPart from
  KnotHolonomy.ProofExecution20261113.OriginalASDFrozenNativeCutoffHasItsActualTwoCompactCommutatorRows

namespace KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherNativeTargetReturn

open OriginalASDRegularSourcePRO002RealizationDifferentialRows
open OriginalASDRegularSourcePRO002HigherOrientationMeasurability
open OriginalASDRegularSourcePRO002HigherNativeSlotReindex
open OriginalASDRegularSourcePRO002HigherNativeHodgeCompletion
open OriginalASDRegularSourcePRO002HigherNativeTargetProjection
open OriginalASDRegularSourcePRO002HigherNativeProjectionReads
open OriginalASDRegularSourcePRO002HigherNativePhysicalTraceJets

universe u

/-- The same actual all-order physical Hodge rows and the original low IY
construct a bounded return from the original rank-two completion to the
original high target, with its unchanged physical zero-row formula. -/
theorem same_actual_all_order_hodge_rows_supply_the_original_high_target_return
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hGeom : S.GeometryConditions) :
    let G := S.completion;
    let P := ASDGeometry.Complement G;
    letI := G.ambientCharts;
    letI := G.ambientManifold;
    letI := S.adjoint.fiberBundle;
    letI := S.adjoint.vectorBundle;
    letI := S.adjoint.smoothBundle;
    letI : MeasurableSpace P := borel P;
    (∀ (T : ASDAdjoint.CovariantTensor S.bundle 2),
      CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T →
      ∀ (j : ℕ) (q : P),
        CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric
          S.nativeAdjoint.val ASDDomains.coefficientBasis (fun _ => 1)
          (fun q => (ASDClosedGraph.selfDualPart S.bundle S.metricData.metric
            (fun z => antisymmetricPart (T z)) q).toContinuousMultilinearMap) j q =
          sameNativeSelfdualAlternatingRows j (preferredOrientationSign G q)
            (CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric
              S.nativeAdjoint.val ASDDomains.coefficientBasis (fun _ => 1) T j q)) →
    ∀ (TY₁ : Submodule ℝ (ASDLinearization.TargetSpace S.measure 1))
      (hTY₁ : (TY₁ : Set (ASDLinearization.TargetSpace S.measure 1)) =
        ASDLinearization.TargetSet S.bundle S.adjoint S.atlas S.metricData.metric S.measure
          S.reference S.nativeAdjoint 1)
      (IY : Lp (EuclideanSpace ℝ (Fin 12)) 2 S.measure ≃L[ℝ] TY₁)
      (targetFrame : P → EuclideanSpace ℝ (Fin 12) →ₗᵢ[ℝ] NativePointRows),
      (∀ f : Lp (EuclideanSpace ℝ (Fin 12)) 2 S.measure,
        (fun q => WithLp.toLp 2
          ((WithLp.ofLp (IY f : ASDLinearization.TargetSpace S.measure 1)).1 0 q,
            (WithLp.ofLp (IY f : ASDLinearization.TargetSpace S.measure 1)).2 0 q))
          =ᵐ[S.measure] fun q => targetFrame q (f q)) →
    ∀ (m : ℕ) (Z : Submodule ℝ (ASDDomains.JetSpace S.measure 2 (m-1))),
      (Z : Set (ASDDomains.JetSpace S.measure 2 (m-1))) =
        ASDDomains.SobolevJetSet S.bundle S.adjoint S.atlas S.metricData.metric S.measure
          S.reference.val.val S.nativeAdjoint 2 (m-1) →
    ∀ (TYm : Submodule ℝ (ASDLinearization.TargetSpace S.measure m)),
      (TYm : Set (ASDLinearization.TargetSpace S.measure m)) =
        ASDLinearization.TargetSet S.bundle S.adjoint S.atlas S.metricData.metric S.measure
          S.reference S.nativeAdjoint m →
      ∃ R : Z →L[ℝ] TYm, ∀ x : Z,
        (fun q => WithLp.toLp 2
          ((WithLp.ofLp (R x : ASDLinearization.TargetSpace S.measure m)).1 0 q,
            (WithLp.ofLp (R x : ASDLinearization.TargetSpace S.measure m)).2 0 q)) =ᵐ[S.measure]
          fun q => nativeFirstRows (preferredOrientationSign G q)
            ((x : ASDDomains.JetSpace S.measure 2 (m-1)) 0 q) := by
  intro G P
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : MeasurableSpace P := borel P
  intro hHodge TY₁ hTY₁ IY targetFrame hRead m Z hZ TYm hTYm
  let s := preferredOrientationSign G
  have hs : AEStronglyMeasurable s S.measure :=
    same_original_IY_forces_original_orientation_sign_aestronglyMeasurable
      S hGeom TY₁ hTY₁ IY targetFrame hRead
  have hSign : ∀ᵐ q ∂S.measure, s q = 1 ∨ s q = -1 := by
    exact Eventually.of_forall fun q => by
      dsimp [s,preferredOrientationSign]
      split <;> simp
  obtain ⟨L,hL⟩ := same_native_trace_and_signed_hodge_have_a_bounded_jet_action
    S (m-1) s hs hSign
  have hCore (b : ASDDomains.OrbifoldCore S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference.val.val S.nativeAdjoint 2 (m-1)) :
      L (ASDDomains.jetMap S.bundle S.adjoint S.atlas S.metricData.metric S.measure
        S.reference.val.val S.nativeAdjoint 2 (m-1) b) ∈
      ASDLinearization.TargetCoreSet S.bundle S.adjoint S.atlas S.metricData.metric
        S.measure S.reference S.nativeAdjoint m := by
    let x := ASDDomains.jetMap S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint 2 (m-1) b
    apply same_actual_projected_tensor_jets_enter_the_original_target_core
      S hGeom m b.val.val b.val.property.1 b.property (L x)
    · intro j
      filter_upwards [(hL x j).1,(b.val.property.2 j).coeFn_toLp] with q hl hb
      change x j q = _ at hb
      rw [hb] at hl
      exact hl.trans (same_physical_trace_has_all_original_native_contraction_rows
        S hGeom b.val.val b.val.property.1 j.val q).symm
    · intro j
      filter_upwards [(hL x j).2,(b.val.property.2 j).coeFn_toLp] with q hl hb
      change x j q = _ at hb
      rw [hb] at hl
      exact hl.trans (hHodge b.val.val b.val.property.1 j.val q).symm
  obtain ⟨R,hR⟩ :=
    same_actual_native_core_projector_returns_to_the_original_completed_target
      S m Z hZ TYm hTYm L hCore
  refine ⟨R,?_⟩
  intro x
  rw [(hR x).1]
  exact same_native_jet_projector_has_the_original_zero_row S m s L hL x.val

end KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherNativeTargetReturn

end HigherRealizationFragment1

section HigherRealizationFragment2
/- Actual regular SOURCE connection to the original higher bracket action.
Source-only until its exact dependency chain is checked. -/
namespace KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherRegularBracketSource

open OriginalASDRegularSourcePRO002RealizationHigherWeightCore
open OriginalASDRegularSourcePRO002RealizationScalarCoreExtension
open OriginalASDRegularSourcePRO002RealizationNativeSubmodules
open OriginalASDRegularSourcePRO002RealizationDifferentialRows
open OriginalASDRegularSourcePRO002HigherOriginalBracketRows
open OriginalASDDataToCoulombQuotient

universe u

/-- The same weighted high physical connection becomes its unchanged
unweighted native representative through the actual regular weight map, and
the original all-rank bracket parent supplies its exact bounded high action. -/
theorem same_regular_source_constructs_the_original_high_bracket_with_its_actual_core_reads
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hGeom : S.GeometryConditions) :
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
    ∀ (TY : Submodule ℝ (ASDLinearization.TargetSpace S.measure 1))
      (hTY : (TY : Set (ASDLinearization.TargetSpace S.measure 1)) =
        ASDLinearization.TargetSet S.bundle S.adjoint S.atlas S.metricData.metric
          S.measure S.reference S.nativeAdjoint 1)
      (IY : Lp (EuclideanSpace ℝ (Fin 12)) 2 S.measure ≃L[ℝ] TY)
      (targetFrame : P → EuclideanSpace ℝ (Fin 12) →ₗᵢ[ℝ] NativePointRows),
      (∀ f : Lp (EuclideanSpace ℝ (Fin 12)) 2 S.measure,
        (fun q => WithLp.toLp 2
          ((WithLp.ofLp (IY f : ASDLinearization.TargetSpace S.measure 1)).1 0 q,
            (WithLp.ofLp (IY f : ASDLinearization.TargetSpace S.measure 1)).2 0 q))
          =ᵐ[S.measure] fun q => targetFrame q (f q)) →
    ∀ (m : ℕ), 0 < m →
      ∀ (aHigher : ASDDomains.Sobolev S.bundle S.adjoint S.atlas S.metricData.metric
          S.measure S.reference.val.val S.nativeAdjoint 1 m)
        (a : ASDAdjoint.CovariantTensor S.bundle 1),
        ASDDomains.PhysicalRealization S.bundle S.adjoint S.atlas S.metricData.metric
          S.measure S.reference.val.val S.nativeAdjoint 1 m S.weight aHigher a →
      let X := originalNativeSobolevSubmodule S;
      ∃ (B : X 1 m →L[ℝ] X 2 (m-1))
        (block : ASDAdjoint.CovariantTensor S.bundle 1 →
          ASDAdjoint.CovariantTensor S.bundle 1 → ASDAdjoint.CovariantTensor S.bundle 2),
        (∀ (a b : ASDAdjoint.CovariantTensor S.bundle 1) (q : P)
          (v w : Fin 1 → TangentSpace (𝓡 4) q),
          block a b q (Fin.append v w) =
            originalAdjointCommutator (S.bundle.Fiber q) (a q v) (b q w)) ∧
        ∀ (b : ASDDomains.OrbifoldCore S.bundle S.adjoint S.atlas S.metricData.metric
            S.measure S.reference.val.val S.nativeAdjoint 1 m) (x : X 1 m),
          x.val = ASDDomains.jetMap S.bundle S.adjoint S.atlas S.metricData.metric S.measure
            S.reference.val.val S.nativeAdjoint 1 m b →
          (fun q => (B x : ASDDomains.JetSpace S.measure 2 (m-1)) 0 q) =ᵐ[S.measure]
            fun q => CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel
              S.metricData.metric q ASDDomains.coefficientBasis (block a b.val.val q) := by
  intro G P
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : MeasurableSpace P := borel P
  intro isR hRegular endRegion hOpen hRegion TY hTY IY targetFrame hRead m hm aHigher a ha X
  have hX (p k : ℕ) : (X p k : Set (ASDDomains.JetSpace S.measure p k)) =
      ASDDomains.SobolevJetSet S.bundle S.adjoint S.atlas S.metricData.metric S.measure
        S.reference.val.val S.nativeAdjoint p k :=
    originalNativeSobolevSubmodule_has_exactly_the_original_carrier S p k
  obtain ⟨M,_hCore,hM⟩ := same_regular_weight_acts_on_every_original_completed_source
    S hGeom isR hRegular endRegion hOpen hRegion TY hTY IY targetFrame hRead m (X 1 m) (hX 1 m)
  obtain ⟨aOrdinary,haOrdinary⟩ :=
    same_completed_weight_map_returns_the_same_unweighted_physical_tensor
      S m (X 1 m) (hX 1 m) S.weight M hM aHigher a ha
  obtain ⟨B,block,hBlock,hPhysical⟩ :=
    same_original_unweighted_connection_has_its_native_higher_bracket_action
      S hGeom m hm aOrdinary a haOrdinary
  let enc (p k : ℕ) (x : X p k) :
      ASDDomains.Sobolev S.bundle S.adjoint S.atlas S.metricData.metric S.measure
        S.reference.val.val S.nativeAdjoint p k := ⟨x.val,by
    rw [←hX p k]
    exact x.property⟩
  refine ⟨B,block,hBlock,?_⟩
  intro b x hx
  have hbPhys := same_original_core_has_its_literal_unweighted_physical_realization
    S 1 m b (enc 1 m x) hx
  have hOut := hPhysical x b.val.val hbPhys
  exact same_original_unweighted_physical_realization_has_its_actual_zero_read
    S 2 (m-1) (enc 2 (m-1) (B x)) (block a b.val.val) hOut

end KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherRegularBracketSource

end HigherRealizationFragment2

section HigherRealizationFragment3
/- Same original high graph outputs from the actual normalized principal
core, original bracket and native target projector. Source-only. -/
open private preferredOrientationSign from
  KnotHolonomy.ProofExecution20261113.OriginalASDFrozenConnectionHasTheSameCompactNativeGraphDifference

namespace KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherProjectedCoreOutputs

open OriginalASDRegularSourcePRO002RealizationNativeSubmodules
open OriginalASDRegularSourcePRO002RealizationDifferentialRows
open OriginalASDRegularSourcePRO002RealizationHigherConnectionRows
open OriginalASDRegularSourcePRO002RealizationHigherCoreRows
open OriginalASDRegularSourcePRO002HigherOriginalBracketRows
open OriginalASDRegularSourcePRO002HigherNativeProjectionReads
open OriginalASDDataToCoulombQuotient

universe u

/-- The actual high graph has one uniformly bounded output for every original
core once its same native principal, bracket and target return have been
constructed. No new physical representatives or target carrier are chosen. -/
theorem same_bounded_native_principal_and_bracket_return_supply_actual_high_core_outputs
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
    ∀ (k : ℕ),
      let X := originalNativeSobolevSubmodule S 1 (k+1);
      let Z := originalNativeSobolevSubmodule S 2 k;
      let Core := ASDDomains.OrbifoldCore S.bundle S.adjoint S.atlas S.metricData.metric
        S.measure S.reference.val.val S.nativeAdjoint 1 (k+1);
      let up := ASDDomains.jetMap S.bundle S.adjoint S.atlas S.metricData.metric S.measure
        S.reference.val.val S.nativeAdjoint 1 (k+1);
      let val := fun (p : ℕ) (T : ASDAdjoint.CovariantTensor S.bundle p) (q : P) =>
        CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel S.metricData.metric q
          ASDDomains.coefficientBasis (T q);
    ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ S.weight → (∀ q, 0 < S.weight q) →
    ∀ (a : ASDAdjoint.CovariantTensor S.bundle 1)
      (TY : Submodule ℝ (ASDLinearization.TargetSpace S.measure (k+1))),
      (TY : Set (ASDLinearization.TargetSpace S.measure (k+1))) =
        ASDLinearization.TargetSet S.bundle S.adjoint S.atlas S.metricData.metric S.measure
          S.reference S.nativeAdjoint (k+1) →
    ∀ (R : Z →L[ℝ] TY),
      (∀ z : Z, (fun q => WithLp.toLp 2
        ((WithLp.ofLp (R z : ASDLinearization.TargetSpace S.measure (k+1))).1 0 q,
          (WithLp.ofLp (R z : ASDLinearization.TargetSpace S.measure (k+1))).2 0 q)) =ᵐ[S.measure]
            fun q => nativeFirstRows (preferredOrientationSign G q)
              ((z : ASDDomains.JetSpace S.measure 2 k) 0 q)) →
    ∀ (B : X →L[ℝ] Z)
      (block : ASDAdjoint.CovariantTensor S.bundle 1 →
        ASDAdjoint.CovariantTensor S.bundle 1 → ASDAdjoint.CovariantTensor S.bundle 2),
      (∀ (a b : ASDAdjoint.CovariantTensor S.bundle 1) (q : P)
          (v w : Fin 1 → TangentSpace (𝓡 4) q),
        block a b q (Fin.append v w) =
          originalAdjointCommutator (S.bundle.Fiber q) (a q v) (b q w)) →
      (∀ (b : Core) (x : X), x.val = up b →
        (fun q => (B x : ASDDomains.JetSpace S.measure 2 k) 0 q) =ᵐ[S.measure]
          val 2 (block a b.val.val)) →
    ∀ (D : ℝ), 0 ≤ D →
      (∀ b : Core,
        ∃ U : ASDDomains.OrbifoldCore S.bundle S.adjoint S.atlas S.metricData.metric
            S.measure S.reference.val.val S.nativeAdjoint 2 k,
          (∀ q w, U.val.val q w = (S.weight q)⁻¹ •
            CovariantSobolev.jetAt ASDAdjoint.AdjointModel S.metricData.metric
              S.nativeAdjoint.val (fun z => S.weight z • b.val.val z) 1 q w) ∧
          ‖ASDDomains.jetMap S.bundle S.adjoint S.atlas S.metricData.metric S.measure
            S.reference.val.val S.nativeAdjoint 2 k U‖ ≤ D * ‖up b‖) →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ b : Core,
        ∃ y : ASDLinearization.TargetSpace S.measure (k+1),
          (up b,y) ∈ ASDLinearization.CoreGraph S.bundle S.adjoint S.atlas S.metricData.metric
            S.measure S.reference S.nativeAdjoint (k+1) S.weight a ∧ ‖y‖ ≤ C * ‖up b‖ := by
  intro G P
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : MeasurableSpace P := borel P
  intro k X Z Core up val hφ hpos a TY hTY R hR B block hBlock hB D hD hPrincipal
  refine ⟨‖R‖ * (D + ‖B‖),mul_nonneg R.opNorm_nonneg (add_nonneg hD B.opNorm_nonneg),?_⟩
  intro b
  obtain ⟨U,hU,hUNorm⟩ := hPrincipal b
  let upU := ASDDomains.jetMap S.bundle S.adjoint S.atlas S.metricData.metric S.measure
    S.reference.val.val S.nativeAdjoint 2 k U
  let xb : X := ⟨up b,by
    change up b ∈ ASDDomains.SobolevJetSet S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference.val.val S.nativeAdjoint 1 (k+1)
    exact subset_closure ⟨b,rfl⟩⟩
  let zU : Z := ⟨upU,by
    change upU ∈ ASDDomains.SobolevJetSet S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference.val.val S.nativeAdjoint 2 k
    exact subset_closure ⟨U,rfl⟩⟩
  let z : Z := zU + B xb
  let y : ASDLinearization.TargetSpace S.measure (k+1) := R z
  have hy : y ∈ ASDLinearization.TargetSet S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference S.nativeAdjoint (k+1) := by
    rw [←hTY]
    exact (R z).property
  obtain ⟨T,r0,F,_hT,hTval,hExterior,hDiv,hActualRows⟩ :=
    same_higher_connection_core_has_its_actual_normalized_physical_rows
      S (k+1) hφ hpos a b
  let r2 : ASDAdjoint.CovariantTensor S.bundle 2 := fun q =>
    (ASDClosedGraph.selfDualPart S.bundle S.metricData.metric F q).toContinuousMultilinearMap
  have hNormalize (q : P) : U.val.val q = (S.weight q)⁻¹ • T q := by
    apply ContinuousMultilinearMap.ext
    intro w
    rw [ContinuousMultilinearMap.smul_apply,hTval]
    exact hU q w
  have hZRead : (fun q => (z : ASDDomains.JetSpace S.measure 2 k) 0 q) =ᵐ[S.measure]
      fun q => val 2 U.val.val q + val 2 (block a b.val.val) q := by
    filter_upwards [Lp.coeFn_add (upU 0) ((B xb : ASDDomains.JetSpace S.measure 2 k) 0),
      (U.val.property.2 (0 : Fin (k+1))).coeFn_toLp,hB b xb rfl] with q hadd hUr hBr
    change (upU 0 + (B xb : ASDDomains.JetSpace S.measure 2 k) 0) q = _
    rw [hadd]
    change upU 0 q + (B xb : ASDDomains.JetSpace S.measure 2 k) 0 q = _
    change upU 0 q = _ at hUr
    rw [hUr,hBr]
    exact congrArg (fun v => v + val 2 (block a b.val.val) q)
      (same_original_zero_jet_is_its_actual_CFC_readout S 2 U.val.val q)
  have hReadPhysical : (fun q => WithLp.toLp 2
      ((WithLp.ofLp y).1 0 q,(WithLp.ofLp y).2 0 q)) =ᵐ[S.measure]
      fun q => WithLp.toLp 2 ((S.weight q)⁻¹ • val 0 r0 q,
        (S.weight q)⁻¹ • val 2 r2 q) := by
    filter_upwards [hR z,hZRead] with q hr hz
    have hNorm : nativeFirstRows (preferredOrientationSign G q) (val 2 U.val.val q) =
        (S.weight q)⁻¹ • nativeFirstRows (preferredOrientationSign G q) (val 2 T q) := by
      change nativeFirstRows (preferredOrientationSign G q)
        (CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel S.metricData.metric q
          ASDDomains.coefficientBasis (U.val.val q)) = _
      rw [hNormalize,map_smul,map_smul]
      rfl
    have hSplit := map_add (nativeFirstRows (preferredOrientationSign G q))
      (val 2 U.val.val q) (val 2 (block a b.val.val) q)
    have hBracket :=
      same_original_bracket_block_has_the_same_actual_native_point_rows S block hBlock a b.val.val q
    have hRows := hSplit.trans (congrArg₂ (fun x y => x + y) hNorm hBracket)
    have hRead := hr.trans
      ((congrArg (nativeFirstRows (preferredOrientationSign G q)) hz).trans hRows)
    exact hRead.trans (hActualRows q).symm
  refine ⟨y,?_,?_⟩
  · exact same_higher_physical_rows_and_same_target_read_supply_actual_core_graph
      S (k+1) S.weight hpos a b r0 r2 F y hy hExterior
      (Eventually.of_forall hDiv) (Eventually.of_forall fun _ => rfl) hReadPhysical
  · have hz : ‖z‖ ≤ (D + ‖B‖) * ‖up b‖ := by
      calc
        ‖z‖ ≤ ‖zU‖ + ‖B xb‖ := norm_add_le _ _
        _ ≤ D * ‖up b‖ + ‖B‖ * ‖up b‖ :=
          add_le_add hUNorm (B.le_opNorm xb)
        _ = _ := (add_mul _ _ _).symm
    change ‖R z‖ ≤ _
    exact (R.le_opNorm z).trans ((mul_le_mul_of_nonneg_left hz R.opNorm_nonneg).trans_eq
      (mul_assoc _ _ _).symm)

end KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherProjectedCoreOutputs

end HigherRealizationFragment3

section HigherRealizationFragment4
/- Exact B1053 high realization on the prescribed carriers, after the actual
same-core outputs and uniform bound are supplied. Source-only. -/
namespace KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherRealizationFromActualOutputs

open OriginalASDRegularSourcePRO002RealizationHigherCoreGraph
open OriginalASDRegularSourcePRO002RealizationTransport

universe u v

/-- The actual low graph and the uniformly bounded actual high core outputs
construct the same high operator and its dense exact graph core on the given
carrier isomorphisms. The original B1053 parent is called directly. -/
theorem same_actual_higher_outputs_construct_the_operator_on_the_prescribed_carriers
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hGeom : S.GeometryConditions) :
    let G := S.completion;
    let P := ASDGeometry.Complement G;
    letI := G.ambientCharts;
    letI := G.ambientManifold;
    letI := S.adjoint.fiberBundle;
    letI := S.adjoint.vectorBundle;
    letI := S.adjoint.smoothBundle;
    letI : MeasurableSpace P := borel P;
    let XT := fun m => ASDLinearization.SourceSpace S.measure m;
    let YT := fun m => ASDLinearization.TargetSpace S.measure m;
    ∀ (m : ℕ) (hm : 1 ≤ m) (a : ASDAdjoint.CovariantTensor S.bundle 1)
      (SX₁ : Submodule ℝ (XT 1)) (TY₁ : Submodule ℝ (YT 1))
      (Pa : SX₁ →L[ℝ] TY₁),
      ASDLinearization.Realizes S.bundle S.adjoint S.atlas S.metricData.metric S.measure
        S.reference S.nativeAdjoint 1 S.weight a SX₁ TY₁ Pa →
    ∀ (SXm : Submodule ℝ (XT m)) (TYm : Submodule ℝ (YT m)),
      (SXm : Set (XT m)) = ASDLinearization.SourceSet S.bundle S.adjoint S.atlas
        S.metricData.metric S.measure S.reference S.nativeAdjoint m →
      (TYm : Set (YT m)) = ASDLinearization.TargetSet S.bundle S.adjoint S.atlas
        S.metricData.metric S.measure S.reference S.nativeAdjoint m →
    ∀ (C : ℝ), 0 ≤ C →
      let Gin := ASDLinearization.CoreGraph S.bundle S.adjoint S.atlas S.metricData.metric
        S.measure S.reference S.nativeAdjoint m S.weight a;
      let Core := ASDLinearization.InputCore S.bundle S.adjoint S.atlas S.metricData.metric
        S.measure S.reference S.nativeAdjoint m;
      let up := ASDDomains.jetMap S.bundle S.adjoint S.atlas S.metricData.metric S.measure
        S.reference.val.val S.nativeAdjoint 1 m;
      (∀ b : Core, ∃ y : YT m, (up b,y) ∈ Gin ∧ ‖y‖ ≤ C * ‖up b‖) →
    ∀ (Xm Ym : Type v) [NormedAddCommGroup Xm] [NormedSpace ℝ Xm]
      [NormedAddCommGroup Ym] [NormedSpace ℝ Ym]
      (IXm : Xm ≃L[ℝ] SXm) (IYm : Ym ≃L[ℝ] TYm),
      ∃ Pam : Xm →L[ℝ] Ym,
        ASDLinearization.Realizes S.bundle S.adjoint S.atlas S.metricData.metric S.measure
          S.reference S.nativeAdjoint m S.weight a SXm TYm
            (IYm.toContinuousLinearMap.comp (Pam.comp IXm.symm.toContinuousLinearMap)) ∧
        Dense {x : Xm | ∃ y : Ym, ((IXm x : XT m),(IYm y : YT m)) ∈ Gin} := by
  intro G P
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : MeasurableSpace P := borel P
  intro XT YT m hm a SX₁ TY₁ Pa hPa SXm TYm hSXm hTYm C hC Gin Core up hCore
  intro Xm Ym _ _ _ _ IXm IYm
  have hRows (b : Core) : ∃ y : YT m, (up b,y) ∈ Gin := by
    obtain ⟨y,hy,_⟩ := hCore b
    exact ⟨y,hy⟩
  have hSpan : ∀ w ∈ Submodule.span ℝ Gin, ‖w.2‖ ≤ C * ‖w.1‖ :=
    same_higher_actual_core_bound_is_a_bound_on_its_entire_span
      S hGeom m hm a SX₁ TY₁ Pa hPa TYm hTYm C hCore
  exact same_actual_rows_and_bound_supply_realization_on_the_given_carriers
    S m hm a SXm TYm hSXm hTYm hRows C hC hSpan Xm Ym IXm IYm

end KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherRealizationFromActualOutputs

end HigherRealizationFragment4

section HigherRealizationFragment5
/- Same regular SOURCE higher realization, consuming only the actual original
all-order Hodge row identity as an independent geometric lemma. This source
is not a final SOURCE certificate until that identity and all dependencies
have been supplied and the original kernel gates pass. -/
open private preferredOrientationSign from
  KnotHolonomy.ProofExecution20261113.OriginalASDFrozenConnectionHasTheSameCompactNativeGraphDifference
open private antisymmetricPart from
  KnotHolonomy.ProofExecution20261113.OriginalASDFrozenNativeCutoffHasItsActualTwoCompactCommutatorRows

namespace KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherRegularRealizationSource

open OriginalASDRegularSourcePRO002RealizationDifferentialRows
open OriginalASDRegularSourcePRO002HigherNativeSlotReindex
open OriginalASDRegularSourcePRO002RealizationNativeSubmodules
open OriginalASDRegularSourcePRO002RealizationHigherNormalizedFirstCore
open OriginalASDRegularSourcePRO002HigherWeightCoordinates
open OriginalASDRegularSourcePRO002HigherNativeTargetReturn
open OriginalASDRegularSourcePRO002HigherRegularBracketSource
open OriginalASDRegularSourcePRO002HigherProjectedCoreOutputs
open OriginalASDRegularSourcePRO002HigherRealizationFromActualOutputs

universe u v

/-- The original high source core, normalized principal tensor, same physical
connection bracket, original high target and actual B1053 extension construct
Pam on the prescribed IXm/IYm. The actual Hodge jet theorem is a separate
geometric supplier and is not an additional regular SOURCE assumption. -/
theorem regular_source_and_actual_hodge_rows_construct_the_same_original_higher_realization
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hGeom : S.GeometryConditions) :
    let G := S.completion;
    let P := ASDGeometry.Complement G;
    letI := G.ambientCharts;
    letI := G.ambientManifold;
    letI := S.adjoint.fiberBundle;
    letI := S.adjoint.vectorBundle;
    letI := S.adjoint.smoothBundle;
    letI : MeasurableSpace P := borel P;
    let XT := fun m => ASDLinearization.SourceSpace S.measure m;
    let YT := fun m => ASDLinearization.TargetSpace S.measure m;
    (∀ (T : ASDAdjoint.CovariantTensor S.bundle 2),
      CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T →
      ∀ (j : ℕ) (q : P),
        CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric
          S.nativeAdjoint.val ASDDomains.coefficientBasis (fun _ => 1)
          (fun q => (ASDClosedGraph.selfDualPart S.bundle S.metricData.metric
            (fun z => antisymmetricPart (T z)) q).toContinuousMultilinearMap) j q =
          sameNativeSelfdualAlternatingRows j (preferredOrientationSign G q)
            (CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric
              S.nativeAdjoint.val ASDDomains.coefficientBasis (fun _ => 1) T j q)) →
    ∀ (isR : Bool → Prop),
      KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions S isR →
      ∀ (endRegion : Bool → Set P),
        (∀ e, IsOpen (endRegion e)) →
        (∀ e q, q ∈ endRegion e ↔
          ∃ (z : KnotHolonomy.Dots.Development.ImmersedCobordism.UnitS3 × Completion.PositiveTime)
            (hz : ASDGeometry.openEndMap (d := disk) e z ∉ Set.range (Completion.surfaceMap disk)),
            1 < z.2.val ∧ ASDGeometry.endPoint G e z hz = q) →
    ∀ (TY₁ : Submodule ℝ (YT 1))
      (hTY₁ : (TY₁ : Set (YT 1)) = ASDLinearization.TargetSet S.bundle S.adjoint S.atlas
        S.metricData.metric S.measure S.reference S.nativeAdjoint 1)
      (IY : Lp (EuclideanSpace ℝ (Fin 12)) 2 S.measure ≃L[ℝ] TY₁)
      (targetFrame : P → EuclideanSpace ℝ (Fin 12) →ₗᵢ[ℝ] NativePointRows),
      (∀ f : Lp (EuclideanSpace ℝ (Fin 12)) 2 S.measure,
        (fun q => WithLp.toLp 2
          ((WithLp.ofLp (IY f : YT 1)).1 0 q,(WithLp.ofLp (IY f : YT 1)).2 0 q))
          =ᵐ[S.measure] fun q => targetFrame q (f q)) →
    ∀ (m : ℕ), 1 ≤ m →
      ∀ (a : ASDAdjoint.CovariantTensor S.bundle 1)
        (aHigher : ASDDomains.Sobolev S.bundle S.adjoint S.atlas S.metricData.metric S.measure
          S.reference.val.val S.nativeAdjoint 1 m),
        ASDDomains.PhysicalRealization S.bundle S.adjoint S.atlas S.metricData.metric S.measure
          S.reference.val.val S.nativeAdjoint 1 m S.weight aHigher a →
    ∀ (SX₁ : Submodule ℝ (XT 1)) (Pa : SX₁ →L[ℝ] TY₁),
      ASDLinearization.Realizes S.bundle S.adjoint S.atlas S.metricData.metric S.measure
        S.reference S.nativeAdjoint 1 S.weight a SX₁ TY₁ Pa →
    ∀ (SXm : Submodule ℝ (XT m)) (TYm : Submodule ℝ (YT m)),
      (SXm : Set (XT m)) = ASDLinearization.SourceSet S.bundle S.adjoint S.atlas
        S.metricData.metric S.measure S.reference S.nativeAdjoint m →
      (TYm : Set (YT m)) = ASDLinearization.TargetSet S.bundle S.adjoint S.atlas
        S.metricData.metric S.measure S.reference S.nativeAdjoint m →
    ∀ (Xm Ym : Type v) [NormedAddCommGroup Xm] [NormedSpace ℝ Xm]
      [NormedAddCommGroup Ym] [NormedSpace ℝ Ym]
      (IXm : Xm ≃L[ℝ] SXm) (IYm : Ym ≃L[ℝ] TYm),
      ∃ Pam : Xm →L[ℝ] Ym,
        ASDLinearization.Realizes S.bundle S.adjoint S.atlas S.metricData.metric S.measure
          S.reference S.nativeAdjoint m S.weight a SXm TYm
            (IYm.toContinuousLinearMap.comp (Pam.comp IXm.symm.toContinuousLinearMap)) ∧
        Dense {x : Xm | ∃ y : Ym, ((IXm x : XT m),(IYm y : YT m)) ∈
          ASDLinearization.CoreGraph S.bundle S.adjoint S.atlas S.metricData.metric S.measure
            S.reference S.nativeAdjoint m S.weight a} := by
  intro G P
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : MeasurableSpace P := borel P
  intro XT YT hHodge isR hRegular endRegion hOpen hRegion TY₁ hTY₁ IY targetFrame hRead m hm
  cases m with
  | zero => omega
  | succ k =>
    intro a aHigher haHigher SX₁ Pa hPa SXm TYm hSXm hTYm Xm Ym _ _ _ _ IXm IYm
    obtain ⟨hφ,_hiφ,_hJets⟩ :=
      same_regular_source_bounds_every_original_normalized_scalar_jet_coordinate
        S hGeom isR hRegular endRegion hOpen hRegion
    obtain ⟨_hEnd,hPositive,_hBounds⟩ :=
      OriginalASDRegularSourcePRO002Realizations.regular_source_has_the_actual_all_order_weight_and_reciprocal_bounds
        S hGeom isR hRegular endRegion hOpen hRegion
    let Z := originalNativeSobolevSubmodule S 2 k
    have hZ : (Z : Set (ASDDomains.JetSpace S.measure 2 k)) =
        ASDDomains.SobolevJetSet S.bundle S.adjoint S.atlas S.metricData.metric S.measure
          S.reference.val.val S.nativeAdjoint 2 k :=
      originalNativeSobolevSubmodule_has_exactly_the_original_carrier S 2 k
    obtain ⟨R,hR⟩ := same_actual_all_order_hodge_rows_supply_the_original_high_target_return
      S hGeom hHodge TY₁ hTY₁ IY targetFrame hRead (k+1) Z hZ TYm hTYm
    obtain ⟨B,block,hBlock,hB⟩ :=
      same_regular_source_constructs_the_original_high_bracket_with_its_actual_core_reads
        S hGeom isR hRegular endRegion hOpen hRegion TY₁ hTY₁ IY targetFrame hRead
          (k+1) (Nat.succ_pos k) aHigher a haHigher
    obtain ⟨D,hD,hFirst⟩ :=
      same_regular_source_constructs_its_bounded_original_normalized_first_cores
        S hGeom isR hRegular endRegion hOpen hRegion TY₁ hTY₁ IY targetFrame hRead k
    have hPrincipal (b : ASDDomains.OrbifoldCore S.bundle S.adjoint S.atlas S.metricData.metric
        S.measure S.reference.val.val S.nativeAdjoint 1 (k+1)) :
        ∃ U : ASDDomains.OrbifoldCore S.bundle S.adjoint S.atlas S.metricData.metric S.measure
            S.reference.val.val S.nativeAdjoint 2 k,
          (∀ q w, U.val.val q w = (S.weight q)⁻¹ •
            CovariantSobolev.jetAt ASDAdjoint.AdjointModel S.metricData.metric
              S.nativeAdjoint.val (fun z => S.weight z • b.val.val z) 1 q w) ∧
          ‖ASDDomains.jetMap S.bundle S.adjoint S.atlas S.metricData.metric S.measure
            S.reference.val.val S.nativeAdjoint 2 k U‖ ≤ D *
            ‖ASDDomains.jetMap S.bundle S.adjoint S.atlas S.metricData.metric S.measure
              S.reference.val.val S.nativeAdjoint 1 (k+1) b‖ := by
      obtain ⟨cb,U,hcb,hU,hNorm⟩ := hFirst b
      refine ⟨U,?_,hNorm⟩
      intro q w
      rw [hU]
      change (S.weight q)⁻¹ •
        AdjointHigherCovariantJets.smoothJetTensor S.bundle S.adjoint S.metricData.metric
          S.reference.val.val S.nativeAdjoint cb.val.val cb.val.property.1 1 q w = _
      have hv := congrFun (AdjointHigherCovariantJets.smoothJetTensor_full_value
        S.bundle S.adjoint S.metricData.metric S.reference.val.val S.nativeAdjoint
          cb.val.val cb.val.property.1 1 q) w
      rw [hv,hcb]
    obtain ⟨C,hC,hOutputs⟩ :=
      same_bounded_native_principal_and_bracket_return_supply_actual_high_core_outputs
        S k hφ hPositive a TYm hTYm R hR B block hBlock hB D hD hPrincipal
    exact same_actual_higher_outputs_construct_the_operator_on_the_prescribed_carriers
      S hGeom (k+1) hm a SX₁ TY₁ Pa hPa SXm TYm hSXm hTYm C hC hOutputs Xm Ym IXm IYm

end KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherRegularRealizationSource

end HigherRealizationFragment5

end
