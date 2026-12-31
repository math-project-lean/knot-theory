import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherRealizations
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherCommutation
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherWeightOperators

noncomputable section
open Set Function Filter MeasureTheory Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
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
set_option maxHeartbeats 90000000

namespace KnotHolonomy.ProofExecution20261113.OriginalOneHighReferenceAndItsActualCoreKeepExactlyTheLowRows

universe u

theorem one_high_reference_and_its_actual_core_keep_exactly_the_low_rows :
    ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hGeom : S.GeometryConditions),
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
    ∀ (SX : Submodule ℝ (ASDLinearization.SourceSpace S.measure 1))
      (Pref : SX →L[ℝ] TY),
      ASDLinearization.Realizes S.bundle S.adjoint S.atlas S.metricData.metric S.measure
        S.reference S.nativeAdjoint 1 S.weight 0 SX TY Pref →
    let m := S.order;
    let X := originalNativeSobolevSubmodule S 1 m;
    let hm : 1 ≤ m := by
      have h := hGeom.order_admissible
      change 1 ≤ S.order
      omega
    ∀ Y : Submodule ℝ (ASDLinearization.TargetSpace S.measure m),
      (Y : Set (ASDLinearization.TargetSpace S.measure m)) =
        ASDLinearization.TargetSet S.bundle S.adjoint S.atlas S.metricData.metric S.measure
          S.reference S.nativeAdjoint m →
    ∃ Pm : X →L[ℝ] Y,
      ASDLinearization.Realizes S.bundle S.adjoint S.atlas S.metricData.metric S.measure
        S.reference S.nativeAdjoint m S.weight 0 X Y Pm ∧
      Dense {z : X | ∃ y : Y, (z.val, y.val) ∈
        ASDLinearization.CoreGraph S.bundle S.adjoint S.atlas S.metricData.metric S.measure
          S.reference S.nativeAdjoint m S.weight 0} ∧
      ∀ (z : X) (x : SX),
        x.val = actualOriginalJetRestriction S 1 1 m hm z.val →
        (WithLp.ofLp (Pref x).val).1 0 = (WithLp.ofLp (Pm z).val).1 0 ∧
        (WithLp.ofLp (Pref x).val).2 0 = (WithLp.ofLp (Pm z).val).2 0 := by
  intro K disk ν omega S hGeom G P
  let := G.ambientCharts
  let := G.ambientManifold
  let := S.adjoint.fiberBundle
  let := S.adjoint.vectorBundle
  let := S.adjoint.smoothBundle
  let : MeasurableSpace P := borel P
  intro isR hRegular endRegion hOpen hEndRegion TY hTY IY targetFrame hTarget
    SX Pref hPref m X hm Y hY
  have hX : (X : Set (ASDLinearization.SourceSpace S.measure m)) =
      ASDLinearization.SourceSet S.bundle S.adjoint S.atlas S.metricData.metric
        S.measure S.reference S.nativeAdjoint m :=
    originalNativeSobolevSubmodule_has_exactly_the_original_carrier S 1 m
  let aHigher : ASDDomains.Sobolev S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference.val.val S.nativeAdjoint 1 m :=
    ⟨0, by
      change (0 : ASDLinearization.SourceSpace S.measure m) ∈
        ASDLinearization.SourceSet S.bundle S.adjoint S.atlas S.metricData.metric
          S.measure S.reference S.nativeAdjoint m
      rw [← hX]
      exact X.zero_mem⟩
  have ha : ASDDomains.PhysicalRealization S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference.val.val S.nativeAdjoint 1 m S.weight aHigher 0 := by
    have hz : ∀ᵐ q ∂S.measure, (0 : Lp (NativeCoordinate 1) 2 S.measure) q = 0 :=
      Lp.coeFn_zero (NativeCoordinate 1) 2 S.measure
    change (fun q => CovariantWeakSobolev.weightedTensor ASDAdjoint.AdjointModel
      S.metricData.metric ASDDomains.coefficientBasis (fun _ => 1)
        (0 : ASDAdjoint.CovariantTensor S.bundle 1) q) =ᵐ[S.measure]
      (fun q => S.weight q • (0 : Lp (NativeCoordinate 1) 2 S.measure) q)
    filter_upwards [hz] with q hq
    rw [hq, smul_zero]
    apply PiLp.ext
    intro i
    simp only [CovariantWeakSobolev.weightedTensor, WithLp.ofLp_toLp,
      Pi.zero_apply, zero_apply, CovariantSobolev.metricFiberCoefficient,
      map_zero, Finsupp.zero_apply, mul_zero, Finset.sum_const_zero, PiLp.zero_apply]
  obtain ⟨Pm, hReal, hdense⟩ :=
    OriginalASDRegularSourcePRO002HigherRealizations.regular_source_constructs_the_same_original_higher_realization
      S hGeom isR hRegular endRegion hOpen hEndRegion TY hTY IY targetFrame hTarget
      m hm 0 aHigher ha SX Pref hPref X Y hX hY X Y
      (ContinuousLinearEquiv.refl ℝ X) (ContinuousLinearEquiv.refl ℝ Y)
  have hPm : ASDLinearization.Realizes S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference S.nativeAdjoint m S.weight 0 X Y Pm := hReal
  refine ⟨Pm, hPm, hdense, ?_⟩
  intro z x hx
  let RX := actualOriginalSourceCarrierRestriction S 1 m hm SX X hPref.1 hPm.1
  let RY := actualOriginalTargetCarrierRestriction S 1 m hm TY Y hPref.2.1 hPm.2.1
  have hc : RY.comp Pm = Pref.comp RX :=
    OriginalASDOrderRestrictionCommutesWithTheActualNativeLinearization.the_same_actual_native_realizations_commute_with_literal_order_inclusion
      S 1 m hm 0 SX X TY Y Pref Pm hPref hPm
  have hx' : x = RX z := Subtype.ext hx
  have he : Pref x = RY (Pm z) := by
    rw [hx']
    exact congrArg (fun f : X →L[ℝ] TY => f z) hc.symm
  rw [he]
  exact ⟨rfl, rfl⟩

private theorem checkedExpected :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hGeom : S.GeometryConditions),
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
    ∀ (SX : Submodule ℝ (ASDLinearization.SourceSpace S.measure 1))
      (Pref : SX →L[ℝ] TY),
      ASDLinearization.Realizes S.bundle S.adjoint S.atlas S.metricData.metric S.measure
        S.reference S.nativeAdjoint 1 S.weight 0 SX TY Pref →
    let m := S.order;
    let X := originalNativeSobolevSubmodule S 1 m;
    let hm : 1 ≤ m := by
      have h := hGeom.order_admissible
      change 1 ≤ S.order
      omega
    ∀ Y : Submodule ℝ (ASDLinearization.TargetSpace S.measure m),
      (Y : Set (ASDLinearization.TargetSpace S.measure m)) =
        ASDLinearization.TargetSet S.bundle S.adjoint S.atlas S.metricData.metric S.measure
          S.reference S.nativeAdjoint m →
    ∃ Pm : X →L[ℝ] Y,
      ASDLinearization.Realizes S.bundle S.adjoint S.atlas S.metricData.metric S.measure
        S.reference S.nativeAdjoint m S.weight 0 X Y Pm ∧
      Dense {z : X | ∃ y : Y, (z.val, y.val) ∈
        ASDLinearization.CoreGraph S.bundle S.adjoint S.atlas S.metricData.metric S.measure
          S.reference S.nativeAdjoint m S.weight 0} ∧
      ∀ (z : X) (x : SX),
        x.val = actualOriginalJetRestriction S 1 1 m hm z.val →
        (WithLp.ofLp (Pref x).val).1 0 = (WithLp.ofLp (Pm z).val).1 0 ∧
        (WithLp.ofLp (Pref x).val).2 0 = (WithLp.ofLp (Pm z).val).2 0 := one_high_reference_and_its_actual_core_keep_exactly_the_low_rows.{u}

end KnotHolonomy.ProofExecution20261113.OriginalOneHighReferenceAndItsActualCoreKeepExactlyTheLowRows
