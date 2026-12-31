import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002LowRealizations
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002NativeCompactDifference

noncomputable section
open Set Function Filter MeasureTheory Manifold Bundle ContinuousLinearMap
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002LowRealizations
open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002RealizationDifferentialRows
open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002NativeCompactDifference
open scoped Topology ENNReal ContDiff Manifold
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 150000
set_option linter.style.haveILetI false

namespace KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002FreezeChange
universe u v

/-- Change only the auxiliary freeze on the same native source and target.
The given unfrozen Pa is retained by equality of its exact closed graph. -/
theorem same_unfrozen_operator_retains_its_value_under_a_new_actual_freeze
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hν : 0 < ν) (hGeom : S.GeometryConditions) :
    let G := S.completion
    let P := ASDGeometry.Complement G
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.ambientT2
    letI := G.ambientSecondCountable
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    letI : MeasurableSpace P := borel P
    let XT := ASDLinearization.SourceSpace S.measure 1
    let YT := ASDLinearization.TargetSpace S.measure 1
    let H := Lp (EuclideanSpace ℝ (Fin 12)) 2 S.measure
    let Rows := fun y : YT => fun q : P => WithLp.toLp 2
      ((WithLp.ofLp y).1 0 q, (WithLp.ofLp y).2 0 q)
    ∀ (isR : Bool → Prop),
      KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions S isR →
      ∀ (endRegion : Bool → Set P), (∀ e, IsOpen (endRegion e)) →
      (∀ e q, q ∈ endRegion e ↔
        ∃ (z : UnitS3 × Completion.PositiveTime)
          (hz : ASDGeometry.openEndMap (d := disk) e z ∉ Set.range (Completion.surfaceMap disk)),
          1 < z.2.val ∧ ASDGeometry.endPoint G e z hz = q) →
      ∀ (SX : Submodule ℝ XT) (TY : Submodule ℝ YT)
        (hSX : (SX : Set XT) = ASDLinearization.SourceSet S.bundle S.adjoint S.atlas
          S.metricData.metric S.measure S.reference S.nativeAdjoint 1)
        (hTY : (TY : Set YT) = ASDLinearization.TargetSet S.bundle S.adjoint S.atlas
          S.metricData.metric S.measure S.reference S.nativeAdjoint 1)
        (X : Type v) [NormedAddCommGroup X] [NormedSpace ℝ X]
        (IX : X ≃L[ℝ] SX) (IY : H ≃L[ℝ] TY)
        (targetFrame : P → EuclideanSpace ℝ (Fin 12) →ₗᵢ[ℝ] NativePointRows),
        (∀ f : H, Rows (IY f) =ᵐ[S.measure] fun q => targetFrame q (f q)) →
        ∀ (a : ASDAdjoint.CovariantTensor S.bundle 1)
          (aHigher : ASDDomains.Sobolev S.bundle S.adjoint S.atlas S.metricData.metric
            S.measure S.reference.val.val S.nativeAdjoint 1 S.order),
          ASDDomains.PhysicalRealization S.bundle S.adjoint S.atlas S.metricData.metric
            S.measure S.reference.val.val S.nativeAdjoint 1 S.order S.weight aHigher a →
        ∀ (Pa : X →L[ℝ] H),
          ASDLinearization.Realizes S.bundle S.adjoint S.atlas S.metricData.metric
            S.measure S.reference S.nativeAdjoint 1 S.weight a SX TY
            (IY.toContinuousLinearMap.comp (Pa.comp IX.symm.toContinuousLinearMap)) →
        ∀ (freeze : P → ℝ), ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ freeze →
          (∀ q, 0 ≤ freeze q ∧ freeze q ≤ 1) →
          ∃ (P0 : X →L[ℝ] H),
            ASDLinearization.Realizes S.bundle S.adjoint S.atlas S.metricData.metric
              S.measure S.reference S.nativeAdjoint 1 S.weight (fun q => freeze q • a q) SX TY
              (IY.toContinuousLinearMap.comp (P0.comp IX.symm.toContinuousLinearMap)) ∧
            Dense {x : X | ∃ y : H, ((IX x : XT),(IY y : YT)) ∈
              ASDLinearization.CoreGraph S.bundle S.adjoint S.atlas S.metricData.metric
                S.measure S.reference S.nativeAdjoint 1 S.weight (fun q => freeze q • a q)} ∧
            IsCompactOperator ((Pa - P0) : X →L[ℝ] H) := by
  intro G P
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.ambientT2
  letI := G.ambientSecondCountable
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : MeasurableSpace P := borel P
  intro XT YT H Rows isR hRegular endRegion hOpen hRegion SX TY hSX hTY X _ _
    IX IY targetFrame hRead a aHigher ha Pa hPa freeze hSmooth hBounds
  obtain ⟨hEnd,hpos,hφ,_hReciprocal,_hOrders⟩ :=
    OriginalASDRegularSourcePRO002Realizations.regular_source_has_the_actual_all_order_weight_and_reciprocal_bounds
      S hGeom isR hRegular endRegion hOpen hRegion
  have hOrd : 1 ≤ S.order := by
    have h := hGeom.order_admissible
    omega
  obtain ⟨P0,Pa',hP0,hPa',hDense,hCore⟩ :=
    regular_source_constructs_original_frozen_and_unfrozen_low_operators
      S hGeom isR hRegular endRegion hOpen hRegion SX TY hSX hTY X IX IY targetFrame hRead
      a aHigher ha freeze hSmooth hBounds
  let NPa := IY.toContinuousLinearMap.comp (Pa.comp IX.symm.toContinuousLinearMap)
  let NPa' := IY.toContinuousLinearMap.comp (Pa'.comp IX.symm.toContinuousLinearMap)
  let N0 := IY.toContinuousLinearMap.comp (P0.comp IX.symm.toContinuousLinearMap)
  have hSameNative : NPa' = NPa := by
    apply ContinuousLinearMap.ext
    intro x
    apply Subtype.ext
    have hx : ((x : XT),(NPa' x : YT)) ∈
        ASDLinearization.ClosedGraph S.bundle S.adjoint S.atlas S.metricData.metric
          S.measure S.reference S.nativeAdjoint 1 S.weight a := by
      rw [← hPa'.2.2.2.2]
      exact Set.mem_range_self x
    rw [← hPa.2.2.2.2] at hx
    obtain ⟨y,hy⟩ := hx
    have hyx : y = x := Subtype.ext (congrArg Prod.fst hy)
    simpa only [hyx] using (congrArg Prod.snd hy).symm
  have hSamePa : Pa' = Pa := by
    apply ContinuousLinearMap.ext
    intro x
    apply IY.injective
    have h := congrArg (fun N : SX →L[ℝ] TY => N (IX x)) hSameNative
    change IY (Pa' (IX.symm (IX x))) = IY (Pa (IX.symm (IX x))) at h
    simpa only [IX.symm_apply_apply] using h
  have hNativeCompact : IsCompactOperator ((NPa' - N0) : SX →L[ℝ] TY) :=
    the_same_actual_core_difference_is_compact_without_frame_measurability
      S hν hGeom hOrd isR hEnd hφ hpos a aHigher ha freeze hSmooth hBounds
      SX TY NPa' N0 hPa' hP0 hCore
  have hConjugate :
      IY.symm.toContinuousLinearMap.comp ((NPa' - N0).comp IX.toContinuousLinearMap) =
        Pa' - P0 := by
    apply ContinuousLinearMap.ext
    intro x
    change IY.symm (IY (Pa' (IX.symm (IX x))) - IY (P0 (IX.symm (IX x)))) =
      Pa' x - P0 x
    rw [IX.symm_apply_apply]
    exact (IY.symm.toContinuousLinearMap.map_sub (IY (Pa' x)) (IY (P0 x))).trans
      (congrArg₂ (fun u v : H => u - v)
        (IY.symm_apply_apply (Pa' x)) (IY.symm_apply_apply (P0 x)))
  have hCompact : IsCompactOperator ((Pa - P0) : X →L[ℝ] H) := by
    have h : IsCompactOperator
        (IY.symm.toContinuousLinearMap.comp ((NPa' - N0).comp IX.toContinuousLinearMap)) :=
      (hNativeCompact.comp_clm IX.toContinuousLinearMap).clm_comp IY.symm.toContinuousLinearMap
    rw [hConjugate,hSamePa] at h
    exact h
  exact ⟨P0,hP0,hDense,hCompact⟩

/-- A new internal frozen operator leaves the already selected Q unchanged.
Its new compact defect is computed from the exact old two differences. -/
theorem same_Q_keeps_its_compact_defect_after_an_actual_freeze_change
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (Q Pa Pold Pnew : X →L[ℝ] Y)
    (hOld : IsCompactOperator ((Q-Pold) : X →L[ℝ] Y))
    (hOldFreeze : IsCompactOperator ((Pa-Pold) : X →L[ℝ] Y))
    (hNewFreeze : IsCompactOperator ((Pa-Pnew) : X →L[ℝ] Y)) :
    IsCompactOperator ((Q-Pnew) : X →L[ℝ] Y) := by
  have h : Q-Pnew = (Q-Pold)-(Pa-Pold)+(Pa-Pnew) := by abel
  rw [h]
  exact (hOld.sub hOldFreeze).add hNewFreeze

#print axioms same_unfrozen_operator_retains_its_value_under_a_new_actual_freeze
#print axioms same_Q_keeps_its_compact_defect_after_an_actual_freeze_change
end KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002FreezeChange
