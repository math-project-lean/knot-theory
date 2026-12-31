import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002SameSmoothReferenceComparison
import KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002FreezeChange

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

namespace KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002GivenFrozenReferenceComparison
universe u v

/-- Recover the compact frozen/reference comparison for the exact supplied
frozen and unfrozen realizations. The auxiliary construction is identified
with the supplied frozen operator by its original closed graph, so the
same P0, Pa, Q and higher inclusions remain unchanged. -/
theorem same_given_original_frozen_pair_has_its_actual_compact_reference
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
        ∀ (freeze : P → ℝ), ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ freeze →
          (∀ q, 0 ≤ freeze q ∧ freeze q ≤ 1) →
        ∀ (P0 Pa : X →L[ℝ] H),
          ASDLinearization.Realizes S.bundle S.adjoint S.atlas S.metricData.metric
            S.measure S.reference S.nativeAdjoint 1 S.weight (fun q => freeze q • a q) SX TY
            (IY.toContinuousLinearMap.comp (P0.comp IX.symm.toContinuousLinearMap)) →
          ASDLinearization.Realizes S.bundle S.adjoint S.atlas S.metricData.metric
            S.measure S.reference S.nativeAdjoint 1 S.weight a SX TY
            (IY.toContinuousLinearMap.comp (Pa.comp IX.symm.toContinuousLinearMap)) →
          IsCompactOperator (Pa-P0) ∧
          ∃ (Pref Kref : X →L[ℝ] H),
            ASDLinearization.Realizes S.bundle S.adjoint S.atlas S.metricData.metric
              S.measure S.reference S.nativeAdjoint 1 S.weight 0 SX TY
              (IY.toContinuousLinearMap.comp (Pref.comp IX.symm.toContinuousLinearMap)) ∧
            Kref = P0-Pref ∧ IsCompactOperator Kref ∧ Pref+Kref = P0 := by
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
    IX IY targetFrame hRead a aHigher ha freeze hSmooth hBounds P0 Pa hP0 hPa
  obtain ⟨Pnew,hPnew,_hDense,hCompact⟩ :=
    OriginalASDMeasuredPRO002FreezeChange.same_unfrozen_operator_retains_its_value_under_a_new_actual_freeze
      S hν hGeom isR hRegular endRegion hOpen hRegion SX TY hSX hTY X IX IY
        targetFrame hRead a aHigher ha Pa hPa freeze hSmooth hBounds
  let N0 := IY.toContinuousLinearMap.comp (P0.comp IX.symm.toContinuousLinearMap)
  let Nnew := IY.toContinuousLinearMap.comp (Pnew.comp IX.symm.toContinuousLinearMap)
  have hSameNative : Nnew = N0 := by
    apply ContinuousLinearMap.ext
    intro x
    apply Subtype.ext
    have hx : ((x : XT),(Nnew x : YT)) ∈
        ASDLinearization.ClosedGraph S.bundle S.adjoint S.atlas S.metricData.metric
          S.measure S.reference S.nativeAdjoint 1 S.weight (fun q => freeze q • a q) := by
      rw [← hPnew.2.2.2.2]
      exact Set.mem_range_self x
    rw [← hP0.2.2.2.2] at hx
    obtain ⟨y,hy⟩ := hx
    have hyx : y = x := Subtype.ext (congrArg Prod.fst hy)
    simpa only [hyx] using (congrArg Prod.snd hy).symm
  have hSameP0 : Pnew = P0 := by
    apply ContinuousLinearMap.ext
    intro x
    apply IY.injective
    have h := congrArg (fun N : SX →L[ℝ] TY => N (IX x)) hSameNative
    change IY (Pnew (IX.symm (IX x))) = IY (P0 (IX.symm (IX x))) at h
    simpa only [IX.symm_apply_apply] using h
  have hDifferenceCompact : IsCompactOperator (Pa-P0) := by
    simpa only [hSameP0] using hCompact
  refine ⟨hDifferenceCompact,?_⟩
  obtain ⟨Pref,Kref,hPref,hKref,hKcompact,_hTotal⟩ :=
    OriginalASDRegularSourcePRO002SameSmoothReferenceComparison.same_original_low_operator_has_its_actual_smooth_reference_compact_comparison
      S hν hGeom isR hRegular endRegion hOpen hRegion SX TY hSX hTY X IX IY
        targetFrame hRead a aHigher ha P0 Pa (Pa-P0) hPa rfl hDifferenceCompact
  refine ⟨Pref,Kref,hPref,hKref,hKcompact,?_⟩
  rw [hKref]
  abel

#print axioms same_given_original_frozen_pair_has_its_actual_compact_reference
end KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002GivenFrozenReferenceComparison
