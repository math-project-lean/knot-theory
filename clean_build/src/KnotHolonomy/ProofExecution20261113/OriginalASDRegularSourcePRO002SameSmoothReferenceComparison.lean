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

namespace KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002SameSmoothReferenceComparison
universe u v

/-- A second invocation with scalar freeze zero constructs only an auxiliary
reference operator on the very same Raw, SX, TY, IX and IY. The existing frozen
P0 and Dfreeze are retained. In particular no smoothness of a or a0 is used. -/
theorem same_original_low_operator_has_its_actual_smooth_reference_compact_comparison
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
        ∀ (P0 Pa Dfreeze : X →L[ℝ] H),
          ASDLinearization.Realizes S.bundle S.adjoint S.atlas S.metricData.metric
            S.measure S.reference S.nativeAdjoint 1 S.weight a SX TY
            (IY.toContinuousLinearMap.comp (Pa.comp IX.symm.toContinuousLinearMap)) →
          Pa - P0 = Dfreeze → IsCompactOperator (Dfreeze : X →L[ℝ] H) →
          ∃ (PRef Kref : X →L[ℝ] H),
            ASDLinearization.Realizes S.bundle S.adjoint S.atlas S.metricData.metric
              S.measure S.reference S.nativeAdjoint 1 S.weight 0 SX TY
              (IY.toContinuousLinearMap.comp (PRef.comp IX.symm.toContinuousLinearMap)) ∧
            Kref = P0 - PRef ∧ IsCompactOperator (Kref : X →L[ℝ] H) ∧
            Pa - PRef = Dfreeze + Kref := by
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
    IX IY targetFrame hRead a aHigher ha P0 Pa Dfreeze hPa hFreeze hCompactFreeze
  obtain ⟨hEnd,hpos,hφ,_hReciprocal,_hOrders⟩ :=
    OriginalASDRegularSourcePRO002Realizations.regular_source_has_the_actual_all_order_weight_and_reciprocal_bounds
      S hGeom isR hRegular endRegion hOpen hRegion
  have hOrd : 1 ≤ S.order := by
    have h := hGeom.order_admissible
    omega
  let zeroFreeze : P → ℝ := fun _ => 0
  have hZeroSmooth : ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ zeroFreeze := contMDiff_const
  have hZeroBound : ∀ q, 0 ≤ zeroFreeze q ∧ zeroFreeze q ≤ 1 :=
    fun _ => ⟨le_rfl,zero_le_one⟩
  obtain ⟨PRef,Pa',hPRef,hPa',_hRefDense,hRefCore⟩ :=
    regular_source_constructs_original_frozen_and_unfrozen_low_operators
      S hGeom isR hRegular endRegion hOpen hRegion SX TY hSX hTY X IX IY targetFrame hRead
      a aHigher ha zeroFreeze hZeroSmooth hZeroBound
  let NPa := IY.toContinuousLinearMap.comp (Pa.comp IX.symm.toContinuousLinearMap)
  let NPa' := IY.toContinuousLinearMap.comp (Pa'.comp IX.symm.toContinuousLinearMap)
  let NRef := IY.toContinuousLinearMap.comp (PRef.comp IX.symm.toContinuousLinearMap)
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
  have hNativeCompact : IsCompactOperator ((NPa' - NRef) : SX →L[ℝ] TY) :=
    the_same_actual_core_difference_is_compact_without_frame_measurability
      S hν hGeom hOrd isR hEnd hφ hpos a aHigher ha zeroFreeze hZeroSmooth hZeroBound
      SX TY NPa' NRef hPa' hPRef hRefCore
  have hConjugate :
      IY.symm.toContinuousLinearMap.comp ((NPa' - NRef).comp IX.toContinuousLinearMap) =
        Pa' - PRef := by
    apply ContinuousLinearMap.ext
    intro x
    change IY.symm (IY (Pa' (IX.symm (IX x))) - IY (PRef (IX.symm (IX x)))) =
      Pa' x - PRef x
    rw [IX.symm_apply_apply]
    exact (IY.symm.toContinuousLinearMap.map_sub (IY (Pa' x)) (IY (PRef x))).trans
      (congrArg₂ (fun u v : H => u - v)
        (IY.symm_apply_apply (Pa' x)) (IY.symm_apply_apply (PRef x)))
  have hCompactRef : IsCompactOperator ((Pa - PRef) : X →L[ℝ] H) := by
    have h : IsCompactOperator
        (IY.symm.toContinuousLinearMap.comp ((NPa' - NRef).comp IX.toContinuousLinearMap)) :=
      (hNativeCompact.comp_clm IX.toContinuousLinearMap).clm_comp IY.symm.toContinuousLinearMap
    rw [hConjugate,hSamePa] at h
    exact h
  let Kref := P0 - PRef
  have hK : Kref = (Pa - PRef) - Dfreeze := by
    rw [← hFreeze]
    dsimp only [Kref]
    abel
  refine ⟨PRef,Kref,?_,rfl,?_,?_⟩
  · have hZeroTensor : (fun q => zeroFreeze q • a q) =
        (0 : ASDAdjoint.CovariantTensor S.bundle 1) := by
      funext q
      exact zero_smul ℝ (a q)
    rw [hZeroTensor] at hPRef
    exact hPRef
  · rw [hK]
    exact hCompactRef.sub hCompactFreeze
  · rw [hK]
    abel

section ExactLocalDefects
variable {X H Xi Hi : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup H] [NormedSpace ℝ H]
  [NormedAddCommGroup Xi] [NormedSpace ℝ Xi]
  [NormedAddCommGroup Hi] [NormedSpace ℝ Hi]

/-- Both geometric local defects use their actual composition order. The
auxiliary reference comparison changes these local defects only; it does not
replace the original global frozen operator or its Hessian correction. -/
theorem same_frozen_operator_has_both_exact_reference_local_defects
    (P0 PRef Kref : X →L[ℝ] H) (hK : Kref = P0 - PRef)
    (hCompact : IsCompactOperator (Kref : X →L[ℝ] H))
    (Pi : Xi →L[ℝ] Hi) (sIn : X →L[ℝ] Xi) (tIn : H →L[ℝ] Hi)
    (sOut : Xi →L[ℝ] X) (tOut : Hi →L[ℝ] H)
    (hLeft : IsCompactOperator ((Pi.comp sIn - tIn.comp PRef) : X →L[ℝ] Hi))
    (hRight : IsCompactOperator ((PRef.comp sOut - tOut.comp Pi) : Xi →L[ℝ] H)) :
    Pi.comp sIn - tIn.comp P0 =
      (Pi.comp sIn - tIn.comp PRef) - tIn.comp Kref ∧
    P0.comp sOut - tOut.comp Pi =
      (PRef.comp sOut - tOut.comp Pi) + Kref.comp sOut ∧
    IsCompactOperator ((Pi.comp sIn - tIn.comp P0) : X →L[ℝ] Hi) ∧
    IsCompactOperator ((P0.comp sOut - tOut.comp Pi) : Xi →L[ℝ] H) := by
  have hL : Pi.comp sIn - tIn.comp P0 =
      (Pi.comp sIn - tIn.comp PRef) - tIn.comp Kref := by
    rw [hK,ContinuousLinearMap.comp_sub]
    abel
  have hR : P0.comp sOut - tOut.comp Pi =
      (PRef.comp sOut - tOut.comp Pi) + Kref.comp sOut := by
    rw [hK,ContinuousLinearMap.sub_comp]
    abel
  refine ⟨hL,hR,?_,?_⟩
  · rw [hL]
    exact hLeft.sub (hCompact.clm_comp tIn)
  · rw [hR]
    exact hRight.add (hCompact.comp_clm sOut)

end ExactLocalDefects
end KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002SameSmoothReferenceComparison
