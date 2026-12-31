import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002OrdinaryReferenceLeftEstimate
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002SameSmoothReferenceComparison

noncomputable section
open Set Function Filter MeasureTheory Manifold Bundle ContinuousLinearMap
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm
open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherNativeTarget
open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002RealizationIntrinsicPairings
open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002NativeBodyPeriodicRead
open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002OrdinaryReferenceLeftEstimate
open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002SameSmoothReferenceComparison
open scoped Topology ContDiff Manifold BigOperators ENNReal InnerProductSpace
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 300000
set_option linter.style.haveILetI false

namespace KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002OrdinaryRegularLeftEstimate
universe u v

local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩

/-- The ordinary native cutoff estimate belongs to the given rough `Pa` and
the given frozen `P0`, through their exact compact comparison with the smooth
reference on the same `SX`, `TY`, `IX`, and `IY`. The two correction maps have
their literal composition order. This is a local compact remainder estimate;
it does not assert a global closed range, finite cokernel, or right inverse. -/
theorem same_original_regular_operator_supplies_its_ordinary_native_cutoff_left_estimates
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
      (targetFrame : P → EuclideanSpace ℝ (Fin 12) →ₗᵢ[ℝ] OriginalLowTargetValue),
      (∀ f : H, Rows (IY f) =ᵐ[S.measure] fun q => targetFrame q (f q)) →
    ∀ (aPhys : ASDAdjoint.CovariantTensor S.bundle 1)
      (aHigher : ASDDomains.Sobolev S.bundle S.adjoint S.atlas S.metricData.metric
        S.measure S.reference.val.val S.nativeAdjoint 1 S.order),
      ASDDomains.PhysicalRealization S.bundle S.adjoint S.atlas S.metricData.metric
        S.measure S.reference.val.val S.nativeAdjoint 1 S.order S.weight aHigher aPhys →
    ∀ (P0 Pa Dfreeze : X →L[ℝ] H),
      ASDLinearization.Realizes S.bundle S.adjoint S.atlas S.metricData.metric
        S.measure S.reference S.nativeAdjoint 1 S.weight aPhys SX TY
        (IY.toContinuousLinearMap.comp (Pa.comp IX.symm.toContinuousLinearMap)) →
      Pa - P0 = Dfreeze → IsCompactOperator Dfreeze →
    ∃ (PRef Kref : X →L[ℝ] H),
      ASDLinearization.Realizes S.bundle S.adjoint S.atlas S.metricData.metric
        S.measure S.reference S.nativeAdjoint 1 S.weight (fun _ => 0) SX TY
        (IY.toContinuousLinearMap.comp (PRef.comp IX.symm.toContinuousLinearMap)) ∧
      Kref = P0 - PRef ∧ IsCompactOperator Kref ∧ Pa - PRef = Dfreeze + Kref ∧
    ∀ anchor : P, ∃ L : Model 4 ≃L[ℝ] Model 4,
      let c := extChartAt (𝓡 4) anchor
      let coord := fun z : Model 4 => c anchor + L z
      let qMap := fun z : Model 4 => c.symm (coord z)
    ∃ Uhat : Set (Model 4),
      IsOpen Uhat ∧ (0 : Model 4) ∈ Uhat ∧ IsCompact (closure Uhat) ∧
      closure Uhat ⊆ coord ⁻¹' AdjointTensorChartReadout.chartDomain S.bundle S.adjoint anchor ∧
      closure Uhat ⊆ physicalOpenBox ∧
    ∀ (O Kc : Set (Model 4)), IsOpen O → IsCompact (closure O) → closure O ⊆ Uhat →
      IsCompact Kc → Kc ⊆ O →
    ∀ (χ : P → ℝ), ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ χ →
      ASDDomains.OrbifoldScalar S.bundle S.atlas χ → tsupport χ ⊆ qMap '' Kc →
    ∀ (B0 B1 : ℝ), 0 ≤ B0 → 0 ≤ B1 →
      (∀ q, ‖χ q‖ ≤ B0) →
      (∀ q, ‖(WithLp.toLp 2 (fun i : Fin 4 =>
        mvfderiv (𝓡 4) χ q (CovariantSobolev.metricFrame S.metricData.metric q i)) :
        EuclideanSpace ℝ (Fin 4))‖ ≤ B1) →
    ∃ (M : SX →L[ℝ] SX) (J : SX →L[ℝ] PeriodicBodyL2) (K0 Ka : SX →L[ℝ] H),
      (∀ b : ASDLinearization.InputCore S.bundle S.adjoint S.atlas S.metricData.metric
          S.measure S.reference S.nativeAdjoint 1,
        ∃ bχ : ASDLinearization.InputCore S.bundle S.adjoint S.atlas S.metricData.metric
            S.measure S.reference S.nativeAdjoint 1,
          bχ.val.val = (fun q => χ q • b.val.val q) ∧
          M (actualOriginalCoreInSourceSubmodule S 1 SX hSX b) =
            actualOriginalCoreInSourceSubmodule S 1 SX hSX bχ) ∧
      IsCompactOperator J ∧ IsCompactOperator K0 ∧ IsCompactOperator Ka ∧
      K0 = Kref.comp (IX.symm.toContinuousLinearMap.comp M) ∧
      Ka = (Dfreeze + Kref).comp (IX.symm.toContinuousLinearMap.comp M) ∧
    ∃ C : ℝ, 0 < C ∧ ∀ x : SX,
      ‖M x‖ ≤ C * (‖P0 (IX.symm (M x))‖ + ‖J x‖ + ‖K0 x‖) ∧
      ‖M x‖ ≤ C * (‖Pa (IX.symm (M x))‖ + ‖J x‖ + ‖Ka x‖) := by
  classical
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
    IX IY targetFrame hRead aPhys aHigher ha P0 Pa Dfreeze hPa hFreeze hCompactFreeze
  obtain ⟨_, hWeightPos, hWeight, _, _⟩ :=
    OriginalASDRegularSourcePRO002Realizations.regular_source_has_the_actual_all_order_weight_and_reciprocal_bounds
      S hGeom isR hRegular endRegion hOpen hRegion
  obtain ⟨PRef, Kref, hPRef, hKref, hCompactRef, hPaRef⟩ :=
    same_original_low_operator_has_its_actual_smooth_reference_compact_comparison
      S hν hGeom isR hRegular endRegion hOpen hRegion SX TY hSX hTY X IX IY targetFrame
      hRead aPhys aHigher ha P0 Pa Dfreeze hPa hFreeze hCompactFreeze
  let NRef := IY.toContinuousLinearMap.comp (PRef.comp IX.symm.toContinuousLinearMap)
  have hNRef : ASDLinearization.Realizes S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference S.nativeAdjoint 1 S.weight (fun _ => 0) SX TY NRef := hPRef
  refine ⟨PRef, Kref, hNRef, hKref, hCompactRef, hPaRef, ?_⟩
  intro anchor
  obtain ⟨L, Uhat, hUhat, h0Uhat, hCompactUhat, hChart, hBox, hLocal⟩ :=
    same_original_smooth_reference_supplies_its_ordinary_native_cutoff_left_estimate
      S hGeom hWeight hWeightPos anchor
  refine ⟨L, ?_⟩
  intro c coord qMap
  refine ⟨Uhat, hUhat, h0Uhat, hCompactUhat, hChart, hBox, ?_⟩
  intro O Kc hO hCompactO hOUhat hKc hKO χ hχ hOrb hSupport B0 B1 hB0 hB1 hχBound hdχBound
  obtain ⟨M, J, hM, hJ, Cnative, hCnative, hNative⟩ :=
    hLocal O Kc hO hCompactO hOUhat hKc hKO χ hχ hOrb hSupport
      B0 B1 hB0 hB1 hχBound hdχBound SX TY NRef hNRef IY targetFrame hRead
  let lift := IX.symm.toContinuousLinearMap.comp M
  let K0 := Kref.comp lift
  let Ka := (Dfreeze + Kref).comp lift
  let n := ‖IY.toContinuousLinearMap‖
  let C := Cnative * (n + 1)
  have hCompact0 : IsCompactOperator K0 := hCompactRef.comp_clm lift
  have hCompacta : IsCompactOperator Ka := (hCompactFreeze.add hCompactRef).comp_clm lift
  refine ⟨M, J, K0, Ka, hM, hJ, hCompact0, hCompacta, rfl, rfl,
    C, mul_pos hCnative (by dsimp only [n]; positivity), ?_⟩
  intro x
  let z := IX.symm (M x)
  have hReference : ‖M x‖ ≤ Cnative * (‖IY (PRef z)‖ + ‖J x‖) := hNative x
  have hIY : ‖IY (PRef z)‖ ≤ n * ‖PRef z‖ :=
    IY.toContinuousLinearMap.le_opNorm (PRef z)
  have hn : 0 ≤ n := norm_nonneg IY.toContinuousLinearMap
  have hJnonneg : 0 ≤ ‖J x‖ := norm_nonneg (J x)
  have hnJ : 0 ≤ n * ‖J x‖ := mul_nonneg hn hJnonneg
  have hCorrection (Pop Kcorr : X →L[ℝ] H)
      (heq : PRef z = Pop z - Kcorr z) :
      ‖M x‖ ≤ C * (‖Pop z‖ + ‖J x‖ + ‖Kcorr z‖) := by
    have hNorm : ‖PRef z‖ ≤ ‖Pop z‖ + ‖Kcorr z‖ := by
      rw [heq]
      exact norm_sub_le _ _
    have hTerms : n * (‖Pop z‖ + ‖Kcorr z‖) + ‖J x‖ ≤
        (n + 1) * (‖Pop z‖ + ‖J x‖ + ‖Kcorr z‖) := by
      have hPnonneg := norm_nonneg (Pop z)
      have hKnonneg := norm_nonneg (Kcorr z)
      nlinarith
    calc
      ‖M x‖ ≤ Cnative * (‖IY (PRef z)‖ + ‖J x‖) := hReference
      _ ≤ Cnative * (n * (‖Pop z‖ + ‖Kcorr z‖) + ‖J x‖) := by
        apply mul_le_mul_of_nonneg_left _ hCnative.le
        exact add_le_add (hIY.trans (mul_le_mul_of_nonneg_left hNorm hn)) le_rfl
      _ ≤ Cnative * ((n + 1) * (‖Pop z‖ + ‖J x‖ + ‖Kcorr z‖)) :=
        mul_le_mul_of_nonneg_left hTerms hCnative.le
      _ = C * (‖Pop z‖ + ‖J x‖ + ‖Kcorr z‖) := by
        dsimp only [C]
        ring
  constructor
  · apply hCorrection P0 Kref
    rw [hKref]
    simp only [ContinuousLinearMap.sub_apply]
    abel
  · apply hCorrection Pa (Dfreeze + Kref)
    rw [← hPaRef]
    simp only [ContinuousLinearMap.sub_apply]
    abel

end KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002OrdinaryRegularLeftEstimate
