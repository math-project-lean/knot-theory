import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002OrdinaryRegularLeftEstimate
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002OrdinaryNativeCutoffUniqueness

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

open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002OrdinaryRegularLeftEstimate
open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002OrdinaryNativeCutoffUniqueness
open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002LowRealizations

namespace KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002OrdinaryUncutLeftEstimate
universe u v

local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩

/-- The actual ordinary cutoff uses the original uncut operator after its own
compact commutator is supplied from the same Raw and core. The native source
cutoff is the identical M used in the measured ordinary estimate. This remains
a local estimate; neither a global Fredholm conclusion nor a fresh physical
inverse return is asserted. -/
theorem same_original_regular_operator_supplies_its_ordinary_uncut_left_estimates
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
    ∃ (M : SX →L[ℝ] SX) (MY : TY →L[ℝ] TY)
      (J : SX →L[ℝ] PeriodicBodyL2) (K0 Ka C0 Ca : SX →L[ℝ] H),
      (∀ b : ASDLinearization.InputCore S.bundle S.adjoint S.atlas S.metricData.metric
          S.measure S.reference S.nativeAdjoint 1,
        ∃ bχ : ASDLinearization.InputCore S.bundle S.adjoint S.atlas S.metricData.metric
            S.measure S.reference S.nativeAdjoint 1,
          bχ.val.val = (fun q => χ q • b.val.val q) ∧
          M (actualOriginalCoreInSourceSubmodule S 1 SX hSX b) =
            actualOriginalCoreInSourceSubmodule S 1 SX hSX bχ) ∧
      (∀ y : TY, Rows (MY y) =ᵐ[S.measure] fun q => χ q • Rows y q) ∧
      IsCompactOperator J ∧ IsCompactOperator K0 ∧ IsCompactOperator Ka ∧
      IsCompactOperator C0 ∧ IsCompactOperator Ca ∧
      let lift := IX.symm.toContinuousLinearMap
      let targetCutoff := IY.symm.toContinuousLinearMap.comp
        (MY.comp IY.toContinuousLinearMap)
      P0.comp (lift.comp M) = targetCutoff.comp (P0.comp lift) + C0 ∧
      Pa.comp (lift.comp M) = targetCutoff.comp (Pa.comp lift) + Ca ∧
    ∃ C : ℝ, 0 < C ∧ ∀ x : SX,
      ‖M x‖ ≤ C * (‖P0 (IX.symm x)‖ + ‖J x‖ + ‖K0 x‖ + ‖C0 x‖) ∧
      ‖M x‖ ≤ C * (‖Pa (IX.symm x)‖ + ‖J x‖ + ‖Ka x‖ + ‖Ca x‖) := by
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
  letI : BorelSpace P := ⟨rfl⟩
  intro XT YT H Rows isR hRegular endRegion hOpen hRegion SX TY hSX hTY X _ _
    IX IY targetFrame hRead aPhys aHigher ha P0 Pa Dfreeze hPa hFreeze hCompactFreeze
  obtain ⟨_, hWeightPos, hWeight, _, _⟩ :=
    OriginalASDRegularSourcePRO002Realizations.regular_source_has_the_actual_all_order_weight_and_reciprocal_bounds
      S hGeom isR hRegular endRegion hOpen hRegion
  obtain ⟨PRef, Kref, hRef, hKref, hCompactRef, hPaRef, hCells⟩ :=
    same_original_regular_operator_supplies_its_ordinary_native_cutoff_left_estimates
      S hν hGeom isR hRegular endRegion hOpen hRegion SX TY hSX hTY X IX IY targetFrame
      hRead aPhys aHigher ha P0 Pa Dfreeze hPa hFreeze hCompactFreeze
  obtain ⟨_, _, _, _, _, hCoreRows⟩ :=
    regular_source_constructs_original_frozen_and_unfrozen_low_operators
      S hGeom isR hRegular endRegion hOpen hRegion SX TY hSX hTY X IX IY targetFrame
      hRead aPhys aHigher ha (fun _ => 0) contMDiff_const
      (fun _ => ⟨le_rfl, zero_le_one⟩)
  intro anchor
  obtain ⟨L, Uhat, hUhat, h0Uhat, hCompactUhat, hChart, hBox, hLocal⟩ := hCells anchor
  refine ⟨L, ?_⟩
  intro c coord qMap
  refine ⟨Uhat, hUhat, h0Uhat, hCompactUhat, hChart, hBox, ?_⟩
  intro O Kc hO hCompactO hOUhat hKc hKO χ hχ hOrb hSupport B0 B1 hB0 hB1 hχBound hdχBound
  obtain ⟨M, J, K0, Ka, hM, hJ, hK0, hKa, hK0Value, hKaValue,
      Cnative, hCnative, hNative⟩ :=
    hLocal O Kc hO hCompactO hOUhat hKc hKO χ hχ hOrb hSupport
      B0 B1 hB0 hB1 hχBound hdχBound
  let NPa := IY.toContinuousLinearMap.comp (Pa.comp IX.symm.toContinuousLinearMap)
  have hNPa : ASDLinearization.Realizes S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference S.nativeAdjoint 1 S.weight aPhys SX TY NPa := hPa
  have hTargetO (z : Model 4) (hz : z ∈ O) : coord z ∈ c.target :=
    (hChart (subset_closure (hOUhat (subset_closure hz)))).1
  have hQMap : ContinuousOn qMap Kc :=
    (continuousOn_extChartAt_symm anchor).comp
      (continuous_const.add L.continuous).continuousOn (fun z hz => hTargetO z (hKO hz))
  let B := qMap '' Kc
  have hB : IsCompact B := hKc.image_of_continuousOn hQMap
  have hBMeasurable : MeasurableSet B := hB.isClosed.measurableSet
  have hBAmbient : IsCompact (closure ((fun q : P => q.val) '' B)) := by
    have hImage : IsCompact ((fun q : P => q.val) '' B) := hB.image continuous_subtype_val
    rw [hImage.isClosed.closure_eq]
    exact hImage
  have hdOff (q : P) (hq : q ∉ B) : mvfderiv (𝓡 4) χ q = 0 := by
    have hOutside : q ∉ tsupport χ := fun h => hq (hSupport h)
    have hZero : χ =ᶠ[𝓝 q] (fun _ : P => (0 : ℝ)) := by
      filter_upwards [(isClosed_tsupport χ).isOpen_compl.mem_nhds hOutside] with r hr
      exact image_eq_zero_of_notMem_tsupport hr
    have hDerivative : mfderiv (𝓡 4) 𝓘(ℝ,ℝ) χ q = 0 := by
      have h := hZero.mfderiv_eq (I := 𝓡 4) (I' := 𝓘(ℝ,ℝ))
      simpa only [mfderiv_const, ContinuousLinearMap.comp_zero] using h
    simp only [mvfderiv, hDerivative, ContinuousLinearMap.comp_zero]
  obtain ⟨MY, JB, Dcut, hMY, hJB, hJBRead, hDefect, hCompactDefect, hRight⟩ :=
    same_given_native_cutoff_has_the_original_compact_commutator
      S hGeom (by exact_mod_cast hν) hWeight hWeightPos aPhys SX TY NPa hNPa
      (fun b => by
        obtain ⟨ya, _, hya, _⟩ := hCoreRows b
        exact ⟨ya, hya⟩)
      IY targetFrame hRead χ hχ hOrb B0 B1 hB0 hB1 hχBound hdχBound
      B hBMeasurable hBAmbient hdOff M hM
  let lift := IX.symm.toContinuousLinearMap
  let T := IY.symm.toContinuousLinearMap.comp (MY.comp IY.toContinuousLinearMap)
  let Ca := IY.symm.toContinuousLinearMap.comp (Dcut.comp JB)
  let C0 := Ca - Dfreeze.comp (lift.comp M) + T.comp (Dfreeze.comp lift)
  have hCa : IsCompactOperator Ca :=
    (hJB.clm_comp Dcut).clm_comp IY.symm.toContinuousLinearMap
  have hC0 : IsCompactOperator C0 :=
    (hCa.sub (hCompactFreeze.comp_clm (lift.comp M))).add
      ((hCompactFreeze.comp_clm lift).clm_comp T)
  have hPaCut : Pa.comp (lift.comp M) = T.comp (Pa.comp lift) + Ca := by
    apply ContinuousLinearMap.ext
    intro x
    have h := congrArg (fun R : SX →L[ℝ] TY => IY.symm (R x)) hRight
    change IY.symm (IY (Pa (IX.symm (M x)))) =
      IY.symm (MY (IY (Pa (IX.symm x))) + Dcut (JB x)) at h
    change Pa (IX.symm (M x)) =
      IY.symm (MY (IY (Pa (IX.symm x)))) + IY.symm (Dcut (JB x))
    simpa only [map_add, IY.symm_apply_apply] using h
  have hP0Cut : P0.comp (lift.comp M) = T.comp (P0.comp lift) + C0 := by
    have hP0 : P0 = Pa - Dfreeze := by
      rw [← hFreeze]
      abel
    rw [hP0, ContinuousLinearMap.sub_comp, hPaCut,
      ContinuousLinearMap.sub_comp, ContinuousLinearMap.comp_sub]
    dsimp only [C0]
    abel
  let n := ‖T‖
  let C := Cnative * (n + 1)
  refine ⟨M, MY, J, K0, Ka, C0, Ca, hM, hMY, hJ, hK0, hKa, hC0, hCa, ?_⟩
  intro lift' targetCutoff
  refine ⟨hP0Cut, hPaCut, C, mul_pos hCnative (by dsimp only [n]; positivity), ?_⟩
  intro x
  have hn : 0 ≤ n := norm_nonneg T
  have hUncut (Pop : X →L[ℝ] H) (Kcorr Jcomm : SX →L[ℝ] H)
      (hLocalBound : ‖M x‖ ≤ Cnative *
        (‖Pop (IX.symm (M x))‖ + ‖J x‖ + ‖Kcorr x‖))
      (hCommutator : Pop.comp (lift.comp M) = T.comp (Pop.comp lift) + Jcomm) :
      ‖M x‖ ≤ C * (‖Pop (IX.symm x)‖ + ‖J x‖ + ‖Kcorr x‖ + ‖Jcomm x‖) := by
    have hValue : Pop (IX.symm (M x)) = T (Pop (IX.symm x)) + Jcomm x :=
      congrArg (fun R : SX →L[ℝ] H => R x) hCommutator
    have hPop : ‖Pop (IX.symm (M x))‖ ≤ n * ‖Pop (IX.symm x)‖ + ‖Jcomm x‖ := by
      rw [hValue]
      exact (norm_add_le _ _).trans
        (add_le_add (T.le_opNorm (Pop (IX.symm x))) le_rfl)
    have hTerms : (n * ‖Pop (IX.symm x)‖ + ‖Jcomm x‖) + ‖J x‖ + ‖Kcorr x‖ ≤
        (n + 1) * (‖Pop (IX.symm x)‖ + ‖J x‖ + ‖Kcorr x‖ + ‖Jcomm x‖) := by
      have hPopNonneg := norm_nonneg (Pop (IX.symm x))
      have hRest : 0 ≤ n * (‖J x‖ + ‖Kcorr x‖ + ‖Jcomm x‖) :=
        mul_nonneg hn (by positivity)
      nlinarith
    calc
      ‖M x‖ ≤ Cnative * (‖Pop (IX.symm (M x))‖ + ‖J x‖ + ‖Kcorr x‖) := hLocalBound
      _ ≤ Cnative * ((n * ‖Pop (IX.symm x)‖ + ‖Jcomm x‖) + ‖J x‖ + ‖Kcorr x‖) := by
        apply mul_le_mul_of_nonneg_left _ hCnative.le
        exact add_le_add (add_le_add hPop le_rfl) le_rfl
      _ ≤ Cnative * ((n + 1) * (‖Pop (IX.symm x)‖ + ‖J x‖ + ‖Kcorr x‖ + ‖Jcomm x‖)) :=
        mul_le_mul_of_nonneg_left hTerms hCnative.le
      _ = C * (‖Pop (IX.symm x)‖ + ‖J x‖ + ‖Kcorr x‖ + ‖Jcomm x‖) := by
        dsimp only [C]
        ring
  exact ⟨hUncut P0 K0 C0 (hNative x).1 hP0Cut,
    hUncut Pa Ka Ca (hNative x).2 hPaCut⟩

end KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002OrdinaryUncutLeftEstimate
