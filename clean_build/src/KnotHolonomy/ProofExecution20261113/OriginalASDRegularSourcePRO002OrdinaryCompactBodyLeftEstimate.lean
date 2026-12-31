import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002OrdinaryUncutLeftEstimate
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002OrdinaryGivenCellRefinement
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002OrdinaryCompactScalarNativeRefinement
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002OrdinaryNativeCutoffUniqueness

noncomputable section
open Set Function Filter MeasureTheory Manifold Bundle ContinuousLinearMap
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm
open KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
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
set_option maxHeartbeats 4500000
set_option synthInstance.maxHeartbeats 300000
set_option linter.style.haveILetI false

open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002OrdinaryRegularLeftEstimate
open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002OrdinaryNativeCutoffUniqueness
open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002LowRealizations

namespace KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002OrdinaryCompactBodyLeftEstimate
universe u v

local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩

open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002OrdinaryUncutLeftEstimate
open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002OrdinaryGivenCellRefinement
open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002OrdinaryCompactScalarNativeRefinement

/-- Every actual ordinary body cutoff with its original compact support witness
has a finite compact-remainder left bound for the same uncut Pa and P0. The
proof constructs the finite subordinate cover from the exact local-estimate
cells, constructs the original native core multipliers, and identifies the
local-estimate multipliers by their literal core action. It does not supply an
inverse return or a right defect. -/
theorem same_original_compact_ordinary_body_cutoff_has_its_finite_uncut_left_estimate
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
    ∀ (value : X →L[ℝ] H)
      (sourceIndex : CovariantSobolev.JetIndex (n := 4)
        (r := ASDDomains.coefficientDimension) 1 0 ≃ Fin 12),
      Function.Injective value →
      (∀ x : X, (fun p => value x p) =ᵐ[S.measure] fun p =>
        (WithLp.toLp 2 (fun j : Fin 12 => ((IX x : XT) 0 p) (sourceIndex.symm j)) :
          EuclideanSpace ℝ (Fin 12))) →
    ∀ χ : P → ℝ, ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ χ → HasCompactSupport χ →
      (∀ p, 0 ≤ χ p ∧ χ p ≤ 1) →
    ∀ T : ℝ,
      (∀ p : P, p.val ∉ originalCompletionCompactBody disk T → χ p = 0) →
    ∀ Mχ : X →L[ℝ] X,
      (∀ x : X, (fun p => value (Mχ x) p) =ᵐ[S.measure] fun p => χ p • value x p) →
    ∃ (q : ℕ) (J : Fin q → X →L[ℝ] PeriodicBodyL2)
      (K0 Ka C0 Ca : Fin q → X →L[ℝ] H),
      (∀ j, IsCompactOperator (J j) ∧ IsCompactOperator (K0 j) ∧
        IsCompactOperator (Ka j) ∧ IsCompactOperator (C0 j) ∧ IsCompactOperator (Ca j)) ∧
      ∃ C : ℝ, 0 < C ∧ ∀ x : X,
        ‖Mχ x‖ ≤ C * (‖P0 x‖ + ∑ j : Fin q, (‖J j x‖ + ‖K0 j x‖ + ‖C0 j x‖)) ∧
        ‖Mχ x‖ ≤ C * (‖Pa x‖ + ∑ j : Fin q, (‖J j x‖ + ‖Ka j x‖ + ‖Ca j x‖)) := by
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
    value sourceIndex hInjective hValue χ hχ hχCompact hInterval T hOutside Mχ hMχ
  have hCells :=
    same_original_regular_operator_supplies_its_ordinary_uncut_left_estimates
      S hν hGeom isR hRegular endRegion hOpen hRegion SX TY hSX hTY X IX IY targetFrame
      hRead aPhys aHigher ha P0 Pa Dfreeze hPa hFreeze hCompactFreeze
  choose L Uhat hUhat hZero hCompactUhat hChart hBox hLocal using hCells
  have hCellInput (a : P) : IsOpen (Uhat a) ∧ (0 : Model 4) ∈ Uhat a ∧
      ∀ z ∈ Uhat a,
        (extChartAt (𝓡 4) a) a + L a z ∈ (extChartAt (𝓡 4) a).target :=
    ⟨hUhat a, hZero a, fun z hz => (hChart a (subset_closure hz)).1⟩
  obtain ⟨q, anchor, O, Kc, V, ρ, hGeometry, _hCover, hPartition⟩ :=
    same_given_ordinary_cells_have_a_finite_actual_compact_refinement
      G L Uhat hCellInput (tsupport χ) hχCompact
  have hρ (j : Fin q) :
      ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ (ρ j) ∧ HasCompactSupport (ρ j) ∧
      ∀ p : P, 0 ≤ ρ j p ∧ ρ j p ≤ 1 := by
    obtain ⟨_hO, _hCO, _hOU, _hKC, _hKO, _hV, _haV, _hCV,
      _hClosure, hSmooth, hCompact, _hSupport, _hPhysicalSupport, hUnit⟩ := hGeometry j
    exact ⟨hSmooth, hCompact, hUnit⟩
  let ψ := fun (j : Fin q) (p : P) => χ p * ρ j p
  obtain ⟨B, M, hM, hSum, _hSumMap⟩ :=
    same_given_ordinary_scalar_refinement_constructs_cutoffs_on_the_original_X
      S hGeom X SX TY hSX hTY IX IY value sourceIndex targetFrame hInjective hValue hRead
      χ hχ hInterval T hOutside Mχ hMχ q ρ hρ hPartition
  let Core := ASDLinearization.InputCore S.bundle S.adjoint S.atlas S.metricData.metric
    S.measure S.reference S.nativeAdjoint 1
  let up := actualOriginalCoreInSourceSubmodule S 1 SX hSX
  have hOne (j : Fin q) :
      ∃ (J : X →L[ℝ] PeriodicBodyL2) (K0 Ka C0 Ca : X →L[ℝ] H) (D : ℝ),
        IsCompactOperator J ∧ IsCompactOperator K0 ∧ IsCompactOperator Ka ∧
        IsCompactOperator C0 ∧ IsCompactOperator Ca ∧ 0 < D ∧
        ∀ x : X,
          ‖M j x‖ ≤ D * (‖P0 x‖ + ‖J x‖ + ‖K0 x‖ + ‖C0 x‖) ∧
          ‖M j x‖ ≤ D * (‖Pa x‖ + ‖J x‖ + ‖Ka x‖ + ‖Ca x‖) := by
    obtain ⟨hO, hCO, hOU, hKC, hKO, _hV, _haV, _hCV,
      _hClosure, _hRhoSmooth, _hRhoCompact, _hRhoSupport, hRhoPhysical, _hRhoUnit⟩ := hGeometry j
    obtain ⟨hB, hSmooth, _hCompact, hOrb, hSupport, hUnit, hDerivative,
      hMCore, _hMRead⟩ := hM j
    obtain ⟨N, MY, JN, KN0, KNa, CN0, CNa, hNCore, _hMY,
      hJN, hKN0, hKNa, hCN0, hCNa, _hP0Cut, _hPaCut, c, hc, hNative⟩ :=
      hLocal (anchor j) (O j) (Kc j) hO hCO hOU hKC hKO (ψ j)
        hSmooth hOrb (hSupport.trans hRhoPhysical)
        1 (2 * B j) (by norm_num) (by positivity)
        (fun p => by
          change ‖χ p * ρ j p‖ ≤ (1 : ℝ)
          simpa only [Real.norm_eq_abs, abs_of_nonneg (hUnit p).1]
            using (hUnit p).2) hDerivative
    let Nexisting : SX →L[ℝ] SX := IX.toContinuousLinearMap.comp
      ((M j).comp IX.symm.toContinuousLinearMap)
    have hExistingCore (b : Core) : ∃ bψ : Core,
        bψ.val.val = (fun p => ψ j p • b.val.val p) ∧
        Nexisting (up b) = up bψ := by
      obtain ⟨bψ, hTensor, hAction⟩ := hMCore b
      refine ⟨bψ, hTensor, ?_⟩
      change IX (M j (IX.symm (up b))) = up bψ
      rw [hAction, IX.apply_symm_apply]
    have hSame : N = Nexisting :=
      same_original_scalar_core_action_determines_its_native_cutoff
        S SX hSX (ψ j) N Nexisting hNCore hExistingCore
    have hValueM (x : X) : M j x = IX.symm (N (IX x)) := by
      rw [hSame]
      change M j x = IX.symm (IX (M j (IX.symm (IX x))))
      simp only [IX.symm_apply_apply]
    let J := JN.comp IX.toContinuousLinearMap
    let K0 := KN0.comp IX.toContinuousLinearMap
    let Ka := KNa.comp IX.toContinuousLinearMap
    let C0 := CN0.comp IX.toContinuousLinearMap
    let Ca := CNa.comp IX.toContinuousLinearMap
    let n := ‖IX.symm.toContinuousLinearMap‖ + 1
    let D := n * c
    have hn : 0 < n := by dsimp only [n]; positivity
    refine ⟨J, K0, Ka, C0, Ca, D,
      hJN.comp_clm IX.toContinuousLinearMap, hKN0.comp_clm IX.toContinuousLinearMap,
      hKNa.comp_clm IX.toContinuousLinearMap, hCN0.comp_clm IX.toContinuousLinearMap,
      hCNa.comp_clm IX.toContinuousLinearMap, mul_pos hn hc, ?_⟩
    intro x
    have hNorm : ‖M j x‖ ≤ n * ‖N (IX x)‖ := by
      rw [hValueM]
      exact (IX.symm.toContinuousLinearMap.le_opNorm (N (IX x))).trans
        (mul_le_mul_of_nonneg_right
          (le_add_of_nonneg_right (by norm_num : (0 : ℝ) ≤ 1)) (norm_nonneg _))
    have hFinish (Pop : X →L[ℝ] H) (Kcorr Comm : SX →L[ℝ] H)
        (hb : ‖N (IX x)‖ ≤ c *
          (‖Pop (IX.symm (IX x))‖ + ‖JN (IX x)‖ + ‖Kcorr (IX x)‖ + ‖Comm (IX x)‖)) :
        ‖M j x‖ ≤ D *
          (‖Pop x‖ + ‖JN (IX x)‖ + ‖Kcorr (IX x)‖ + ‖Comm (IX x)‖) := by
      have hb' : ‖N (IX x)‖ ≤ c *
          (‖Pop x‖ + ‖JN (IX x)‖ + ‖Kcorr (IX x)‖ + ‖Comm (IX x)‖) := by
        simpa only [IX.symm_apply_apply] using hb
      exact (hNorm.trans (mul_le_mul_of_nonneg_left hb' hn.le)).trans_eq
        (mul_assoc n c _).symm
    exact ⟨hFinish P0 KN0 CN0 (hNative (IX x)).1,
      hFinish Pa KNa CNa (hNative (IX x)).2⟩
  choose J K0 Ka C0 Ca D hJ hK0 hKa hC0 hCa hD hBounds using hOne
  let C := (∑ j : Fin q, D j) + 1
  have hC : 0 < C := by
    have hs : 0 ≤ ∑ j : Fin q, D j := Finset.sum_nonneg (fun j _ => (hD j).le)
    dsimp only [C]
    linarith
  refine ⟨q, J, K0, Ka, C0, Ca,
    (fun j => ⟨hJ j, hK0 j, hKa j, hC0 j, hCa j⟩), C, hC, ?_⟩
  intro x
  have hGlobal (Pop : X →L[ℝ] H) (Kcorr Comm : Fin q → X →L[ℝ] H)
      (hb : ∀ j, ‖M j x‖ ≤ D j *
        (‖Pop x‖ + ‖J j x‖ + ‖Kcorr j x‖ + ‖Comm j x‖)) :
      ‖Mχ x‖ ≤ C * (‖Pop x‖ +
        ∑ j : Fin q, (‖J j x‖ + ‖Kcorr j x‖ + ‖Comm j x‖)) := by
    let R := ∑ j : Fin q, (‖J j x‖ + ‖Kcorr j x‖ + ‖Comm j x‖)
    have hR : 0 ≤ R := Finset.sum_nonneg (fun j _ => by positivity)
    have hSingle (j : Fin q) : ‖J j x‖ + ‖Kcorr j x‖ + ‖Comm j x‖ ≤ R := by
      dsimp only [R]
      exact Finset.single_le_sum
        (fun (i : Fin q) _ =>
          show (0 : ℝ) ≤ ‖J i x‖ + ‖Kcorr i x‖ + ‖Comm i x‖ by positivity)
        (Finset.mem_univ j)
    have hTerm (j : Fin q) : ‖M j x‖ ≤ D j * (‖Pop x‖ + R) := by
      apply (hb j).trans
      apply mul_le_mul_of_nonneg_left _ (hD j).le
      have hj := hSingle j
      linarith
    calc
      ‖Mχ x‖ = ‖∑ j : Fin q, M j x‖ := congrArg norm (hSum x).symm
      _ ≤ ∑ j : Fin q, ‖M j x‖ := norm_sum_le _ _
      _ ≤ ∑ j : Fin q, D j * (‖Pop x‖ + R) :=
        Finset.sum_le_sum (fun j _ => hTerm j)
      _ = (∑ j : Fin q, D j) * (‖Pop x‖ + R) := (Finset.sum_mul _ _ _).symm
      _ ≤ C * (‖Pop x‖ + R) :=
        mul_le_mul_of_nonneg_right
          (le_add_of_nonneg_right (by norm_num : (0 : ℝ) ≤ 1))
          (add_nonneg (norm_nonneg _) hR)
  exact ⟨hGlobal P0 K0 C0 (fun j => (hBounds j x).1),
    hGlobal Pa Ka Ca (fun j => (hBounds j x).2)⟩

end KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002OrdinaryCompactBodyLeftEstimate
