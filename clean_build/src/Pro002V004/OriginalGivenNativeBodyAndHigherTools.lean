import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002OrdinaryCompactHilbertRemainder
import KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002GivenOrdinaryNativeLeftEstimate
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002OrdinaryNormalizedPhysicalCell
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002OrdinaryOriginalAffineVolume
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherActualOrdinaryCompletedRows
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002OrdinaryActualReadIdentification
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002OrdinaryActualNativeCutoffEstimate
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002OrdinaryActualCutoffPhysicalSupport
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002OrdinaryNativeLocalEstimate
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002NativeFreezeNorm
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002LowRealizations
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherSameSolutionLift
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherWeightOperators
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherWeakEquationBridge

/- Exact preserved proof unit: Pro002V004.OriginalGivenOrdinaryCompactLeftBound -/
section
noncomputable section
open Function ContinuousLinearMap MeasureTheory
open KnotHolonomy.ProofExecution20261113
open OriginalASDRegularSourcePRO002NativeBodyPeriodicRead
open OriginalASDRegularSourcePRO002OrdinaryActualPartitionLeftEstimates
open OriginalASDRegularSourcePRO002OrdinaryCompactHilbertRemainder
open scoped Topology BigOperators
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

namespace Pro002V004.OriginalGivenOrdinaryCompactLeftBound
local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩

/-- The compact bound on the actual native source transports through the
given IX and IY. Neither equivalent Hilbert realization is selected again. -/
theorem same_native_compact_bound_uses_the_given_source_and_target
    {X SX H TY : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup SX] [NormedSpace ℝ SX]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup TY] [NormedSpace ℝ TY]
    (IX : X ≃L[ℝ] SX) (IY : H ≃L[ℝ] TY)
    (Pref : X →L[ℝ] H) (M : X →L[ℝ] X)
    (J : SX →L[ℝ] PeriodicBodyL2) (hJ : IsCompactOperator J)
    (c : ℝ) (hc : 0 < c)
    (hBound : ∀ z : SX,
      ‖(IX.toContinuousLinearMap.comp (M.comp IX.symm.toContinuousLinearMap)) z‖ ≤
        c * (‖(IY.toContinuousLinearMap.comp
          (Pref.comp IX.symm.toContinuousLinearMap))
            ((IX.toContinuousLinearMap.comp (M.comp IX.symm.toContinuousLinearMap)) z)‖ +
          ‖J z‖)) :
    IsCompactOperator (J.comp IX.toContinuousLinearMap) ∧
    ∃ C : ℝ, 0 < C ∧ ∀ x : X,
      ‖M x‖ ≤ C * (‖Pref (M x)‖ + ‖J (IX x)‖) := by
  let ax : ℝ := ‖IX.symm.toContinuousLinearMap‖
  let ay : ℝ := ‖IY.toContinuousLinearMap‖
  have hax : 0 ≤ ax := norm_nonneg _
  have hay : 0 ≤ ay := norm_nonneg _
  refine ⟨hJ.comp_clm IX.toContinuousLinearMap,
    (ax+1)*c*(ay+1),mul_pos (mul_pos (by positivity) hc) (by positivity),?_⟩
  intro x
  have hNative : ‖IX (M x)‖ ≤ c * (‖IY (Pref (M x))‖ + ‖J (IX x)‖) := by
    simpa only [ContinuousLinearMap.comp_apply,ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.symm_apply_apply]
      using hBound (IX x)
  have hX : ‖M x‖ ≤ ax * ‖IX (M x)‖ := by
    simpa only [ContinuousLinearEquiv.coe_coe,ContinuousLinearEquiv.symm_apply_apply]
      using IX.symm.toContinuousLinearMap.le_opNorm (IX (M x))
  have hY : ‖IY (Pref (M x))‖ ≤ ay * ‖Pref (M x)‖ :=
    IY.toContinuousLinearMap.le_opNorm _
  have hScale : ay * ‖Pref (M x)‖ + ‖J (IX x)‖ ≤
      (ay+1) * (‖Pref (M x)‖ + ‖J (IX x)‖) := by
    nlinarith [norm_nonneg (Pref (M x)),norm_nonneg (J (IX x)),
      mul_nonneg hay (norm_nonneg (J (IX x)))]
  calc
    ‖M x‖ ≤ ax * ‖IX (M x)‖ := hX
    _ ≤ ax * (c * (‖IY (Pref (M x))‖ + ‖J (IX x)‖)) :=
      mul_le_mul_of_nonneg_left hNative hax
    _ ≤ ax * (c * (ay * ‖Pref (M x)‖ + ‖J (IX x)‖)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (add_le_add hY le_rfl) hc.le) hax
    _ ≤ ax * (c * ((ay+1) * (‖Pref (M x)‖ + ‖J (IX x)‖))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hScale hc.le) hax
    _ ≤ (ax+1)*c*(ay+1)*(‖Pref (M x)‖ + ‖J (IX x)‖) := by
      have hIncrease := mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_right zero_le_one : ax ≤ ax+1)
        (show 0 ≤ c*((ay+1)*(‖Pref (M x)‖+‖J (IX x)‖)) from by positivity)
      simpa only [mul_assoc] using hIncrease

/-- The actual compact cutoff estimate and literal sharp commutator give
the same uncut reference bound used by the axis branch. The periodic compact
read and actual commutator are retained in one finite Hilbert remainder. -/
theorem same_ordinary_cutoff_and_sharp_commutator_give_the_uncut_Hilbert_bound
    {X H : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    (Pref : X →L[ℝ] H) (M : X →L[ℝ] X)
    (J : X →L[ℝ] PeriodicBodyL2) (hJ : IsCompactOperator J)
    (MY Dcut : H →L[ℝ] H) (Jsharp : X →L[ℝ] H)
    (hSharp : IsCompactOperator Jsharp)
    (hCommutator : Pref.comp M = MY.comp Pref + Dcut.comp Jsharp)
    (c : ℝ) (hc : 0 < c)
    (hBound : ∀ x : X, ‖M x‖ ≤ c * (‖Pref (M x)‖ + ‖J x‖)) :
    SameOrdinaryCutoffHilbertLeftBounds Pref Pref M := by
  let Ccut := Dcut.comp Jsharp
  have hCcut : IsCompactOperator Ccut := hSharp.clm_comp Dcut
  let cost : ℝ := c * (‖MY‖+1)
  have hCost : 0 < cost := mul_pos hc (by positivity)
  have hUncut (x : X) :
      ‖M x‖ ≤ cost * (‖Pref x‖ + (‖J x‖ + ‖Ccut x‖)) := by
    have hEquation : Pref (M x) = MY (Pref x) + Ccut x :=
      congrArg (fun L : X →L[ℝ] H => L x) hCommutator
    have hRow : ‖Pref (M x)‖ ≤ ‖MY‖ * ‖Pref x‖ + ‖Ccut x‖ := by
      rw [hEquation]
      exact (norm_add_le _ _).trans (add_le_add (MY.le_opNorm _) le_rfl)
    have hScale : ‖MY‖*‖Pref x‖+‖Ccut x‖+‖J x‖ ≤
        (‖MY‖+1)*(‖Pref x‖+(‖J x‖+‖Ccut x‖)) := by
      nlinarith [norm_nonneg MY,norm_nonneg (Pref x),norm_nonneg (J x),
        norm_nonneg (Ccut x),mul_nonneg (norm_nonneg MY) (norm_nonneg (J x)),
        mul_nonneg (norm_nonneg MY) (norm_nonneg (Ccut x))]
    calc
      ‖M x‖ ≤ c*(‖Pref (M x)‖+‖J x‖) := hBound x
      _ ≤ c*(‖MY‖*‖Pref x‖+‖Ccut x‖+‖J x‖) :=
        mul_le_mul_of_nonneg_left (add_le_add hRow le_rfl) hc.le
      _ ≤ c*((‖MY‖+1)*(‖Pref x‖+(‖J x‖+‖Ccut x‖))) :=
        mul_le_mul_of_nonneg_left hScale hc.le
      _ = cost*(‖Pref x‖+(‖J x‖+‖Ccut x‖)) := by
        dsimp only [cost]
        ring
  apply actual_finite_ordinary_left_bounds_have_one_compact_Hilbert_remainder
  refine ⟨1,(fun _ => J),(fun _ => 0),(fun _ => 0),
    (fun _ => Ccut),(fun _ => Ccut),?_,cost,hCost,?_⟩
  · intro j
    exact ⟨hJ,isCompactOperator_zero,isCompactOperator_zero,hCcut,hCcut⟩
  · intro x
    have h := hUncut x
    simpa only [Fin.sum_univ_one,ContinuousLinearMap.zero_apply,norm_zero,add_zero]
      using And.intro h h

#print axioms same_native_compact_bound_uses_the_given_source_and_target
#print axioms same_ordinary_cutoff_and_sharp_commutator_give_the_uncut_Hilbert_bound
end Pro002V004.OriginalGivenOrdinaryCompactLeftBound
end -- original noncomputable section
end -- isolated proof unit

/- Exact preserved proof unit: KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002GivenOrdinaryCompactLeftEstimate -/
section
noncomputable section
open Set Function Filter MeasureTheory Manifold Bundle ContinuousLinearMap
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm
open KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherNativeTarget
open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002RealizationIntrinsicPairings
open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002NativeBodyFullRankRead
open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002NativeBodyPeriodicRead
open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002BodyFirstGraphEquivalence
open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002ActualPeriodicFirstCommutator
open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002ActualPeriodicBodyEstimate
open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002NativeCutoffRows
open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002OrdinaryAnchoredHomRead
open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002OrdinaryHomCoordinates
open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002OrdinaryAffineMeasure
open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002OrdinaryRestrictedPeriodicRead
open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002OrdinaryNormalizedPhysicalCell
open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002OrdinaryOriginalAffineVolume
open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherActualOrdinaryCompletedRows
open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002OrdinaryActualReadIdentification
open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002OrdinaryActualNativeCutoffEstimate
open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002OrdinaryActualCutoffPhysicalSupport
open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002OrdinaryNativeLocalEstimate
open scoped Topology ContDiff Manifold BigOperators ENNReal InnerProductSpace Matrix.Norms.Elementwise
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 300000
set_option linter.style.haveILetI false

open private color_dimension from
  KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002NativeBodyFullRankRead
open private principalCoefficient rawCoefficient pair3 lowerCoefficient covariantCoefficient matrixRead_apply from
  KnotHolonomy.ProofExecution20261113.OriginalASDBodyChartParametrix

open OriginalASDMeasuredPRO002GivenOrdinaryNativeLeftEstimate
open OriginalASDRegularSourcePRO002OrdinaryCompactHilbertRemainder
open Pro002V004.OriginalGivenOrdinaryCompactLeftBound

namespace KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002GivenOrdinaryCompactLeftEstimate
universe u v

local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩

/-- One fixed original normalized ordinary cell, the given native cutoff,
and its literal sharp commutator supply the uncut compact Hilbert estimate. -/
theorem same_given_ordinary_cell_has_the_original_uncut_compact_Hilbert_left_bound
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hGeom : S.GeometryConditions) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
    ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ S.weight →
    (∀ q : ASDGeometry.Complement S.completion,0 < S.weight q) →
    ∃ delta > (0 : ℝ),
    ∀ (a : ASDGeometry.Complement S.completion) (L : Model 4 ≃L[ℝ] Model 4),
    let c := extChartAt (𝓡 4) a
    let coord := fun z : Model 4 => c a+L z
    let qMap := fun z : Model 4 => c.symm (coord z)
    let dir := fun (z : Model 4) (i : Fin 4) =>
      mfderiv (𝓡 4) (𝓡 4) qMap z (EuclideanSpace.single i 1)
    let gram : Model 4 → Matrix (Fin 4) (Fin 4) ℝ := fun z i j =>
      S.metricData.metric.tensor (qMap z) (dir z i) (dir z j)
    ∀ Uhat : Set (Model 4),
      IsOpen Uhat → IsCompact (closure Uhat) →
      closure Uhat ⊆ coord ⁻¹' AdjointTensorChartReadout.chartDomain S.bundle S.adjoint a →
      closure Uhat ⊆ physicalOpenBox →
      (∀ z ∈ closure Uhat,(gram z).PosDef ∧ ‖gram z-1‖ < delta ∧
        ASDGeometry.volumeCoefficient S.completion S.metricData.metric (qMap z) *
          Matrix.det (fun i j : Fin 4 =>
            (ASDGeometry.tangentCoordinates S.completion (qMap z) (dir z j)).ofLp i) =
              Real.sqrt (Matrix.det (gram z))) →
    ∀ (O Kc : Set (Model 4)), IsOpen O → IsCompact (closure O) → closure O ⊆ Uhat →
      IsCompact Kc → Kc ⊆ O →
    ∀ (χ : ASDGeometry.Complement S.completion → ℝ),
      ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ χ → tsupport χ ⊆ qMap '' Kc →
    ∀ (SX : Submodule ℝ (ASDLinearization.SourceSpace S.measure 1))
      (TY : Submodule ℝ (ASDLinearization.TargetSpace S.measure 1))
      (X : Type v) [NormedAddCommGroup X] [NormedSpace ℝ X]
      (IX : X ≃L[ℝ] SX) (IY : Lp (EuclideanSpace ℝ (Fin 12)) 2 S.measure ≃L[ℝ] TY)
      (Pref : X →L[ℝ] Lp (EuclideanSpace ℝ (Fin 12)) 2 S.measure)
      (hPref : ASDLinearization.Realizes S.bundle S.adjoint S.atlas S.metricData.metric
        S.measure S.reference S.nativeAdjoint 1 S.weight 0 SX TY
          (IY.toContinuousLinearMap.comp (Pref.comp IX.symm.toContinuousLinearMap)))
      (M : X →L[ℝ] X)
      (MY Dcut : Lp (EuclideanSpace ℝ (Fin 12)) 2 S.measure →L[ℝ]
        Lp (EuclideanSpace ℝ (Fin 12)) 2 S.measure)
      (Jsharp : X →L[ℝ] Lp (EuclideanSpace ℝ (Fin 12)) 2 S.measure),
      (∀ (b : ASDLinearization.InputCore S.bundle S.adjoint S.atlas S.metricData.metric
          S.measure S.reference S.nativeAdjoint 1) (x : X),
        (IX x : ASDLinearization.SourceSpace S.measure 1) =
          ASDDomains.jetMap S.bundle S.adjoint S.atlas S.metricData.metric S.measure
            S.reference.val.val S.nativeAdjoint 1 1 b →
        ∃ bχ : ASDLinearization.InputCore S.bundle S.adjoint S.atlas S.metricData.metric
            S.measure S.reference S.nativeAdjoint 1,
          bχ.val.val = (fun q => χ q • b.val.val q) ∧
          (IX (M x) : ASDLinearization.SourceSpace S.measure 1) =
            ASDDomains.jetMap S.bundle S.adjoint S.atlas S.metricData.metric S.measure
              S.reference.val.val S.nativeAdjoint 1 1 bχ) →
      IsCompactOperator Jsharp →
      Pref.comp M = MY.comp Pref + Dcut.comp Jsharp →
      SameOrdinaryCutoffHilbertLeftBounds Pref Pref M := by
  classical
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  let P := ASDGeometry.Complement S.completion
  letI : MeasurableSpace P := borel P
  letI : BorelSpace P := ⟨rfl⟩
  letI : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q
  letI : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q
  letI : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q
  letI : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q
  letI : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q
  letI : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace S.bundle q
  letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  intro hWeight hWeightPos
  obtain ⟨δ,hδ,hGiven⟩ :=
    same_given_original_ordinary_cell_and_native_cutoff_have_their_compact_left_estimate
      S hGeom hWeight hWeightPos
  refine ⟨δ,hδ,?_⟩
  intro a L c coord qMap dir gram Uhat hUhat hCompactUhat hChartUhat hBoxUhat hCell
    O Kc hO hCompactO hOUhat hKc hKO χ hχ hχSupport
    SX TY X _ _ IX IY Pref hPref M MY Dcut Jsharp hMCore hSharp hCommutator
  let Pnative := IY.toContinuousLinearMap.comp (Pref.comp IX.symm.toContinuousLinearMap)
  let Mnative := IX.toContinuousLinearMap.comp (M.comp IX.symm.toContinuousLinearMap)
  have hNativeCore (b : ASDLinearization.InputCore S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference S.nativeAdjoint 1) :
      ∃ bχ : ASDLinearization.InputCore S.bundle S.adjoint S.atlas S.metricData.metric
          S.measure S.reference S.nativeAdjoint 1,
        bχ.val.val = (fun q => χ q • b.val.val q) ∧
        Mnative (actualOriginalCoreInSourceSubmodule S 1 SX hPref.1 b) =
          actualOriginalCoreInSourceSubmodule S 1 SX hPref.1 bχ := by
    let x := IX.symm (actualOriginalCoreInSourceSubmodule S 1 SX hPref.1 b)
    have hx : (IX x : ASDLinearization.SourceSpace S.measure 1) =
        ASDDomains.jetMap S.bundle S.adjoint S.atlas S.metricData.metric S.measure
          S.reference.val.val S.nativeAdjoint 1 1 b := by
      rw [IX.apply_symm_apply]
      rfl
    obtain ⟨bχ,hProduct,hMap⟩ := hMCore b x hx
    refine ⟨bχ,hProduct,?_⟩
    apply Subtype.ext
    exact hMap
  obtain ⟨J,hJ,c,hc,hNative⟩ := hGiven a L Uhat hUhat hCompactUhat hChartUhat hBoxUhat hCell
    O Kc hO hCompactO hOUhat hKc hKO χ hχ hχSupport SX TY Pnative hPref Mnative hNativeCore
  obtain ⟨hJX,C,hC,hX⟩ := same_native_compact_bound_uses_the_given_source_and_target
    IX IY Pref M J hJ c hc hNative
  exact same_ordinary_cutoff_and_sharp_commutator_give_the_uncut_Hilbert_bound
    Pref M (J.comp IX.toContinuousLinearMap) hJX MY Dcut Jsharp hSharp hCommutator C hC hX

#print axioms same_given_ordinary_cell_has_the_original_uncut_compact_Hilbert_left_bound
end KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002GivenOrdinaryCompactLeftEstimate
end -- original noncomputable section
end -- isolated proof unit

/- Exact preserved proof unit: Pro002V004.OriginalNativeDifferenceSupportedZero -/
section
noncomputable section
open Set Function Filter MeasureTheory Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open scoped Topology ContDiff Manifold ENNReal
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 200000

open private nativeTargetEquiv dense_core_map from
  KnotHolonomy.ProofExecution20261113.OriginalASDFrozenConnectionHasTheSameCompactNativeGraphDifference

namespace Pro002V004.OriginalNativeDifferenceSupportedZero
universe u

/-- If the actual two connection tensors agree wherever the supplied scalar
cutoff is nonzero, the cutoff of their original closed-graph difference is
zero. The proof uses their actual original CoreGraph rows, the native
pointwise difference formula, and density in the same SourceSet. -/
theorem same_actual_connection_agreement_kills_the_original_target_cutoff_difference
    {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk nu omega) :
    let G := S.completion
    let P := ASDGeometry.Complement G
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    letI : MeasurableSpace P := borel P
    let E := S.bundle
    let J := S.adjoint
    let g := S.metricData.metric
    let mu := S.measure
    let D := S.nativeAdjoint
    let phi := S.weight
    let XT := ASDLinearization.SourceSpace mu 1
    let YT := ASDLinearization.TargetSpace mu 1
    let Core := ASDLinearization.InputCore E J S.atlas g mu S.reference D 1
    let jet := ASDDomains.jetMap E J S.atlas g mu S.reference.val.val D 1 1
    let CG := ASDLinearization.CoreGraph E J S.atlas g mu S.reference D 1 phi
    let read := fun (y : YT) (q : P) => WithLp.toLp 2
      (y.ofLp.1.ofLp (0 : Fin 1) q,y.ofLp.2.ofLp (0 : Fin 1) q)
    (∀ q : P,0 < phi q) → ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ phi →
    ∀ (a0 a1 : ASDAdjoint.CovariantTensor E 1)
      (SX : Submodule ℝ XT) (TY : Submodule ℝ YT)
      (P0 P1 : SX →L[ℝ] TY),
      ASDLinearization.Realizes E J S.atlas g mu S.reference D 1 phi a0 SX TY P0 →
      ASDLinearization.Realizes E J S.atlas g mu S.reference D 1 phi a1 SX TY P1 →
      (∀ b : Core,∃ y : YT,(jet b,y) ∈ CG a0) →
      (∀ b : Core,∃ y : YT,(jet b,y) ∈ CG a1) →
    ∀ (chi : P → ℝ) (MY : TY →L[ℝ] TY),
      (∀ q : P,chi q ≠ 0 → a0 q = a1 q) →
      (∀ y : TY,read (MY y) =ᵐ[mu] fun q => chi q • read y q) →
      MY.comp (P0-P1) = 0 := by
  classical
  intro G P
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : MeasurableSpace P := borel P
  intro E J g mu D phi XT YT Core jet CG read hPositive hWeight
    a0 a1 SX TY P0 P1 hP0 hP1 hCore0 hCore1 chi MY hAgreement hMY
  let Z := fun p : ℕ => CovariantSobolev.JetValue (n := 4)
    (r := ASDDomains.coefficientDimension) p 0
  let ZY := WithLp 2 (Z 0 × Z 2)
  have hReadZero : read (0 : TY) =ᵐ[mu] fun _ => (0 : ZY) := by
    filter_upwards [Lp.coeFn_zero (Z 0) 2 mu,Lp.coeFn_zero (Z 2) 2 mu] with q h0 h2
    change WithLp.toLp 2 (((0 : Lp (Z 0) 2 mu) q),((0 : Lp (Z 2) 2 mu) q)) = _
    rw [h0,h2]
    rfl
  have hReadInj (y z : TY) (h : read y =ᵐ[mu] read z) : y = z := by
    apply Subtype.ext
    apply (nativeTargetEquiv mu).injective
    apply (WithLp.equiv 2 _).injective
    apply Prod.ext
    · exact Lp.ext (h.mono fun q hq => congrArg (fun w : ZY => w.ofLp.1) hq)
    · exact Lp.ext (h.mono fun q hq => congrArg (fun w : ZY => w.ofLp.2) hq)
  have hClosure : (SX : Set XT) = closure (range jet) := hP0.1
  let liftCore (b : Core) : SX := ⟨jet b,by
    change jet b ∈ (SX : Set XT)
    rw [hClosure]
    exact subset_closure (mem_range_self b)⟩
  have hDense : DenseRange liftCore := dense_core_map jet SX hClosure
  have hIdentify (a : ASDAdjoint.CovariantTensor E 1) (Pa : SX →L[ℝ] TY)
      (hPa : ASDLinearization.Realizes E J S.atlas g mu S.reference D 1 phi a SX TY Pa)
      (b : Core) (y : YT) (hy : (jet b,y) ∈ CG a) :
      (Pa (liftCore b)).val = y := by
    have hc : (jet b,y) ∈ ASDLinearization.ClosedGraph E J S.atlas g mu S.reference D 1 phi a :=
      subset_closure hy
    rw [← hPa.2.2.2.2] at hc
    obtain ⟨x,hx⟩ := hc
    have he : x = liftCore b := Subtype.ext (congrArg Prod.fst hx)
    simpa only [he] using congrArg Prod.snd hx
  obtain ⟨bracket,hBracket,_hFirst,_hSecond⟩ :=
    OriginalASDLinearizationHasItsActualPointwiseNativeRows.the_original_weighted_variation_has_actual_trace_and_exterior_rows_on_its_core S
  obtain ⟨C,hC,hNorm⟩ :=
    OriginalASDRegularSourcePRO002NativeFreezeNorm.actual_core_pair_has_the_same_uniform_norm_majorant
      S hPositive hWeight bracket hBracket
  let difference := P0-P1
  let output := MY.comp difference
  have hOnCore (b : Core) : output (liftCore b) = 0 := by
    obtain ⟨y0,hy0⟩ := hCore0 b
    obtain ⟨y1,hy1⟩ := hCore1 b
    have h0 := hIdentify a0 P0 hP0 b y0 hy0
    have h1 := hIdentify a1 P1 hP1 b y1 hy1
    have hSame (q : P) : read (difference (liftCore b)) q = read (y0-y1) q := by
      change read ((P0 (liftCore b)).val-(P1 (liftCore b)).val) q = _
      rw [h0,h1]
    have hBound := hNorm a0 a1 b y0 y1 hy0 hy1
    apply hReadInj
    filter_upwards [hMY (difference (liftCore b)),hBound,hReadZero]
      with q hCut hBoundq hZeroq
    change read (MY (difference (liftCore b))) q = read (0 : TY) q
    rw [hCut,hZeroq]
    by_cases hchi : chi q = 0
    · rw [hchi,zero_smul]
    · have hNativeZero : read (difference (liftCore b)) q = 0 := by
        have hNormZero : ‖read (difference (liftCore b)) q‖ ≤ 0 := by
          rw [hSame]
          simpa only [hAgreement q hchi,sub_self,map_zero,norm_zero,mul_zero,zero_mul]
            using hBoundq
        exact norm_eq_zero.mp (le_antisymm hNormZero (norm_nonneg _))
      rw [hNativeZero,smul_zero]
  apply ContinuousLinearMap.ext
  intro x
  change output x = 0
  have hClosed : IsClosed {x : SX | output x = 0} :=
    isClosed_eq output.continuous continuous_const
  exact closure_minimal (range_subset_iff.mpr hOnCore) hClosed (hDense x)

/-- Transport this actual vanishing identity through the same supplied
source and target equivalences; the original two global operators remain. -/
theorem same_native_zero_cutoff_difference_uses_the_given_equivalences
    {X SX Y TY : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup SX] [NormedSpace ℝ SX]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup TY] [NormedSpace ℝ TY]
    (IX : X ≃L[ℝ] SX) (IY : Y ≃L[ℝ] TY)
    (P0 P1 : X →L[ℝ] Y) (MY : Y →L[ℝ] Y)
    (hNative :
      (IY.toContinuousLinearMap.comp (MY.comp IY.symm.toContinuousLinearMap)).comp
        ((IY.toContinuousLinearMap.comp (P0.comp IX.symm.toContinuousLinearMap))-
          (IY.toContinuousLinearMap.comp (P1.comp IX.symm.toContinuousLinearMap))) = 0) :
    MY.comp (P0-P1) = 0 := by
  apply ContinuousLinearMap.ext
  intro x
  apply IY.injective
  have h := congrArg (fun T : SX →L[ℝ] TY => T (IX x)) hNative
  simpa only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.zero_apply,ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.symm_apply_apply,map_sub,map_zero] using h

#print axioms same_actual_connection_agreement_kills_the_original_target_cutoff_difference
#print axioms same_native_zero_cutoff_difference_uses_the_given_equivalences
end Pro002V004.OriginalNativeDifferenceSupportedZero
end -- original noncomputable section
end -- isolated proof unit

/- Exact preserved proof unit: KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002GivenFrozenEndDifference -/
section
noncomputable section
open Set Function Filter MeasureTheory Manifold Bundle ContinuousLinearMap
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open OriginalASDLinearizationToNativeFredholm
open OriginalASDRegularSourcePRO002RealizationDifferentialRows
open OriginalASDRegularSourcePRO002LowRealizations
open Pro002V004.OriginalNativeDifferenceSupportedZero
open scoped Topology ContDiff Manifold ENNReal
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002GivenFrozenEndDifference
universe u v

/-- The actual regular source supplies both original core-output witnesses.
Where the given end cutoff is nonzero the same freeze is zero, so the
original frozen-minus-reference operator has identically zero cutoff.
The given P0 and Pref, their original carriers, and both frames are kept. -/
theorem same_regular_frozen_source_has_zero_difference_on_the_actual_end_cutoff
    {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk nu omega) (hGeom : S.GeometryConditions) :
    let G := S.completion
    let P := ASDGeometry.Complement G
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    letI : MeasurableSpace P := borel P
    let mu := S.measure
    let Y := Lp (EuclideanSpace ℝ (Fin 12)) 2 mu
    let XT := ASDLinearization.SourceSpace mu 1
    let YT := ASDLinearization.TargetSpace mu 1
    let Core := ASDLinearization.InputCore S.bundle S.adjoint S.atlas S.metricData.metric
      mu S.reference S.nativeAdjoint 1
    let jet := ASDDomains.jetMap S.bundle S.adjoint S.atlas S.metricData.metric mu
      S.reference.val.val S.nativeAdjoint 1 1
    let CG := ASDLinearization.CoreGraph S.bundle S.adjoint S.atlas S.metricData.metric
      mu S.reference S.nativeAdjoint 1 S.weight
    let read := fun (y : YT) (q : P) => WithLp.toLp 2
      ((WithLp.ofLp y).1 0 q,(WithLp.ofLp y).2 0 q)
    ∀ (isR : Bool → Prop),
      KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions S isR →
    ∀ (endRegion : Bool → Set P),(∀ e,IsOpen (endRegion e)) →
      (∀ e q,q ∈ endRegion e ↔
        ∃ (z : UnitS3 × Completion.PositiveTime)
          (hz : ASDGeometry.openEndMap (d := disk) e z ∉ Set.range (Completion.surfaceMap disk)),
          1 < z.2.val ∧ ASDGeometry.endPoint G e z hz = q) →
    ∀ (SX : Submodule ℝ XT) (TY : Submodule ℝ YT)
      (hSX : (SX : Set XT) = ASDLinearization.SourceSet S.bundle S.adjoint S.atlas
        S.metricData.metric mu S.reference S.nativeAdjoint 1)
      (hTY : (TY : Set YT) = ASDLinearization.TargetSet S.bundle S.adjoint S.atlas
        S.metricData.metric mu S.reference S.nativeAdjoint 1)
      (X : Type v) [NormedAddCommGroup X] [NormedSpace ℝ X]
      (IX : X ≃L[ℝ] SX) (IY : Y ≃L[ℝ] TY)
      (targetFrame : P → EuclideanSpace ℝ (Fin 12) →ₗᵢ[ℝ] NativePointRows),
      (∀ y : Y,read (IY y) =ᵐ[mu] fun q => targetFrame q (y q)) →
    ∀ (a : ASDAdjoint.CovariantTensor S.bundle 1)
      (aHigher : ASDDomains.Sobolev S.bundle S.adjoint S.atlas S.metricData.metric
        mu S.reference.val.val S.nativeAdjoint 1 S.order),
      ASDDomains.PhysicalRealization S.bundle S.adjoint S.atlas S.metricData.metric
        mu S.reference.val.val S.nativeAdjoint 1 S.order S.weight aHigher a →
    ∀ (freeze : P → ℝ),ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ freeze →
      (∀ q,0 ≤ freeze q ∧ freeze q ≤ 1) →
      let a0 : ASDAdjoint.CovariantTensor S.bundle 1 := fun q => freeze q • a q
    ∀ (P0 Pref : X →L[ℝ] Y),
      ASDLinearization.Realizes S.bundle S.adjoint S.atlas S.metricData.metric
        mu S.reference S.nativeAdjoint 1 S.weight a0 SX TY
        (IY.toContinuousLinearMap.comp (P0.comp IX.symm.toContinuousLinearMap)) →
      ASDLinearization.Realizes S.bundle S.adjoint S.atlas S.metricData.metric
        mu S.reference S.nativeAdjoint 1 S.weight 0 SX TY
        (IY.toContinuousLinearMap.comp (Pref.comp IX.symm.toContinuousLinearMap)) →
    ∀ (chi : P → ℝ) (MY : Y →L[ℝ] Y),
      (∀ q : P,chi q ≠ 0 → freeze q = 0) →
      (∀ y : Y,(fun q => read (IY (MY y)) q) =ᵐ[mu]
        fun q => chi q • read (IY y) q) →
      MY.comp (P0-Pref) = 0 := by
  classical
  intro G P
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : MeasurableSpace P := borel P
  intro mu Y XT YT Core jet CG read isR hRegular endRegion hOpen hRegion
    SX TY hSX hTY X _ _ IX IY targetFrame hRead a aHigher ha freeze hFreeze hBound
    a0 P0 Pref hP0 hPref chi MY hFreezeZero hMY
  obtain ⟨_hEnd,hPositive,hWeight,_hReciprocal,_hOrders⟩ :=
    OriginalASDRegularSourcePRO002Realizations.regular_source_has_the_actual_all_order_weight_and_reciprocal_bounds
      S hGeom isR hRegular endRegion hOpen hRegion
  obtain ⟨_P0,_Pa,_hP0,_hPa,_hDense,hFrozenCore⟩ :=
    regular_source_constructs_original_frozen_and_unfrozen_low_operators
      S hGeom isR hRegular endRegion hOpen hRegion SX TY hSX hTY X IX IY targetFrame hRead
      a aHigher ha freeze hFreeze hBound
  let zeroFreeze : P → ℝ := fun _ => 0
  have hZeroSmooth : ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ zeroFreeze := contMDiff_const
  have hZeroBound : ∀ q,0 ≤ zeroFreeze q ∧ zeroFreeze q ≤ 1 :=
    fun _ => ⟨le_rfl,zero_le_one⟩
  obtain ⟨_PRef,_PaRef,_hPRef,_hPaRef,_hDenseRef,hZeroCore⟩ :=
    regular_source_constructs_original_frozen_and_unfrozen_low_operators
      S hGeom isR hRegular endRegion hOpen hRegion SX TY hSX hTY X IX IY targetFrame hRead
      a aHigher ha zeroFreeze hZeroSmooth hZeroBound
  have hCore0 (b : Core) : ∃ y : YT,(jet b,y) ∈ CG a0 := by
    obtain ⟨ya,y0,_hya,hy0⟩ := hFrozenCore b
    exact ⟨y0,hy0⟩
  have hCoreRef (b : Core) : ∃ y : YT,(jet b,y) ∈ CG 0 := by
    obtain ⟨ya,y0,_hya,hy0⟩ := hZeroCore b
    have hZero : (fun q => zeroFreeze q • a q) = (0 : ASDAdjoint.CovariantTensor S.bundle 1) := by
      funext q
      change (0 : ℝ) • a q = 0
      exact zero_smul ℝ (a q)
    change (jet b,y0) ∈ CG (fun q => zeroFreeze q • a q) at hy0
    rw [hZero] at hy0
    exact ⟨y0,hy0⟩
  let N0 := IY.toContinuousLinearMap.comp (P0.comp IX.symm.toContinuousLinearMap)
  let Nref := IY.toContinuousLinearMap.comp (Pref.comp IX.symm.toContinuousLinearMap)
  let MYN := IY.toContinuousLinearMap.comp (MY.comp IY.symm.toContinuousLinearMap)
  have hNativeCut (y : TY) : read (MYN y) =ᵐ[mu] fun q => chi q • read y q := by
    have h := hMY (IY.symm y)
    simpa only [MYN,ContinuousLinearMap.comp_apply,ContinuousLinearEquiv.coe_coe,
      IY.apply_symm_apply] using h
  have hAgreement (q : P) (hq : chi q ≠ 0) :
      a0 q = (0 : ASDAdjoint.CovariantTensor S.bundle 1) q := by
    change freeze q • a q = 0
    rw [hFreezeZero q hq]
    exact zero_smul ℝ (a q)
  have hNative := same_actual_connection_agreement_kills_the_original_target_cutoff_difference
    S hPositive hWeight a0 (0 : ASDAdjoint.CovariantTensor S.bundle 1)
      SX TY N0 Nref hP0 hPref hCore0 hCoreRef chi MYN hAgreement hNativeCut
  exact same_native_zero_cutoff_difference_uses_the_given_equivalences IX IY P0 Pref MY hNative

#print axioms same_regular_frozen_source_has_zero_difference_on_the_actual_end_cutoff
end KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002GivenFrozenEndDifference
end -- original noncomputable section
end -- isolated proof unit

/- Exact preserved proof unit: KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002NativeHigherPatchAssembly -/
section
noncomputable section
open Set Function Filter MeasureTheory Manifold
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofExecution20261113
open OriginalASDLinearizationToNativeFredholm
open OriginalASDRegularSourcePRO002HigherSameSolutionLift
open OriginalASDRegularSourcePRO002RealizationNativeSubmodules
open scoped Topology ContDiff Manifold ENNReal BigOperators
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

namespace KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002NativeHigherPatchAssembly
universe u v w

/-- A finite actual square partition of native high returns gives one
vector in the original Sobolev space, with its exact global native zero
slot. The local carrier universe is independent of the final X and Ym. -/
theorem same_native_square_patches_sum_in_the_original_source
    {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk nu omega) {I : Type w} [Fintype I] :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    let P := ASDGeometry.Complement S.completion
    letI : MeasurableSpace P := borel P
    ∀ (k ell : ℕ)
      (old : ASDDomains.Sobolev S.bundle S.adjoint S.atlas S.metricData.metric
        S.measure S.reference.val.val S.nativeAdjoint 1 ell)
      (chi : I → P → ℝ),
      (∀ p : P, ∑ i : I, chi i p ^ 2 = 1) →
      ∀ patch : I → ASDDomains.Sobolev S.bundle S.adjoint S.atlas S.metricData.metric
        S.measure S.reference.val.val S.nativeAdjoint 1 k,
      (∀ i : I, (fun p => (patch i : ASDDomains.JetSpace S.measure 1 k) 0 p) =ᵐ[S.measure]
        fun p => chi i p ^ 2 • (old : ASDDomains.JetSpace S.measure 1 ell) 0 p) →
      ∃ high : ASDDomains.Sobolev S.bundle S.adjoint S.atlas S.metricData.metric
        S.measure S.reference.val.val S.nativeAdjoint 1 k,
        (high : ASDDomains.JetSpace S.measure 1 k) =
          ∑ i : I, (patch i : ASDDomains.JetSpace S.measure 1 k) ∧
        (high : ASDDomains.JetSpace S.measure 1 k) 0 =
          (old : ASDDomains.JetSpace S.measure 1 ell) 0 := by
  classical
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  intro P
  letI : MeasurableSpace P := borel P
  intro k ell old chi hSquare patch hRead
  let Z := originalNativeSobolevSubmodule S 1 k
  have hMem (i : I) : (patch i : ASDDomains.JetSpace S.measure 1 k) ∈ Z := by
    exact (patch i).property
  let total : ASDDomains.JetSpace S.measure 1 k :=
    ∑ i : I, (patch i : ASDDomains.JetSpace S.measure 1 k)
  have hTotal : total ∈ Z := Z.sum_mem (fun i _ => hMem i)
  let high : ASDDomains.Sobolev S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference.val.val S.nativeAdjoint 1 k := ⟨total,hTotal⟩
  refine ⟨high,rfl,?_⟩
  let zeroRead := PiLp.proj (p := 2) (𝕜 := ℝ)
    (β := fun j : Fin (k+1) => Lp (CovariantSobolev.JetValue (n := 4)
      (r := ASDDomains.coefficientDimension) 1 j.val) 2 S.measure) (0 : Fin (k+1))
  change zeroRead total = _
  dsimp only [total]
  rw [map_sum]
  apply Lp.ext
  have hAll : ∀ᵐ p ∂S.measure, ∀ i : I,
      (patch i : ASDDomains.JetSpace S.measure 1 k) 0 p =
        chi i p ^ 2 • (old : ASDDomains.JetSpace S.measure 1 ell) 0 p :=
    ae_all_iff.mpr hRead
  filter_upwards [Lp.coeFn_finsetSum Finset.univ
    (fun i : I => zeroRead (patch i : ASDDomains.JetSpace S.measure 1 k)), hAll]
    with p hSum hLocal
  calc
    _ = ∑ i : I, (patch i : ASDDomains.JetSpace S.measure 1 k) 0 p := by
      simpa only [Finset.sum_apply,zeroRead,PiLp.proj_apply] using hSum
    _ = ∑ i : I, chi i p ^ 2 • (old : ASDDomains.JetSpace S.measure 1 ell) 0 p :=
      Finset.sum_congr rfl (fun i _ => hLocal i)
    _ = (∑ i : I, chi i p ^ 2) • (old : ASDDomains.JetSpace S.measure 1 ell) 0 p := by
      rw [Finset.sum_smul]
    _ = _ := by rw [hSquare p,one_smul]

/-- Finite induction of genuine native one-order returns keeps the
identical low zero slot at every stage. The one-order construction remains
an explicit internal proof obligation to be supplied by actual local
elliptic gain and the finite patch theorem above. -/
theorem same_native_one_order_returns_keep_the_original_solution_at_every_order
    {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk nu omega) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
    let Native := fun k => ASDDomains.Sobolev S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference.val.val S.nativeAdjoint 1 k
    ∀ (m : ℕ) (hm : 1 ≤ m) (low : Native 1),
      (∀ (k : ℕ), 1 ≤ k → k < m →
        ∀ z : Native k,
          (z : ASDDomains.JetSpace S.measure 1 k) 0 =
            (low : ASDDomains.JetSpace S.measure 1 1) 0 →
          ∃ high : Native (k+1),
            (high : ASDDomains.JetSpace S.measure 1 (k+1)) 0 =
              (z : ASDDomains.JetSpace S.measure 1 k) 0) →
      ∃ high : Native m, (high : ASDDomains.JetSpace S.measure 1 m) 0 =
        (low : ASDDomains.JetSpace S.measure 1 1) 0 := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
  intro Native m hm low hStep
  have hInduction : ∀ (k : ℕ), 1 ≤ k → k ≤ m →
      ∃ z : Native k, (z : ASDDomains.JetSpace S.measure 1 k) 0 =
        (low : ASDDomains.JetSpace S.measure 1 1) 0 := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base =>
      intro _
      exact ⟨low,rfl⟩
    | succ k hk ih =>
      intro hkm
      obtain ⟨z,hz⟩ := ih (Nat.le_of_succ_le hkm)
      obtain ⟨high,hHigh⟩ := hStep k hk (lt_of_lt_of_le (Nat.lt_succ_self k) hkm) z hz
      exact ⟨high,hHigh.trans hz⟩
  exact hInduction m hm le_rfl

/-- Native zero-slot equality determines the whole original low jet.
This lets each intermediate high vector enter the contract's smoothing
maps using the supplied literal low restriction. -/
theorem same_native_high_zero_slot_has_the_given_original_low_restriction
    {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk nu omega) (hGeom : S.GeometryConditions) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
    ∀ (k : ℕ) (hk : 1 ≤ k)
      (z : ASDDomains.Sobolev S.bundle S.adjoint S.atlas S.metricData.metric
        S.measure S.reference.val.val S.nativeAdjoint 1 k)
      (low : ASDDomains.Sobolev S.bundle S.adjoint S.atlas S.metricData.metric
        S.measure S.reference.val.val S.nativeAdjoint 1 1),
      (z : ASDDomains.JetSpace S.measure 1 k) 0 =
        (low : ASDDomains.JetSpace S.measure 1 1) 0 →
      actualOriginalJetRestriction S 1 1 k hk (z : ASDDomains.JetSpace S.measure 1 k) =
        (low : ASDDomains.JetSpace S.measure 1 1) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
  intro k hk z low hZero
  let restricted : ASDDomains.Sobolev S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference.val.val S.nativeAdjoint 1 1 :=
    ⟨actualOriginalJetRestriction S 1 1 k hk z.val,
      actual_original_jet_restriction_maps_sobolev_set S 1 1 k hk z.val z.property⟩
  have h : ASDDomains.zeroJet S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference.val.val S.nativeAdjoint 1 1 restricted =
      ASDDomains.zeroJet S.bundle S.adjoint S.atlas S.metricData.metric
        S.measure S.reference.val.val S.nativeAdjoint 1 1 low := hZero
  exact congrArg Subtype.val (AdjointZeroJetFaithfulness.zeroJet_injective S.bundle S.adjoint
    S.atlas S.metricData.metric S.measure S.reference.val.val S.nativeAdjoint 1 1 hGeom.volume h)

#print axioms same_native_square_patches_sum_in_the_original_source
#print axioms same_native_one_order_returns_keep_the_original_solution_at_every_order
#print axioms same_native_high_zero_slot_has_the_given_original_low_restriction
end KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002NativeHigherPatchAssembly
end -- original noncomputable section
end -- isolated proof unit

/- Exact preserved proof unit: KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002ActualHigherForcingAssembly -/
section
noncomputable section
open Set Function Filter MeasureTheory Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open OriginalASDLinearizationToNativeFredholm
open OriginalASDRegularSourcePRO002HigherActualEquationForcing
open OriginalASDMeasuredPRO002NativeHigherPatchAssembly
open scoped Topology ContDiff Manifold ENNReal BigOperators
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

namespace KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002ActualHigherForcingAssembly
universe u v

/-- The contract's actual smoothing data, evaluated on the current original
native solution, supplies the two original higher forcing tensors. Equality
of the zero slot is sufficient: native zero-jet faithfulness first proves
the literal low restriction required by the same supplied smoothing maps.
The resulting low forcing is exactly the given Pa on the given IX/IY. -/
theorem same_actual_Q_solution_supplies_original_forcing_for_each_native_step
    {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk nu omega) (hGeom : S.GeometryConditions) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    let P := ASDGeometry.Complement S.completion
    letI : MeasurableSpace P := borel P
    let N := EuclideanSpace ℝ (Fin 12)
    let Y := Lp N 2 S.measure
    let XT := fun r => ASDLinearization.SourceSpace S.measure r
    let YT := fun r => ASDLinearization.TargetSpace S.measure r
    let Native := fun p k => ASDDomains.Sobolev S.bundle S.adjoint S.atlas
      S.metricData.metric S.measure S.reference.val.val S.nativeAdjoint p k
    ∀ (m k : ℕ) (hk : 1 ≤ k) (hkm : k < m)
      (X : Type v) [NormedAddCommGroup X] [NormedSpace ℝ X]
      (SX : Submodule ℝ (XT 1)) (TY : Submodule ℝ (YT 1))
      (IX : X ≃L[ℝ] SX) (IY : Y ≃L[ℝ] TY),
      (SX : Set (XT 1)) = ASDLinearization.SourceSet S.bundle S.adjoint S.atlas
        S.metricData.metric S.measure S.reference S.nativeAdjoint 1 →
    ∀ (value Pa Zlin : X →L[ℝ] Y),
      -- Zlin below is the already composed original stationary map.
      ∀ (Zraw : Y →L[ℝ] Y), Zlin = Zraw.comp value →
    ∀ (Omega : ℕ → X →L[ℝ] Y) (body : ℕ → X → P → N),
      (∀ j x,(fun p => Omega j x p) =ᵐ[S.measure] body j x) →
      Summable (fun j => ‖Omega j‖) →
      (∃ (SXk : Submodule ℝ (XT k)),
        (SXk : Set (XT k)) = ASDLinearization.SourceSet S.bundle S.adjoint S.atlas
          S.metricData.metric S.measure S.reference S.nativeAdjoint k ∧
        ∃ (Zk Ok : SXk →L[ℝ] YT (k+1)),
          (∀ z : SXk,
            Zk z ∈ ASDLinearization.TargetSet S.bundle S.adjoint S.atlas
              S.metricData.metric S.measure S.reference S.nativeAdjoint (k+1) ∧
            Ok z ∈ ASDLinearization.TargetSet S.bundle S.adjoint S.atlas
              S.metricData.metric S.measure S.reference S.nativeAdjoint (k+1)) ∧
          (∀ (z : SXk) (x : X),
            actualOriginalJetRestriction S 1 1 k hk z.val = (IX x : XT 1) →
            actualOriginalTargetJetRestriction S 1 (k+1) (by omega) (Zk z) =
              (IY (Zraw (value x)) : YT 1) ∧
            ∃ fO : Y,
              actualOriginalTargetJetRestriction S 1 (k+1) (by omega) (Ok z) =
                (IY fO : YT 1) ∧
              (fun p => fO p) =ᵐ[S.measure] fun p => ∑' j,body j x p)) →
    ∀ (x : X) (fm : YT m) (f : Y),
      fm ∈ ASDLinearization.TargetSet S.bundle S.adjoint S.atlas
        S.metricData.metric S.measure S.reference S.nativeAdjoint m →
      actualOriginalTargetJetRestriction S 1 m (by omega) fm = (IY f : YT 1) →
      (Pa + Zlin + ∑' j,Omega j) x = f →
    ∀ old : Native 1 k,
      (old : XT k) 0 = (IX x : XT 1) 0 →
      ∃ (f0 : Native 0 k) (f2 : Native 2 k),
        actualOriginalJetRestriction S 1 1 k hk old.val = (IX x : XT 1) ∧
        (IY (Pa x) : YT 1) = WithLp.toLp 2
          (actualOriginalJetRestriction S 0 0 k (Nat.zero_le k) f0.val,
           actualOriginalJetRestriction S 2 0 k (Nat.zero_le k) f2.val) := by
  classical
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  intro P
  letI : MeasurableSpace P := borel P
  intro N Y XT YT Native m k hk hkm X _ _ SX TY IX IY hSX
    value Pa Zlin Zraw hZlin Omega body hOmega hSum hSteps x fm f hfm hF hQ old hZero
  obtain ⟨SXk,hSXk,Zk,Ok,hMem,hLow⟩ := hSteps
  have hOldMem : old.val ∈ SXk := by
    change old.val ∈ (SXk : Set (XT k))
    rw [hSXk]
    exact old.property
  let z : SXk := ⟨old.val,hOldMem⟩
  have hLowMem : (IX x : XT 1) ∈ ASDDomains.SobolevJetSet S.bundle S.adjoint S.atlas
      S.metricData.metric S.measure S.reference.val.val S.nativeAdjoint 1 1 := by
    change (IX x : XT 1) ∈ ASDLinearization.SourceSet S.bundle S.adjoint S.atlas
      S.metricData.metric S.measure S.reference S.nativeAdjoint 1
    rw [← hSX]
    exact (IX x).property
  let low : Native 1 1 := ⟨IX x,hLowMem⟩
  have hRestriction : actualOriginalJetRestriction S 1 1 k hk old.val = (IX x : XT 1) :=
    same_native_high_zero_slot_has_the_given_original_low_restriction
      S hGeom k hk old low hZero
  have hActualQ : (Pa + Zraw.comp value + ∑' j,Omega j) x = f := by
    rw [← hZlin]
    exact hQ
  have hForcing := same_actual_Q_solution_has_original_higher_jets_for_its_local_linearized_forcing
    S m k hk hkm X SX TY SXk IX IY value Pa Zraw Omega body hOmega hSum
      Zk Ok hMem hLow z x fm f hRestriction hfm hF hActualQ
  let F : YT (k+1) := actualOriginalTargetJetRestriction S (k+1) m (by omega) fm - Zk z - Ok z
  let f0 : Native 0 k := ⟨(WithLp.ofLp F).1,hForcing.1⟩
  let f2 : Native 2 k := ⟨(WithLp.ofLp F).2,hForcing.2.1⟩
  refine ⟨f0,f2,hRestriction,?_⟩
  exact hForcing.2.2.symm

#print axioms same_actual_Q_solution_supplies_original_forcing_for_each_native_step
end KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002ActualHigherForcingAssembly
end -- original noncomputable section
end -- isolated proof unit
