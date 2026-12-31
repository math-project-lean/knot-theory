import KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002OrdinaryAllRankJetBounds
import KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002JetMeasurabilityAndDensity
import KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002CompactSmoothNativeReturn
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002OrdinaryNativeNormIntegration
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherNativeLimitTools
import KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002OrdinaryRankOneTensorReturn
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002OrdinaryAnchoredHomRead
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002OrdinaryHomCoordinates
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002OrdinaryAffineHomRead
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002OrdinaryHomMetricRead
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherActualCoverZeroReturn
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherWeakEquationBridge
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherFullAxisTranslation
import KnotHolonomy.ProofExecution20261113.OriginalASDHighNativeDomainHasItsPhysicalChartAndAffineConfiguration
import KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002AffineSmoothOrderedReturn
import KnotHolonomy.ProofExecution20261113.OriginalASDBodyWeakJetsAreTheSamePeriodicFourierGraph
import KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalAdjointAndHigherBodyGraph
import KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002OrdinaryNativeClosureAssembly

import KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002OrdinaryNativeHomCoresAssembly

noncomputable section

open Set Filter Function MeasureTheory Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open OriginalASDLinearizationToNativeFredholm
open OriginalASDSelectedSourceUsesItsActualFrames
open OriginalASDMeasuredPRO002JetMeasurabilityAndDensity
open OriginalASDMeasuredPRO002CompactSmoothNativeReturn
open OriginalASDMeasuredPRO002OrdinaryAllRankJetBounds
open OriginalASDRegularSourcePRO002HigherVanishingJets
open OriginalASDRegularSourcePRO002HigherNativeVanishingJets
open scoped Topology ContDiff Manifold ENNReal BigOperators

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

noncomputable section

open Set Filter Function MeasureTheory Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open OriginalASDLinearizationToNativeFredholm
open OriginalASDSelectedSourceUsesItsActualFrames
open OriginalASDMeasuredPRO002OrdinaryAllRankJetBounds
open OriginalASDMeasuredPRO002OrdinaryUniformCoreBounds
open OriginalASDRegularSourcePRO002HigherNativeLimitTools
open scoped Topology ContDiff Manifold ENNReal BigOperators

open private core_add core_smul jetMap_add jetMap_smul from
  KnotHolonomy.ProofExecution20261113.AdjointCoreSubspace
open private eLpNorm_eq_of_lp_read ofReal_ordered_norm_sum from
  KnotHolonomy.ProofExecution20261113.OriginalASDAllOrderCompactCoverApproximationsReturnTheSameClosedScalarJet

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000


noncomputable section

open Set Filter Function MeasureTheory Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open OriginalASDLinearizationToNativeFredholm
open OriginalASDSelectedSourceUsesItsActualFrames
open OriginalASDRegularSourcePRO002OrdinaryRankOneTensorReturn
open OriginalASDMeasuredPRO002OrdinaryRankOneTensorReturn
open OriginalASDMeasuredPRO002CompactSmoothNativeReturn
open OriginalASDRegularSourcePRO002OrdinaryAnchoredHomRead
open OriginalASDRegularSourcePRO002OrdinaryHomCoordinates
open OriginalASDRegularSourcePRO002OrdinaryHomMetricRead
open OriginalASDRegularSourcePRO002NativeBodyFullRankRead
open scoped Topology ContDiff Manifold ENNReal

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes true
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002OrdinaryCompactHomCompletion

universe u

open OriginalASDMeasuredPRO002OrdinaryNativeClosure
open OriginalASDMeasuredPRO002OrdinaryCompactHomCores

local instance : NormedAddCommGroup BodyHom := ContinuousLinearMap.toNormedAddCommGroup
local instance : NormedSpace ℝ BodyHom := ContinuousLinearMap.toNormedSpace

/-- The identical original completion proposition is named once before
elaborating its proof. The public signature uses this exact proposition by definition. -/
def SameCutoffHomCompletionExpected
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hFrame : ActualSourceFrameReads S)
    (hGeom : S.GeometryConditions) (hν : ν ≠ 0) : Prop :=
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    let P := ASDGeometry.Complement S.completion
    letI : MeasurableSpace P := borel P
    ∀ (k : ℕ) (anchor : P) (L : Set (Model 4)), IsCompact L →
      L ⊆ AdjointTensorChartReadout.chartDomain S.bundle S.adjoint anchor →
    let e := extChartAt (𝓡 4) anchor
    let V := e.source ∩ e ⁻¹' L
    let flat := (volume : Measure (Model 4)).restrict L
    ∀ (χ : P → ℝ), ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ χ → tsupport χ ⊆ V →
    ∃ D : ℝ, ∀ (theta : ℕ → Model 4 → BodyHom),
      (∀ n, ContDiff ℝ ∞ (theta n)) →
      ∀ (approx : List (Fin 4) → ℕ → Lp BodyHom 2 flat)
        (jets : List (Fin 4) → Lp BodyHom 2 flat),
        (∀ word, word.length ≤ k → ∀ n,
          (fun z => approx word n z) =ᵐ[flat] sameOrdinaryWord word (theta n)) →
        (∀ word, word.length ≤ k → Tendsto (approx word) atTop (𝓝 (jets word))) →
        ∃ a : ℕ → ASDLinearization.InputCore S.bundle S.adjoint S.atlas S.metricData.metric
          S.measure S.reference S.nativeAdjoint k,
          (∀ n, (a n).val.val = tensorOfActualHom S.completion S.bundle
            (fun q => χ q • actualHomChartReturn S.completion S.bundle S.adjoint anchor
              (fun q => theta n (e q)) q)) ∧
          ∃ x : ASDDomains.Sobolev S.bundle S.adjoint S.atlas S.metricData.metric
            S.measure S.reference.val.val S.nativeAdjoint 1 k,
            Tendsto (fun n => ASDDomains.ofCore S.bundle S.adjoint S.atlas S.metricData.metric
              S.measure S.reference.val.val S.nativeAdjoint 1 k (a n)) atTop (𝓝 x) ∧
            ‖(x : ASDDomains.JetSpace S.measure 1 k)‖ ≤
              D * ∑ j : Fin (k+1), ∑ word : Fin j.val → Fin 4, ‖jets (List.ofFn word)‖

private theorem sameCutoffHomCompletionProof
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hFrame : ActualSourceFrameReads S)
    (hGeom : S.GeometryConditions) (hν : ν ≠ 0) :
    SameCutoffHomCompletionExpected S hFrame hGeom hν := by
  classical
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  let P := ASDGeometry.Complement S.completion
  letI : MeasurableSpace P := borel P
  intro k anchor L hL hLU e V flat χ hχ hχV
  let U := AdjointTensorChartReadout.chartDomain S.bundle S.adjoint anchor
  have hFactorExists : ∃ M : Model 4 → BodyHom →L[ℝ] ActualHomMetricCoordinates,
      ContDiffOn ℝ ∞ M U ∧
      (∀ z, M z = χ (e.symm z) •
        actualHomMetricRead S.completion S.metricData.metric anchor z) ∧
      ∀ (f : P → BodyHom) (z : Model 4), z ∈ U →
        AdjointTensorChartReadout.localReadout S.bundle S.adjoint S.metricData.metric anchor
          (stdOrthonormalBasis ℝ ASDAdjoint.AdjointModel)
          (tensorOfActualHom S.completion S.bundle
            (fun q => χ q • actualHomChartReturn S.completion S.bundle S.adjoint anchor f q)) z =
          M z (f (e.symm z)) :=
    same_actual_hom_return_has_its_given_smooth_metric_factor S anchor χ hχ
  let M : Model 4 → BodyHom →L[ℝ] ActualHomMetricCoordinates := Classical.choose hFactorExists
  have hM := (Classical.choose_spec hFactorExists).1
  have hFactor := (Classical.choose_spec hFactorExists).2.2
  have hCloseExists := actual_source_frames_close_the_same_given_coordinate_approximations.{u,0}
    S hFrame hGeom hν 1 k anchor L hL hLU BodyHom M hM
  let D : ℝ := Classical.choose hCloseExists
  have hClose := Classical.choose_spec hCloseExists
  refine ⟨D,?_⟩
  intro theta hTheta approx jets hRead hLim
  let TV := actualTangentFamily S.completion
  let AV := ASDAdjoint.Fiber S.bundle
  let HV := fun q : P => TV q →L[ℝ] AV q
  let UH := e.source ∩ (trivializationAt ASDAdjoint.AdjointModel AV anchor).baseSet
  have hUH : IsOpen UH := (isOpen_extChartAt_source anchor).inter
    (trivializationAt ASDAdjoint.AdjointModel AV anchor).open_baseSet
  have hUHbase : UH ⊆ (trivializationAt BodyHom HV anchor).baseSet := by
    intro q hq
    rw [hom_trivializationAt_baseSet]
    refine ⟨?_,hq.2⟩
    simpa only [TangentBundle.trivializationAt_baseSet,e,extChartAt_source] using hq.1
  have hχUH : tsupport χ ⊆ UH := by
    intro q hq
    have hqV := hχV hq
    refine ⟨hqV.1,?_⟩
    have hAdj := (hLU hqV.2).2
    change e.symm (e q) ∈ (trivializationAt ASDAdjoint.AdjointModel AV anchor).baseSet at hAdj
    simpa only [e.left_inv hqV.1] using hAdj
  have he : ContMDiffOn (𝓡 4) 𝓘(ℝ,Model 4) ∞ e UH := by
    apply (contMDiffOn_extChartAt (I := 𝓡 4) (n := ∞) (x := anchor)).mono
    intro q hq
    simpa only [e,extChartAt_source] using hq.1
  let f : ℕ → P → BodyHom := fun n q => theta n (e q)
  let T := fun n => tensorOfActualHom S.completion S.bundle
    (fun q => χ q • actualHomChartReturn S.completion S.bundle S.adjoint anchor (f n) q)
  have hf (n : ℕ) : ContMDiffOn (𝓡 4) 𝓘(ℝ,BodyHom) ∞ (f n) UH :=
    (hTheta n).contMDiff.comp_contMDiffOn he
  have hT (n : ℕ) : CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel (T n) :=
    actual_compact_chart_hom_return_is_original_smooth S.completion S.bundle S.adjoint
      anchor UH hUH hUHbase χ hχ hχUH (f n) (hf n)
  have hZero (n : ℕ) (q : P) (hq : q ∉ V) : T n q = 0 := by
    have hqχ : q ∉ tsupport χ := fun h => hq (hχV h)
    apply ContinuousMultilinearMap.ext
    intro v
    rw [tensorOfActualHom_apply]
    change χ q • (actualHomChartReturn S.completion S.bundle S.adjoint anchor (f n) q (v 0)) = 0
    rw [image_eq_zero_of_notMem_tsupport hqχ]
    exact zero_smul ℝ _
  have hLiteral (n : ℕ) (z : Model 4) (hz : z ∈ U) :
      AdjointTensorChartReadout.localReadout S.bundle S.adjoint S.metricData.metric anchor
        (stdOrthonormalBasis ℝ ASDAdjoint.AdjointModel) (T n) z = M z (theta n z) := by
    have h := hFactor (f n) z hz
    have hSame : f n (e.symm z) = theta n z := by
      dsimp only [f]
      rw [e.right_inv hz.1]
    rw [hSame] at h
    exact h
  exact hClose T hT hZero theta (fun n => (hTheta n).contDiffOn) hLiteral
    approx jets hRead hLim


/-- The actual compact Hom inverse tensors, with the original physical
cutoff, complete in the unchanged native source at every order. The only
sequence read assumptions are on the given ordinary Hom coordinates. -/
theorem actual_source_frames_complete_the_same_cutoff_hom_coordinate_approximations
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hFrame : ActualSourceFrameReads S)
    (hGeom : S.GeometryConditions) (hν : ν ≠ 0) :
    SameCutoffHomCompletionExpected S hFrame hGeom hν := by
  exact sameCutoffHomCompletionProof S hFrame hGeom hν

end KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002OrdinaryCompactHomCompletion
