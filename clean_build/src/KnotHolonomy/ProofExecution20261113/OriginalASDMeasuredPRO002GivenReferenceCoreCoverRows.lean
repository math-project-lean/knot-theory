import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002LowRealizations
import KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002NormalizedOrbifoldFirstTensor
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherFullAxisWeightNormalization
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherFullAxisCovariantRow
import KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002SignedBodyAssembly
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002OrdinaryCompactHilbertRemainder
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002OrdinaryAxisRetainedGeometry
import Lean
import KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholmPRO002ActualPartition
import KnotHolonomy.ProofExecution20261113.OriginalASDActualBodyAtomsGiveTheSameFinitePhysicalSquareAtlas
import KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholmPRO002WeightContract
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002Realizations
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Matrix.Normed
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002NativeCutoffRows
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002PartitionGeometry
import Pro002Resume.OriginalConditionalZeroSolution


/- Original reference unit: OriginalASDMeasuredPRO002SameReferenceCoreValuesUnit -/
section

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle ContinuousLinearMap
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open OriginalASDRegularSourcePRO002RealizationReferenceCore
open OriginalASDRegularSourcePRO002RealizationDifferentialRows
open scoped Topology ContDiff Manifold ENNReal BigOperators
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 8192
set_option maxHeartbeats 5000000

open private preferredOrientationSign from
  KnotHolonomy.ProofExecution20261113.OriginalASDFrozenConnectionHasTheSameCompactNativeGraphDifference
open private modelRows from
  KnotHolonomy.ProofExecution20261113.OriginalASDFrozenNativeCutoffHasItsActualTwoCompactCommutatorRows

namespace KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002SameReferenceCoreValues
universe u v

/-- The published actual reference-core supplier identifies the output of
the already chosen reference realizer, on the same IX and IY. No second
reference operator or replacement source is introduced. -/
theorem same_given_reference_realizer_returns_each_original_core_with_the_same_two_jets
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
    let φ := S.weight;
    let μ := S.measure;
    let TY := ASDLinearization.TargetSpace μ 1;
    let Core := ASDLinearization.InputCore S.bundle S.adjoint S.atlas S.metricData.metric
      μ S.reference S.nativeAdjoint 1;
    let jet := ASDDomains.jetMap S.bundle S.adjoint S.atlas S.metricData.metric μ
      S.reference.val.val S.nativeAdjoint 1 1;
    let d : ∀ q : P, TangentSpace (𝓡 4) q →L[ℝ] ℝ :=
      fun q => (φ q)⁻¹ • mfderiv (𝓡 4) 𝓘(ℝ,ℝ) φ q;
    let R := fun (y : TY) (q : P) => WithLp.toLp 2
      ((WithLp.ofLp y).1 0 q, (WithLp.ofLp y).2 0 q);
    ∀ (isR : Bool → Prop),
      KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions S isR →
      ∀ (endRegion : Bool → Set P),
        (∀ e, IsOpen (endRegion e)) →
        (∀ e p, p ∈ endRegion e ↔
          ∃ (z : UnitS3 × Completion.PositiveTime)
            (hz : ASDGeometry.openEndMap (d := disk) e z ∉
              Set.range (Completion.surfaceMap disk)),
            1 < z.2.val ∧ ASDGeometry.endPoint G e z hz = p) →
    ∀ (TY₁ : Submodule ℝ TY)
      (hTY₁ : (TY₁ : Set TY) = ASDLinearization.TargetSet S.bundle S.adjoint S.atlas
        S.metricData.metric μ S.reference S.nativeAdjoint 1)
      (IY : Lp (EuclideanSpace ℝ (Fin 12)) 2 μ ≃L[ℝ] TY₁)
      (targetFrame : P → EuclideanSpace ℝ (Fin 12) →ₗᵢ[ℝ] NativePointRows),
      (∀ f : Lp (EuclideanSpace ℝ (Fin 12)) 2 μ,
        R (IY f) =ᵐ[μ] fun q => targetFrame q (f q)) →
      ∀ (SX : Submodule ℝ (ASDLinearization.SourceSpace μ 1))
        (X : Type v) [NormedAddCommGroup X] [NormedSpace ℝ X]
        (IX : X ≃L[ℝ] SX)
        (PRef : X →L[ℝ] Lp (EuclideanSpace ℝ (Fin 12)) 2 μ),
        ASDLinearization.Realizes S.bundle S.adjoint S.atlas S.metricData.metric
          μ S.reference S.nativeAdjoint 1 φ 0 SX TY₁
          (IY.toContinuousLinearMap.comp (PRef.comp IX.symm.toContinuousLinearMap)) →
      ∀ (b : Core) (x : X), (IX x : ASDLinearization.SourceSpace μ 1) = jet b →
        ((IX x : ASDLinearization.SourceSpace μ 1),(IY (PRef x) : TY)) ∈
          ASDLinearization.CoreGraph S.bundle S.adjoint S.atlas S.metricData.metric
            μ S.reference S.nativeAdjoint 1 φ 0 ∧
        (fun q => R (IY (PRef x)) q) =ᵐ[μ] fun q =>
          nativeFirstRows (preferredOrientationSign G q) ((jet b) (1 : Fin 2) q) +
          modelRows (preferredOrientationSign G q)
            (fun i => d q (CovariantSobolev.metricFrame S.metricData.metric q i))
            ((jet b) (0 : Fin 2) q) := by
  intro G P
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : MeasurableSpace P := borel P
  intro φ μ TY Core jet d R isR hRegular endRegion hOpen hRegion TY₁ hTY₁ IY targetFrame hRead
  intro SX X _ _ IX PRef hPRef b x hX
  obtain ⟨y,hy,hRows⟩ := regular_source_supplies_actual_reference_rows_with_the_same_two_jets
    S hGeom isR hRegular endRegion hOpen hRegion TY₁ hTY₁ IY targetFrame hRead b
  let N := IY.toContinuousLinearMap.comp (PRef.comp IX.symm.toContinuousLinearMap)
  have hClosed : (jet b,y) ∈ ASDLinearization.ClosedGraph S.bundle S.adjoint S.atlas
      S.metricData.metric μ S.reference S.nativeAdjoint 1 φ 0 := subset_closure hy
  rw [←hPRef.2.2.2.2] at hClosed
  obtain ⟨z,hz⟩ := hClosed
  have hzX : z = IX x := by
    apply Subtype.ext
    exact (congrArg Prod.fst hz).trans hX.symm
  have hY : (IY (PRef x) : TY) = y := by
    have h := congrArg Prod.snd hz
    rw [hzX] at h
    change (IY (PRef (IX.symm (IX x))) : TY) = y at h
    simpa only [IX.symm_apply_apply] using h
  refine ⟨?_,?_⟩
  · rw [hX,hY]
    exact hy
  · simpa only [hY] using hRows

end KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002SameReferenceCoreValues

end -- original noncomputable section
end -- isolated draft

/- Original reference unit: OriginalASDMeasuredPRO002ActualReferenceSmoothRows -/
section
noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open OriginalASDRegularSourcePRO002RealizationDifferentialRows
open OriginalASDRegularSourcePRO002RealizationNormalizedFirstTensor
open OriginalASDRegularSourcePRO002RealizationNormalizedRowNorm
open scoped Topology ContDiff Manifold ENNReal BigOperators
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 5000000

open private preferredOrientationSign from
  KnotHolonomy.ProofExecution20261113.OriginalASDFrozenConnectionHasTheSameCompactNativeGraphDifference
open private modelRows from
  KnotHolonomy.ProofExecution20261113.OriginalASDFrozenNativeCutoffHasItsActualTwoCompactCommutatorRows

namespace KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002ActualReferenceSmoothRows
universe u

/-- The exact two-jet row of a given original core is the trace/self-dual
row of its actual smooth normalized first covariant tensor. This keeps the
given core and given output; it never selects another witness from CoreGraph. -/
theorem same_reference_two_jet_row_has_its_given_core_smooth_normalized_tensor
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hGeom : S.GeometryConditions) :
    let G := S.completion
    let P := ASDGeometry.Complement G
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    letI : MeasurableSpace P := borel P
    let φ := S.weight
    let Core := ASDLinearization.InputCore S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference S.nativeAdjoint 1
    let jet := ASDDomains.jetMap S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint 1 1
    let d : ∀ q : P, TangentSpace (𝓡 4) q →L[ℝ] ℝ :=
      fun q => (φ q)⁻¹ • mfderiv (𝓡 4) 𝓘(ℝ,ℝ) φ q
    ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ φ →
      ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ (fun q => (φ q)⁻¹) → (∀ q, 0 < φ q) →
    ∀ (b : Core) (y : ASDLinearization.TargetSpace S.measure 1),
      (fun q => WithLp.toLp 2 ((WithLp.ofLp y).1 0 q,(WithLp.ofLp y).2 0 q)) =ᵐ[S.measure]
        (fun q => nativeFirstRows (preferredOrientationSign G q) ((jet b) (1 : Fin 2) q) +
          modelRows (preferredOrientationSign G q)
            (fun i => d q (CovariantSobolev.metricFrame S.metricData.metric q i))
            ((jet b) (0 : Fin 2) q)) →
      ∃ Tn : ASDAdjoint.CovariantTensor S.bundle 2,
        CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel Tn ∧
        (∀ q w, Tn q w = (φ q)⁻¹ • CovariantSobolev.jetAt ASDAdjoint.AdjointModel
          S.metricData.metric S.nativeAdjoint.val (fun p => φ p • b.val.val p) 1 q w) ∧
        (fun q => WithLp.toLp 2 ((WithLp.ofLp y).1 0 q,(WithLp.ofLp y).2 0 q)) =ᵐ[S.measure]
          fun q => nativeFirstRows (preferredOrientationSign G q)
            (CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel S.metricData.metric
              q ASDDomains.coefficientBasis (Tn q)) := by
  intro G P
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : MeasurableSpace P := borel P
  intro φ Core jet d hφ hiφ hPositive b y hRows
  obtain ⟨Tb,Tn,_hTb,hTn,hTbValue,hTnValue,hProduct⟩ :=
    same_weight_has_the_actual_smooth_normalized_first_tensor
      S hGeom φ hφ hiφ hPositive b.val.val b.val.property.1
  refine ⟨Tn,hTn,hTnValue,?_⟩
  have h0 := (b.val.property.2 (0 : Fin 2)).coeFn_toLp
  have h1 := (b.val.property.2 (1 : Fin 2)).coeFn_toLp
  filter_upwards [hRows,h0,h1] with q hq h0q h1q
  change (jet b) (0 : Fin 2) q = _ at h0q
  change (jet b) (1 : Fin 2) q = _ at h1q
  rw [hq,h0q,h1q]
  exact (same_normalized_first_rows_are_the_actual_two_jet_formula
    S d b.val.val Tb Tn hTbValue hProduct q).symm

end KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002ActualReferenceSmoothRows
end -- original noncomputable section
end -- isolated unchanged reference unit

/- Original reference unit: OriginalASDMeasuredPRO002ActualNormalizedCoverFirstTensor -/
section
noncomputable section
open Set Function Filter MeasureTheory Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open OriginalASDLinearizationToNativeFredholm OriginalASDDataToCoulombQuotient
open OriginalASDRegularSourcePRO002RealizationDifferentialRows
open OriginalASDRegularSourcePRO002RealizationFirstOrderBounds
open OriginalASDRegularSourcePRO002HigherFullAxisWeightNormalization
open OriginalASDMeasuredPRO002NormalizedOrbifoldFirstTensor
open scoped Topology ContDiff Manifold ENNReal BigOperators
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 8192
set_option maxHeartbeats 7000000
set_option synthInstance.maxHeartbeats 160000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002ActualNormalizedCoverFirstTensor
universe u

/-- Choose the original reference cover connection and the regular weight
lift once. Every original smooth orbifold one-form then has its actual
normalized first tensor with that same B and f in its literal cover row.
The retained cell coefficients can consume these universally quantified
B and f without identifying independent existential choices. -/
theorem same_original_reference_and_weight_give_the_literal_normalized_cover_first_tensor
    {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk nu omega) (hGeom : S.GeometryConditions)
    (hP : Nonempty (ASDGeometry.Complement S.completion))
    (isR : Bool → Prop)
    (hRegular : KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions
      S isR) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    ∀ (hWeight : ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ S.weight)
      (hInverse : ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ (fun q => (S.weight q)⁻¹)),
      (∀ q, 0 < S.weight q) →
      ∀ s : Completion.Surface disk,
        let C := S.atlas.charts s
        let U := ASDGeometry.uniformizingSource S.completion nu C.chart
        let Z := ASDAdjoint.OffAxisSource (G := S.completion) nu C.chart
        ∃ (B : Model 4 → Model 4 →L[ℝ] ASDAdjoint.AdjointModel →L[ℝ] ASDAdjoint.AdjointModel)
          (f : Model 4 → ℝ),
          ASDAdjoint.CoverConnectionCondition S.bundle C S.adjoint
            S.reference.val.val S.nativeAdjoint B ∧
          ContDiffOn ℝ ∞ f U ∧ (∀ z ∈ U, 0 < f z) ∧
          (∀ z : Z, f z.val = S.weight (ASDAdjoint.coverPoint nu C.chart z)) ∧
          (∀ (j : ℤ) (z : Model 4), z ∈ U → f (ASDAdjoint.deckCoordinates nu j z) = f z) ∧
          ∀ (b : ASDAdjoint.CovariantTensor S.bundle 1)
            (hb : CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel b)
            (hOrb : ASDAdjoint.OrbifoldSmoothTensor S.bundle S.atlas 1 b),
            ∃ (Tn : ASDAdjoint.CovariantTensor S.bundle 2)
              (hTn : CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel Tn)
              (hTnOrb : ASDAdjoint.OrbifoldSmoothTensor S.bundle S.atlas 2 Tn),
              (∀ q w, Tn q w = (S.weight q)⁻¹ • CovariantSobolev.jetAt ASDAdjoint.AdjointModel
                S.metricData.metric S.nativeAdjoint.val (fun p => S.weight p • b p) 1 q w) ∧
              let theta := originalOrbifoldTensorLift S.bundle C 1 b (hOrb s)
              let thetaN := originalOrbifoldTensorLift S.bundle C 2 Tn (hTnOrb s)
              ∀ (z : Z) (v : Fin 2 → Model 4),
                thetaN z.val v = actualOriginalCoverFirstJetTensor S hGeom s 1 B theta z.val v +
                  (f z.val)⁻¹ • actualCoverFirstJetScalarSymbol 1
                    (fderiv ℝ f z.val) (theta z.val) v := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  intro hWeight hInverse hPositive s C U Z
  obtain ⟨B,hB,hFirst⟩ := actual_original_native_first_jet_full_raw_cover_identity S hGeom s hP
  obtain ⟨f,hf,hfPositive,hfValue,hfDeck,_hi,_hLog,hNormalize⟩ :=
    same_regular_weight_normalizes_its_actual_full_axis_covariant_row S hGeom isR hRegular s
  refine ⟨B,f,hB,hf,hfPositive,hfValue,hfDeck,?_⟩
  intro b hb hOrb
  obtain ⟨Tb,Tn,_hTb,hTn,_hTbOrb,hTnOrb,_hTbValue,hTnValue,_hSum⟩ :=
    same_regular_weight_keeps_the_actual_normalized_first_tensor_orbifold_smooth
      S hGeom isR hRegular hWeight hInverse hPositive b hb hOrb
  refine ⟨Tn,hTn,hTnOrb,hTnValue,?_⟩
  intro theta thetaN z v
  let wb : ASDAdjoint.CovariantTensor S.bundle 1 := fun q => S.weight q • b q
  have hwb : CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel wb :=
    actual_original_native_smooth_tensor_scalar_mul S 1 S.weight b hWeight hb
  have hwbOrb : ASDAdjoint.OrbifoldSmoothTensor S.bundle S.atlas 1 wb :=
    actual_original_orbifold_smooth_tensor_scalar_mul S 1 S.weight
      (same_regular_weight_and_reciprocal_are_original_orbifold_scalars S isR hRegular).1 b hOrb
  let eta := originalOrbifoldTensorLift S.bundle C 1 wb (hwbOrb s)
  have hEta : ContDiffOn ℝ ∞ eta U :=
    original_orbifold_tensor_lift_smooth S.bundle C 1 wb (hwbOrb s)
  have hEtaRead (y : Z) : eta y.val =
      actualOriginalNativeTensorRawCoverRead S.bundle C 1 wb y.val :=
    (actual_original_native_tensor_raw_cover_read_eq_selected_lift
      S.bundle C 1 wb (hwbOrb s) y).symm
  have hFirstValue := congrArg (fun R => R v) (hFirst 1 wb hwb (hwbOrb s) z)
  rw [actual_original_native_tensor_raw_cover_read_apply] at hFirstValue
  have hJetValue := congrFun
    (AdjointHigherCovariantJets.smoothJetTensor_full_value S.bundle S.adjoint
      S.metricData.metric S.reference.val.val S.nativeAdjoint wb hwb 1
      (ASDAdjoint.coverPoint nu C.chart z))
    (fun j : Fin 2 => ASDAdjoint.coverTangent nu C.chart z (v j))
  have hFirstNative := (congrArg (C.fiberIsometry z) hJetValue).symm.trans hFirstValue
  have hNative : thetaN z.val v =
      (f z.val)⁻¹ • actualOriginalCoverFirstJetTensor S hGeom s 1 B eta z.val v := by
    rw [original_orbifold_tensor_lift_value,hTnValue,map_smul,←hfValue z]
    exact congrArg (fun a => (f z.val)⁻¹ • a) hFirstNative
  have hNormalizeValue := hNormalize B b hOrb eta hEta hEtaRead z 0 v
    (fun _ : Fin 1 => (0 : Model 4))
  simp only [map_zero,ContinuousLinearMap.zero_apply,add_zero] at hNormalizeValue
  exact hNative.trans hNormalizeValue

end KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002ActualNormalizedCoverFirstTensor

/- The shared literal row predicate is declared with its original fully
qualified name here so the forward actual-core row does not depend on the
separate reverse finite-deck proof. Its declaration body is unchanged. -/
namespace KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002GivenNormalizedCoverNaturality
universe u
local instance (p : ℕ) : NormedAddCommGroup (ContinuousMultilinearMap ℝ
    (fun _ : Fin p => Model 4) ASDAdjoint.AdjointModel) :=
  ContinuousMultilinearMap.normedAddCommGroup
local instance (p : ℕ) : NormedSpace ℝ (ContinuousMultilinearMap ℝ
    (fun _ : Fin p => Model 4) ASDAdjoint.AdjointModel) :=
  ContinuousMultilinearMap.normedSpace

/-- The literal normalized native row belonging to the supplied B and f.
This proposition retains every original tensor and selected orbifold lift. -/
def GivenNormalizedNativeTensorRows
    {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk nu omega) (hGeom : S.GeometryConditions)
    (s : Completion.Surface disk)
    (B : Model 4 → Model 4 →L[ℝ] ASDAdjoint.AdjointModel →L[ℝ] ASDAdjoint.AdjointModel)
    (f : Model 4 → ℝ) : Prop :=
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    let C := S.atlas.charts s
    let Z := ASDAdjoint.OffAxisSource (G := S.completion) nu C.chart
    ∀ (b : ASDAdjoint.CovariantTensor S.bundle 1)
      (hb : CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel b)
      (hOrb : ASDAdjoint.OrbifoldSmoothTensor S.bundle S.atlas 1 b),
      ∃ (Tn : ASDAdjoint.CovariantTensor S.bundle 2)
        (hTn : CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel Tn)
        (hTnOrb : ASDAdjoint.OrbifoldSmoothTensor S.bundle S.atlas 2 Tn),
        (∀ q w, Tn q w = (S.weight q)⁻¹ • CovariantSobolev.jetAt ASDAdjoint.AdjointModel
          S.metricData.metric S.nativeAdjoint.val (fun p => S.weight p • b p) 1 q w) ∧
        let theta := originalOrbifoldTensorLift S.bundle C 1 b (hOrb s)
        let thetaN := originalOrbifoldTensorLift S.bundle C 2 Tn (hTnOrb s)
        ∀ (z : Z) (v : Fin 2 → Model 4),
          thetaN z.val v = actualOriginalCoverFirstJetTensor S hGeom s 1 B theta z.val v +
            (f z.val)⁻¹ • actualCoverFirstJetScalarSymbol 1
              (fderiv ℝ f z.val) (theta z.val) v

end KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002GivenNormalizedCoverNaturality
end -- original noncomputable section
end -- isolated unchanged reference unit

/- Original reference unit: OriginalASDMeasuredPRO002GivenReferenceCoreCoverRows -/
section
noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle ContinuousLinearMap
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open OriginalASDRegularSourcePRO002RealizationReferenceCore
open OriginalASDRegularSourcePRO002RealizationDifferentialRows
open scoped Topology ContDiff Manifold ENNReal BigOperators
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 8192
set_option maxHeartbeats 5000000

open private preferredOrientationSign from
  KnotHolonomy.ProofExecution20261113.OriginalASDFrozenConnectionHasTheSameCompactNativeGraphDifference
open private modelRows from
  KnotHolonomy.ProofExecution20261113.OriginalASDFrozenNativeCutoffHasItsActualTwoCompactCommutatorRows

open OriginalASDMeasuredPRO002SameReferenceCoreValues
open OriginalASDMeasuredPRO002ActualReferenceSmoothRows
open OriginalASDMeasuredPRO002GivenNormalizedCoverNaturality
open OriginalASDLinearizationToNativeFredholm OriginalASDDataToCoulombQuotient

namespace KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002GivenReferenceCoreCoverRows
universe u v

/-- The caller's B/f and the caller's reference realizer meet on the same
original core and its actual normalized covariant tensor. All original
carriers, core graph, IX and IY remain the supplied values. -/
theorem same_given_reference_realizer_has_the_same_supplied_B_and_f_on_each_original_core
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
    let φ := S.weight;
    let μ := S.measure;
    let TY := ASDLinearization.TargetSpace μ 1;
    let Core := ASDLinearization.InputCore S.bundle S.adjoint S.atlas S.metricData.metric
      μ S.reference S.nativeAdjoint 1;
    let jet := ASDDomains.jetMap S.bundle S.adjoint S.atlas S.metricData.metric μ
      S.reference.val.val S.nativeAdjoint 1 1;
    let d : ∀ q : P, TangentSpace (𝓡 4) q →L[ℝ] ℝ :=
      fun q => (φ q)⁻¹ • mfderiv (𝓡 4) 𝓘(ℝ,ℝ) φ q;
    let R := fun (y : TY) (q : P) => WithLp.toLp 2
      ((WithLp.ofLp y).1 0 q, (WithLp.ofLp y).2 0 q);
    ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ φ →
      ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ (fun q => (φ q)⁻¹) → (∀ q, 0 < φ q) →
    ∀ (isR : Bool → Prop),
      KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions S isR →
      ∀ (endRegion : Bool → Set P),
        (∀ e, IsOpen (endRegion e)) →
        (∀ e p, p ∈ endRegion e ↔
          ∃ (z : UnitS3 × Completion.PositiveTime)
            (hz : ASDGeometry.openEndMap (d := disk) e z ∉
              Set.range (Completion.surfaceMap disk)),
            1 < z.2.val ∧ ASDGeometry.endPoint G e z hz = p) →
    ∀ (TY₁ : Submodule ℝ TY)
      (hTY₁ : (TY₁ : Set TY) = ASDLinearization.TargetSet S.bundle S.adjoint S.atlas
        S.metricData.metric μ S.reference S.nativeAdjoint 1)
      (IY : Lp (EuclideanSpace ℝ (Fin 12)) 2 μ ≃L[ℝ] TY₁)
      (targetFrame : P → EuclideanSpace ℝ (Fin 12) →ₗᵢ[ℝ] NativePointRows),
      (∀ f : Lp (EuclideanSpace ℝ (Fin 12)) 2 μ,
        R (IY f) =ᵐ[μ] fun q => targetFrame q (f q)) →
      ∀ (SX : Submodule ℝ (ASDLinearization.SourceSpace μ 1))
        (X : Type v) [NormedAddCommGroup X] [NormedSpace ℝ X]
        (IX : X ≃L[ℝ] SX)
        (PRef : X →L[ℝ] Lp (EuclideanSpace ℝ (Fin 12)) 2 μ),
        ASDLinearization.Realizes S.bundle S.adjoint S.atlas S.metricData.metric
          μ S.reference S.nativeAdjoint 1 φ 0 SX TY₁
          (IY.toContinuousLinearMap.comp (PRef.comp IX.symm.toContinuousLinearMap)) →
      ∀ (s : Completion.Surface disk)
        (B : Model 4 → Model 4 →L[ℝ] ASDAdjoint.AdjointModel →L[ℝ] ASDAdjoint.AdjointModel)
        (f : Model 4 → ℝ), GivenNormalizedNativeTensorRows S hGeom s B f →
      ∀ (b : Core) (x : X), (IX x : ASDLinearization.SourceSpace μ 1) = jet b →
        ∃ (Tn : ASDAdjoint.CovariantTensor S.bundle 2)
          (hTn : CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel Tn)
          (hOrb : ASDAdjoint.OrbifoldSmoothTensor S.bundle S.atlas 2 Tn),
          (∀ q w, Tn q w = (φ q)⁻¹ • CovariantSobolev.jetAt ASDAdjoint.AdjointModel
            S.metricData.metric S.nativeAdjoint.val (fun p => φ p • b.val.val p) 1 q w) ∧
          let C := S.atlas.charts s
          let Z := ASDAdjoint.OffAxisSource (G := S.completion) ν C.chart
          let theta := originalOrbifoldTensorLift S.bundle C 1 b.val.val (b.property s)
          let thetaN := originalOrbifoldTensorLift S.bundle C 2 Tn (hOrb s)
          (∀ (z : Z) (v : Fin 2 → Model 4),
            thetaN z.val v = actualOriginalCoverFirstJetTensor S hGeom s 1 B theta z.val v +
              (f z.val)⁻¹ • actualCoverFirstJetScalarSymbol 1
                (fderiv ℝ f z.val) (theta z.val) v) ∧
          (fun q => R (IY (PRef x)) q) =ᵐ[μ] fun q =>
            nativeFirstRows (preferredOrientationSign G q)
              (CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel S.metricData.metric
                q ASDDomains.coefficientBasis (Tn q)) := by
  intro G P
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : MeasurableSpace P := borel P
  intro φ μ TY Core jet d R hWeight hInverse hPositive isR hRegular
    endRegion hOpen hRegion TY₁ hTY₁ IY targetFrame hRead
    SX X _ _ IX PRef hPRef s B f hGiven b x hX
  obtain ⟨_hCore,hRows⟩ :=
    same_given_reference_realizer_returns_each_original_core_with_the_same_two_jets
      S hGeom isR hRegular endRegion hOpen hRegion TY₁ hTY₁ IY targetFrame hRead
      SX X IX PRef hPRef b x hX
  obtain ⟨T0,_hT0,hT0Value,hNative⟩ :=
    same_reference_two_jet_row_has_its_given_core_smooth_normalized_tensor
      S hGeom hWeight hInverse hPositive b (IY (PRef x)) hRows
  obtain ⟨Tn,hTn,hOrb,hTnValue,hCover⟩ :=
    hGiven b.val.val b.val.property.1 b.property
  have hSame : T0 = Tn := by
    funext q
    apply ContinuousMultilinearMap.ext
    intro w
    exact (hT0Value q w).trans (hTnValue q w).symm
  refine ⟨Tn,hTn,hOrb,hTnValue,hCover,?_⟩
  simpa only [hSame] using hNative

end KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002GivenReferenceCoreCoverRows
end -- original noncomputable section
end -- isolated unchanged reference unit


/- Exact retained reference unit: OriginalSignedNativeCompactLeftBound -/
section
noncomputable section
open Set Function MeasureTheory ContinuousLinearMap
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open OriginalASDRegularSourcePRO002NativeBodyFullRankRead
open OriginalASDRegularSourcePRO002NativeBodyPeriodicRead
open OriginalASDRegularSourcePRO002BodyFirstGraphEquivalence
open OriginalASDRegularSourcePRO002ActualPeriodicFirstCommutator
open OriginalASDRegularSourcePRO002HigherFullAxisSignedPrincipal
open OriginalASDMeasuredPRO002SignedBodyParametrices
open OriginalASDRegularSourcePRO002OrdinaryActualPartitionLeftEstimates
open OriginalASDRegularSourcePRO002OrdinaryCompactHilbertRemainder
open scoped Topology ContDiff BigOperators ENNReal
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 300000

open private actual_graph_compact_inclusions from
  KnotHolonomy.ProofExecution20261113.OriginalASDBodyChartParametrix

namespace Pro002V004.OriginalSignedNativeCompactLeftBound

local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩

/-- The actual signed local graph, native return and exact reference row
supply a compact left bound for the same native cutoff. The compact terms
are precisely the periodic zeroth read and the supplied sharp commutator;
no estimate of an arbitrary compact map by the original value is assumed.
The common Hilbert-remainder record is the one already used for ordinary
atoms, so the two actual body branches can be assembled together. -/
theorem same_signed_native_maps_supply_the_original_compact_left_bound
    {X H : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    (Pref : X →L[ℝ] H) (M : X →L[ℝ] X)
    (read : X →L[ℝ] actualRieszFirstBodyGraph)
    (ret : actualRieszFirstBodyGraph →L[ℝ] X)
    (target : H →L[ℝ] PeriodicBodyL2) (MY Dcut : H →L[ℝ] H)
    (Jsharp : X →L[ℝ] H) (hJsharp : IsCompactOperator Jsharp)
    (epsilon : ℝ) (hSign : epsilon = 1 ∨ epsilon = -1)
    (A : Fin 4 → Model 4 → BodyValue →L[ℝ] BodyValue)
    (hA : ∀ j, ContDiff ℝ ∞ (A j))
    (B : Model 4 → BodyValue →L[ℝ] BodyValue) (hB : Continuous B)
    (hSmall : ∀ j x,
      ‖A j x-signedPrincipal (1 : Matrix (Fin 4) (Fin 4) ℝ) epsilon j‖ ≤ (1/16 : ℝ))
    (hRoundtrip : ret.comp read = M)
    (hReference :
      (actualPeriodicFirstBodyOperator A (fun j => (hA j).continuous) B hB).comp read =
        target.comp (Pref.comp M))
    (hCommutator : Pref.comp M = MY.comp Pref + Dcut.comp Jsharp) :
    SameOrdinaryCutoffHilbertLeftBounds Pref Pref M := by
  classical
  obtain ⟨c,hc,hEstimate⟩ :=
    same_retained_signed_body_operator_has_both_first_order_estimates
      epsilon hSign A hA B hB hSmall
  let P := actualPeriodicFirstBodyOperator A (fun j => (hA j).continuous) B hB
  let Jzero := actualRieszFirstBodyValue.comp read
  let Jcomm := target.comp (Dcut.comp Jsharp)
  let row := target.comp MY
  have hJzero : IsCompactOperator Jzero := actual_graph_compact_inclusions.1.comp_clm read
  have hJcomm : IsCompactOperator Jcomm := (hJsharp.clm_comp Dcut).clm_comp target
  have hRow (x : X) : P (read x) = row (Pref x) + Jcomm x := by
    have h := congrArg (fun L : X →L[ℝ] PeriodicBodyL2 => L x) hReference
    have hC := congrArg (fun L : X →L[ℝ] H => L x) hCommutator
    change P (read x) = target (Pref (M x)) at h
    change Pref (M x) = MY (Pref x) + Dcut (Jsharp x) at hC
    rw [hC,map_add] at h
    exact h
  let cost : ℝ := (‖ret‖+1) * c * (‖row‖+1)
  have hRetNonneg : (0 : ℝ) ≤ ‖ret‖ := norm_nonneg ret
  have hCost : 0 < cost := mul_pos (mul_pos (by positivity) hc) (by positivity)
  have hBound (x : X) :
      ‖M x‖ ≤ cost * (‖Pref x‖ + (‖Jzero x‖ + ‖Jcomm x‖)) := by
    have hRound : ret (read x) = M x :=
      congrArg (fun L : X →L[ℝ] X => L x) hRoundtrip
    have hP : ‖P (read x)‖ ≤ ‖row‖ * ‖Pref x‖ + ‖Jcomm x‖ := by
      rw [hRow]
      exact (norm_add_le _ _).trans (add_le_add (row.le_opNorm _) (le_refl ‖Jcomm x‖))
    have hScale : ‖row‖ * ‖Pref x‖ + ‖Jcomm x‖ + ‖Jzero x‖ ≤
        (‖row‖+1) * (‖Pref x‖ + (‖Jzero x‖+‖Jcomm x‖)) := by
      have hR := norm_nonneg row
      have hP := norm_nonneg (Pref x)
      have hZ := norm_nonneg (Jzero x)
      have hC := norm_nonneg (Jcomm x)
      nlinarith [mul_nonneg hR hZ,mul_nonneg hR hC]
    calc
      ‖M x‖ = ‖ret (read x)‖ := congrArg norm hRound.symm
      _ ≤ ‖ret‖ * ‖read x‖ := ret.le_opNorm _
      _ ≤ ‖ret‖ * (c * (‖P (read x)‖ + ‖Jzero x‖)) :=
        mul_le_mul_of_nonneg_left (hEstimate (read x)).1 hRetNonneg
      _ ≤ ‖ret‖ * (c * (‖row‖*‖Pref x‖ + ‖Jcomm x‖ + ‖Jzero x‖)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (add_le_add hP (le_refl ‖Jzero x‖)) hc.le) hRetNonneg
      _ ≤ ‖ret‖ * (c * ((‖row‖+1) * (‖Pref x‖+(‖Jzero x‖+‖Jcomm x‖)))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hScale hc.le) hRetNonneg
      _ ≤ cost * (‖Pref x‖+(‖Jzero x‖+‖Jcomm x‖)) := by
        have hIncrease := mul_le_mul_of_nonneg_right
          (le_add_of_nonneg_right (zero_le_one : (0 : ℝ) ≤ 1) : ‖ret‖ ≤ ‖ret‖+1)
          (show 0 ≤ c * ((‖row‖+1) *
            (‖Pref x‖+(‖Jzero x‖+‖Jcomm x‖))) from by positivity)
        simpa only [cost,mul_assoc] using hIncrease
  apply actual_finite_ordinary_left_bounds_have_one_compact_Hilbert_remainder
  let J : Fin 2 → X →L[ℝ] PeriodicBodyL2 := Fin.cases Jzero (fun _ => Jcomm)
  refine ⟨2,J,(fun _ => 0),(fun _ => 0),(fun _ => 0),(fun _ => 0),?_,cost,hCost,?_⟩
  · intro j
    have hJ : IsCompactOperator (J j) := by
      fin_cases j
      · exact hJzero
      · exact hJcomm
    exact ⟨hJ,isCompactOperator_zero,isCompactOperator_zero,
      isCompactOperator_zero,isCompactOperator_zero⟩
  · intro x
    have h := hBound x
    simpa [J,Fin.sum_univ_succ] using And.intro h h

end Pro002V004.OriginalSignedNativeCompactLeftBound
end -- original noncomputable section
end -- isolated original unit

/- Exact retained reference unit: OriginalASDMeasuredPRO002RetainedGeometryWithEndStart -/
section
/-!
The partition is purely geometric.  The existing atom constructor also builds
weighted scalar coefficient models, and therefore asks for a positive weight
on the entire cover.  We invoke that constructor with the auxiliary scalar 1
and extract only its actual geometric chart domains and scalar cutoffs.  Every
completion, atlas, metric, bundle and reference field remains the original one.
No conclusion about the original weighted operators or their realizations is
inferred from the auxiliary coefficient models.
-/

/-!
This strengthened version retains the original atom constructor's ordinary
compact support witness. It calls exactly the same original Raw geometry and
unchanged auxiliary-weight geometric supplier. Every body atom is either tied
to an actual full-axis chart or has compact support in the complement itself.
The latter follows from its actual compact coordinate Q0; it is not inferred
from an ambient-compact public patch alone and is not a new SOURCE assumption.
-/

noncomputable section
open Set Function Filter Manifold MeasureTheory
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry KnotHolonomy.FullContracts20261013
open scoped Topology Manifold ContDiff BigOperators Matrix.Norms.Elementwise
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192


namespace KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002RetainedGeometryWithEndStart
universe u v
open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002OrdinaryAxisRetainedGeometry
open KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm
open KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholmPRO002ActualPartition
open private square_sum_function_at from
  KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholmPRO002ActualPartition

/-- The exact seven partition obligations in the original contract, with the
literal threshold T=2.  The last two clauses retain actual chart provenance and
full-axis lifts rather than treating arbitrary regions as body charts. -/
def SameOriginalFiniteOrbifoldPartitionWithEndStartExpected
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (δ : ℝ) : Prop :=
  let G := S.completion
  let P := ASDGeometry.Complement G
  letI := G.ambientT2
  letI := G.ambientCharts
  letI := G.ambientManifold
  S.GeometryConditions →
  ∀ (endRegion : Bool → Set P) (r : Bool → P → ℝ),
    (∀ e p, p ∈ endRegion e ↔
      ∃ (z : UnitS3 × Completion.PositiveTime)
        (hz : ASDGeometry.openEndMap (d := disk) e z ∉ Set.range (Completion.surfaceMap disk)),
        1 < z.2.val ∧ ASDGeometry.endPoint S.completion e z hz = p) →
    (∀ (e : Bool) (z : UnitS3 × Completion.PositiveTime)
      (hz : ASDGeometry.openEndMap (d := disk) e z ∉ Set.range (Completion.surfaceMap disk)),
      1 < z.2.val → r e (ASDGeometry.endPoint S.completion e z hz) = z.2.val) →
  ∃ (q : ℕ) (V : Fin q → Set P) (χ : (Fin q ⊕ Bool) → P → ℝ),
    (∀ j : Fin q, IsOpen (V j) ∧ IsCompact (closure ((fun p : P => p.val) '' V j))) ∧
    (∀ p : P, (∃ j : Fin q, p ∈ V j) ∨ p ∈ endRegion false ∨ p ∈ endRegion true) ∧
    (∀ i : Fin q ⊕ Bool, ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ (χ i) ∧
      ∀ p : P, 0 ≤ χ i p ∧ χ i p ≤ 1) ∧
    (∀ p : P, ∑ i : Fin q ⊕ Bool, χ i p ^ 2 = 1) ∧
    (∀ j : Fin q, tsupport (χ (.inl j)) ⊆ V j) ∧
    (∀ e : Bool, tsupport (χ (.inr e)) ⊆ endRegion e) ∧
    (∀ e : Bool, ∀ p ∈ endRegion e, (1 : ℝ)+2 ≤ r e p →
      χ (.inr e) p = 1 ∧ ∀ i : Fin q ⊕ Bool, i ≠ .inr e → χ i p = 0) ∧
    (∃ O : Fin q → Set (Completion.Ambient disk), ∀ j,
      V j = (fun p : P => p.val) ⁻¹' O j ∧ IsOpen (O j) ∧
      IsCompact (closure (O j)) ∧ ActualBodyPatchDomain S (O j)) ∧
    (∀ (j : Fin q) (s : Completion.Surface disk),
      let C := S.atlas.charts s
      let U := ASDGeometry.uniformizingSource G ν C.chart
      ∃ cv : Model 4 → ℝ,
        ContDiffOn ℝ ∞ cv U ∧
        (∀ (k : ℤ), ∀ x ∈ U, cv (ASDAdjoint.deckCoordinates ν k x) = cv x) ∧
        ∀ z : ASDAdjoint.OffAxisSource ν C.chart,
          cv z.val = χ (.inl j) (ASDAdjoint.coverPoint ν C.chart z)) ∧
    (∀ i : Fin q ⊕ Bool, ASDDomains.OrbifoldScalar S.bundle S.atlas (χ i)) ∧
    (∀ j : Fin q,
      ActualAxisCutoffOnRetainedCell S δ (χ (.inl j)) ∨
      HasCompactSupport (χ (.inl j))) ∧
    (∀ (e : Bool) (p : P), χ (.inr e) p ≠ 0 → p ∈ endRegion e ∧ 2 ≤ r e p)

theorem same_original_geometry_retains_actual_axis_cells_and_ordinary_compact_support
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (δ : ℝ) (hδ : 0 < δ) (hδ16 : δ < 1 / 16) :
    SameOriginalFiniteOrbifoldPartitionWithEndStartExpected S δ := by
  unfold SameOriginalFiniteOrbifoldPartitionWithEndStartExpected
  classical
  intro G P
  letI := G.ambientT2
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.ambientSecondCountable
  letI : LocallyCompactSpace (Completion.Ambient disk) :=
    ChartedSpace.locallyCompactSpace (Model 4) (Completion.Ambient disk)
  intro hGeom endRegion r hRegion hR
  let Sone := pro002_withWeight S (fun _ => (1 : ℝ))
  have hGeomOne : Sone.GeometryConditions :=
    (pro002_withWeight_geometry_iff S (fun _ => (1 : ℝ))).mpr hGeom
  have hWeightOne : ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ Sone.weight := contMDiff_const
  have hLiftOne : ∀ s : Completion.Surface disk,
      let C := Sone.atlas.charts s
      let U := ASDGeometry.uniformizingSource Sone.completion ν C.chart
      ∃ w : Model 4 → ℝ, ContDiffOn ℝ ∞ w U ∧ (∀ x ∈ U, 0 < w x) ∧
        ∀ z : ASDAdjoint.OffAxisSource ν C.chart,
          w z.val = Sone.weight (ASDAdjoint.coverPoint ν C.chart z) := by
    intro s C U
    exact ⟨fun _ => 1, contDiffOn_const, fun _ _ => zero_lt_one, fun _ => rfl⟩
  have hData :=
    OriginalASDActualBodyAtomsGiveTheSameFinitePhysicalSquareAtlas.the_actual_body_residual_has_its_same_finite_regular_and_axis_cover
      Sone hGeomOne hWeightOne hLiftOne δ hδ hδ16
      (fun _ => Set.univ) (fun _ => Set.univ)
      (fun _ => ⟨isOpen_univ, Set.mem_univ _, isOpen_univ, Set.mem_univ _⟩)
  run_tac do
    let names : Array Lean.Name := #[`hCutSmooth, `hResidualSmooth, `hCutBounds, `hResidualBounds, `hNear, `hFar, `hCutSupport, `hCutDerivativeSupport, `hCutDerivativeCompact, `ew, `bw, `hEW, `hBW, `hBWCompact, `hEWBounds, `hBWBounds, `hProfile, `hOff, `hSquare, `hBWSupport, `hEWSupport, `hLifts, `q, `centers, `plates, `bumps, `wides, `sites, `smallQs, `seeds, `hCover, `hAtoms, `hBodySmooth, `hBodyZero, `hBodySquare, `hBodyLifts, `hBodyAxis]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    let mut cursor ← goal.withContext do
      return (← Lean.Meta.getLocalDeclFromUserName `hData).fvarId
    for i in [:names.size] do
      let (nextGoal, nextCursor) ← goal.withContext do
        let name := names[i]!
        let tailName := Lean.Name.mkSimple s!"partition_tail_hData_{i}"
        let h := Lean.mkFVar cursor
        let ty ← Lean.Meta.whnf (← Lean.Meta.inferType h)
        if ty.isAppOfArity ``Exists 2 then
          let a := ty.getAppArgs[0]!
          let pred := ty.getAppArgs[1]!
          let u ← Lean.Meta.getLevel a
          let val := Lean.mkAppN (Lean.mkConst ``Classical.choose [u]) #[a, pred, h]
          let (xid, g1) ← (← goal.define name a val).intro1P
          g1.withContext do
            let tail := (Lean.mkApp pred (Lean.mkFVar xid)).headBeta
            let spec := Lean.mkAppN (Lean.mkConst ``Classical.choose_spec [u]) #[a, pred, h]
            let (hid, g2) ← g1.note tailName spec (some tail)
            pure (g2, hid)
        else if ty.isAppOfArity ``And 2 then
          let a := ty.getAppArgs[0]!
          let c := ty.getAppArgs[1]!
          let left := Lean.mkAppN (Lean.mkConst ``And.left) #[a, c, h]
          let right := Lean.mkAppN (Lean.mkConst ``And.right) #[a, c, h]
          let (_, g1) ← goal.note name left (some a)
          let (hid, g2) ← g1.note tailName right (some c)
          pure (g2, hid)
        else
          unless i + 1 == names.size do
            Lean.throwError "Unexpected geometric output at {name}: {ty}"
          let (hid, g1) ← goal.note name h (some ty)
          pure (g1, hid)
      goal := nextGoal
      cursor := nextCursor
    Lean.Elab.Tactic.replaceMainGoal [goal]
  let body : Fin q → P → ℝ := fun j p =>
    bw p.val * bumps j p.val / Real.sqrt (∑ k : Fin q, bumps k p.val ^ 2)
  have hBody : ∀ j : Fin q, ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ (body j) ∧
      ∀ p : P, 0 ≤ body j p ∧ body j p ≤ 1 := hBodySmooth
  have hBodyS : ∀ p : P, ∑ j, body j p ^ 2 + ew false p.val ^ 2 + ew true p.val ^ 2 = 1 :=
    hBodySquare
  have hGeometry : ∀ j : Fin q, IsCompact (wides j) ∧
      (∃ O : Set (Completion.Ambient disk), IsOpen O ∧ wides j ⊆ O ∧
        ActualBodyPatchDomain S O) ∧
      (ActualAxisCutoffOnRetainedCell S δ (body j) ∨
        ∃ KP : Set P, IsCompact KP ∧ wides j ⊆ (fun p : P => p.val) '' KP) := by
    intro j
    rcases (hAtoms j).2.2 with ha | hr
    ·
      run_tac do
        let names : Array Lean.Name := #[`s, `hs, `hz, `w, `hw, `hwp, `hwm, `gc, `B, `hCon, `hmetric, `hgram, `hpos, `hlower, `hzero, `hphysical, `hx0, `haxis, `hFx0, `Gamma, `instGamma, `hGsame, `hGfull, `hfree, `L, `hUhat, `h0Uhat, `hG0, `hGs, `hGpos, `hbs, `hcs, `hjac, `hMap, `hOp, `Vsmall, `hVOpen, `h0V, `hVC, `hVU, `hsmall, `r0, `R0, `hr0, `hrR, `hQC, `hQU, `hbackQ, `hGroupQ, `chi0, `eta, `hPlateEq, `hWideEq, `hSmallQ, `hSeed, `hChi, `hEta, `h01, `hBall, `hChiEta, `hEtaQ, `hChiQ, `hDeck, `hWideCompact, `hPlateOpen, `hCenterPlate, `hPhiContinuous, `hPhiNonneg, `hPhiSupp, `hPhiSmooth, `hPhiPlate, `hPhiRead, `hPhiLift]
        let mut goal ← Lean.Elab.Tactic.getMainGoal
        let mut cursor ← goal.withContext do
          return (← Lean.Meta.getLocalDeclFromUserName `ha).fvarId
        for i in [:names.size] do
          let (nextGoal, nextCursor) ← goal.withContext do
            let name := names[i]!
            let tailName := Lean.Name.mkSimple s!"partition_tail_ha_{i}"
            let h := Lean.mkFVar cursor
            let ty ← Lean.Meta.whnf (← Lean.Meta.inferType h)
            if ty.isAppOfArity ``Exists 2 then
              let a := ty.getAppArgs[0]!
              let pred := ty.getAppArgs[1]!
              let u ← Lean.Meta.getLevel a
              let val := Lean.mkAppN (Lean.mkConst ``Classical.choose [u]) #[a, pred, h]
              let (xid, g1) ← (← goal.define name a val).intro1P
              g1.withContext do
                let tail := (Lean.mkApp pred (Lean.mkFVar xid)).headBeta
                let spec := Lean.mkAppN (Lean.mkConst ``Classical.choose_spec [u]) #[a, pred, h]
                let (hid, g2) ← g1.note tailName spec (some tail)
                pure (g2, hid)
            else if ty.isAppOfArity ``And 2 then
              let a := ty.getAppArgs[0]!
              let c := ty.getAppArgs[1]!
              let left := Lean.mkAppN (Lean.mkConst ``And.left) #[a, c, h]
              let right := Lean.mkAppN (Lean.mkConst ``And.right) #[a, c, h]
              let (_, g1) ← goal.note name left (some a)
              let (hid, g2) ← g1.note tailName right (some c)
              pure (g2, hid)
            else
              unless i + 1 == names.size do
                Lean.throwError "Unexpected geometric output at {name}: {ty}"
              let (hid, g1) ← goal.note name h (some ty)
              pure (g1, hid)
          goal := nextGoal
          cursor := nextCursor
        Lean.Elab.Tactic.replaceMainGoal [goal]
      have hWideTarget : wides j ⊆ (S.atlas.charts s).chart.chart.target := by
        rw [hWideEq]
        rintro _ ⟨z, hz, rfl⟩
        exact (S.atlas.charts s).chart.chart.map_source (hQU (interior_subset (hChiQ hz)))
      have hWideCompact' : IsCompact (wides j) := by
        simpa only [hWideEq] using hWideCompact
      obtain ⟨ci, hciLift, hciSmooth, hciSmall⟩ := hBodyAxis j s hs
      let C := S.atlas.charts s
      let x₀ := C.chart.chart.symm (Completion.surfaceMap disk s)
      let Q := Metric.closedBall x₀ R0
      let coord := fun x : Model 4 => x₀ + L x
      let back := fun x : Model 4 => L.symm (x - x₀)
      have hciSupport : tsupport ci ⊆ tsupport chi0 := by
        simpa only [hSmallQ] using hciSmall
      have hciQ : tsupport ci ⊆ Q :=
        hciSupport.trans (hChiQ.trans interior_subset)
      have hciCompact : HasCompactSupport ci :=
        hQC.of_isClosed_subset isClosed_closure hciQ
      have hDeckQ (k : ℤ) : MapsTo (ASDAdjoint.deckCoordinates ν k) Q Q := by
        obtain ⟨g, hg, _hColor⟩ := hGfull k
        intro z hz
        rw [← hg z]
        exact (hGroupQ g).1 hz
      have hBodyWideAxis : tsupport (body j) ⊆ (fun p : P => p.val) ⁻¹' wides j := by
        have hClosed : IsClosed ((fun p : P => p.val) ⁻¹' wides j) :=
          hWideCompact'.isClosed.preimage continuous_subtype_val
        apply closure_minimal _ hClosed
        intro p hp
        by_contra hn
        exact hp (hBodyZero j p (fun h => hn h.2))
      have hPhysicalSupport : tsupport (body j) ⊆ (fun p : P => p.val) ⁻¹'
          (ASDGeometry.uniformizingMap G ν C.chart '' tsupport chi0) := by
        simpa only [hWideEq, C, G, Sone, pro002_withWeight] using hBodyWideAxis
      have hCoord : Continuous coord := continuous_const.add L.continuous
      have hBack : Continuous back :=
        L.symm.continuous.comp (continuous_id.sub continuous_const)
      have hBackCompact : IsCompact (back '' Q) := hQC.image hBack
      have hNormSupport : tsupport (ci ∘ coord) ⊆ back '' Q := by
        have hPreClosed : IsClosed (coord ⁻¹' Q) := hQC.isClosed.preimage hCoord
        have hPre : tsupport (ci ∘ coord) ⊆ coord ⁻¹' Q := by
          apply closure_minimal _ hPreClosed
          intro z hz
          by_contra hn
          apply hz
          change ci (coord z) = 0
          exact image_eq_zero_of_notMem_tsupport (f := ci) (fun h => hn (hciQ h))
        intro z hz
        refine ⟨coord z, hPre hz, ?_⟩
        change L.symm ((x₀ + L z) - x₀) = z
        simp only [add_sub_cancel_left, L.symm_apply_apply]
      have hAxisCell : ActualAxisCutoffOnRetainedCell S δ (body j) := by
        refine ⟨s, gc, L, Vsmall, r0, R0, chi0, eta, ci,
          hx0, haxis, hFx0, hmetric, hgram, hpos,
          hUhat, h0Uhat, hG0, hGs, hGpos, hjac, hMap,
          hVOpen, h0V, hVC, hVU, ?_, hr0, hrR,
          hQC, hQU, hbackQ, hDeckQ, hChi, hEta, h01, hBall,
          hChiEta, hEtaQ, hChiQ, hDeck, hciSmooth,
          hciLift.2.1, hciLift.2.2, hciSupport, hciCompact,
          hPhysicalSupport, hBackCompact, hNormSupport⟩
        simpa only [Sone, pro002_withWeight] using hsmall
      exact ⟨hWideCompact',
        ⟨(S.atlas.charts s).chart.chart.target,
          (S.atlas.charts s).chart.chart.open_target, hWideTarget,
          Or.inl ⟨s, Set.Subset.rfl⟩⟩,
        Or.inl hAxisCell⟩
    ·
      run_tac do
        let names : Array Lean.Name := #[`p0, `hs, `hz, `Q0, `chi1, `eta, `Psi, `hQC, `hQSub, `hToW, `hChi, `hEta, `h01, `hChiEta, `hEtaQ, `hChiQ, `hWideCompact, `hEtaCompact, `hPhiSmooth, `hPsiSmooth, `hPhi01, `hPhiSupp, `hPsiSupp, `hRead, `hWideEq, `hSmallQ, `hSeed, `hPlateOpen, `hpPlate, `hPlateWide, `hPlateOne, `hLift]
        let mut goal ← Lean.Elab.Tactic.getMainGoal
        let mut cursor ← goal.withContext do
          return (← Lean.Meta.getLocalDeclFromUserName `hr).fvarId
        for i in [:names.size] do
          let (nextGoal, nextCursor) ← goal.withContext do
            let name := names[i]!
            let tailName := Lean.Name.mkSimple s!"partition_tail_hr_{i}"
            let h := Lean.mkFVar cursor
            let ty ← Lean.Meta.whnf (← Lean.Meta.inferType h)
            if ty.isAppOfArity ``Exists 2 then
              let a := ty.getAppArgs[0]!
              let pred := ty.getAppArgs[1]!
              let u ← Lean.Meta.getLevel a
              let val := Lean.mkAppN (Lean.mkConst ``Classical.choose [u]) #[a, pred, h]
              let (xid, g1) ← (← goal.define name a val).intro1P
              g1.withContext do
                let tail := (Lean.mkApp pred (Lean.mkFVar xid)).headBeta
                let spec := Lean.mkAppN (Lean.mkConst ``Classical.choose_spec [u]) #[a, pred, h]
                let (hid, g2) ← g1.note tailName spec (some tail)
                pure (g2, hid)
            else if ty.isAppOfArity ``And 2 then
              let a := ty.getAppArgs[0]!
              let c := ty.getAppArgs[1]!
              let left := Lean.mkAppN (Lean.mkConst ``And.left) #[a, c, h]
              let right := Lean.mkAppN (Lean.mkConst ``And.right) #[a, c, h]
              let (_, g1) ← goal.note name left (some a)
              let (hid, g2) ← g1.note tailName right (some c)
              pure (g2, hid)
            else
              unless i + 1 == names.size do
                Lean.throwError "Unexpected geometric output at {name}: {ty}"
              let (hid, g1) ← goal.note name h (some ty)
              pure (g1, hid)
          goal := nextGoal
          cursor := nextCursor
        Lean.Elab.Tactic.replaceMainGoal [goal]
      let c := extChartAt (𝓡 4) p0
      let O := (fun p : P => p.val) '' c.source
      have hO : IsOpen O := G.complementOpen.isOpen.isOpenMap_subtype_val _ (isOpen_extChartAt_source p0)
      have hWideO : wides j ⊆ O := by
        rw [hWideEq]
        rintro _ ⟨z, hz, rfl⟩
        exact ⟨c.symm z, c.map_target ((hQSub (interior_subset (hChiQ hz))).1), rfl⟩
      let KP : Set P := c.symm '' Q0
      have hKP : IsCompact KP := hQC.image_of_continuousOn
        ((continuousOn_extChartAt_symm p0).mono (fun z hz => (hQSub hz).1))
      have hWideKP : wides j ⊆ (fun p : P => p.val) '' KP := by
        rw [hWideEq]
        rintro _ ⟨z, hz, rfl⟩
        exact ⟨c.symm z, ⟨z, interior_subset (hChiQ hz), rfl⟩, rfl⟩
      exact ⟨by simpa only [hWideEq] using hWideCompact,
        ⟨O, hO, hWideO, Or.inr ⟨p0, Set.Subset.rfl⟩⟩,
        Or.inr ⟨KP, hKP, hWideKP⟩⟩
  have hOpenPatches : ∀ j : Fin q, ∃ O : Set (Completion.Ambient disk),
      IsOpen O ∧ wides j ⊆ O ∧ IsCompact (closure O) ∧ ActualBodyPatchDomain S O := by
    intro j
    obtain ⟨hWideCompact, ⟨U, hU, hWideU, hActualU⟩, _hKind⟩ := hGeometry j
    obtain ⟨C, hC, hWideC, hCU⟩ := exists_compact_between hWideCompact hU hWideU
    have hActual : ActualBodyPatchDomain S (interior C) := by
      rcases hActualU with ⟨s, hs⟩ | ⟨p, hp⟩
      · exact Or.inl ⟨s, interior_subset.trans (hCU.trans hs)⟩
      · exact Or.inr ⟨p, interior_subset.trans (hCU.trans hp)⟩
    exact ⟨interior C, isOpen_interior, hWideC,
      hC.of_isClosed_subset isClosed_closure (closure_minimal interior_subset hC.isClosed), hActual⟩
  choose O hO hWideO hOC hOActual using hOpenPatches
  let V : Fin q → Set P := fun j => (fun p : P => p.val) ⁻¹' O j
  let χ : (Fin q ⊕ Bool) → P → ℝ := Sum.elim body (fun e p => ew e p.val)
  have hEndSupport : ∀ e : Bool, tsupport (fun p : P => ew e p.val) ⊆ endRegion e := by
    intro e
    have hClosed : IsClosed ((fun p : P => p.val) ⁻¹' actualFarAmbient disk e 2) :=
      (actualFarAmbient_isClosed disk e 2 (by norm_num)).preimage continuous_subtype_val
    have hSub : tsupport (fun p : P => ew e p.val) ⊆
        (fun p : P => p.val) ⁻¹' actualFarAmbient disk e 2 := by
      apply closure_minimal _ hClosed
      intro p hp
      exact hEWSupport e (subset_closure hp)
    intro p hp
    obtain ⟨z, ht, hz⟩ := (actualFarAmbient_iff_end_coordinates disk e 2 (by norm_num) p.val).mp (hSub hp)
    have hsz : ASDGeometry.openEndMap (d := disk) e z ∉ Set.range (Completion.surfaceMap disk) := by
      rw [hz]
      exact p.property
    exact (hRegion e p).mpr ⟨z, hsz, by linarith, Subtype.ext hz⟩
  have hEndStart : ∀ (e : Bool) (p : P), χ (.inr e) p ≠ 0 →
      p ∈ endRegion e ∧ 2 ≤ r e p := by
    intro e p hp
    change ew e p.val ≠ 0 at hp
    have hFarPoint : p.val ∈ actualFarAmbient disk e 2 :=
      hEWSupport e (subset_closure hp)
    obtain ⟨z, ht, hz⟩ :=
      (actualFarAmbient_iff_end_coordinates disk e 2 (by norm_num) p.val).mp hFarPoint
    have hsz : ASDGeometry.openEndMap (d := disk) e z ∉
        Set.range (Completion.surfaceMap disk) := by
      rw [hz]
      exact p.property
    have heq : ASDGeometry.endPoint S.completion e z hsz = p := Subtype.ext hz
    have hr : r e p = z.2.val := by
      rw [← heq]
      exact hR e z hsz (by linarith)
    refine ⟨hEndSupport e (subset_closure hp), ?_⟩
    rw [hr]
    exact ht
  have hBodyWide : ∀ j : Fin q,
      tsupport (body j) ⊆ (fun p : P => p.val) ⁻¹' wides j := by
    intro j
    have hClosed : IsClosed ((fun p : P => p.val) ⁻¹' wides j) :=
      (hGeometry j).1.isClosed.preimage continuous_subtype_val
    apply closure_minimal _ hClosed
    intro p hp
    by_contra hn
    exact hp (hBodyZero j p (fun h => hn h.2))
  have hBodySupport : ∀ j : Fin q, tsupport (body j) ⊆ V j :=
    fun j => (hBodyWide j).trans (fun _ hp => hWideO j hp)
  have hBodyKind : ∀ j : Fin q,
      ActualAxisCutoffOnRetainedCell S δ (body j) ∨ HasCompactSupport (body j) := by
    intro j
    rcases (hGeometry j).2.2 with hAxisCell | ⟨KP, hKP, hWideKP⟩
    · exact Or.inl hAxisCell
    · have hSupport : tsupport (body j) ⊆ KP := by
        intro p hp
        obtain ⟨q, hq, heq⟩ := hWideKP (hBodyWide j hp)
        have hqp : q = p := Subtype.ext heq
        exact hqp ▸ hq
      exact Or.inr (hKP.of_isClosed_subset isClosed_closure hSupport)
  refine ⟨q, V, χ, ?_, ?_, ?_, ?_, hBodySupport, hEndSupport, ?_, ?_, ?_, ?_, hBodyKind, hEndStart⟩
  ·
    intro j
    refine ⟨(hO j).preimage continuous_subtype_val, ?_⟩
    exact (hOC j).of_isClosed_subset isClosed_closure (closure_mono (by
      rintro _ ⟨p, hp, rfl⟩
      exact hp))
  ·
    intro p
    by_cases hf : p ∈ endRegion false
    · exact Or.inr (Or.inl hf)
    by_cases ht : p ∈ endRegion true
    · exact Or.inr (Or.inr ht)
    have hEF : ew false p.val = 0 := image_eq_zero_of_notMem_tsupport (f := fun p : P => ew false p.val) (fun h => hf (hEndSupport false h))
    have hET : ew true p.val = 0 := image_eq_zero_of_notMem_tsupport (f := fun p : P => ew true p.val) (fun h => ht (hEndSupport true h))
    have hSome : ∃ j : Fin q, body j p ≠ 0 := by
      by_contra hn
      push_neg at hn
      have h := hBodyS p
      simp only [hn, zero_pow (by decide : 2 ≠ 0), Finset.sum_const_zero, hEF, hET, zero_add] at h
      norm_num at h
    obtain ⟨j, hj⟩ := hSome
    exact Or.inl ⟨j, hBodySupport j (subset_closure hj)⟩
  ·
    rintro (j | e)
    · exact hBody j
    · exact ⟨(hEW e).comp contMDiff_subtype_val, fun p => hEWBounds e p.val⟩
  ·
    intro p
    exact square_sum_function_at body (fun e p => ew e p.val) p (hBodyS p)
  ·
    intro e p hp hfar
    obtain ⟨z, hsz, ht, hzp⟩ := (hRegion e p).mp hp
    have hr : r e p = z.2.val := by rw [← hzp]; exact hR e z hsz ht
    have hlate := hFar z.2.val (by linarith : (3 : ℝ) ≤ z.2.val)
    have hew : ew e p.val = 1 := by
      rw [← hzp]
      exact (hProfile e z).1.trans hlate.1
    have hewOther : ew (!e) p.val = 0 := by
      rw [← hzp]
      exact (hProfile e z).2.1
    have hbw : bw p.val = 0 := by
      rw [← hzp]
      exact (hProfile e z).2.2.trans hlate.2
    refine ⟨hew, ?_⟩
    rintro (j | f) hne
    · simp only [χ, Sum.elim_inl, body, hbw, zero_mul, zero_div]
    · have hf : f = !e := by
        cases e <;> cases f
        · exact False.elim (hne rfl)
        · rfl
        · rfl
        · exact False.elim (hne rfl)
      simpa only [χ, Sum.elim_inr, hf] using hewOther
  ·
    exact ⟨O, fun j => ⟨rfl, hO j, hOC j, hOActual j⟩⟩
  ·
    exact hBodyLifts
  ·
    rintro (j | e) s
    · obtain ⟨cv, hcv, hDeck, hRead⟩ := hBodyLifts j s
      exact ⟨cv, hcv, hRead, hDeck⟩
    · let C := S.atlas.charts s
      let F := ASDGeometry.uniformizingMap G ν C.chart
      refine ⟨ew e ∘ F, (hLifts s).2.1 e, ?_, ?_⟩
      · intro z
        rfl
      · intro k z hz
        exact ((hLifts s).2.2.1 k).2 e hz

#print axioms same_original_geometry_retains_actual_axis_cells_and_ordinary_compact_support

end KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002RetainedGeometryWithEndStart
end -- original noncomputable section
end -- isolated original unit

/- Exact retained reference unit: OriginalASDMeasuredPRO002RetainedNativePartitionWithEndStart -/
section
noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm
open KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholmPRO002ActualPartition
open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002NativeCutoffRows
open KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002RetainedGeometryWithEndStart
open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002OrdinaryAxisRetainedGeometry
open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002PartitionBounds
open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002RealizationIntrinsicPairings
open scoped Topology ContDiff Manifold BigOperators ENNReal
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 300000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002RetainedNativePartitionWithEndStart
universe u v

open KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002OrdinaryCompactBodyLeftEstimate
open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002OrdinaryActualPartitionLeftEstimates
open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002OrdinaryCompactHilbertRemainder

/-- The strengthened actual original physical body/end partition is called here, together
with its genuine full-axis orbifold lifts and native differential bounds.
The same IX, IY, prescribed value and sourceIndex then give bounded cutoffs on
the original X, their literal original core action, and the exact square-sum
reconstruction. This does not assert a local inverse or a fresh-source return. -/
theorem same_original_retained_axis_partition_has_its_native_source_cutoffs
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hGeom : S.GeometryConditions)
    (δ : ℝ) (hδ : 0 < δ) (hδ16 : δ < 1 / 16)
    (X : Type v) [NormedAddCommGroup X] [NormedSpace ℝ X] :
    let G := S.completion
    let P := ASDGeometry.Complement G
    letI := G.ambientT2
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    letI : MeasurableSpace P := borel P
    let μ := S.measure
    let XT := ASDLinearization.SourceSpace μ 1
    let YT := ASDLinearization.TargetSpace μ 1
    let F := EuclideanSpace ℝ (Fin 12)
    let Core := ASDLinearization.InputCore S.bundle S.adjoint S.atlas S.metricData.metric
      μ S.reference S.nativeAdjoint 1
    ∀ (SX : Submodule ℝ XT) (TY : Submodule ℝ YT)
      (hSX : (SX : Set XT) = ASDLinearization.SourceSet S.bundle S.adjoint S.atlas
        S.metricData.metric μ S.reference S.nativeAdjoint 1)
      (hTY : (TY : Set YT) = ASDLinearization.TargetSet S.bundle S.adjoint S.atlas
        S.metricData.metric μ S.reference S.nativeAdjoint 1)
      (IX : X ≃L[ℝ] SX) (IY : Lp F 2 μ ≃L[ℝ] TY)
      (value : X →L[ℝ] Lp F 2 μ)
      (sourceIndex : CovariantSobolev.JetIndex (n := 4)
        (r := ASDDomains.coefficientDimension) 1 0 ≃ Fin 12)
      (targetFrame : P → F →ₗᵢ[ℝ] OriginalLowTargetValue),
      Function.Injective value →
      (∀ x : X, (fun q => value x q) =ᵐ[μ] fun q =>
        (WithLp.toLp 2 (fun j : Fin 12 => ((IX x : XT) 0 q) (sourceIndex.symm j)) : F)) →
      (∀ f : Lp F 2 μ, (fun q => WithLp.toLp 2
        ((WithLp.ofLp (IY f : YT)).1 0 q,(WithLp.ofLp (IY f : YT)).2 0 q))
          =ᵐ[μ] fun q => targetFrame q (f q)) →
      ∀ (endRegion : Bool → Set P) (r : Bool → P → ℝ),
      (∀ e p, p ∈ endRegion e ↔
        ∃ (z : UnitS3 × Completion.PositiveTime)
          (hz : ASDGeometry.openEndMap (d := disk) e z ∉ Set.range (Completion.surfaceMap disk)),
          1 < z.2.val ∧ ASDGeometry.endPoint S.completion e z hz = p) →
      (∀ (e : Bool) (z : UnitS3 × Completion.PositiveTime)
        (hz : ASDGeometry.openEndMap (d := disk) e z ∉ Set.range (Completion.surfaceMap disk)),
        1 < z.2.val → r e (ASDGeometry.endPoint S.completion e z hz) = z.2.val) →
      ∃ (q : ℕ) (V : Fin q → Set P) (χ : (Fin q ⊕ Bool) → P → ℝ),
        (∀ j : Fin q, IsOpen (V j) ∧ IsCompact (closure ((fun p : P => p.val) '' V j))) ∧
        (∀ p : P, (∃ j : Fin q, p ∈ V j) ∨ p ∈ endRegion false ∨ p ∈ endRegion true) ∧
        (∀ i : Fin q ⊕ Bool, ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ (χ i) ∧
          ∀ p : P, 0 ≤ χ i p ∧ χ i p ≤ 1) ∧
        (∀ p : P, ∑ i : Fin q ⊕ Bool, χ i p ^ 2 = 1) ∧
        (∀ j : Fin q, tsupport (χ (.inl j)) ⊆ V j) ∧
        (∀ e : Bool, tsupport (χ (.inr e)) ⊆ endRegion e) ∧
        (∀ e : Bool, ∀ p ∈ endRegion e, (1 : ℝ)+2 ≤ r e p →
          χ (.inr e) p = 1 ∧ ∀ i : Fin q ⊕ Bool, i ≠ .inr e → χ i p = 0) ∧
        (∃ O : Fin q → Set (Completion.Ambient disk), ∀ j,
          V j = (fun p : P => p.val) ⁻¹' O j ∧ IsOpen (O j) ∧
          IsCompact (closure (O j)) ∧ ActualBodyPatchDomain S (O j)) ∧
        (∀ (j : Fin q) (s : Completion.Surface disk),
          let C := S.atlas.charts s
          let U := ASDGeometry.uniformizingSource G ν C.chart
          ∃ cv : Model 4 → ℝ,
            ContDiffOn ℝ ∞ cv U ∧
            (∀ (k : ℤ), ∀ x ∈ U, cv (ASDAdjoint.deckCoordinates ν k x) = cv x) ∧
            ∀ z : ASDAdjoint.OffAxisSource ν C.chart,
              cv z.val = χ (.inl j) (ASDAdjoint.coverPoint ν C.chart z)) ∧
        (∀ i : Fin q ⊕ Bool, ASDDomains.OrbifoldScalar S.bundle S.atlas (χ i)) ∧
        ∃ (B : Set P) (C : ℝ),
          MeasurableSet B ∧ IsCompact (closure ((fun p : P => p.val) '' B)) ∧ 0 < C ∧
          (∀ i : Fin q ⊕ Bool,
            (∀ p, ‖χ i p‖ ≤ 1) ∧
            (∀ p, ‖fun k : Fin 4 => mvfderiv (𝓡 4) (χ i) p
              (CovariantSobolev.metricFrame S.metricData.metric p k)‖ ≤ C) ∧
            (∀ p, ‖(WithLp.toLp 2 (fun k : Fin 4 => mvfderiv (𝓡 4) (χ i) p
              (CovariantSobolev.metricFrame S.metricData.metric p k)) :
              EuclideanSpace ℝ (Fin 4))‖ ≤ 2 * C) ∧
            (∀ p ∉ B, mvfderiv (𝓡 4) (χ i) p = 0)) ∧
          ∃ M : (Fin q ⊕ Bool) → X →L[ℝ] X,
            (∀ i (b : Core), ∃ bχ : Core,
              bχ.val.val = (fun p => χ i p • b.val.val p) ∧
              M i (IX.symm (actualOriginalCoreInSourceSubmodule S 1 SX hSX b)) =
                IX.symm (actualOriginalCoreInSourceSubmodule S 1 SX hSX bχ)) ∧
            (∀ i (x : X), (fun p => value (M i x) p) =ᵐ[μ]
              fun p => χ i p • value x p) ∧
            (∀ x : X, ∑ i : Fin q ⊕ Bool, M i (M i x) = x) ∧
            (∑ i : Fin q ⊕ Bool, (M i).comp (M i)) = ContinuousLinearMap.id ℝ X ∧
            (∀ j : Fin q,
              ActualAxisCutoffOnRetainedCell S δ (χ (.inl j)) ∨
              HasCompactSupport (χ (.inl j))) ∧
            (∀ (e : Bool) (p : P), χ (.inr e) p ≠ 0 → p ∈ endRegion e ∧ 2 ≤ r e p) := by
  classical
  intro G P
  letI := G.ambientT2
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : MeasurableSpace P := borel P
  letI : BorelSpace P := ⟨rfl⟩
  intro μ XT YT F Core SX TY hSX hTY IX IY value sourceIndex targetFrame
    hInjective hValue hRead endRegion r hRegion hR
  obtain ⟨q,V,χ,hV,hCover,hχ,hSquare,hBody,hEnd,hTail,hProvenance,hLifts,hOrb,hKinds,hEndStart⟩ :=
    KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002RetainedGeometryWithEndStart.same_original_geometry_retains_actual_axis_cells_and_ordinary_compact_support
      S δ hδ hδ16 hGeom endRegion r hRegion hR
  have hTail4 : ∀ e p, p ∈ endRegion e → (4 : ℝ) ≤ r e p →
      χ (.inr e) p = 1 ∧ ∀ i, i ≠ .inr e → χ i p = 0 := by
    intro e p hp hr
    exact hTail e p hp (by linarith)
  obtain ⟨B,C,hB,hCompact,hC,hNorm⟩ :=
    same_actual_orbifold_partition_supplies_native_cutoff_norms
      S hGeom q χ endRegion r hRegion hR hχ hOrb hTail4
  have hOne (i : Fin q ⊕ Bool) : ∃ M : X →L[ℝ] X,
      (∀ x : X, (fun p => value (M x) p) =ᵐ[μ] fun p => χ i p • value x p) ∧
      (∀ b : Core, ∃ bχ : Core,
        bχ.val.val = (fun p => χ i p • b.val.val p) ∧
        M (IX.symm (actualOriginalCoreInSourceSubmodule S 1 SX hSX b)) =
          IX.symm (actualOriginalCoreInSourceSubmodule S 1 SX hSX bχ)) := by
    obtain ⟨MX,hMX,hMXRead⟩ :=
      same_original_low_target_supplies_the_actual_native_source_cutoff
        S hGeom TY hTY IY targetFrame hRead (χ i) (hχ i).1 (hOrb i)
          1 (2*C) (by norm_num) (by positivity) (hNorm i).1 (hNorm i).2.2.1 SX hSX
    exact same_native_cutoff_has_its_literal_action_on_the_supplied_original_X
      S SX hSX X IX sourceIndex value hValue (χ i) MX hMX hMXRead
  choose M hM hCore using hOne
  obtain ⟨hSum,hMapSum⟩ := same_actual_scalar_cutoffs_reconstruct_the_original_source
    μ value hInjective χ hSquare M hM
  exact ⟨q,V,χ,hV,hCover,hχ,hSquare,hBody,hEnd,hTail,hProvenance,hLifts,hOrb,
    B,C,hB,hCompact,hC,hNorm,M,hCore,hM,hSum,hMapSum,hKinds,hEndStart⟩


/-- The actual original native partition itself supplies each ordinary body
left estimate. Compact support comes from the retained original atom Q0;
tail-zero comes from the original two-end threshold. Neither becomes a new
SOURCE hypothesis. Actual axis atoms remain identified with their original
axis charts, for the separate full-axis analytic branch. -/
theorem same_original_retained_axis_partition_has_its_ordinary_Hilbert_left_bounds
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hν : 0 < ν) (hGeom : S.GeometryConditions)
    (δ : ℝ) (hδ : 0 < δ) (hδ16 : δ < 1 / 16)
    (X : Type v) [NormedAddCommGroup X] [NormedSpace ℝ X] :
    let G := S.completion
    let P := ASDGeometry.Complement G
    letI := G.ambientT2
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    letI : MeasurableSpace P := borel P
    let μ := S.measure
    let XT := ASDLinearization.SourceSpace μ 1
    let YT := ASDLinearization.TargetSpace μ 1
    let F := EuclideanSpace ℝ (Fin 12)
    let Core := ASDLinearization.InputCore S.bundle S.adjoint S.atlas S.metricData.metric
      μ S.reference S.nativeAdjoint 1
    ∀ (SX : Submodule ℝ XT) (TY : Submodule ℝ YT)
      (hSX : (SX : Set XT) = ASDLinearization.SourceSet S.bundle S.adjoint S.atlas
        S.metricData.metric μ S.reference S.nativeAdjoint 1)
      (hTY : (TY : Set YT) = ASDLinearization.TargetSet S.bundle S.adjoint S.atlas
        S.metricData.metric μ S.reference S.nativeAdjoint 1)
      (IX : X ≃L[ℝ] SX) (IY : Lp F 2 μ ≃L[ℝ] TY)
      (value : X →L[ℝ] Lp F 2 μ)
      (sourceIndex : CovariantSobolev.JetIndex (n := 4)
        (r := ASDDomains.coefficientDimension) 1 0 ≃ Fin 12)
      (targetFrame : P → F →ₗᵢ[ℝ] OriginalLowTargetValue),
      Function.Injective value →
      (∀ x : X, (fun q => value x q) =ᵐ[μ] fun q =>
        (WithLp.toLp 2 (fun j : Fin 12 => ((IX x : XT) 0 q) (sourceIndex.symm j)) : F)) →
      (∀ f : Lp F 2 μ, (fun q => WithLp.toLp 2
        ((WithLp.ofLp (IY f : YT)).1 0 q,(WithLp.ofLp (IY f : YT)).2 0 q))
          =ᵐ[μ] fun q => targetFrame q (f q)) →
      ∀ (isR : Bool → Prop),
        KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions S isR →
      ∀ (aPhys : ASDAdjoint.CovariantTensor S.bundle 1)
        (aHigher : ASDDomains.Sobolev S.bundle S.adjoint S.atlas S.metricData.metric
          μ S.reference.val.val S.nativeAdjoint 1 S.order),
        ASDDomains.PhysicalRealization S.bundle S.adjoint S.atlas S.metricData.metric
          μ S.reference.val.val S.nativeAdjoint 1 S.order S.weight aHigher aPhys →
      ∀ (P0 Pa Dfreeze : X →L[ℝ] Lp F 2 μ),
        ASDLinearization.Realizes S.bundle S.adjoint S.atlas S.metricData.metric
          μ S.reference S.nativeAdjoint 1 S.weight aPhys SX TY
          (IY.toContinuousLinearMap.comp (Pa.comp IX.symm.toContinuousLinearMap)) →
        Pa - P0 = Dfreeze → IsCompactOperator Dfreeze →
      ∀ (endRegion : Bool → Set P) (r : Bool → P → ℝ),
        (∀ e, IsOpen (endRegion e)) →
      (∀ e p, p ∈ endRegion e ↔
        ∃ (z : UnitS3 × Completion.PositiveTime)
          (hz : ASDGeometry.openEndMap (d := disk) e z ∉ Set.range (Completion.surfaceMap disk)),
          1 < z.2.val ∧ ASDGeometry.endPoint S.completion e z hz = p) →
      (∀ (e : Bool) (z : UnitS3 × Completion.PositiveTime)
        (hz : ASDGeometry.openEndMap (d := disk) e z ∉ Set.range (Completion.surfaceMap disk)),
        1 < z.2.val → r e (ASDGeometry.endPoint S.completion e z hz) = z.2.val) →
      ∃ (q : ℕ) (V : Fin q → Set P) (χ : (Fin q ⊕ Bool) → P → ℝ),
        (∀ j : Fin q, IsOpen (V j) ∧ IsCompact (closure ((fun p : P => p.val) '' V j))) ∧
        (∀ p : P, (∃ j : Fin q, p ∈ V j) ∨ p ∈ endRegion false ∨ p ∈ endRegion true) ∧
        (∀ i : Fin q ⊕ Bool, ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ (χ i) ∧
          ∀ p : P, 0 ≤ χ i p ∧ χ i p ≤ 1) ∧
        (∀ p : P, ∑ i : Fin q ⊕ Bool, χ i p ^ 2 = 1) ∧
        (∀ j : Fin q, tsupport (χ (.inl j)) ⊆ V j) ∧
        (∀ e : Bool, tsupport (χ (.inr e)) ⊆ endRegion e) ∧
        (∀ e : Bool, ∀ p ∈ endRegion e, (1 : ℝ)+2 ≤ r e p →
          χ (.inr e) p = 1 ∧ ∀ i : Fin q ⊕ Bool, i ≠ .inr e → χ i p = 0) ∧
        (∃ O : Fin q → Set (Completion.Ambient disk), ∀ j,
          V j = (fun p : P => p.val) ⁻¹' O j ∧ IsOpen (O j) ∧
          IsCompact (closure (O j)) ∧ ActualBodyPatchDomain S (O j)) ∧
        (∀ (j : Fin q) (s : Completion.Surface disk),
          let C := S.atlas.charts s
          let U := ASDGeometry.uniformizingSource G ν C.chart
          ∃ cv : Model 4 → ℝ,
            ContDiffOn ℝ ∞ cv U ∧
            (∀ (k : ℤ), ∀ x ∈ U, cv (ASDAdjoint.deckCoordinates ν k x) = cv x) ∧
            ∀ z : ASDAdjoint.OffAxisSource ν C.chart,
              cv z.val = χ (.inl j) (ASDAdjoint.coverPoint ν C.chart z)) ∧
        (∀ i : Fin q ⊕ Bool, ASDDomains.OrbifoldScalar S.bundle S.atlas (χ i)) ∧
        ∃ (B : Set P) (C : ℝ),
          MeasurableSet B ∧ IsCompact (closure ((fun p : P => p.val) '' B)) ∧ 0 < C ∧
          (∀ i : Fin q ⊕ Bool,
            (∀ p, ‖χ i p‖ ≤ 1) ∧
            (∀ p, ‖fun k : Fin 4 => mvfderiv (𝓡 4) (χ i) p
              (CovariantSobolev.metricFrame S.metricData.metric p k)‖ ≤ C) ∧
            (∀ p, ‖(WithLp.toLp 2 (fun k : Fin 4 => mvfderiv (𝓡 4) (χ i) p
              (CovariantSobolev.metricFrame S.metricData.metric p k)) :
              EuclideanSpace ℝ (Fin 4))‖ ≤ 2 * C) ∧
            (∀ p ∉ B, mvfderiv (𝓡 4) (χ i) p = 0)) ∧
          ∃ M : (Fin q ⊕ Bool) → X →L[ℝ] X,
            (∀ i (b : Core), ∃ bχ : Core,
              bχ.val.val = (fun p => χ i p • b.val.val p) ∧
              M i (IX.symm (actualOriginalCoreInSourceSubmodule S 1 SX hSX b)) =
                IX.symm (actualOriginalCoreInSourceSubmodule S 1 SX hSX bχ)) ∧
            (∀ i (x : X), (fun p => value (M i x) p) =ᵐ[μ]
              fun p => χ i p • value x p) ∧
            (∀ x : X, ∑ i : Fin q ⊕ Bool, M i (M i x) = x) ∧
            (∑ i : Fin q ⊕ Bool, (M i).comp (M i)) = ContinuousLinearMap.id ℝ X ∧
            (∀ j : Fin q,
              ActualAxisCutoffOnRetainedCell S δ (χ (.inl j)) ∨
              SameOrdinaryCutoffHilbertLeftBounds P0 Pa (M (.inl j))) ∧
            (∀ (e : Bool) (p : P), χ (.inr e) p ≠ 0 → p ∈ endRegion e ∧ 2 ≤ r e p) := by
  classical
  intro G P
  letI := G.ambientT2
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : MeasurableSpace P := borel P
  letI : BorelSpace P := ⟨rfl⟩
  intro μ XT YT F Core SX TY hSX hTY IX IY value sourceIndex targetFrame
    hInjective hValue hRead isR hRegular aPhys aHigher ha P0 Pa Dfreeze hPa hFreeze hCompactFreeze
    endRegion r hOpen hRegion hR
  obtain ⟨q, V, χ, hV, hCover, hχ, hSquare, hBody, hEnd, hTail,
      hProvenance, hLifts, hOrb, B, C, hB, hCompact, hC, hNorm,
      M, hCore, hM, hSum, hMapSum, hKinds, hEndStart⟩ :=
    same_original_retained_axis_partition_has_its_native_source_cutoffs
      S hGeom δ hδ hδ16 X SX TY hSX hTY IX IY value sourceIndex targetFrame
      hInjective hValue hRead endRegion r hRegion hR
  have hBodyOutside (j : Fin q) (p : P)
      (hp : p.val ∉ originalCompletionCompactBody disk 4) : χ (.inl j) p = 0 := by
    obtain ⟨e, z, ht, hz⟩ :=
      original_completion_outside_compact_body_on_original_open_end
        S.completion 4 (by norm_num) p hp
    have hOff : ASDGeometry.openEndMap (d := disk) e z ∉
        Set.range (Completion.surfaceMap disk) := by
      rw [hz]
      exact p.property
    have heq : ASDGeometry.endPoint S.completion e z hOff = p := Subtype.ext hz
    have hEndP : p ∈ endRegion e :=
      (hRegion e p).mpr ⟨z, hOff, by linarith, heq⟩
    have hr : r e p = z.2.val := by
      rw [← heq]
      exact hR e z hOff (by linarith)
    have hLate := hTail e p hEndP (by rw [hr]; linarith)
    exact hLate.2 (.inl j) (by intro h; cases h)
  have hBodyBounds (j : Fin q) :
      ActualAxisCutoffOnRetainedCell S δ (χ (.inl j)) ∨
      SameOrdinaryCutoffHilbertLeftBounds P0 Pa (M (.inl j)) := by
    rcases hKinds j with hAxis | hOrdinaryCompact
    · exact Or.inl hAxis
    · right
      apply actual_finite_ordinary_left_bounds_have_one_compact_Hilbert_remainder
      exact same_original_compact_ordinary_body_cutoff_has_its_finite_uncut_left_estimate
        S hν hGeom isR hRegular endRegion hOpen hRegion SX TY hSX hTY X IX IY targetFrame
        hRead aPhys aHigher ha P0 Pa Dfreeze hPa hFreeze hCompactFreeze
        value sourceIndex hInjective hValue (χ (.inl j)) (hχ (.inl j)).1
        hOrdinaryCompact (hχ (.inl j)).2 4 (hBodyOutside j) (M (.inl j)) (hM (.inl j))
  exact ⟨q, V, χ, hV, hCover, hχ, hSquare, hBody, hEnd, hTail,
    hProvenance, hLifts, hOrb, B, C, hB, hCompact, hC, hNorm,
    M, hCore, hM, hSum, hMapSum, hBodyBounds, hEndStart⟩


end KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002RetainedNativePartitionWithEndStart
end -- original noncomputable section
end -- isolated original unit

/- Exact retained reference unit: OriginalASDMeasuredPRO002ZeroReferenceRetainedPartition -/
section
noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm
open KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholmPRO002ActualPartition
open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002NativeCutoffRows
open KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002RetainedGeometryWithEndStart
open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002OrdinaryAxisRetainedGeometry
open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002PartitionBounds
open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002RealizationIntrinsicPairings
open scoped Topology ContDiff Manifold BigOperators ENNReal
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 300000


namespace KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002ZeroReferenceRetainedPartition
universe u v
open OriginalASDRegularSourcePRO002OrdinaryCompactHilbertRemainder

/-- The original literal zero core gives the same reference realization its
actual retained ordinary compact bounds. No auxiliary potential, frame,
source carrier or weight is chosen or identified with the original one. -/
theorem same_zero_reference_retains_the_original_partition_and_compact_left_bounds
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hν : 0 < ν) (hGeom : S.GeometryConditions)
    (δ : ℝ) (hδ : 0 < δ) (hδ16 : δ < 1 / 16)
    (X : Type v) [NormedAddCommGroup X] [NormedSpace ℝ X] :
    let G := S.completion
    let P := ASDGeometry.Complement G
    letI := G.ambientT2
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    letI : MeasurableSpace P := borel P
    let μ := S.measure
    let XT := ASDLinearization.SourceSpace μ 1
    let YT := ASDLinearization.TargetSpace μ 1
    let F := EuclideanSpace ℝ (Fin 12)
    let Core := ASDLinearization.InputCore S.bundle S.adjoint S.atlas S.metricData.metric
      μ S.reference S.nativeAdjoint 1
    ∀ (SX : Submodule ℝ XT) (TY : Submodule ℝ YT)
      (hSX : (SX : Set XT) = ASDLinearization.SourceSet S.bundle S.adjoint S.atlas
        S.metricData.metric μ S.reference S.nativeAdjoint 1)
      (hTY : (TY : Set YT) = ASDLinearization.TargetSet S.bundle S.adjoint S.atlas
        S.metricData.metric μ S.reference S.nativeAdjoint 1)
      (IX : X ≃L[ℝ] SX) (IY : Lp F 2 μ ≃L[ℝ] TY)
      (value : X →L[ℝ] Lp F 2 μ)
      (sourceIndex : CovariantSobolev.JetIndex (n := 4)
        (r := ASDDomains.coefficientDimension) 1 0 ≃ Fin 12)
      (targetFrame : P → F →ₗᵢ[ℝ] OriginalLowTargetValue),
      Function.Injective value →
      (∀ x : X, (fun q => value x q) =ᵐ[μ] fun q =>
        (WithLp.toLp 2 (fun j : Fin 12 => ((IX x : XT) 0 q) (sourceIndex.symm j)) : F)) →
      (∀ f : Lp F 2 μ, (fun q => WithLp.toLp 2
        ((WithLp.ofLp (IY f : YT)).1 0 q,(WithLp.ofLp (IY f : YT)).2 0 q))
          =ᵐ[μ] fun q => targetFrame q (f q)) →
      ∀ (isR : Bool → Prop),
        KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions S isR →
      ∀ (PRef : X →L[ℝ] Lp F 2 μ),
        ASDLinearization.Realizes S.bundle S.adjoint S.atlas S.metricData.metric
          μ S.reference S.nativeAdjoint 1 S.weight (fun _ => 0) SX TY
          (IY.toContinuousLinearMap.comp (PRef.comp IX.symm.toContinuousLinearMap)) →
      ∀ (endRegion : Bool → Set P) (r : Bool → P → ℝ),
        (∀ e, IsOpen (endRegion e)) →
      (∀ e p, p ∈ endRegion e ↔
        ∃ (z : UnitS3 × Completion.PositiveTime)
          (hz : ASDGeometry.openEndMap (d := disk) e z ∉ Set.range (Completion.surfaceMap disk)),
          1 < z.2.val ∧ ASDGeometry.endPoint S.completion e z hz = p) →
      (∀ (e : Bool) (z : UnitS3 × Completion.PositiveTime)
        (hz : ASDGeometry.openEndMap (d := disk) e z ∉ Set.range (Completion.surfaceMap disk)),
        1 < z.2.val → r e (ASDGeometry.endPoint S.completion e z hz) = z.2.val) →
      ∃ (q : ℕ) (V : Fin q → Set P) (χ : (Fin q ⊕ Bool) → P → ℝ),
        (∀ j : Fin q, IsOpen (V j) ∧ IsCompact (closure ((fun p : P => p.val) '' V j))) ∧
        (∀ p : P, (∃ j : Fin q, p ∈ V j) ∨ p ∈ endRegion false ∨ p ∈ endRegion true) ∧
        (∀ i : Fin q ⊕ Bool, ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ (χ i) ∧
          ∀ p : P, 0 ≤ χ i p ∧ χ i p ≤ 1) ∧
        (∀ p : P, ∑ i : Fin q ⊕ Bool, χ i p ^ 2 = 1) ∧
        (∀ j : Fin q, tsupport (χ (.inl j)) ⊆ V j) ∧
        (∀ e : Bool, tsupport (χ (.inr e)) ⊆ endRegion e) ∧
        (∀ e : Bool, ∀ p ∈ endRegion e, (1 : ℝ)+2 ≤ r e p →
          χ (.inr e) p = 1 ∧ ∀ i : Fin q ⊕ Bool, i ≠ .inr e → χ i p = 0) ∧
        (∃ O : Fin q → Set (Completion.Ambient disk), ∀ j,
          V j = (fun p : P => p.val) ⁻¹' O j ∧ IsOpen (O j) ∧
          IsCompact (closure (O j)) ∧ ActualBodyPatchDomain S (O j)) ∧
        (∀ (j : Fin q) (s : Completion.Surface disk),
          let C := S.atlas.charts s
          let U := ASDGeometry.uniformizingSource G ν C.chart
          ∃ cv : Model 4 → ℝ,
            ContDiffOn ℝ ∞ cv U ∧
            (∀ (k : ℤ), ∀ x ∈ U, cv (ASDAdjoint.deckCoordinates ν k x) = cv x) ∧
            ∀ z : ASDAdjoint.OffAxisSource ν C.chart,
              cv z.val = χ (.inl j) (ASDAdjoint.coverPoint ν C.chart z)) ∧
        (∀ i : Fin q ⊕ Bool, ASDDomains.OrbifoldScalar S.bundle S.atlas (χ i)) ∧
        ∃ (B : Set P) (C : ℝ),
          MeasurableSet B ∧ IsCompact (closure ((fun p : P => p.val) '' B)) ∧ 0 < C ∧
          (∀ i : Fin q ⊕ Bool,
            (∀ p, ‖χ i p‖ ≤ 1) ∧
            (∀ p, ‖fun k : Fin 4 => mvfderiv (𝓡 4) (χ i) p
              (CovariantSobolev.metricFrame S.metricData.metric p k)‖ ≤ C) ∧
            (∀ p, ‖(WithLp.toLp 2 (fun k : Fin 4 => mvfderiv (𝓡 4) (χ i) p
              (CovariantSobolev.metricFrame S.metricData.metric p k)) :
              EuclideanSpace ℝ (Fin 4))‖ ≤ 2 * C) ∧
            (∀ p ∉ B, mvfderiv (𝓡 4) (χ i) p = 0)) ∧
          ∃ M : (Fin q ⊕ Bool) → X →L[ℝ] X,
            (∀ i (b : Core), ∃ bχ : Core,
              bχ.val.val = (fun p => χ i p • b.val.val p) ∧
              M i (IX.symm (actualOriginalCoreInSourceSubmodule S 1 SX hSX b)) =
                IX.symm (actualOriginalCoreInSourceSubmodule S 1 SX hSX bχ)) ∧
            (∀ i (x : X), (fun p => value (M i x) p) =ᵐ[μ]
              fun p => χ i p • value x p) ∧
            (∀ x : X, ∑ i : Fin q ⊕ Bool, M i (M i x) = x) ∧
            (∑ i : Fin q ⊕ Bool, (M i).comp (M i)) = ContinuousLinearMap.id ℝ X ∧
            (∀ j : Fin q,
              ActualAxisCutoffOnRetainedCell S δ (χ (.inl j)) ∨
              SameOrdinaryCutoffHilbertLeftBounds PRef PRef (M (.inl j))) ∧
            (∀ (e : Bool) (p : P), χ (.inr e) p ≠ 0 → p ∈ endRegion e ∧ 2 ≤ r e p) := by
  classical
  intro G P
  letI := G.ambientT2
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : MeasurableSpace P := borel P
  letI : BorelSpace P := ⟨rfl⟩
  intro μ XT YT F Core SX TY hSX hTY IX IY value sourceIndex targetFrame
    hInjective hValue hRead isR hRegular PRef hPRef endRegion r hOpen hRegion hR
  obtain ⟨aH, _haH, hJaH⟩ :=
    Pro002Resume.OriginalConditionalZeroSolution.exists_literal_zero_core S 1 S.order
  let aHigher := ASDDomains.ofCore S.bundle S.adjoint S.atlas S.metricData.metric
    μ S.reference.val.val S.nativeAdjoint 1 S.order aH
  have hZeroPhysical :=
    Pro002Resume.OriginalConditionalZeroSolution.zero_physical_realization
      S 1 S.order S.weight aHigher hJaH
  exact OriginalASDMeasuredPRO002RetainedNativePartitionWithEndStart.same_original_retained_axis_partition_has_its_ordinary_Hilbert_left_bounds
    S hν hGeom δ hδ hδ16 X SX TY hSX hTY IX IY value sourceIndex targetFrame
      hInjective hValue hRead isR hRegular (fun _ => 0) aHigher hZeroPhysical
      PRef PRef 0 hPRef (sub_self PRef) isCompactOperator_zero
      endRegion r hOpen hRegion hR

end KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002ZeroReferenceRetainedPartition
end -- original noncomputable section
end -- isolated original unit
