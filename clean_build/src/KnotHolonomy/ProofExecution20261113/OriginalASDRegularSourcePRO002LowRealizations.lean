import KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholmPRO002OriginalWeightL4
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002Realizations
import KnotHolonomy.ProofExecution20261113.CFCMetricReadout
import KnotHolonomy.ProofExecution20261113.OriginalASDFrozenNativeCutoffHasItsActualTwoCompactCommutatorRows
import KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholmNativeCoreTransport
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002RealizationDifferentialRows
import KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholmNativeSourceH1Read
import KnotHolonomy.ProofExecution20261113.OriginalASDActualMetricTraceCommutesWithHigherCovariantJets
import KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalHodgePreservesItsNativeSmoothTwoForms
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002RealizationIntrinsicPairings
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002RealizationNativeTargetDimension
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002RealizationOutputMeasurability
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherCorePairings
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherNativeFrame
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002RealizationTargetReturn
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002Higher
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002RealizationCoreRows
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherOrientationMeasurability
import Mathlib.MeasureTheory.Function.Holder
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002CoreRowSpan
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002RealizationTransport
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002L4FirstJetBound

/-! PRO002 V003 canonical low realizations. The previously unverified fragments
are preserved byte-for-byte in the consolidation manifest. Verified predecessor
modules and the independently running native dimension module remain unchanged.
This file is NOT validated until its own original CLI/kernel and audit gates pass. -/

noncomputable section
open KnotHolonomy.Dots.Development.ImmersedCobordism
set_option synthInstance.maxHeartbeats 300000
open scoped NNReal

section LowFragment1

open Set Filter Function MeasureTheory Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open scoped Topology ContDiff Manifold BigOperators ENNReal InnerProductSpace
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

namespace KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002RealizationRegularCoefficientBound

universe u

theorem same_actual_metric_frame_has_unit_metric_length
    {K : Representative} {disk : ImmersedDisk K}
    (G : Completion.Geometry disk) (g : ASDGeometry.Metric G) :
    letI := G.ambientCharts;
    letI := G.ambientManifold;
    ∀ (q : ASDGeometry.Complement G) (i : Fin 4),
      g.tensor q (CovariantSobolev.metricFrame g q i)
        (CovariantSobolev.metricFrame g q i) = 1 := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro q i
  let b := CFCMetricReadout.originalMetricONB g q
  let tn := PhysicalTangentMetric.PhysicalTangent.toNative g q
  have hb : tn (b i) = CovariantSobolev.metricFrame g q i := by
    change tn (CFCMetricReadout.originalMetricONB g q i) = _
    rw [congrFun (CFCMetricReadout.originalMetricONB_full_value g q) i]
    exact tn.apply_symm_apply _
  have hi := b.inner_eq_ite i i
  rw [PhysicalTangentMetric.PhysicalTangent.inner_eq_g] at hi
  change g.tensor q (tn (b i)) (tn (b i)) = _ at hi
  simpa [hb] using hi

/-- The original B1486 first normalized scalar jet bounds the exact
logarithmic derivative coordinates used by the native row symbol. -/
theorem regular_source_bounds_the_same_native_logarithmic_derivative
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) :
    let G := S.completion;
    let P := ASDGeometry.Complement G;
    letI := G.ambientCharts;
    letI := G.ambientManifold;
    S.GeometryConditions → ∀ (isR : Bool → Prop),
      KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions S isR →
      ∀ (endRegion : Bool → Set P),
        (∀ e, IsOpen (endRegion e)) →
        (∀ e p, p ∈ endRegion e ↔
          ∃ (z : UnitS3 × Completion.PositiveTime)
            (hz : ASDGeometry.openEndMap (d := disk) e z ∉
              Set.range (Completion.surfaceMap disk)),
            1 < z.2.val ∧ ASDGeometry.endPoint G e z hz = p) →
        ∃ C : ℝ, 0 < C ∧ ∀ q : P,
          let dφ : TangentSpace (𝓡 4) q →L[ℝ] ℝ := mfderiv (𝓡 4) 𝓘(ℝ,ℝ) S.weight q;
          ‖fun i : Fin 4 => (S.weight q)⁻¹ *
            dφ (CovariantSobolev.metricFrame S.metricData.metric q i)‖ ≤ C := by
  intro G P
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro hGeom isR hRegular endRegion hOpen hRegion
  obtain ⟨_hEnd, _hpos, hw, _hwi, hAll⟩ :=
    OriginalASDRegularSourcePRO002Realizations.regular_source_has_the_actual_all_order_weight_and_reciprocal_bounds
      S hGeom isR hRegular endRegion hOpen hRegion
  obtain ⟨C, hC, hBound⟩ := hAll 1
  refine ⟨C, hC, ?_⟩
  intro q dφ
  apply (pi_norm_le_iff_of_nonneg (le_of_lt hC)).mpr
  intro i
  have hUnit : ∀ j : Fin (CovariantSobolev.tensorRank 0 1),
      S.metricData.metric.tensor q
        (![CovariantSobolev.metricFrame S.metricData.metric q i] j)
        (![CovariantSobolev.metricFrame S.metricData.metric q i] j) ≤ 1 := by
    intro j
    fin_cases j
    exact le_of_eq (same_actual_metric_frame_has_unit_metric_length G S.metricData.metric q i)
  have h := (hBound q ![CovariantSobolev.metricFrame S.metricData.metric q i] hUnit).1
  rw [OriginalASDDataToCoulombQuotient.original_real_first_scalar_jet_eq_native_differential] at h
  exact h

end KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002RealizationRegularCoefficientBound

end LowFragment1

section LowFragment2

open Set Filter Function MeasureTheory Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm
open scoped Topology ContDiff Manifold BigOperators ENNReal InnerProductSpace
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

open private native_scalar_product_first cutoffTensor cutoffTensor_read from
  KnotHolonomy.ProofExecution20261113.OriginalASDFrozenNativeCutoffHasItsActualTwoCompactCommutatorRows

namespace KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002RealizationNormalizedFirstTensor

universe u

/-- The same smooth weight and reciprocal produce the actual normalized
first derivative tensor, with the literal scalar-product decomposition. -/
theorem same_weight_has_the_actual_smooth_normalized_first_tensor
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hGeom : S.GeometryConditions) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    ∀ (φ : ASDGeometry.Complement S.completion → ℝ),
      ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ φ →
      ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ (fun q => (φ q)⁻¹) →
      (∀ q, 0 < φ q) →
      ∀ (b : ASDAdjoint.CovariantTensor S.bundle 1),
      CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel b →
      ∃ (Tb Tn : ASDAdjoint.CovariantTensor S.bundle 2),
        CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel Tb ∧
        CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel Tn ∧
        (∀ q w, Tb q w = CovariantSobolev.jetAt ASDAdjoint.AdjointModel
          S.metricData.metric S.nativeAdjoint.val b 1 q w) ∧
        (∀ q w, Tn q w = (φ q)⁻¹ • CovariantSobolev.jetAt ASDAdjoint.AdjointModel
          S.metricData.metric S.nativeAdjoint.val (fun p => φ p • b p) 1 q w) ∧
        ∀ q, Tn q = Tb q +
          cutoffTensor ((φ q)⁻¹ • mfderiv (𝓡 4) 𝓘(ℝ,ℝ) φ q) (b q) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  intro φ hφ hiφ hpos b hb
  let wb : ASDAdjoint.CovariantTensor S.bundle 1 := fun q => φ q • b q
  have hwb : CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel wb :=
    actual_original_native_smooth_tensor_scalar_mul S 1 φ b hφ hb
  let Tb : ASDAdjoint.CovariantTensor S.bundle 2 :=
    AdjointHigherCovariantJets.smoothJetTensor S.bundle S.adjoint S.metricData.metric
      S.reference.val.val S.nativeAdjoint b hb 1
  let Twb : ASDAdjoint.CovariantTensor S.bundle 2 :=
    AdjointHigherCovariantJets.smoothJetTensor S.bundle S.adjoint S.metricData.metric
      S.reference.val.val S.nativeAdjoint wb hwb 1
  let Tn : ASDAdjoint.CovariantTensor S.bundle 2 := fun q => (φ q)⁻¹ • Twb q
  have hTb : CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel Tb :=
    AdjointHigherCovariantJets.smoothJetTensor_smooth S.bundle S.adjoint S.metricData.metric
      S.reference.val.val S.nativeAdjoint b hb 1
  have hTwb : CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel Twb :=
    AdjointHigherCovariantJets.smoothJetTensor_smooth S.bundle S.adjoint S.metricData.metric
      S.reference.val.val S.nativeAdjoint wb hwb 1
  have hTn : CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel Tn :=
    actual_original_native_smooth_tensor_scalar_mul S 2 (fun q => (φ q)⁻¹) Twb hiφ hTwb
  have hTbval (q : ASDGeometry.Complement S.completion) w :
      Tb q w = CovariantSobolev.jetAt ASDAdjoint.AdjointModel
        S.metricData.metric S.nativeAdjoint.val b 1 q w :=
    congrFun (AdjointHigherCovariantJets.smoothJetTensor_full_value S.bundle S.adjoint
      S.metricData.metric S.reference.val.val S.nativeAdjoint b hb 1 q) w
  have hTnval (q : ASDGeometry.Complement S.completion) w :
      Tn q w = (φ q)⁻¹ • CovariantSobolev.jetAt ASDAdjoint.AdjointModel
        S.metricData.metric S.nativeAdjoint.val wb 1 q w := by
    change (φ q)⁻¹ • Twb q w = _
    exact congrArg (fun z => (φ q)⁻¹ • z)
      (congrFun (AdjointHigherCovariantJets.smoothJetTensor_full_value S.bundle S.adjoint
        S.metricData.metric S.reference.val.val S.nativeAdjoint wb hwb 1 q) w)
  refine ⟨Tb, Tn, hTb, hTn, hTbval, hTnval, ?_⟩
  intro q
  apply ContinuousMultilinearMap.ext
  intro w
  have hw : w = ![w 0,w 1] := by
    funext i
    fin_cases i <;> rfl
  rw [hw]
  change Tn q ![w 0,w 1] = Tb q ![w 0,w 1] +
    cutoffTensor ((φ q)⁻¹ • mfderiv (𝓡 4) 𝓘(ℝ,ℝ) φ q) (b q) ![w 0,w 1]
  rw [hTnval, hTbval, cutoffTensor_read]
  have hp := native_scalar_product_first S hGeom φ b hφ hb q (w 0) (w 1)
  change CovariantSobolev.jetAt ASDAdjoint.AdjointModel S.metricData.metric
      S.nativeAdjoint.val wb 1 q ![w 0,w 1] = _ at hp
  rw [hp]
  simp only [smul_add, smul_smul, inv_mul_cancel₀ (ne_of_gt (hpos q)),
    one_smul, ContinuousLinearMap.smul_apply, smul_eq_mul]
  exact add_comm _ _

end KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002RealizationNormalizedFirstTensor

end LowFragment2

section LowFragment3

open Set Filter Function MeasureTheory Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm
open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002RealizationDifferentialRows
open scoped Topology ContDiff Manifold BigOperators ENNReal InnerProductSpace
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

open private preferredOrientationSign from
  KnotHolonomy.ProofExecution20261113.OriginalASDFrozenConnectionHasTheSameCompactNativeGraphDifference
open private modelRows cutoffTensor literal_cutoff_rows from
  KnotHolonomy.ProofExecution20261113.OriginalASDFrozenNativeCutoffHasItsActualTwoCompactCommutatorRows

namespace KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002RealizationNormalizedRowNorm

universe u

/-- The literal first covariant tensor has exactly the original first-jet
readout. This does not replace the original moving CFC frame. -/
theorem same_first_tensor_read_is_the_original_first_jet
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    ∀ (b : ASDAdjoint.CovariantTensor S.bundle 1)
      (T : ASDAdjoint.CovariantTensor S.bundle 2),
      (∀ q w, T q w = CovariantSobolev.jetAt ASDAdjoint.AdjointModel
        S.metricData.metric S.nativeAdjoint.val b 1 q w) →
      ∀ q : ASDGeometry.Complement S.completion,
        CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel
          S.metricData.metric q ASDDomains.coefficientBasis (T q) =
        CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric
          S.nativeAdjoint.val ASDDomains.coefficientBasis (fun _ => 1) b 1 q := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  intro b T hT q
  ext idx
  simp only [CovariantSobolev.weightedJet, CFCMetricReadout.originalTensorReadout,
    PiLp.toLp_apply, one_mul]
  change CovariantSobolev.metricFiberCoefficient ASDAdjoint.AdjointModel
    ASDDomains.coefficientBasis q
    (T q (fun j => CovariantSobolev.metricFrame S.metricData.metric q (idx.1 j))) idx.2 = _
  rw [hT]
  rfl

/-- The original first-row map on the actual scalar-product tensor is the
original cutoff symbol, with the same physical frame and orientation. -/
theorem same_first_rows_of_the_actual_product_tensor
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    ∀ (d : ∀ q : ASDGeometry.Complement S.completion,
        TangentSpace (𝓡 4) q →L[ℝ] ℝ)
      (b : ASDAdjoint.CovariantTensor S.bundle 1) (q : ASDGeometry.Complement S.completion),
      let val := fun (p : ℕ) (T : ASDAdjoint.CovariantTensor S.bundle p) =>
        CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel
          S.metricData.metric q ASDDomains.coefficientBasis (T q)
      nativeFirstRows (preferredOrientationSign S.completion q)
          (val 2 (fun z => cutoffTensor (d z) (b z))) =
        modelRows (preferredOrientationSign S.completion q)
          (fun i => d q (CovariantSobolev.metricFrame S.metricData.metric q i)) (val 1 b) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  intro d b q val
  exact (same_native_first_rows_are_the_actual_trace_and_selfdual_exterior
    S (fun z => cutoffTensor (d z) (b z)) q).trans
      (literal_cutoff_rows S.bundle S.adjoint S.metricData.metric d b q).symm

/-- The exact normalized physical first rows are pointwise linear in the same
two native jet values. This equality is suitable for the original CoreGraph
span, without any assumption that the coefficient field is measurable. -/
theorem same_normalized_first_rows_are_the_actual_two_jet_formula
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    ∀ (d : ∀ q : ASDGeometry.Complement S.completion,
        TangentSpace (𝓡 4) q →L[ℝ] ℝ)
      (b : ASDAdjoint.CovariantTensor S.bundle 1)
      (Tb Tn : ASDAdjoint.CovariantTensor S.bundle 2),
      (∀ q w, Tb q w = CovariantSobolev.jetAt ASDAdjoint.AdjointModel
        S.metricData.metric S.nativeAdjoint.val b 1 q w) →
      (∀ q, Tn q = Tb q + cutoffTensor (d q) (b q)) →
      ∀ q : ASDGeometry.Complement S.completion,
        nativeFirstRows (preferredOrientationSign S.completion q)
          (CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel
            S.metricData.metric q ASDDomains.coefficientBasis (Tn q)) =
          nativeFirstRows (preferredOrientationSign S.completion q)
            (CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric
              S.nativeAdjoint.val ASDDomains.coefficientBasis (fun _ => 1) b 1 q) +
          modelRows (preferredOrientationSign S.completion q)
            (fun i => d q (CovariantSobolev.metricFrame S.metricData.metric q i))
            (CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric
              S.nativeAdjoint.val ASDDomains.coefficientBasis (fun _ => 1) b 0 q) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  intro d b Tb Tn hTb hTensor q
  let L := nativeFirstRows (preferredOrientationSign S.completion q)
  let C : ASDAdjoint.CovariantTensor S.bundle 2 := fun z => cutoffTensor (d z) (b z)
  let val := fun (T : ASDAdjoint.CovariantTensor S.bundle 2) =>
    CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel
      S.metricData.metric q ASDDomains.coefficientBasis (T q)
  have hRead : val Tn = val Tb + val C := by
    change CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel
      S.metricData.metric q ASDDomains.coefficientBasis (Tn q) = _
    rw [hTensor q, map_add]
  have hFirst := congrArg L (same_first_tensor_read_is_the_original_first_jet S b Tb hTb q)
  have hCut := (same_first_rows_of_the_actual_product_tensor S d b q).trans
    (congrArg (modelRows (preferredOrientationSign S.completion q)
      (fun i => d q (CovariantSobolev.metricFrame S.metricData.metric q i)))
      (actual_original_native_zero_jet_readout S 1 b q).symm)
  exact (congrArg L hRead).trans ((map_add L (val Tb) (val C)).trans
    (congrArg₂ (fun x y : NativePointRows => x + y) hFirst hCut))

/-- One pair of constants controls the literal normalized first rows by the
same first jet and the same zero jet. No measurability of the selected tangent
frame, its derivative coordinates, or the orientation sign is required. -/
theorem same_normalized_first_rows_have_the_original_two_jet_majorant
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    ∃ C1 C0 : ℝ, 0 < C1 ∧ 0 < C0 ∧
      ∀ (d : ∀ q : ASDGeometry.Complement S.completion,
          TangentSpace (𝓡 4) q →L[ℝ] ℝ)
        (b : ASDAdjoint.CovariantTensor S.bundle 1)
        (Tb Tn : ASDAdjoint.CovariantTensor S.bundle 2),
        (∀ q, Tn q = Tb q + cutoffTensor (d q) (b q)) →
        ∀ (M : ℝ),
          (∀ q, ‖fun i : Fin 4 => d q (CovariantSobolev.metricFrame S.metricData.metric q i)‖ ≤ M) →
          ∀ q : ASDGeometry.Complement S.completion,
            let val := fun (p : ℕ) (T : ASDAdjoint.CovariantTensor S.bundle p) =>
              CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel
                S.metricData.metric q ASDDomains.coefficientBasis (T q)
            ‖nativeFirstRows (preferredOrientationSign S.completion q) (val 2 Tn)‖ ≤
              C1 * ‖val 2 Tb‖ + (C0 * M) * ‖val 1 b‖ := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  obtain ⟨C1, hC1, hFirst⟩ := same_native_first_rows_have_one_uniform_bound S.completion
  let C0 : ℝ := max ‖modelRows 1‖ ‖modelRows (-1)‖ + 1
  have hC0 : 0 < C0 := by dsimp [C0]; positivity
  refine ⟨C1, C0, hC1, hC0, ?_⟩
  intro d b Tb Tn hTensor M hM q val
  let C : ASDAdjoint.CovariantTensor S.bundle 2 := fun z => cutoffTensor (d z) (b z)
  have hRead : val 2 Tn = val 2 Tb + val 2 C := by
    change CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel
      S.metricData.metric q ASDDomains.coefficientBasis (Tn q) = _
    rw [hTensor q, map_add]
  have hRows : nativeFirstRows (preferredOrientationSign S.completion q) (val 2 Tn) =
      nativeFirstRows (preferredOrientationSign S.completion q) (val 2 Tb) +
        modelRows (preferredOrientationSign S.completion q)
          (fun i => d q (CovariantSobolev.metricFrame S.metricData.metric q i)) (val 1 b) := by
    rw [hRead, map_add]
    rw [same_first_rows_of_the_actual_product_tensor S d b q]
  have hModel : ‖modelRows (preferredOrientationSign S.completion q)‖ ≤ C0 := by
    unfold preferredOrientationSign
    split_ifs
    · exact (le_max_left _ _).trans (le_add_of_nonneg_right zero_le_one)
    · exact (le_max_right _ _).trans (le_add_of_nonneg_right zero_le_one)
  have hProduct : ‖modelRows (preferredOrientationSign S.completion q)
      (fun i => d q (CovariantSobolev.metricFrame S.metricData.metric q i)) (val 1 b)‖ ≤
      (C0 * M) * ‖val 1 b‖ :=
    ((modelRows (preferredOrientationSign S.completion q)).le_opNorm₂ _ _).trans
      (mul_le_mul_of_nonneg_right
        (mul_le_mul hModel (hM q) (norm_nonneg _) (le_of_lt hC0)) (norm_nonneg _))
  rw [hRows]
  exact (norm_add_le _ _).trans (add_le_add (hFirst q (val 2 Tb)) hProduct)

end KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002RealizationNormalizedRowNorm

end LowFragment3

section LowFragment4

open Set Filter Function MeasureTheory Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm
open scoped Topology ContDiff Manifold BigOperators ENNReal InnerProductSpace
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

open private native_trace_on_metricFrame from
  KnotHolonomy.ProofExecution20261113.OriginalASDFrozenConnectionHasTheSameCompactNativeGraphDifference
open private tracePart antisymmetricPart antisymmetricPart_read from
  KnotHolonomy.ProofExecution20261113.OriginalASDFrozenNativeCutoffHasItsActualTwoCompactCommutatorRows

namespace KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002RealizationSmoothDifferential

universe u
variable {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
variable (S : ASDSetup.Raw.{u} disk ν omega)

/-- A permutation of the actual native tensor slots preserves the original
smooth-tensor predicate in its original fixed charts. -/
theorem same_original_smooth_tensor_permuted_slots (p : ℕ)
    (T : ASDAdjoint.CovariantTensor S.bundle p)
    (hT : actualOriginalNativeSmoothPredicate S p T) (σ : Equiv.Perm (Fin p)) :
    actualOriginalNativeSmoothPredicate S p (fun q => (T q).domDomCongr σ) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  intro q index
  exact hT q (fun j => index (σ j))

theorem same_original_antisymmetric_tensor_is_smooth
    (T : ASDAdjoint.CovariantTensor S.bundle 2)
    (hT : actualOriginalNativeSmoothPredicate S 2 T) :
    actualOriginalNativeSmoothPredicate S 2
      (fun q => (antisymmetricPart (T q)).toContinuousMultilinearMap) := by
  change T - (fun q => (T q).domDomCongr (Equiv.swap 0 1)) ∈
    actualOriginalNativeSmoothTensors S 2
  exact (actualOriginalNativeSmoothTensors S 2).sub_mem hT
    (same_original_smooth_tensor_permuted_slots S 2 T hT (Equiv.swap 0 1))

/-- The positive trace row used by the actual linearization is the negative
of the existing originalScalarMetricTrace. This uses the original metric Gram. -/
theorem same_physical_trace_is_negative_original_scalar_trace
    (T : ASDAdjoint.CovariantTensor S.bundle 2) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    (fun q => tracePart (CovariantSobolev.tangentFrame q)
      (CovariantSobolev.metricGram S.metricData.metric q)⁻¹ (T q)) =
      -originalScalarMetricTrace S.bundle S.metricData.metric T := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  funext q
  apply ContinuousMultilinearMap.ext
  intro w
  change (∑ i : Fin 4, ∑ j : Fin 4,
      (CovariantSobolev.metricGram S.metricData.metric q)⁻¹ i j •
        T q ![CovariantSobolev.tangentFrame q i,CovariantSobolev.tangentFrame q j]) =
      -(-∑ i : Fin 4, T q ![CovariantSobolev.metricFrame S.metricData.metric q i,
        CovariantSobolev.metricFrame S.metricData.metric q i])
  rw [neg_neg]
  exact native_trace_on_metricFrame S.completion S.metricData.metric q (T q)

/-- The exact physical trace and self-dual exterior rows of a smooth native
rank-two tensor are smooth, without assumptions on preferred-frame selectors. -/
theorem same_smooth_tensor_has_smooth_trace_and_selfdual_exterior
    (hGeom : S.GeometryConditions) (T : ASDAdjoint.CovariantTensor S.bundle 2)
    (hT : actualOriginalNativeSmoothPredicate S 2 T) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    let tr : ASDAdjoint.CovariantTensor S.bundle 0 := fun q =>
      tracePart (CovariantSobolev.tangentFrame q)
        (CovariantSobolev.metricGram S.metricData.metric q)⁻¹ (T q)
    let F : ASDClosedGraph.TwoForm S.bundle := fun q => antisymmetricPart (T q)
    CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel tr ∧
      CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel (fun q =>
        (ASDClosedGraph.selfDualPart S.bundle S.metricData.metric F q).toContinuousMultilinearMap) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  intro tr F
  have ht := OriginalASDActualMetricTraceCommutesWithHigherCovariantJets.the_same_original_metric_trace_of_a_native_two_tensor_commutes_with_every_covariant_jet
      S hGeom T hT
  have hTrace : actualOriginalNativeSmoothPredicate S 0 tr := by
    change tr ∈ actualOriginalNativeSmoothTensors S 0
    have he : tr = -originalScalarMetricTrace S.bundle S.metricData.metric T :=
      same_physical_trace_is_negative_original_scalar_trace S T
    rw [he]
    exact (actualOriginalNativeSmoothTensors S 0).neg_mem ht.1
  have hAlt : CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel
      (fun q => (F q).toContinuousMultilinearMap) :=
    same_original_antisymmetric_tensor_is_smooth S T hT
  have hHodge := OriginalASDPhysicalHodgePreservesItsNativeSmoothTwoForms.the_same_original_metric_hodge_respects_its_physical_frames_and_orbifold_two_forms
      S hGeom.metric.1 hGeom F
  exact ⟨hTrace, hHodge.2.1 hAlt⟩

end KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002RealizationSmoothDifferential

end LowFragment4

section LowFragment5

open Set Filter Function MeasureTheory Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm
open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002Higher
open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherCorePairings
open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherNativeTarget
open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherNativeFrame
open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002RealizationIntrinsicPairings
open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002RealizationNativeTargetDimension
open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002RealizationOutputMeasurability
open scoped Topology ContDiff Manifold BigOperators ENNReal InnerProductSpace
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

namespace KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002RealizationSmoothLowRows

universe u

/-- The fixed low target hypothesis supplies measurability of every smooth
physical scalar plus self-dual readout, in exactly its original CFC coordinates.
No measurable tangent-frame hypothesis is added. -/
theorem same_original_smooth_selfdual_low_row_is_aestronglyMeasurable
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hGeom : S.GeometryConditions) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
    ∀ (TY₁ : Submodule ℝ (ASDLinearization.TargetSpace S.measure 1))
      (hTY₁ : (TY₁ : Set (ASDLinearization.TargetSpace S.measure 1)) =
        ASDLinearization.TargetSet S.bundle S.adjoint S.atlas S.metricData.metric
          S.measure S.reference S.nativeAdjoint 1)
      (IY : Lp (EuclideanSpace ℝ (Fin 12)) 2 S.measure ≃L[ℝ] TY₁)
      (targetFrame : ASDGeometry.Complement S.completion →
        EuclideanSpace ℝ (Fin 12) →ₗᵢ[ℝ] OriginalLowTargetValue)
      (hRead : ∀ f : Lp (EuclideanSpace ℝ (Fin 12)) 2 S.measure,
        (fun q => WithLp.toLp 2
          ((WithLp.ofLp (IY f : ASDLinearization.TargetSpace S.measure 1)).1 0 q,
            (WithLp.ofLp (IY f : ASDLinearization.TargetSpace S.measure 1)).2 0 q))
          =ᵐ[S.measure] fun q => targetFrame q (f q))
      (T0 : ASDAdjoint.CovariantTensor S.bundle 0)
      (T2 : ASDAdjoint.CovariantTensor S.bundle 2)
      (hT0 : actualOriginalNativeSmoothPredicate S 0 T0)
      (hT2 : actualOriginalNativeSmoothPredicate S 2 T2)
      (hSD : ∀ q, originalZeroRead S 2 T2 q ∈ nativeSelfDualValues S q),
      AEStronglyMeasurable (originalLowTargetRead S T0 T2) S.measure := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
  intro TY₁ hTY₁ IY targetFrame hRead T0 T2 hT0 hT2 hSD
  let b := EuclideanSpace.basisFun (Fin 12) ℝ
  have hColumns := original_target_frame_columns_are_aestronglyMeasurable
    S hGeom TY₁ IY targetFrame hRead
  have hCore := same_original_smooth_low_target_pairs_measurably_with_actual_core
    S T0 T2 hT0 hT2
  have hPair := same_actual_core_pairings_recover_original_target_frame_pairings
    S hGeom TY₁ hTY₁ IY targetFrame hRead (originalLowTargetRead S T0 T2) hCore
  have hFiber := original_target_frame_range_is_in_same_selfdual_fiber_ae
    S targetFrame
    (original_target_frame_columns_have_same_selfdual_two_row
      S hGeom TY₁ hTY₁ IY targetFrame hRead)
  apply aestronglyMeasurable_of_same_frame_columns_and_pairings
    S.measure b targetFrame (originalLowTargetRead S T0 T2)
    (fun i => hColumns (b i)) ?_ ?_
  · intro i
    simpa only [real_inner_comm] using hPair (b i)
  · filter_upwards [hFiber] with q hq
    rw [same_twelve_frame_range_is_the_native_target_fiber S q (targetFrame q) hq]
    exact hSD q

end KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002RealizationSmoothLowRows

end LowFragment5

section LowFragment6

open Set Filter Function MeasureTheory Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002Higher
open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherNativeTarget
open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherNativeFrame
open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002RealizationNativeTargetDimension
open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002RealizationTargetReturn
open scoped Topology ContDiff Manifold BigOperators ENNReal InnerProductSpace
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

namespace KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002RealizationNativeTargetReturn

universe u

/-- Every L2 readout in the same physical scalar plus self-dual fiber returns
through the given IY to the original TargetSet, with its exact readout and a
bounded norm. The original target is used without a replacement core. -/
theorem same_native_fiber_L2_row_has_actual_IY_return
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hGeom : S.GeometryConditions) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
    ∀ (TY₁ : Submodule ℝ (ASDLinearization.TargetSpace S.measure 1))
      (hTY₁ : (TY₁ : Set (ASDLinearization.TargetSpace S.measure 1)) =
        ASDLinearization.TargetSet S.bundle S.adjoint S.atlas S.metricData.metric
          S.measure S.reference S.nativeAdjoint 1)
      (IY : Lp (EuclideanSpace ℝ (Fin 12)) 2 S.measure ≃L[ℝ] TY₁)
      (targetFrame : ASDGeometry.Complement S.completion →
        EuclideanSpace ℝ (Fin 12) →ₗᵢ[ℝ] NativeTargetValue)
      (hRead : ∀ f : Lp (EuclideanSpace ℝ (Fin 12)) 2 S.measure,
        (fun q => WithLp.toLp 2
          ((WithLp.ofLp (IY f : ASDLinearization.TargetSpace S.measure 1)).1 0 q,
            (WithLp.ofLp (IY f : ASDLinearization.TargetSpace S.measure 1)).2 0 q))
          =ᵐ[S.measure] fun q => targetFrame q (f q))
      (r : ASDGeometry.Complement S.completion → NativeTargetValue)
      (hR : MemLp r 2 S.measure)
      (hSD : ∀ᵐ q ∂S.measure, (WithLp.ofLp (r q)).2 ∈ nativeSelfDualValues S q),
      ∃ y : ASDLinearization.TargetSpace S.measure 1,
        y ∈ ASDLinearization.TargetSet S.bundle S.adjoint S.atlas S.metricData.metric
          S.measure S.reference S.nativeAdjoint 1 ∧
        (fun q => WithLp.toLp 2
          ((WithLp.ofLp y).1 0 q, (WithLp.ofLp y).2 0 q)) =ᵐ[S.measure] r ∧
        ‖y‖ ≤ ‖IY.toContinuousLinearMap‖ * ‖hR.toLp r‖ := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
  intro TY₁ hTY₁ IY targetFrame hRead r hR hSD
  let b := EuclideanSpace.basisFun (Fin 12) ℝ
  have hColumns := original_target_frame_columns_are_aestronglyMeasurable
    S hGeom TY₁ IY targetFrame hRead
  have hFiber := original_target_frame_range_is_in_same_selfdual_fiber_ae
    S targetFrame
    (original_target_frame_columns_have_same_selfdual_two_row
      S hGeom TY₁ hTY₁ IY targetFrame hRead)
  have hRange : ∀ᵐ q ∂S.measure, r q ∈ Set.range (targetFrame q) := by
    filter_upwards [hFiber, hSD] with q hq hrq
    rw [same_twelve_frame_range_is_the_native_target_fiber S q (targetFrame q) hq]
    exact hrq
  obtain ⟨y, hread, hnorm⟩ := same_target_equivalence_returns_exact_L2_row
    S.measure b targetFrame r IY
    (fun y q => WithLp.toLp 2
      ((WithLp.ofLp (y : ASDLinearization.TargetSpace S.measure 1)).1 0 q,
        (WithLp.ofLp (y : ASDLinearization.TargetSpace S.measure 1)).2 0 q))
    hRead (fun i => hColumns (b i)) hR hRange
  refine ⟨y.val, ?_, hread, hnorm⟩
  rw [← hTY₁]
  exact y.property

end KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002RealizationNativeTargetReturn

end LowFragment6

section LowFragment7

open Set Filter Function MeasureTheory Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm
open scoped Topology ContDiff Manifold BigOperators ENNReal InnerProductSpace
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

open private tracePart antisymmetricPart antisymmetricPart_read from
  KnotHolonomy.ProofExecution20261113.OriginalASDFrozenNativeCutoffHasItsActualTwoCompactCommutatorRows

namespace KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002RealizationReferenceRows

universe u

/-- Call the original actual-row theorem on the same reference input core.
Its scalar/exterior witnesses are exactly the trace/antisymmetrization of the
same smooth first covariant tensor, and retain the original physical actions. -/
theorem the_same_reference_core_has_its_actual_smooth_differential_rows
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
    let φ := S.weight;
      ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ φ →
      ∀ (b : ASDLinearization.InputCore S.bundle S.adjoint S.atlas S.metricData.metric
        S.measure S.reference S.nativeAdjoint 1),
      let v := ASDLinearization.physicalVariation S.bundle S.adjoint S.atlas S.metricData.metric
        S.measure S.reference S.nativeAdjoint 1 φ b
      ∃ (T : ASDAdjoint.CovariantTensor S.bundle 2)
        (r0 : ASDAdjoint.CovariantTensor S.bundle 0) (F : ASDClosedGraph.TwoForm S.bundle),
        CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T ∧
        (∀ q w, T q w = CovariantSobolev.jetAt ASDAdjoint.AdjointModel S.metricData.metric
          S.nativeAdjoint.val v 1 q w) ∧
        r0 = (fun q => tracePart (CovariantSobolev.tangentFrame q)
          (CovariantSobolev.metricGram S.metricData.metric q)⁻¹ (T q)) ∧
        F = (fun q => antisymmetricPart (T q)) ∧
        ASDLinearization.ExteriorDerivativeRepresents S.bundle S.adjoint S.metricData.metric
          S.measure S.reference S.nativeAdjoint 0 v F ∧
        ∀ (q : ASDGeometry.Complement S.completion) (s : S.bundle.Fiber q),
          ASDAdjoint.AdjointFiber.toEnd _ (r0 q 0) s =
            ASDLinearization.negativeCodifferentialAction S.bundle S.adjoint S.metricData.metric
              S.reference S.nativeAdjoint 0 v q s := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
  intro φ hφ b v
  have hv : CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel v :=
    actual_original_native_smooth_tensor_scalar_mul S 1 φ b.val.val hφ b.val.property.1
  let T : ASDAdjoint.CovariantTensor S.bundle 2 :=
    AdjointHigherCovariantJets.smoothJetTensor S.bundle S.adjoint S.metricData.metric
      S.reference.val.val S.nativeAdjoint v hv 1
  have hT : CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T :=
    AdjointHigherCovariantJets.smoothJetTensor_smooth S.bundle S.adjoint S.metricData.metric
      S.reference.val.val S.nativeAdjoint v hv 1
  have hTval (q : ASDGeometry.Complement S.completion) w :
      T q w = CovariantSobolev.jetAt ASDAdjoint.AdjointModel S.metricData.metric
        S.nativeAdjoint.val v 1 q w :=
    congrFun (AdjointHigherCovariantJets.smoothJetTensor_full_value S.bundle S.adjoint
      S.metricData.metric S.reference.val.val S.nativeAdjoint v hv 1 q) w
  obtain ⟨C, _hC, _hCnorm, hRows⟩ :=
    OriginalASDLinearizationHasItsActualPointwiseNativeRows.the_original_weighted_variation_has_actual_trace_and_exterior_rows_on_its_core S
  obtain ⟨_hAction, r0, F, hTrace, hExteriorValue, hExterior, hDiv⟩ :=
    hRows hφ 1 0 b
  have hTrace' (q : ASDGeometry.Complement S.completion) :
      r0 q 0 = ∑ i : Fin 4, ∑ j : Fin 4,
        (CovariantSobolev.metricGram S.metricData.metric q)⁻¹ i j •
          T q ![CovariantSobolev.tangentFrame q i,CovariantSobolev.tangentFrame q j] := by
    simpa only [hTval, Pi.zero_apply, ContinuousMultilinearMap.zero_apply,
      map_zero, ContinuousLinearMap.zero_apply, add_zero] using hTrace q
  have hExterior' (q : ASDGeometry.Complement S.completion)
      (U V : TangentSpace (𝓡 4) q) :
      F q ![U,V] = T q ![U,V] - T q ![V,U] := by
    simpa only [hTval, Pi.zero_apply, ContinuousMultilinearMap.zero_apply,
      map_zero, ContinuousLinearMap.zero_apply, add_zero] using hExteriorValue q U V
  have hr0 : r0 = (fun q => tracePart (CovariantSobolev.tangentFrame q)
      (CovariantSobolev.metricGram S.metricData.metric q)⁻¹ (T q)) := by
    funext q
    apply ContinuousMultilinearMap.ext
    intro w
    have hw : w = 0 := Subsingleton.elim _ _
    rw [hw]
    exact hTrace' q
  have hF : F = fun q => antisymmetricPart (T q) := by
    funext q
    apply ContinuousAlternatingMap.ext
    intro w
    have hw : w = ![w 0,w 1] := by
      funext i
      fin_cases i <;> rfl
    rw [hw, hExterior', antisymmetricPart_read]
  exact ⟨T, r0, F, hT, hTval, hr0, hF, hExterior, hDiv⟩

end KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002RealizationReferenceRows

end LowFragment7

section LowFragment8

open Set Filter Function MeasureTheory Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm
open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002RealizationDifferentialRows
open scoped Topology ContDiff Manifold BigOperators ENNReal InnerProductSpace
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4500000
set_option maxRecDepth 8192

open private preferredOrientationSign modelRows literal_model_rows
  bracketTensor oneSlot oneSlot_read traceRow exteriorRow from
  KnotHolonomy.ProofExecution20261113.OriginalASDFrozenConnectionHasTheSameCompactNativeGraphDifference
open private tracePart antisymmetricPart antisymmetricPart_read from
  KnotHolonomy.ProofExecution20261113.OriginalASDFrozenNativeCutoffHasItsActualTwoCompactCommutatorRows

namespace KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002RealizationConnectionRows

universe u

/-- The original bracket symbol is the first-row map of the literal original
bracket tensor. The physical bracket representation is actually used. -/
theorem same_bracket_tensor_has_the_original_model_rows
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    ∀ (C : ∀ q : ASDGeometry.Complement S.completion,
        ASDAdjoint.Fiber S.bundle q →L[ℝ] ASDAdjoint.Fiber S.bundle q →L[ℝ]
          ASDAdjoint.Fiber S.bundle q),
      (∀ q x y (s : S.bundle.Fiber q), ASDAdjoint.AdjointFiber.toEnd _ (C q x y) s =
        ASDAdjoint.AdjointFiber.toEnd _ x (ASDAdjoint.AdjointFiber.toEnd _ y s) -
          ASDAdjoint.AdjointFiber.toEnd _ y (ASDAdjoint.AdjointFiber.toEnd _ x s)) →
      ∀ (a b : ASDAdjoint.CovariantTensor S.bundle 1) (q : ASDGeometry.Complement S.completion),
        let val := fun (p : ℕ) (T : ASDAdjoint.CovariantTensor S.bundle p) =>
          CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel
            S.metricData.metric q ASDDomains.coefficientBasis (T q)
        nativeFirstRows (preferredOrientationSign S.completion q)
          (val 2 (fun z => bracketTensor (C z) (a z) (b z))) =
          modelRows ASDDomains.coefficientDimension ASDDomains.coefficientBasis
            (preferredOrientationSign S.completion q) (val 1 a) (val 1 b) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  intro C hC a b q val
  have hTrace : (fun z => tracePart (CovariantSobolev.tangentFrame z)
      (CovariantSobolev.metricGram S.metricData.metric z)⁻¹
      (bracketTensor (C z) (a z) (b z))) =
      (fun z => traceRow (C z) (CovariantSobolev.tangentFrame z)
        (CovariantSobolev.metricGram S.metricData.metric z)⁻¹ (a z) (b z)) := by
    funext z
    apply ContinuousMultilinearMap.ext
    intro w
    change (∑ i : Fin 4, ∑ j : Fin 4,
      (CovariantSobolev.metricGram S.metricData.metric z)⁻¹ i j •
        C z (oneSlot (a z) (CovariantSobolev.tangentFrame z i))
          (oneSlot (b z) (CovariantSobolev.tangentFrame z j))) = _
    simp only [oneSlot_read]
    rfl
  have hAlt : (fun z => antisymmetricPart (bracketTensor (C z) (a z) (b z))) =
      (fun z => exteriorRow (C z) (a z) (b z)) := rfl
  refine (same_native_first_rows_are_the_actual_trace_and_selfdual_exterior
    S (fun z => bracketTensor (C z) (a z) (b z)) q).trans ?_
  simpa only [congrFun hTrace q, hAlt] using
    (literal_model_rows S.bundle S.adjoint S.metricData.metric C hC
      ASDDomains.coefficientDimension ASDDomains.coefficientBasis a b q).symm

/-- The original B1058 actual witnesses for an arbitrary physical connection
have exactly the normalized reference row plus the same original bracket row.
The connection is not assumed smooth and no preferred-frame premise is added. -/
theorem same_original_connection_core_has_its_actual_normalized_physical_rows
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) :
    let G := S.completion;
    let P := ASDGeometry.Complement G;
    letI := G.ambientCharts;
    letI := G.ambientManifold;
    letI := S.adjoint.fiberBundle;
    letI := S.adjoint.vectorBundle;
    letI := S.adjoint.smoothBundle;
    letI : MeasurableSpace P := borel P;
    let φ := S.weight;
    let Core := ASDLinearization.InputCore S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference S.nativeAdjoint 1;
    let val := fun (p : ℕ) (T : ASDAdjoint.CovariantTensor S.bundle p) (q : P) =>
      CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel
        S.metricData.metric q ASDDomains.coefficientBasis (T q);
    ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ φ → (∀ q, 0 < φ q) →
    ∀ (a : ASDAdjoint.CovariantTensor S.bundle 1) (b : Core),
      let v := ASDLinearization.physicalVariation S.bundle S.adjoint S.atlas S.metricData.metric
        S.measure S.reference S.nativeAdjoint 1 φ b;
      ∃ (T : ASDAdjoint.CovariantTensor S.bundle 2)
        (r0 : ASDAdjoint.CovariantTensor S.bundle 0) (F : ASDClosedGraph.TwoForm S.bundle),
        CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T ∧
        (∀ q w, T q w = CovariantSobolev.jetAt ASDAdjoint.AdjointModel S.metricData.metric
          S.nativeAdjoint.val v 1 q w) ∧
        ASDLinearization.ExteriorDerivativeRepresents S.bundle S.adjoint S.metricData.metric
          S.measure S.reference S.nativeAdjoint a v F ∧
        (∀ q (s : S.bundle.Fiber q), ASDAdjoint.AdjointFiber.toEnd _ (r0 q 0) s =
          ASDLinearization.negativeCodifferentialAction S.bundle S.adjoint S.metricData.metric
            S.reference S.nativeAdjoint a v q s) ∧
        ∀ q : P,
          (φ q)⁻¹ • WithLp.toLp 2
            (val 0 r0 q, val 2 (fun z =>
              (ASDClosedGraph.selfDualPart S.bundle S.metricData.metric F z).toContinuousMultilinearMap) q) =
          (φ q)⁻¹ • nativeFirstRows (preferredOrientationSign G q) (val 2 T q) +
            modelRows ASDDomains.coefficientDimension ASDDomains.coefficientBasis
              (preferredOrientationSign G q) (val 1 a q) (val 1 b.val.val q) := by
  intro G P
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : MeasurableSpace P := borel P
  intro φ Core val hφ hpos a b v
  have hv : CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel v :=
    actual_original_native_smooth_tensor_scalar_mul S 1 φ b.val.val hφ b.val.property.1
  let T : ASDAdjoint.CovariantTensor S.bundle 2 :=
    AdjointHigherCovariantJets.smoothJetTensor S.bundle S.adjoint S.metricData.metric
      S.reference.val.val S.nativeAdjoint v hv 1
  have hT : CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T :=
    AdjointHigherCovariantJets.smoothJetTensor_smooth S.bundle S.adjoint S.metricData.metric
      S.reference.val.val S.nativeAdjoint v hv 1
  have hTval (q : P) w : T q w = CovariantSobolev.jetAt ASDAdjoint.AdjointModel
      S.metricData.metric S.nativeAdjoint.val v 1 q w :=
    congrFun (AdjointHigherCovariantJets.smoothJetTensor_full_value S.bundle S.adjoint
      S.metricData.metric S.reference.val.val S.nativeAdjoint v hv 1 q) w
  obtain ⟨C, hC, _hCnorm, hRows⟩ :=
    OriginalASDLinearizationHasItsActualPointwiseNativeRows.the_original_weighted_variation_has_actual_trace_and_exterior_rows_on_its_core S
  obtain ⟨_hAction, r0, F, hTrace, hExteriorValue, hExterior, hDiv⟩ := hRows hφ 1 a b
  let B : ASDAdjoint.CovariantTensor S.bundle 2 := fun q =>
    T q + bracketTensor (C q) (a q) (φ q • b.val.val q)
  have hB (q : P) (U V : TangentSpace (𝓡 4) q) : B q ![U,V] =
      CovariantSobolev.jetAt ASDAdjoint.AdjointModel S.metricData.metric S.nativeAdjoint.val
        v 1 q ![U,V] + C q (a q ![U]) (v q ![V]) := by
    change T q ![U,V] + C q (oneSlot (a q) U) (oneSlot (φ q • b.val.val q) V) = _
    rw [hTval, oneSlot_read, oneSlot_read]
    rfl
  have hr0 : r0 = fun q => tracePart (CovariantSobolev.tangentFrame q)
      (CovariantSobolev.metricGram S.metricData.metric q)⁻¹ (B q) := by
    funext q
    apply ContinuousMultilinearMap.ext
    intro w
    have hw : w = 0 := Subsingleton.elim _ _
    rw [hw]
    change r0 q 0 = ∑ i : Fin 4, ∑ j : Fin 4,
      (CovariantSobolev.metricGram S.metricData.metric q)⁻¹ i j •
        B q ![CovariantSobolev.tangentFrame q i,CovariantSobolev.tangentFrame q j]
    simp only [hB]
    exact hTrace q
  have hF : F = fun q => antisymmetricPart (B q) := by
    funext q
    apply ContinuousAlternatingMap.ext
    intro w
    have hw : w = ![w 0,w 1] := by funext i; fin_cases i <;> rfl
    rw [hw, antisymmetricPart_read, hB, hB]
    exact hExteriorValue q (w 0) (w 1)
  have hBracket (q : P) : bracketTensor (C q) (a q) (φ q • b.val.val q) =
      φ q • bracketTensor (C q) (a q) (b.val.val q) := by
    apply ContinuousMultilinearMap.ext
    intro w
    change C q (oneSlot (a q) (w 0)) (oneSlot (φ q • b.val.val q) (w 1)) =
      φ q • C q (oneSlot (a q) (w 0)) (oneSlot (b.val.val q) (w 1))
    rw [oneSlot_read, oneSlot_read]
    simp only [ContinuousMultilinearMap.smul_apply, map_smul, oneSlot_read]
  refine ⟨T, r0, F, hT, hTval, hExterior, hDiv, ?_⟩
  intro q
  have hPhysical : nativeFirstRows (preferredOrientationSign G q) (val 2 B q) =
      WithLp.toLp 2 (val 0 r0 q, val 2 (fun z =>
        (ASDClosedGraph.selfDualPart S.bundle S.metricData.metric F z).toContinuousMultilinearMap) q) := by
    rw [hr0, hF]
    exact same_native_first_rows_are_the_actual_trace_and_selfdual_exterior S B q
  have hTotal : nativeFirstRows (preferredOrientationSign G q) (val 2 B q) =
      nativeFirstRows (preferredOrientationSign G q) (val 2 T q) +
        φ q • modelRows ASDDomains.coefficientDimension ASDDomains.coefficientBasis
          (preferredOrientationSign G q) (val 1 a q) (val 1 b.val.val q) := by
    change nativeFirstRows (preferredOrientationSign G q)
      (CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel
        S.metricData.metric q ASDDomains.coefficientBasis
        (T q + bracketTensor (C q) (a q) (φ q • b.val.val q))) = _
    rw [map_add, map_add, hBracket, map_smul, map_smul]
    exact congrArg (fun z : NativePointRows =>
      nativeFirstRows (preferredOrientationSign G q) (val 2 T q) + φ q • z)
      (same_bracket_tensor_has_the_original_model_rows S C hC a b.val.val q)
  rw [← hPhysical, hTotal, smul_add, smul_smul,
    inv_mul_cancel₀ (ne_of_gt (hpos q)), one_smul]

end KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002RealizationConnectionRows

end LowFragment8

section LowFragment9

open Set Filter Function MeasureTheory Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm
open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherNativeTarget
open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherNativeOrientation
open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002RealizationIntrinsicPairings
open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002RealizationDifferentialRows
open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002RealizationNormalizedFirstTensor
open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002RealizationNormalizedRowNorm
open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002RealizationSmoothDifferential
open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002RealizationSmoothLowRows
open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002RealizationNativeTargetReturn
open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002RealizationReferenceRows
open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002RealizationCoreRows
open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002RealizationRegularCoefficientBound
open scoped Topology ContDiff Manifold BigOperators ENNReal InnerProductSpace
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4500000
set_option maxRecDepth 8192

open private preferredOrientationSign from
  KnotHolonomy.ProofExecution20261113.OriginalASDFrozenConnectionHasTheSameCompactNativeGraphDifference
open private modelRows cutoffTensor tracePart antisymmetricPart from
  KnotHolonomy.ProofExecution20261113.OriginalASDFrozenNativeCutoffHasItsActualTwoCompactCommutatorRows

namespace KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002RealizationReferenceCore

universe u

/-- The same smooth positive weight and bounded original logarithmic
derivative construct a genuine reference output for every original native
InputCore element. The output is returned through the prescribed IY, and the
exact two-jet row formula is retained. -/
theorem same_normalized_reference_rows_enter_the_original_core_graph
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
    ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ (fun q => (φ q)⁻¹) →
    (∀ q, 0 < φ q) →
    ∀ M : ℝ,
      (∀ q, ‖fun i : Fin 4 => d q (CovariantSobolev.metricFrame S.metricData.metric q i)‖ ≤ M) →
    ∀ (TY₁ : Submodule ℝ TY)
      (hTY₁ : (TY₁ : Set TY) = ASDLinearization.TargetSet S.bundle S.adjoint S.atlas
        S.metricData.metric μ S.reference S.nativeAdjoint 1)
      (IY : Lp (EuclideanSpace ℝ (Fin 12)) 2 μ ≃L[ℝ] TY₁)
      (targetFrame : P → EuclideanSpace ℝ (Fin 12) →ₗᵢ[ℝ] NativePointRows),
      (∀ f : Lp (EuclideanSpace ℝ (Fin 12)) 2 μ,
        R (IY f) =ᵐ[μ] fun q => targetFrame q (f q)) →
      ∀ b : Core, ∃ y : TY,
        (jet b, y) ∈ ASDLinearization.CoreGraph S.bundle S.adjoint S.atlas S.metricData.metric
          μ S.reference S.nativeAdjoint 1 φ 0 ∧
        (fun q => R y q) =ᵐ[μ] fun q =>
          nativeFirstRows (preferredOrientationSign G q) ((jet b) (1 : Fin 2) q) +
          modelRows (preferredOrientationSign G q)
            (fun i => d q (CovariantSobolev.metricFrame S.metricData.metric q i))
            ((jet b) (0 : Fin 2) q) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  intro G P φ μ TY Core jet d R hφ hiφ hpos M hM TY₁ hTY₁ IY targetFrame hRead b
  letI : MeasurableSpace P := borel P
  obtain ⟨Tb, Tn, hTb, hTn, hTbval, hTnval, hProduct⟩ :=
    same_weight_has_the_actual_smooth_normalized_first_tensor
      S hGeom φ hφ hiφ hpos b.val.val b.val.property.1
  let val := fun (p : ℕ) (T : ASDAdjoint.CovariantTensor S.bundle p) (q : P) =>
    CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel
      S.metricData.metric q ASDDomains.coefficientBasis (T q)
  let tr : ASDAdjoint.CovariantTensor S.bundle 0 := fun q =>
    tracePart (CovariantSobolev.tangentFrame q)
      (CovariantSobolev.metricGram S.metricData.metric q)⁻¹ (Tn q)
  let Fn : ASDClosedGraph.TwoForm S.bundle := fun q => antisymmetricPart (Tn q)
  let sn : ASDAdjoint.CovariantTensor S.bundle 2 := fun q =>
    (ASDClosedGraph.selfDualPart S.bundle S.metricData.metric Fn q).toContinuousMultilinearMap
  let rn : P → NativePointRows := fun q =>
    nativeFirstRows (preferredOrientationSign G q) (val 2 Tn q)
  have hRn (q : P) : rn q = originalLowTargetRead S tr sn q :=
    same_native_first_rows_are_the_actual_trace_and_selfdual_exterior S Tn q
  have hSmooth := same_smooth_tensor_has_smooth_trace_and_selfdual_exterior S hGeom Tn hTn
  have hSD (q : P) : originalZeroRead S 2 sn q ∈ nativeSelfDualValues S q :=
    original_selfdual_projection_value_mem_native_fiber S q (Fn q)
  have hMeas : AEStronglyMeasurable rn μ :=
    (same_original_smooth_selfdual_low_row_is_aestronglyMeasurable
      S hGeom TY₁ hTY₁ IY targetFrame hRead tr sn hSmooth.1 hSmooth.2 hSD).congr
        (Eventually.of_forall fun q => (hRn q).symm)
  have hZero : val 1 b.val.val = CovariantSobolev.weightedJet ASDAdjoint.AdjointModel
      S.metricData.metric S.nativeAdjoint.val ASDDomains.coefficientBasis
      (fun _ => 1) b.val.val 0 := by
    funext q
    exact (actual_original_native_zero_jet_readout S 1 b.val.val q).symm
  have hFirst : val 2 Tb = CovariantSobolev.weightedJet ASDAdjoint.AdjointModel
      S.metricData.metric S.nativeAdjoint.val ASDDomains.coefficientBasis
      (fun _ => 1) b.val.val 1 := by
    funext q
    exact same_first_tensor_read_is_the_original_first_jet S b.val.val Tb hTbval q
  have hMem0 : MemLp (val 1 b.val.val) 2 μ := by
    rw [hZero]
    exact b.val.property.2 (0 : Fin 2)
  have hMem1 : MemLp (val 2 Tb) 2 μ := by
    rw [hFirst]
    exact b.val.property.2 (1 : Fin 2)
  obtain ⟨C1, C0, _hC1, _hC0, hBound⟩ :=
    same_normalized_first_rows_have_the_original_two_jet_majorant S
  have hMemRn : MemLp rn 2 μ :=
    ((hMem1.norm.const_mul C1).add (hMem0.norm.const_mul (C0 * M))).mono' hMeas
      (Eventually.of_forall fun q => hBound d b.val.val Tb Tn hProduct M hM q)
  have hSDRn : ∀ᵐ q ∂μ, (WithLp.ofLp (rn q)).2 ∈ nativeSelfDualValues S q := by
    filter_upwards [] with q
    rw [hRn q]
    exact hSD q
  obtain ⟨y, hy, hReturn, _hReturnBound⟩ :=
    same_native_fiber_L2_row_has_actual_IY_return S hGeom
      TY₁ hTY₁ IY targetFrame hRead rn hMemRn hSDRn
  obtain ⟨T, r0, F, _hT, hTval, hTrace, hExteriorValue, hExterior, hDiv⟩ :=
    the_same_reference_core_has_its_actual_smooth_differential_rows S hφ b
  let r2 : ASDAdjoint.CovariantTensor S.bundle 2 := fun q =>
    (ASDClosedGraph.selfDualPart S.bundle S.metricData.metric F q).toContinuousMultilinearMap
  have hNormalize (q : P) : Tn q = (φ q)⁻¹ • T q := by
    apply ContinuousMultilinearMap.ext
    intro w
    rw [hTnval]
    change (φ q)⁻¹ • CovariantSobolev.jetAt ASDAdjoint.AdjointModel
      S.metricData.metric S.nativeAdjoint.val (fun z => φ z • b.val.val z) 1 q w =
      (φ q)⁻¹ • T q w
    rw [hTval]
    rfl
  have hReferenceRow (q : P) :
      nativeFirstRows (preferredOrientationSign G q) (val 2 T q) =
        WithLp.toLp 2 (val 0 r0 q, val 2 r2 q) := by
    dsimp only [r2]
    rw [hTrace, hExteriorValue]
    exact same_native_first_rows_are_the_actual_trace_and_selfdual_exterior S T q
  have hPhysicalRead (q : P) : rn q = WithLp.toLp 2
      ((φ q)⁻¹ • val 0 r0 q, (φ q)⁻¹ • val 2 r2 q) := by
    change nativeFirstRows (preferredOrientationSign G q)
      (CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel
        S.metricData.metric q ASDDomains.coefficientBasis (Tn q)) = _
    rw [hNormalize, map_smul, map_smul]
    exact congrArg (fun z : NativePointRows => (φ q)⁻¹ • z) (hReferenceRow q)
  have hCore : (jet b, y) ∈ ASDLinearization.CoreGraph S.bundle S.adjoint S.atlas
      S.metricData.metric μ S.reference S.nativeAdjoint 1 φ 0 :=
    same_physical_rows_and_same_target_read_supply_actual_core_graph
      S φ hpos 0 b r0 r2 F y hy hExterior (Eventually.of_forall hDiv)
      (Eventually.of_forall fun _ => rfl)
      (hReturn.trans (Eventually.of_forall hPhysicalRead))
  refine ⟨y, hCore, ?_⟩
  have h0 := (b.val.property.2 (0 : Fin 2)).coeFn_toLp
  have h1 := (b.val.property.2 (1 : Fin 2)).coeFn_toLp
  filter_upwards [hReturn, h0, h1] with q hq h0q h1q
  change R y q = _ at hq
  change (jet b) (0 : Fin 2) q = _ at h0q
  change (jet b) (1 : Fin 2) q = _ at h1q
  rw [hq, h0q, h1q]
  exact same_normalized_first_rows_are_the_actual_two_jet_formula
    S d b.val.val Tb Tn hTbval hProduct q

/-- The V003 regular SOURCE discharges the weight, reciprocal, and bounded
logarithmic-derivative premises for the very same original reference core.
The two calls use the unchanged Raw value, isR, and both end regions. -/
theorem regular_source_supplies_actual_reference_rows_with_the_same_two_jets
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
      ∀ b : Core, ∃ y : TY,
        (jet b, y) ∈ ASDLinearization.CoreGraph S.bundle S.adjoint S.atlas S.metricData.metric
          μ S.reference S.nativeAdjoint 1 φ 0 ∧
        (fun q => R y q) =ᵐ[μ] fun q =>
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
  obtain ⟨_hEnd, hpos, hφ, hiφ, _hAll⟩ :=
    OriginalASDRegularSourcePRO002Realizations.regular_source_has_the_actual_all_order_weight_and_reciprocal_bounds
      S hGeom isR hRegular endRegion hOpen hRegion
  obtain ⟨M, _hMpos, hM⟩ := regular_source_bounds_the_same_native_logarithmic_derivative
    S hGeom isR hRegular endRegion hOpen hRegion
  apply same_normalized_reference_rows_enter_the_original_core_graph
    S hGeom hφ hiφ hpos M ?_ TY₁ hTY₁ IY targetFrame hRead
  intro q
  simpa only [d, ContinuousLinearMap.smul_apply, smul_eq_mul] using hM q

end KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002RealizationReferenceCore

end LowFragment9

section LowFragment10

open Set Filter Function MeasureTheory Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm
open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherNativeTarget
open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherNativeOrientation
open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherOrientationMeasurability
open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002RealizationDifferentialRows
open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002RealizationNormalizedFirstTensor
open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002RealizationNormalizedRowNorm
open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002RealizationNativeTargetReturn
open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002RealizationCoreRows
open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002RealizationReferenceCore
open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002RealizationConnectionRows
open scoped Topology ContDiff Manifold BigOperators ENNReal InnerProductSpace
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4500000
set_option maxRecDepth 8192

open private preferredOrientationSign modelRows literal_model_rows exteriorRow source_four_bound from
  KnotHolonomy.ProofExecution20261113.OriginalASDFrozenConnectionHasTheSameCompactNativeGraphDifference

namespace KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002RealizationConnectionCore

universe u

local instance : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩
local instance : ENNReal.HolderTriple 4 4 2 :=
  ⟨by
    have h := congrArg (fun x : ℝ≥0 => (x : ℝ≥0∞))
      (show (4 : ℝ≥0)⁻¹ + (4 : ℝ≥0)⁻¹ = (2 : ℝ≥0)⁻¹ by norm_num)
    simpa only [ENNReal.coe_add, ENNReal.coe_inv (by norm_num : (4 : ℝ≥0) ≠ 0),
      ENNReal.coe_inv_two, ENNReal.coe_ofNat] using h⟩

/-- The original source L4 supplier is applied to the unchanged native core
jet. Its representative is exactly the original physical zero readout. -/
theorem same_original_core_zero_readout_is_memLp_four
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hGeom : S.GeometryConditions) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
    ∀ (SX : Submodule ℝ (ASDLinearization.SourceSpace S.measure 1)),
      (SX : Set (ASDLinearization.SourceSpace S.measure 1)) =
        ASDLinearization.SourceSet S.bundle S.adjoint S.atlas S.metricData.metric
          S.measure S.reference S.nativeAdjoint 1 →
      ∀ b : ASDLinearization.InputCore S.bundle S.adjoint S.atlas S.metricData.metric
          S.measure S.reference S.nativeAdjoint 1,
        MemLp (fun q => CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel
          S.metricData.metric q ASDDomains.coefficientBasis (b.val.val q)) 4 S.measure := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
  intro SX hSX b
  let jet := ASDDomains.jetMap S.bundle S.adjoint S.atlas S.metricData.metric S.measure
    S.reference.val.val S.nativeAdjoint 1 1
  let x : SX := ⟨jet b, by
    change jet b ∈ (SX : Set (ASDLinearization.SourceSpace S.measure 1))
    rw [hSX]
    exact subset_closure (Set.mem_range_self b)⟩
  obtain ⟨J4, hJ4⟩ := source_four_bound S hGeom SX hSX
  have hrep := (b.val.property.2 (0 : Fin 2)).coeFn_toLp
  have hread : (fun q => J4 x q) =ᵐ[S.measure] fun q =>
      CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel
        S.metricData.metric q ASDDomains.coefficientBasis (b.val.val q) := by
    filter_upwards [hJ4 x, hrep] with q hq hbq
    change J4 x q = (jet b) (0 : Fin 2) q at hq
    change (jet b) (0 : Fin 2) q = _ at hbq
    exact hq.trans (hbq.trans (actual_original_native_zero_jet_readout S 1 b.val.val q))
  exact (memLp_congr_ae hread).mp (Lp.memLp (J4 x))

/-- Every original low InputCore has a genuine output for the same physical
L4 connection. The reference output, original bracket, and given target IY are
used directly, so neither a replacement source nor a frame premise is added. -/
theorem regular_source_and_same_physical_L4_connection_supply_actual_core_rows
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
    let XT := ASDLinearization.SourceSpace μ 1;
    let TY := ASDLinearization.TargetSpace μ 1;
    let Core := ASDLinearization.InputCore S.bundle S.adjoint S.atlas S.metricData.metric
      μ S.reference S.nativeAdjoint 1;
    let jet := ASDDomains.jetMap S.bundle S.adjoint S.atlas S.metricData.metric μ
      S.reference.val.val S.nativeAdjoint 1 1;
    let R := fun (y : TY) (q : P) => WithLp.toLp 2
      ((WithLp.ofLp y).1 0 q, (WithLp.ofLp y).2 0 q);
    let val := fun (p : ℕ) (T : ASDAdjoint.CovariantTensor S.bundle p) (q : P) =>
      CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel
        S.metricData.metric q ASDDomains.coefficientBasis (T q);
    ∀ (isR : Bool → Prop),
      KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions S isR →
      ∀ (endRegion : Bool → Set P),
        (∀ e, IsOpen (endRegion e)) →
        (∀ e p, p ∈ endRegion e ↔
          ∃ (z : UnitS3 × Completion.PositiveTime)
            (hz : ASDGeometry.openEndMap (d := disk) e z ∉ Set.range (Completion.surfaceMap disk)),
            1 < z.2.val ∧ ASDGeometry.endPoint G e z hz = p) →
    ∀ (SX : Submodule ℝ XT) (TY₁ : Submodule ℝ TY)
      (hSX : (SX : Set XT) = ASDLinearization.SourceSet S.bundle S.adjoint S.atlas
        S.metricData.metric μ S.reference S.nativeAdjoint 1)
      (hTY₁ : (TY₁ : Set TY) = ASDLinearization.TargetSet S.bundle S.adjoint S.atlas
        S.metricData.metric μ S.reference S.nativeAdjoint 1)
      (IY : Lp (EuclideanSpace ℝ (Fin 12)) 2 μ ≃L[ℝ] TY₁)
      (targetFrame : P → EuclideanSpace ℝ (Fin 12) →ₗᵢ[ℝ] NativePointRows),
      (∀ f : Lp (EuclideanSpace ℝ (Fin 12)) 2 μ,
        R (IY f) =ᵐ[μ] fun q => targetFrame q (f q)) →
      AEStronglyMeasurable (preferredOrientationSign G) μ →
      ∀ a : ASDAdjoint.CovariantTensor S.bundle 1, MemLp (val 1 a) 4 μ →
        ∀ b : Core, ∃ y : TY,
          (jet b,y) ∈ ASDLinearization.CoreGraph S.bundle S.adjoint S.atlas S.metricData.metric
            μ S.reference S.nativeAdjoint 1 φ a := by
  intro G P
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : MeasurableSpace P := borel P
  intro φ μ XT TY Core jet R val isR hRegular endRegion hOpen hRegion
    SX TY₁ hSX hTY₁ IY targetFrame hRead hSign a ha b
  obtain ⟨_hEnd, hpos, hφ, hiφ, _hAll⟩ :=
    OriginalASDRegularSourcePRO002Realizations.regular_source_has_the_actual_all_order_weight_and_reciprocal_bounds
      S hGeom isR hRegular endRegion hOpen hRegion
  obtain ⟨y0, hy0, hRef⟩ := regular_source_supplies_actual_reference_rows_with_the_same_two_jets
    S hGeom isR hRegular endRegion hOpen hRegion TY₁ hTY₁ IY targetFrame hRead b
  have hy0Target : y0 ∈ TY₁ := by
    change y0 ∈ (TY₁ : Set TY)
    rw [hTY₁]
    obtain ⟨b', u0, u2, r0, r2, F, _hIn, _hOut, hY, _rest⟩ := hy0
    exact hY
  let rb : P → NativePointRows := fun q => modelRows ASDDomains.coefficientDimension
    ASDDomains.coefficientBasis (preferredOrientationSign G q) (val 1 a q) (val 1 b.val.val q)
  have hb4 : MemLp (val 1 b.val.val) 4 μ :=
    same_original_core_zero_readout_is_memLp_four S hGeom SX hSX b
  have hCoeff : MemLp (fun q => modelRows ASDDomains.coefficientDimension
      ASDDomains.coefficientBasis (preferredOrientationSign G q) (val 1 a q)) 4 μ :=
    (same_native_model_coefficient_memLp_four S hSign (val 1 a) ha).1
  have hRb : MemLp rb 2 μ :=
    (ContinuousLinearMap.apply (E := NativeCoordinate 1) ℝ NativePointRows).memLp_of_bilin 2 hb4 hCoeff
  obtain ⟨C, hC, _hCnorm, _hRows⟩ :=
    OriginalASDLinearizationHasItsActualPointwiseNativeRows.the_original_weighted_variation_has_actual_trace_and_exterior_rows_on_its_core S
  have hRbSD : ∀ᵐ q ∂μ, (WithLp.ofLp (rb q)).2 ∈ nativeSelfDualValues S q := by
    filter_upwards [] with q
    have hLiteral := literal_model_rows S.bundle S.adjoint S.metricData.metric C hC
      ASDDomains.coefficientDimension ASDDomains.coefficientBasis a b.val.val q
    change (WithLp.ofLp (modelRows ASDDomains.coefficientDimension ASDDomains.coefficientBasis
      (preferredOrientationSign G q) (val 1 a q) (val 1 b.val.val q))).2 ∈ _
    have hTwo := congrArg (fun z : NativePointRows => (WithLp.ofLp z).2) hLiteral
    exact Eq.mpr (congrArg (fun z : NativeCoordinate 2 => z ∈ nativeSelfDualValues S q) hTwo)
      (original_selfdual_projection_value_mem_native_fiber S q
        (exteriorRow (C q) (a q) (b.val.val q)))
  obtain ⟨yb, hyb, hBr, _hBrNorm⟩ := same_native_fiber_L2_row_has_actual_IY_return
    S hGeom TY₁ hTY₁ IY targetFrame hRead rb hRb hRbSD
  let y : TY := y0 + yb
  have hybTarget : yb ∈ TY₁ := by
    change yb ∈ (TY₁ : Set TY)
    rw [hTY₁]
    exact hyb
  have hy : y ∈ ASDLinearization.TargetSet S.bundle S.adjoint S.atlas S.metricData.metric
      μ S.reference S.nativeAdjoint 1 := by
    rw [← hTY₁]
    exact TY₁.add_mem hy0Target hybTarget
  have hAdd : (fun q => R y q) =ᵐ[μ] fun q => R y0 q + R yb q := by
    filter_upwards [Lp.coeFn_add ((WithLp.ofLp y0).1 0) ((WithLp.ofLp yb).1 0),
      Lp.coeFn_add ((WithLp.ofLp y0).2 0) ((WithLp.ofLp yb).2 0)] with q h0 h2
    apply (WithLp.equiv 2 _).injective
    exact Prod.ext h0 h2
  obtain ⟨T, r0, F, _hT, hTval, hExterior, hDiv, hPhysical⟩ :=
    same_original_connection_core_has_its_actual_normalized_physical_rows S hφ hpos a b
  let r2 : ASDAdjoint.CovariantTensor S.bundle 2 := fun q =>
    (ASDClosedGraph.selfDualPart S.bundle S.metricData.metric F q).toContinuousMultilinearMap
  obtain ⟨Tb, Tn, _hTb, _hTn, hTbval, hTnval, hProduct⟩ :=
    same_weight_has_the_actual_smooth_normalized_first_tensor
      S hGeom φ hφ hiφ hpos b.val.val b.val.property.1
  have hNormalize (q : P) : Tn q = (φ q)⁻¹ • T q := by
    apply ContinuousMultilinearMap.ext
    intro w
    rw [hTnval]
    change (φ q)⁻¹ • CovariantSobolev.jetAt ASDAdjoint.AdjointModel
      S.metricData.metric S.nativeAdjoint.val (fun z => φ z • b.val.val z) 1 q w =
      (φ q)⁻¹ • T q w
    rw [hTval]
    rfl
  have hRefPrincipal : (fun q => R y0 q) =ᵐ[μ] fun q =>
      (φ q)⁻¹ • nativeFirstRows (preferredOrientationSign G q) (val 2 T q) := by
    filter_upwards [hRef, (b.val.property.2 (0 : Fin 2)).coeFn_toLp,
      (b.val.property.2 (1 : Fin 2)).coeFn_toLp] with q hq h0 h1
    change (jet b) (0 : Fin 2) q = _ at h0
    change (jet b) (1 : Fin 2) q = _ at h1
    rw [h0, h1] at hq
    have hf := same_normalized_first_rows_are_the_actual_two_jet_formula
      S (fun z => (φ z)⁻¹ • mfderiv (𝓡 4) 𝓘(ℝ,ℝ) φ z)
      b.val.val Tb Tn hTbval hProduct q
    have hNorm : nativeFirstRows (preferredOrientationSign G q) (val 2 Tn q) =
        (φ q)⁻¹ • nativeFirstRows (preferredOrientationSign G q) (val 2 T q) := by
      change nativeFirstRows (preferredOrientationSign G q)
        (CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel
          S.metricData.metric q ASDDomains.coefficientBasis (Tn q)) = _
      rw [hNormalize, map_smul, map_smul]
      rfl
    exact hq.trans (hf.symm.trans hNorm)
  have hReadPhysical : (fun q => R y q) =ᵐ[μ] fun q =>
      WithLp.toLp 2 ((φ q)⁻¹ • val 0 r0 q, (φ q)⁻¹ • val 2 r2 q) := by
    filter_upwards [hAdd, hRefPrincipal, hBr] with q hadd href hbr
    exact hadd.trans ((congrArg₂ (fun x z : NativePointRows => x + z) href hbr).trans
      (hPhysical q).symm)
  refine ⟨y, ?_⟩
  exact same_physical_rows_and_same_target_read_supply_actual_core_graph
    S φ hpos a b r0 r2 F y hy hExterior (Eventually.of_forall hDiv)
      (Eventually.of_forall fun _ => rfl) hReadPhysical

end KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002RealizationConnectionCore

end LowFragment10

section LowFragment11

open Set Filter Function MeasureTheory Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002RealizationDifferentialRows
open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002RealizationReferenceCore
open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002CoreRowSpan
open scoped Topology ContDiff Manifold BigOperators ENNReal InnerProductSpace
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4500000
set_option maxRecDepth 8192

open private preferredOrientationSign modelRows actual_core_pair_sub_readout from
  KnotHolonomy.ProofExecution20261113.OriginalASDFrozenConnectionHasTheSameCompactNativeGraphDifference

namespace KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002RealizationConnectionSpan

abbrev actualOriginalBracketRows :=
  modelRows ASDDomains.coefficientDimension ASDDomains.coefficientBasis

open private modelRows from
  KnotHolonomy.ProofExecution20261113.OriginalASDFrozenNativeCutoffHasItsActualTwoCompactCommutatorRows

abbrev actualOriginalCutoffRows (s : ℝ) :
    (Fin 4 → ℝ) →L[ℝ] NativeCoordinate 1 →L[ℝ] NativePointRows := modelRows s

universe u

/-- The same reference outputs and the original actual graph-difference
theorem identify every original connection core output. The resulting exact
linear relation is propagated to the span of that unchanged CoreGraph. -/
theorem same_original_connection_two_jet_formula_holds_on_its_graph_span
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
    let XT := ASDLinearization.SourceSpace μ 1;
    let TY := ASDLinearization.TargetSpace μ 1;
    let Core := ASDLinearization.InputCore S.bundle S.adjoint S.atlas S.metricData.metric
      μ S.reference S.nativeAdjoint 1;
    let jet := ASDDomains.jetMap S.bundle S.adjoint S.atlas S.metricData.metric μ
      S.reference.val.val S.nativeAdjoint 1 1;
    let CG := ASDLinearization.CoreGraph S.bundle S.adjoint S.atlas S.metricData.metric
      μ S.reference S.nativeAdjoint 1 φ;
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
            (hz : ASDGeometry.openEndMap (d := disk) e z ∉ Set.range (Completion.surfaceMap disk)),
            1 < z.2.val ∧ ASDGeometry.endPoint G e z hz = p) →
    ∀ (TY₁ : Submodule ℝ TY)
      (hTY₁ : (TY₁ : Set TY) = ASDLinearization.TargetSet S.bundle S.adjoint S.atlas
        S.metricData.metric μ S.reference S.nativeAdjoint 1)
      (IY : Lp (EuclideanSpace ℝ (Fin 12)) 2 μ ≃L[ℝ] TY₁)
      (targetFrame : P → EuclideanSpace ℝ (Fin 12) →ₗᵢ[ℝ] NativePointRows),
      (∀ f : Lp (EuclideanSpace ℝ (Fin 12)) 2 μ,
        R (IY f) =ᵐ[μ] fun q => targetFrame q (f q)) →
      ∀ a : ASDAdjoint.CovariantTensor S.bundle 1,
        let A := fun (q : P) (u0 : NativeCoordinate 1) (u1 : NativeCoordinate 2) =>
          nativeFirstRows (preferredOrientationSign G q) u1 +
            actualOriginalCutoffRows (preferredOrientationSign G q)
              (fun i => d q (CovariantSobolev.metricFrame S.metricData.metric q i)) u0 +
            actualOriginalBracketRows (preferredOrientationSign G q)
              (CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel
                S.metricData.metric q ASDDomains.coefficientBasis (a q)) u0;
        ∀ w : XT × TY, w ∈ Submodule.span ℝ (CG a) →
          (fun q => R w.2 q) =ᵐ[μ] fun q => A q (w.1 (0 : Fin 2) q) (w.1 (1 : Fin 2) q) := by
  intro G P
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : MeasurableSpace P := borel P
  intro φ μ XT TY Core jet CG d R isR hRegular endRegion hOpen hRegion
    TY₁ hTY₁ IY targetFrame hRead a A
  obtain ⟨_hEnd, hpos, hφ, _hiφ, _hAll⟩ :=
    OriginalASDRegularSourcePRO002Realizations.regular_source_has_the_actual_all_order_weight_and_reciprocal_bounds
      S hGeom isR hRegular endRegion hOpen hRegion
  obtain ⟨C, hC, _hCnorm, _hRows⟩ :=
    OriginalASDLinearizationHasItsActualPointwiseNativeRows.the_original_weighted_variation_has_actual_trace_and_exterior_rows_on_its_core S
  let J0 : XT →L[ℝ] Lp (NativeCoordinate 1) 2 μ :=
    PiLp.proj 2 (fun j : Fin 2 => Lp (CovariantSobolev.JetValue (n := 4)
      (r := ASDDomains.coefficientDimension) 1 j.val) 2 μ) 0
  let J1 : XT →L[ℝ] Lp (NativeCoordinate 2) 2 μ :=
    PiLp.proj 2 (fun j : Fin 2 => Lp (CovariantSobolev.JetValue (n := 4)
      (r := ASDDomains.coefficientDimension) 1 j.val) 2 μ) 1
  let R0 : TY →L[ℝ] Lp (NativeCoordinate 0) 2 μ :=
    (PiLp.proj 2 (fun j : Fin 1 => Lp (CovariantSobolev.JetValue (n := 4)
      (r := ASDDomains.coefficientDimension) 0 j.val) 2 μ) 0).comp (WithLp.fstL 2 ℝ _ _)
  let R2 : TY →L[ℝ] Lp (NativeCoordinate 2) 2 μ :=
    (PiLp.proj 2 (fun j : Fin 1 => Lp (CovariantSobolev.JetValue (n := 4)
      (r := ASDDomains.coefficientDimension) 2 j.val) 2 μ) 0).comp (WithLp.sndL 2 ℝ _ _)
  let AL (q : P) : (NativeCoordinate 1 × NativeCoordinate 2) →ₗ[ℝ]
      (NativeCoordinate 0 × NativeCoordinate 2) :=
    (WithLp.linearEquiv 2 ℝ (NativeCoordinate 0 × NativeCoordinate 2)).toLinearMap.comp
      (((nativeFirstRows (preferredOrientationSign G q)).toLinearMap.comp (LinearMap.snd ℝ _ _)) +
       ((actualOriginalCutoffRows (preferredOrientationSign G q)
         (fun i => d q (CovariantSobolev.metricFrame S.metricData.metric q i))).toLinearMap.comp
           (LinearMap.fst ℝ _ _)) +
       ((actualOriginalBracketRows (preferredOrientationSign G q)
         (CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel
           S.metricData.metric q ASDDomains.coefficientBasis (a q))).toLinearMap.comp
             (LinearMap.fst ℝ _ _)))
  have hAll (w : XT × TY) (hw : w ∈ CG a) :
      ∀ᵐ q ∂μ, (R0 w.2 q, R2 w.2 q) = AL q (J0 w.1 q, J1 w.1 q) := by
    have hwOriginal := hw
    obtain ⟨b, u0, u2, r0, r2, F, hIn, _hOut, _hY, _hP0, _hP2, _hExterior, _hDiv, _hSD⟩ := hw
    obtain ⟨y0, hy0, hRef⟩ := regular_source_supplies_actual_reference_rows_with_the_same_two_jets
      S hGeom isR hRegular endRegion hOpen hRegion TY₁ hTY₁ IY targetFrame hRead b
    have hga : (jet b,w.2) ∈ CG a := by
      change (w.1,w.2) ∈ CG a at hwOriginal
      rw [hIn] at hwOriginal
      exact hwOriginal
    have hDiff := actual_core_pair_sub_readout S hpos hφ C hC a 0 b w.2 y0 hga hy0
    filter_upwards [hRef, hDiff,
      Lp.coeFn_sub ((WithLp.ofLp w.2).1 0) ((WithLp.ofLp y0).1 0),
      Lp.coeFn_sub ((WithLp.ofLp w.2).2 0) ((WithLp.ofLp y0).2 0)]
      with q href hdiff h0 h2
    have hd : R w.2 q - R y0 q = actualOriginalBracketRows (preferredOrientationSign G q)
        (CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel
          S.metricData.metric q ASDDomains.coefficientBasis (a q)) ((jet b) 0 q) := by
      have hSub : R (w.2 - y0) q = R w.2 q - R y0 q := by
        apply (WithLp.equiv 2 _).injective
        exact Prod.ext h0 h2
      exact hSub.symm.trans (by simpa only [Pi.zero_apply, sub_zero] using hdiff)
    have href' : R y0 q =
        nativeFirstRows (preferredOrientationSign G q) ((jet b) 1 q) +
          actualOriginalCutoffRows (preferredOrientationSign G q)
            (fun i => d q (CovariantSobolev.metricFrame S.metricData.metric q i)) ((jet b) 0 q) := href
    have hr : R w.2 q = A q ((jet b) 0 q) ((jet b) 1 q) := by
      calc
        R w.2 q = (R w.2 q - R y0 q) + R y0 q := (sub_add_cancel _ _).symm
        _ = actualOriginalBracketRows (preferredOrientationSign G q)
              (CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel
                S.metricData.metric q ASDDomains.coefficientBasis (a q)) ((jet b) 0 q) +
            (nativeFirstRows (preferredOrientationSign G q) ((jet b) 1 q) +
              actualOriginalCutoffRows (preferredOrientationSign G q)
                (fun i => d q (CovariantSobolev.metricFrame S.metricData.metric q i)) ((jet b) 0 q)) :=
          congrArg₂ (fun x y : NativePointRows => x + y) hd href'
        _ = A q ((jet b) 0 q) ((jet b) 1 q) := by
          dsimp only [A]
          abel
    change WithLp.ofLp (R w.2 q) = WithLp.ofLp (A q (w.1 0 q) (w.1 1 q))
    rw [hIn, hr]
  have hSpan := the_same_actual_core_rows_hold_on_their_linear_span μ J0 J1 R0 R2 AL (CG a) hAll
  intro w hw
  filter_upwards [hSpan w hw] with q hq
  change WithLp.ofLp (R w.2 q) = WithLp.ofLp (A q (w.1 0 q) (w.1 1 q)) at hq
  exact (WithLp.equiv 2 _).injective hq

end KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002RealizationConnectionSpan

end LowFragment11

section LowFragment12

open Set Function MeasureTheory Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002RealizationDifferentialRows
open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002RealizationConnectionSpan
open scoped Topology ContDiff Manifold BigOperators ENNReal InnerProductSpace
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

open private preferredOrientationSign from
  KnotHolonomy.ProofExecution20261113.OriginalASDFrozenConnectionHasTheSameCompactNativeGraphDifference

namespace KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002LowOperatorBounds

universe u

/-- The exact same three-term native symbol has a uniform principal bound,
the original bounded weight correction, and the same L4 connection coefficient.
This estimate is pointwise and assumes no coefficient measurability. -/
theorem actual_original_three_term_rows_have_the_same_pointwise_majorant
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) :
    let G := S.completion;
    let P := ASDGeometry.Complement G;
    letI := G.ambientCharts;
    letI := G.ambientManifold;
    ∀ (d : ∀ q : P, TangentSpace (𝓡 4) q →L[ℝ] ℝ) (M : ℝ), 0 ≤ M →
      (∀ q, ‖fun i : Fin 4 => d q (CovariantSobolev.metricFrame S.metricData.metric q i)‖ ≤ M) →
      ∃ C0 C1 Ca : ℝ, 0 ≤ C0 ∧ 0 ≤ C1 ∧ 0 ≤ Ca ∧
        ∀ (q : P) (u0 va : NativeCoordinate 1) (u1 : NativeCoordinate 2),
          ‖nativeFirstRows (preferredOrientationSign G q) u1 +
            actualOriginalCutoffRows (preferredOrientationSign G q)
              (fun i => d q (CovariantSobolev.metricFrame S.metricData.metric q i)) u0 +
            actualOriginalBracketRows (preferredOrientationSign G q) va u0‖ ≤
          C0 * ‖u0‖ + C1 * ‖u1‖ + (Ca * ‖va‖) * ‖u0‖ := by
  intro G P
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro d M hM hD
  obtain ⟨C1, hC1, hFirst⟩ := same_native_first_rows_have_one_uniform_bound G
  let Cd := max ‖actualOriginalCutoffRows 1‖ ‖actualOriginalCutoffRows (-1)‖ + 1
  let Ca := max ‖actualOriginalBracketRows 1‖ ‖actualOriginalBracketRows (-1)‖ + 1
  have hCd : 0 ≤ Cd := by dsimp [Cd]; positivity
  have hCa : 0 ≤ Ca := by dsimp [Ca]; positivity
  refine ⟨Cd * M, C1, Ca, mul_nonneg hCd hM, le_of_lt hC1, hCa, ?_⟩
  intro q u0 va u1
  have hCutNorm : ‖actualOriginalCutoffRows (preferredOrientationSign G q)‖ ≤ Cd := by
    unfold preferredOrientationSign
    split_ifs
    · exact (le_max_left _ _).trans (le_add_of_nonneg_right zero_le_one)
    · exact (le_max_right _ _).trans (le_add_of_nonneg_right zero_le_one)
  have hBracketNorm : ‖actualOriginalBracketRows (preferredOrientationSign G q)‖ ≤ Ca := by
    unfold preferredOrientationSign
    split_ifs
    · exact (le_max_left _ _).trans (le_add_of_nonneg_right zero_le_one)
    · exact (le_max_right _ _).trans (le_add_of_nonneg_right zero_le_one)
  have hCut : ‖actualOriginalCutoffRows (preferredOrientationSign G q)
      (fun i => d q (CovariantSobolev.metricFrame S.metricData.metric q i)) u0‖ ≤
      (Cd * M) * ‖u0‖ :=
    ((actualOriginalCutoffRows (preferredOrientationSign G q)).le_opNorm₂ _ _).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul hCutNorm (hD q) (norm_nonneg _) hCd)
        (norm_nonneg _))
  have hBracket : ‖actualOriginalBracketRows (preferredOrientationSign G q) va u0‖ ≤
      (Ca * ‖va‖) * ‖u0‖ :=
    ((actualOriginalBracketRows (preferredOrientationSign G q)).le_opNorm₂ _ _).trans
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hBracketNorm (norm_nonneg _)) (norm_nonneg _))
  calc
    _ ≤ (‖nativeFirstRows (preferredOrientationSign G q) u1‖ +
          ‖actualOriginalCutoffRows (preferredOrientationSign G q)
            (fun i => d q (CovariantSobolev.metricFrame S.metricData.metric q i)) u0‖) +
          ‖actualOriginalBracketRows (preferredOrientationSign G q) va u0‖ :=
      (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ (C1 * ‖u1‖ + (Cd * M) * ‖u0‖) + (Ca * ‖va‖) * ‖u0‖ :=
      add_le_add (add_le_add (hFirst q u1) hCut) hBracket
    _ = _ := by ring

end KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002LowOperatorBounds

end LowFragment12

section LowFragment13

open private source_four_bound nativeTargetEquiv from
  KnotHolonomy.ProofExecution20261113.OriginalASDFrozenConnectionHasTheSameCompactNativeGraphDifference

open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient KnotHolonomy.ProofExecution20261113 KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm KnotHolonomy.Dots.Development.SingularAnalysis
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal NNReal Pointwise Matrix.Norms.Elementwise InnerProductSpace
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 300000
set_option maxHeartbeats 3000000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002NativeSpanBound
universe u

/-- The literal B1053 span estimate on the original source and target spaces.
The three-term row estimate is an explicit premise supplied by the actual
principal, weight, and bracket row identities. -/
theorem the_same_original_three_term_rows_bound_the_entire_actual_core_span
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) :
    let G := S.completion;
    let P := ASDGeometry.Complement G;
    letI := G.ambientCharts;
    letI := G.ambientManifold;
    letI := S.adjoint.fiberBundle;
    letI := S.adjoint.vectorBundle;
    letI := S.adjoint.smoothBundle;
    letI : MeasurableSpace P := borel P;
    let E := S.bundle;
    let J := S.adjoint;
    let g := S.metricData.metric;
    let D := S.nativeAdjoint;
    let ad := ASDAdjoint.AdjointModel;
    let φ := S.weight;
    let μ := S.measure;
    let XT := ASDLinearization.SourceSpace μ 1;
    let YT := ASDLinearization.TargetSpace μ 1;
    let R := fun (y : YT) (q : P) => WithLp.toLp 2
      (y.ofLp.1.ofLp (0 : Fin 1) q, y.ofLp.2.ofLp (0 : Fin 1) q);
    S.GeometryConditions →
    ∀ (SX : Submodule ℝ XT),
      (SX : Set XT) = ASDLinearization.SourceSet E J S.atlas g μ S.reference D 1 →
    ∀ (a : ASDAdjoint.CovariantTensor E 1),
      MemLp (fun q : P => CFCMetricReadout.originalTensorReadout ad g q
        ASDDomains.coefficientBasis (a q)) 4 μ →
    ∀ (C0 C1 C2 : ℝ), 0 ≤ C0 → 0 ≤ C1 → 0 ≤ C2 →
      let Gin := ASDLinearization.CoreGraph E J S.atlas g μ S.reference D 1 φ a;
      (∀ w ∈ Submodule.span ℝ Gin, ∀ᵐ q ∂μ,
        ‖R w.2 q‖ ≤ C0 * ‖w.1 (0 : Fin 2) q‖ + C1 * ‖w.1 (1 : Fin 2) q‖ +
          C2 * ‖CFCMetricReadout.originalTensorReadout ad g q
            ASDDomains.coefficientBasis (a q)‖ * ‖w.1 (0 : Fin 2) q‖) →
      ∃ Cb : ℝ, 0 ≤ Cb ∧ ∀ w ∈ Submodule.span ℝ Gin, ‖w.2‖ ≤ Cb * ‖w.1‖ := by
  classical
  intro G P
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : MeasurableSpace P := borel P
  intro E J g D ad φ μ XT YT R hGeom SX hSX a hA C0 C1 C2 hC0 hC1 hC2 Gin hRows
  let Z0 := CovariantSobolev.JetValue (n := 4) (r := ASDDomains.coefficientDimension) 1 0
  let Z1 := CovariantSobolev.JetValue (n := 4) (r := ASDDomains.coefficientDimension) 1 1
  let J0 : SX →L[ℝ] Lp Z0 2 μ :=
    (PiLp.proj (p := 2) (𝕜 := ℝ)
      (β := fun j : Fin 2 => Lp (CovariantSobolev.JetValue (n := 4)
        (r := ASDDomains.coefficientDimension) 1 j.val) 2 μ)
      (0 : Fin 2)).comp SX.subtypeL
  let J1 : SX →L[ℝ] Lp Z1 2 μ :=
    (PiLp.proj (p := 2) (𝕜 := ℝ)
      (β := fun j : Fin 2 => Lp (CovariantSobolev.JetValue (n := 4)
        (r := ASDDomains.coefficientDimension) 1 j.val) 2 μ)
      (1 : Fin 2)).comp SX.subtypeL
  obtain ⟨J4, hJ4⟩ := source_four_bound S hGeom SX hSX
  let c : P → ℝ := fun q => C2 * ‖CFCMetricReadout.originalTensorReadout ad g q
    ASDDomains.coefficientBasis (a q)‖
  have hc : MemLp c 4 μ := hA.norm.const_mul C2
  obtain ⟨Cb, hCb, hBound⟩ :=
    OriginalASDRegularSourcePRO002L4FirstJetBound.paired_rows_have_a_uniform_bound_from_the_same_L4_and_first_jet_reads
      (V0 := CovariantSobolev.JetValue (n := 4)
        (r := ASDDomains.coefficientDimension) 0 0)
      (V2 := CovariantSobolev.JetValue (n := 4)
        (r := ASDDomains.coefficientDimension) 2 0)
      μ J4 J0 J1 c hc C0 C1 hC0 hC1
  let M : Submodule ℝ (XT × YT) := SX.comap (LinearMap.fst ℝ XT YT)
  have hGin : Gin ⊆ M := by
    intro w hw
    obtain ⟨b, u0, u2, r0, r2, F, hIn, _⟩ := hw
    change w.1 ∈ (SX : Set XT)
    rw [hSX, hIn]
    exact subset_closure (Set.mem_range_self b)
  have hSpan : Submodule.span ℝ Gin ≤ M := Submodule.span_le.mpr hGin
  refine ⟨Cb, hCb, ?_⟩
  intro w hw
  let x : SX := ⟨w.1, hSpan hw⟩
  let I := nativeTargetEquiv μ
  let y := I w.2
  have hPair : ∀ᵐ q ∂μ, ‖WithLp.toLp 2 (y.ofLp.1 q, y.ofLp.2 q)‖ ≤
      C0 * ‖J0 x q‖ + C1 * ‖J1 x q‖ + |c q| * ‖J4 x q‖ := by
    filter_upwards [hRows w hw, hJ4 x] with q hq h4
    rw [h4, abs_of_nonneg (show 0 ≤ c q from mul_nonneg hC2 (norm_nonneg _))]
    exact hq
  have hNorm : ‖y‖ ≤ Cb * ‖x‖ := hBound x y.ofLp.1 y.ofLp.2 hPair
  change ‖y‖ ≤ Cb * ‖w.1‖ at hNorm
  have hI : ‖y‖ = ‖w.2‖ := I.norm_map w.2
  simpa only [hI] using hNorm

end KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002NativeSpanBound

end LowFragment13

section LowFragment14

open Set Filter Function MeasureTheory Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002RealizationDifferentialRows
open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002RealizationRegularCoefficientBound
open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002RealizationConnectionCore
open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002RealizationConnectionSpan
open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002LowOperatorBounds
open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002NativeSpanBound
open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherOrientationMeasurability
open scoped Topology ContDiff Manifold BigOperators ENNReal InnerProductSpace
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4500000
set_option maxRecDepth 8192

namespace KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002LowRealizations

universe u v

/-- The same regular SOURCE and prescribed physical target readout supply the
actual low native closed linearization for every same physical L4 connection.
The B1486 and B1053 parents are used on the unchanged Raw data, and the dense
core is exactly the projection of its unchanged CoreGraph through IX and IY.
The native L4 premise is supplied by the original higher connection in the final
contract, and by its same bounded frozen scalar product for P0. -/
theorem regular_source_constructs_the_same_low_realization_and_exact_dense_core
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
    let XT := ASDLinearization.SourceSpace μ 1;
    let YT := ASDLinearization.TargetSpace μ 1;
    let Y := Lp (EuclideanSpace ℝ (Fin 12)) 2 μ;
    let CG := ASDLinearization.CoreGraph S.bundle S.adjoint S.atlas S.metricData.metric
      μ S.reference S.nativeAdjoint 1 φ;
    let R := fun (y : YT) (q : P) => WithLp.toLp 2
      ((WithLp.ofLp y).1 0 q, (WithLp.ofLp y).2 0 q);
    ∀ (isR : Bool → Prop),
      KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions S isR →
      ∀ (endRegion : Bool → Set P),
        (∀ e, IsOpen (endRegion e)) →
        (∀ e p, p ∈ endRegion e ↔
          ∃ (z : UnitS3 × Completion.PositiveTime)
            (hz : ASDGeometry.openEndMap (d := disk) e z ∉ Set.range (Completion.surfaceMap disk)),
            1 < z.2.val ∧ ASDGeometry.endPoint G e z hz = p) →
    ∀ (SX : Submodule ℝ XT) (TY : Submodule ℝ YT)
      (hSX : (SX : Set XT) = ASDLinearization.SourceSet S.bundle S.adjoint S.atlas
        S.metricData.metric μ S.reference S.nativeAdjoint 1)
      (hTY : (TY : Set YT) = ASDLinearization.TargetSet S.bundle S.adjoint S.atlas
        S.metricData.metric μ S.reference S.nativeAdjoint 1)
      (X : Type v) [NormedAddCommGroup X] [NormedSpace ℝ X]
      (IX : X ≃L[ℝ] SX) (IY : Y ≃L[ℝ] TY)
      (targetFrame : P → EuclideanSpace ℝ (Fin 12) →ₗᵢ[ℝ] NativePointRows),
      (∀ f : Y, R (IY f) =ᵐ[μ] fun q => targetFrame q (f q)) →
      ∀ (a : ASDAdjoint.CovariantTensor S.bundle 1),
        MemLp (fun q => CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel
          S.metricData.metric q ASDDomains.coefficientBasis (a q)) 4 μ →
      ∃ A : X →L[ℝ] Y,
        ASDLinearization.Realizes S.bundle S.adjoint S.atlas S.metricData.metric
          μ S.reference S.nativeAdjoint 1 φ a SX TY
          (IY.toContinuousLinearMap.comp (A.comp IX.symm.toContinuousLinearMap)) ∧
        Dense {x : X | ∃ y : Y, ((IX x : XT), (IY y : YT)) ∈ CG a} := by
  intro G P
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : MeasurableSpace P := borel P
  intro φ μ XT YT Y CG R isR hRegular endRegion hOpen hRegion
    SX TY hSX hTY X _ _ IX IY targetFrame hRead a hA
  let d : ∀ q : P, TangentSpace (𝓡 4) q →L[ℝ] ℝ :=
    fun q => (φ q)⁻¹ • mfderiv (𝓡 4) 𝓘(ℝ,ℝ) φ q
  obtain ⟨M, hM, hD⟩ := regular_source_bounds_the_same_native_logarithmic_derivative
    S hGeom isR hRegular endRegion hOpen hRegion
  have hD' (q : P) :
      ‖fun i : Fin 4 => d q (CovariantSobolev.metricFrame S.metricData.metric q i)‖ ≤ M := by
    simpa only [d, ContinuousLinearMap.smul_apply, smul_eq_mul] using hD q
  obtain ⟨C0, C1, C2, hC0, hC1, hC2, hPoint⟩ :=
    actual_original_three_term_rows_have_the_same_pointwise_majorant S d M (le_of_lt hM) hD'
  have hFormula := same_original_connection_two_jet_formula_holds_on_its_graph_span
    S hGeom isR hRegular endRegion hOpen hRegion TY hTY IY targetFrame hRead a
  have hRowsBound : ∀ w ∈ Submodule.span ℝ (CG a), ∀ᵐ q ∂μ,
      ‖R w.2 q‖ ≤ C0 * ‖w.1 (0 : Fin 2) q‖ + C1 * ‖w.1 (1 : Fin 2) q‖ +
        C2 * ‖CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel
          S.metricData.metric q ASDDomains.coefficientBasis (a q)‖ * ‖w.1 (0 : Fin 2) q‖ := by
    intro w hw
    filter_upwards [hFormula w hw] with q hq
    exact (congrArg norm hq).trans_le (hPoint q _ _ _)
  obtain ⟨Cb, hCb, hBound⟩ :=
    the_same_original_three_term_rows_bound_the_entire_actual_core_span
      S hGeom SX hSX a hA C0 C1 C2 hC0 hC1 hC2 hRowsBound
  have hSign := same_original_IY_forces_original_orientation_sign_aestronglyMeasurable
    S hGeom TY hTY IY targetFrame hRead
  have hRows := regular_source_and_same_physical_L4_connection_supply_actual_core_rows
    S hGeom isR hRegular endRegion hOpen hRegion SX TY hSX hTY
      IY targetFrame hRead hSign a hA
  obtain ⟨_hDomain, L, hL, _hUnique⟩ :=
    OriginalASDCoreEstimatesConstructTheActualClosedLinearization.the_same_actual_native_core_rows_and_finite_estimate_construct_the_unique_closed_operator
      S 1 le_rfl a SX TY hSX hTY hRows Cb hCb hBound
  let A : X →L[ℝ] Y := IY.symm.toContinuousLinearMap.comp
    (L.comp IX.toContinuousLinearMap)
  have hTransport : IY.toContinuousLinearMap.comp
      (A.comp IX.symm.toContinuousLinearMap) = L := by
    apply ContinuousLinearMap.ext
    intro z
    change IY (IY.symm (L (IX (IX.symm z)))) = L z
    rw [IX.apply_symm_apply, IY.apply_symm_apply]
  refine ⟨A, ?_, ?_⟩
  · rw [hTransport]
    exact hL.2
  · have hGraph : Set.range (fun z : SX => ((z : XT), (L z : YT))) = closure (CG a) :=
      hL.2.2.2.2.2
    let Dcore : Set SX := {z : SX | ∃ w : TY, ((z : XT), (w : YT)) ∈ CG a}
    have hGin (w : XT × YT) (hw : w ∈ CG a) : w.1 ∈ SX ∧ w.2 ∈ TY := by
      have hm : w ∈ Set.range (fun z : SX => ((z : XT), (L z : YT))) := by
        rw [hGraph]
        exact subset_closure hw
      obtain ⟨z, rfl⟩ := hm
      exact ⟨z.property, (L z).property⟩
    have hImage : (Subtype.val : SX → XT) '' Dcore = Prod.fst '' CG a := by
      ext e
      constructor
      · rintro ⟨z, ⟨w, hw⟩, rfl⟩
        exact ⟨((z : XT), (w : YT)), hw, rfl⟩
      · rintro ⟨w, hw, rfl⟩
        exact ⟨⟨w.1, (hGin w hw).1⟩, ⟨⟨w.2, (hGin w hw).2⟩, hw⟩, rfl⟩
    have hDense : Dense Dcore := by
      intro z
      apply closure_subtype.mpr
      rw [hImage]
      have hz : ((z : XT), (L z : YT)) ∈ closure (CG a) := by
        rw [← hGraph]
        exact Set.mem_range_self z
      exact mem_closure_image continuous_fst.continuousAt hz
    have hPre : Dense (IX ⁻¹' Dcore) := hDense.preimage IX.toHomeomorph.isOpenMap
    apply hPre.mono
    rintro x ⟨w, hw⟩
    exact ⟨IY.symm w, by simpa only [IY.apply_symm_apply] using hw⟩

end KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002LowRealizations

end LowFragment14

section LowFragment15

open Set Filter Function MeasureTheory Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002RealizationDifferentialRows
open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002RealizationConnectionCore
open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherOrientationMeasurability
open scoped Topology ContDiff Manifold BigOperators ENNReal InnerProductSpace
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4500000
set_option maxRecDepth 8192

namespace KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002LowRealizations

universe u v

/-- The actual frozen tensor has the same L4 native readout, using only the
original scalar freeze and its stated pointwise bound. -/
theorem same_bounded_freeze_preserves_original_native_L4
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) :
    let P := ASDGeometry.Complement S.completion;
    letI := S.completion.ambientCharts;
    letI := S.completion.ambientManifold;
    letI := S.adjoint.fiberBundle;
    letI := S.adjoint.vectorBundle;
    letI := S.adjoint.smoothBundle;
    letI : MeasurableSpace P := borel P;
    let val := fun (a : ASDAdjoint.CovariantTensor S.bundle 1) (q : P) =>
      CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel
        S.metricData.metric q ASDDomains.coefficientBasis (a q);
    ∀ (a : ASDAdjoint.CovariantTensor S.bundle 1), MemLp (val a) 4 S.measure →
      ∀ (freeze : P → ℝ), ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ freeze →
        (∀ q, 0 ≤ freeze q ∧ freeze q ≤ 1) →
        MemLp (val (fun q => freeze q • a q)) 4 S.measure := by
  intro P
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : MeasurableSpace P := borel P
  letI : BorelSpace P := ⟨rfl⟩
  intro val a ha freeze hfreeze hBound
  have hEq : val (fun q => freeze q • a q) = fun q => freeze q • val a q := by
    funext q
    change CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel
      S.metricData.metric q ASDDomains.coefficientBasis (freeze q • a q) = _
    simp only [map_smul]
    rfl
  rw [hEq]
  apply ha.mono (hfreeze.continuous.aestronglyMeasurable.smul ha.aestronglyMeasurable)
  apply Eventually.of_forall
  intro q
  change ‖freeze q • val a q‖ ≤ ‖val a q‖
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hBound q).1]
  exact mul_le_of_le_one_left (norm_nonneg _) (hBound q).2

/-- On the same original higher physical connection, the V003 regular SOURCE
constructs both the actual frozen P0 and unfrozen Pa, with the exact frozen
CoreGraph as a dense core. The actual output pair for each unchanged InputCore
is retained for the original Dfreeze compactness proof. -/
theorem regular_source_constructs_original_frozen_and_unfrozen_low_operators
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
    let E := S.bundle;
    let J := S.adjoint;
    let g := S.metricData.metric;
    let D := S.nativeAdjoint;
    let φ := S.weight;
    let μ := S.measure;
    let XT := ASDLinearization.SourceSpace μ 1;
    let YT := ASDLinearization.TargetSpace μ 1;
    let Y := Lp (EuclideanSpace ℝ (Fin 12)) 2 μ;
    let Core := ASDLinearization.InputCore E J S.atlas g μ S.reference D 1;
    let jet := ASDDomains.jetMap E J S.atlas g μ S.reference.val.val D 1 1;
    let CG := ASDLinearization.CoreGraph E J S.atlas g μ S.reference D 1 φ;
    let R := fun (y : YT) (q : P) => WithLp.toLp 2
      ((WithLp.ofLp y).1 0 q, (WithLp.ofLp y).2 0 q);
    ∀ (isR : Bool → Prop),
      KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions S isR →
      ∀ (endRegion : Bool → Set P),
        (∀ e, IsOpen (endRegion e)) →
        (∀ e p, p ∈ endRegion e ↔
          ∃ (z : UnitS3 × Completion.PositiveTime)
            (hz : ASDGeometry.openEndMap (d := disk) e z ∉ Set.range (Completion.surfaceMap disk)),
            1 < z.2.val ∧ ASDGeometry.endPoint G e z hz = p) →
    ∀ (SX : Submodule ℝ XT) (TY : Submodule ℝ YT)
      (hSX : (SX : Set XT) = ASDLinearization.SourceSet E J S.atlas g μ S.reference D 1)
      (hTY : (TY : Set YT) = ASDLinearization.TargetSet E J S.atlas g μ S.reference D 1)
      (X : Type v) [NormedAddCommGroup X] [NormedSpace ℝ X]
      (IX : X ≃L[ℝ] SX) (IY : Y ≃L[ℝ] TY)
      (targetFrame : P → EuclideanSpace ℝ (Fin 12) →ₗᵢ[ℝ] NativePointRows),
      (∀ f : Y, R (IY f) =ᵐ[μ] fun q => targetFrame q (f q)) →
      ∀ (a : ASDAdjoint.CovariantTensor E 1)
        (aHigher : ASDDomains.Sobolev E J S.atlas g μ S.reference.val.val D 1 S.order),
        ASDDomains.PhysicalRealization E J S.atlas g μ S.reference.val.val D
          1 S.order φ aHigher a →
        ∀ (freeze : P → ℝ), ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ freeze →
          (∀ q, 0 ≤ freeze q ∧ freeze q ≤ 1) →
          let a₀ : ASDAdjoint.CovariantTensor E 1 := fun q => freeze q • a q;
          ∃ P₀ Pa : X →L[ℝ] Y,
            ASDLinearization.Realizes E J S.atlas g μ S.reference D 1 φ a₀ SX TY
              (IY.toContinuousLinearMap.comp (P₀.comp IX.symm.toContinuousLinearMap)) ∧
            ASDLinearization.Realizes E J S.atlas g μ S.reference D 1 φ a SX TY
              (IY.toContinuousLinearMap.comp (Pa.comp IX.symm.toContinuousLinearMap)) ∧
            Dense {x : X | ∃ y : Y, ((IX x : XT), (IY y : YT)) ∈ CG a₀} ∧
            ∀ b : Core, ∃ ya y₀ : YT, (jet b,ya) ∈ CG a ∧ (jet b,y₀) ∈ CG a₀ := by
  intro G P
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : MeasurableSpace P := borel P
  intro E J g D φ μ XT YT Y Core jet CG R isR hRegular endRegion hOpen hRegion
    SX TY hSX hTY X _ _ IX IY targetFrame hRead a aHigher ha freeze hfreeze hFreeze a₀
  obtain ⟨hEnd, _hpos, _hφ, _hiφ, _hAll⟩ :=
    OriginalASDRegularSourcePRO002Realizations.regular_source_has_the_actual_all_order_weight_and_reciprocal_bounds
      S hGeom isR hRegular endRegion hOpen hRegion
  have hOrd : 1 ≤ S.order := by
    have h := hGeom.order_admissible
    omega
  obtain ⟨_C, _hC, hL4⟩ :=
    OriginalASDLinearizationToNativeFredholmPRO002OriginalWeightL4.same_original_weighted_physical_tensor_has_global_L4_for_its_actual_end_predicate
      S hGeom isR hEnd 1
  have hA := (hL4 S.order hOrd aHigher a ha).2
  have hA₀ := same_bounded_freeze_preserves_original_native_L4 S a hA freeze hfreeze hFreeze
  obtain ⟨P₀, hP₀, hDense⟩ := regular_source_constructs_the_same_low_realization_and_exact_dense_core
    S hGeom isR hRegular endRegion hOpen hRegion SX TY hSX hTY X IX IY targetFrame hRead a₀ hA₀
  obtain ⟨Pa, hPa, _hDenseA⟩ := regular_source_constructs_the_same_low_realization_and_exact_dense_core
    S hGeom isR hRegular endRegion hOpen hRegion SX TY hSX hTY X IX IY targetFrame hRead a hA
  refine ⟨P₀, Pa, hP₀, hPa, hDense, ?_⟩
  have hSign := same_original_IY_forces_original_orientation_sign_aestronglyMeasurable
    S hGeom TY hTY IY targetFrame hRead
  intro b
  obtain ⟨ya, hya⟩ := regular_source_and_same_physical_L4_connection_supply_actual_core_rows
    S hGeom isR hRegular endRegion hOpen hRegion SX TY hSX hTY IY targetFrame hRead hSign a hA b
  obtain ⟨y₀, hy₀⟩ := regular_source_and_same_physical_L4_connection_supply_actual_core_rows
    S hGeom isR hRegular endRegion hOpen hRegion SX TY hSX hTY IY targetFrame hRead hSign a₀ hA₀ b
  exact ⟨ya, y₀, hya, hy₀⟩

end KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002LowRealizations

end LowFragment15


section LowFragment16

open Set Function MeasureTheory Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002RealizationRegularCoefficientBound
open scoped Topology ContDiff Manifold BigOperators ENNReal
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

namespace KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherWeightCoordinates

universe u

/-- The very same B1486 smooth witnesses bound every actual preferred native
scalar jet coordinate of the weight and its reciprocal. This is a norm theorem;
no coordinate measurability conclusion or extra frame premise is introduced. -/
theorem same_regular_source_bounds_every_original_normalized_scalar_jet_coordinate
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hGeom : S.GeometryConditions) :
    let G := S.completion;
    let P := ASDGeometry.Complement G;
    letI := G.ambientCharts;
    letI := G.ambientManifold;
    ∀ (isR : Bool → Prop),
      KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions S isR →
      ∀ (endRegion : Bool → Set P),
        (∀ e, IsOpen (endRegion e)) →
        (∀ e p, p ∈ endRegion e ↔
          ∃ (z : UnitS3 × Completion.PositiveTime)
            (hz : ASDGeometry.openEndMap (d := disk) e z ∉ Set.range (Completion.surfaceMap disk)),
            1 < z.2.val ∧ ASDGeometry.endPoint G e z hz = p) →
        ∃ (hφ : ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ S.weight)
          (hiφ : ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ (fun q => (S.weight q)⁻¹)),
          let Jφ := OriginalASDDataToCoulombQuotient.originalRealScalarJet S.metricData.metric S.weight hφ;
          let Jiφ := OriginalASDDataToCoulombQuotient.originalRealScalarJet S.metricData.metric
            (fun q => (S.weight q)⁻¹) hiφ;
          ∀ j : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ (q : P)
            (i : Fin (CovariantSobolev.tensorRank 0 j) → Fin 4),
            ‖(S.weight q)⁻¹ * Jφ j q
              (fun k => CovariantSobolev.metricFrame S.metricData.metric q (i k))‖ ≤ C ∧
            ‖S.weight q * Jiφ j q
              (fun k => CovariantSobolev.metricFrame S.metricData.metric q (i k))‖ ≤ C := by
  intro G P
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro isR hRegular endRegion hOpen hRegion
  obtain ⟨_hEnd, _hpos, hφ, hiφ, hAll⟩ :=
    OriginalASDRegularSourcePRO002Realizations.regular_source_has_the_actual_all_order_weight_and_reciprocal_bounds
      S hGeom isR hRegular endRegion hOpen hRegion
  refine ⟨hφ, hiφ, ?_⟩
  intro Jφ Jiφ j
  obtain ⟨C, hC, hBound⟩ := hAll j
  refine ⟨C, hC, ?_⟩
  intro q i
  exact hBound q (fun k => CovariantSobolev.metricFrame S.metricData.metric q (i k))
    (fun k => le_of_eq
      (same_actual_metric_frame_has_unit_metric_length G S.metricData.metric q (i k)))

end KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherWeightCoordinates

end LowFragment16
