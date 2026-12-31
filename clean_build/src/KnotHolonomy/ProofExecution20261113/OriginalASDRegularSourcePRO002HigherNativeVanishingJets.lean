import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherNativeTarget
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherVanishingJets

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherVanishingJets
open scoped Topology ContDiff Manifold ENNReal BigOperators
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherNativeVanishingJets

universe u
variable {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
variable (S : ASDSetup.Raw.{u} disk ν omega)

/-- The unchanged original CFC readout of a physical tensor at the same point. -/
def sameNativeTensorRead {p : ℕ} (T : ASDAdjoint.CovariantTensor S.bundle p)
    (q : ASDGeometry.Complement S.completion) :
    EuclideanSpace ℝ (TensorHSReadout.Index 4 ASDDomains.coefficientDimension p) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  exact CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel
    S.metricData.metric q ASDDomains.coefficientBasis (T q)

/-- The fixed metric-volume equation transports any Euclidean almost-everywhere
statement through the same original chart on its source. It needs no regularity
of the pointwise chart selector. -/
theorem same_original_chart_pulls_back_volume_ae
    (hGeom : S.GeometryConditions) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
    ∀ (a : ASDGeometry.Complement S.completion)
      (p : EuclideanSpace ℝ (Fin 4) → Prop),
      (∀ᵐ z ∂volume, p z) →
      ∀ᵐ q ∂S.measure.restrict (extChartAt (𝓡 4) a).source,
        p (extChartAt (𝓡 4) a q) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
  letI : BorelSpace (ASDGeometry.Complement S.completion) := ⟨rfl⟩
  intro a p hp
  have hm : AEMeasurable (extChartAt (𝓡 4) a)
      (S.measure.restrict (extChartAt (𝓡 4) a).source) :=
    (continuousOn_extChartAt a).aemeasurable (isOpen_extChartAt_source a).measurableSet
  apply ae_of_ae_map hm
  rw [hGeom.volume a]
  exact hp.filter_mono (Measure.absolutelyContinuous_restrict.trans
    (MeasureTheory.withDensity_absolutelyContinuous volume _)).ae_le

/-- The unchanged native first covariant tensor has zero anchored readout when
the same anchored field and its actual derivative vanish at that point. This
uses the original arbitrary-rank coordinate operator, not a scalar surrogate. -/
theorem same_native_first_tensor_readout_zero_of_value_and_derivative_zero :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    ∀ (p : ℕ) (T : ASDAdjoint.CovariantTensor S.bundle p)
      (hT : CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T)
      (a : ASDGeometry.Complement S.completion)
      (z : EuclideanSpace ℝ (Fin 4)),
      z ∈ AdjointTensorChartReadout.chartDomain S.bundle S.adjoint a →
      let bF := stdOrthonormalBasis ℝ ASDAdjoint.AdjointModel
      let read := AdjointTensorChartReadout.localReadout S.bundle S.adjoint
        S.metricData.metric a bF
      read T z = 0 → fderiv ℝ (read T) z = 0 →
      AdjointTensorChartReadout.localReadout S.bundle S.adjoint S.metricData.metric a bF
        (AdjointFirstCovariantTensor.firstTensor S.bundle S.adjoint S.metricData.metric
          S.nativeAdjoint.val T hT) z = 0 := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  intro p T hT a z hz bF read hzero hderiv
  rw [← AdjointTensorLocalOperator.tensorOperator_eq_firstTensor_readout
    S.bundle S.adjoint S.metricData.metric S.reference.val.val S.nativeAdjoint a bF p T hT z hz]
  rw [AdjointTensorLocalOperator.tensorOperator_full_value]
  change (∑ j, WithLp.toLp 2
      ((AdjointTensorLocalOperator.principalMatrix S.completion S.metricData.metric a
        ASDDomains.coefficientDimension p j z).mulVec
          ((fderiv ℝ (read T) z) ((EuclideanSpace.basisFun (Fin 4) ℝ) j)).ofLp)) +
      WithLp.toLp 2
        ((AdjointTensorLocalOperator.zeroOrderMatrix S.bundle S.adjoint S.metricData.metric
          S.reference.val.val S.nativeAdjoint a bF p z).mulVec (read T z).ofLp) = 0
  simp [hzero, hderiv]

/-- For the same smooth coordinate field in an original anchored chart, its
actual fixed-coordinate derivatives all vanish almost everywhere on its zero
set with respect to the original physical measure. This is the measure/chart
step only; conversion to native covariant jets remains a separate obligation. -/
theorem same_original_chart_field_has_all_derivatives_zero_ae
    (hGeom : S.GeometryConditions) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
    ∀ (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]
      (a : ASDGeometry.Complement S.completion)
      (f : EuclideanSpace ℝ (Fin 4) → F),
      (∀ z ∈ (extChartAt (𝓡 4) a).target, ContDiffAt ℝ ∞ f z) →
      ∀ᵐ q ∂S.measure.restrict (extChartAt (𝓡 4) a).source,
        f (extChartAt (𝓡 4) a q) = 0 →
          ∀ i : ℕ, iteratedFDeriv ℝ i f (extChartAt (𝓡 4) a q) = 0 := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
  letI : BorelSpace (ASDGeometry.Complement S.completion) := ⟨rfl⟩
  intro F _ _ a f hf
  have hflat := same_smooth_function_has_all_derivatives_zero_ae_on_its_zero_set
    (volume : Measure (EuclideanSpace ℝ (Fin 4))) f (extChartAt (𝓡 4) a).target hf
  have hpull := same_original_chart_pulls_back_volume_ae S hGeom a _ hflat
  filter_upwards [hpull, ae_restrict_mem (isOpen_extChartAt_source a).measurableSet]
    with q hq hqs
  exact hq ((extChartAt (𝓡 4) a).map_source hqs)

/-- On the actual zero-read set of any original smooth tensor, its original
first covariant tensor also has zero read almost everywhere for S.measure.
The local charts are only anchored proof devices; the conclusion retains the
original pointwise preferred CFC readouts. -/
theorem same_native_first_tensor_vanishes_ae_on_its_same_zero_read_set
    (hGeom : S.GeometryConditions) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
    ∀ (p : ℕ) (T : ASDAdjoint.CovariantTensor S.bundle p)
      (hT : CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T),
      ∀ᵐ q ∂S.measure, sameNativeTensorRead S T q = 0 →
        sameNativeTensorRead S
          (AdjointFirstCovariantTensor.firstTensor S.bundle S.adjoint S.metricData.metric
            S.nativeAdjoint.val T hT) q = 0 := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.completion.ambientSecondCountable
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
  letI : BorelSpace (ASDGeometry.Complement S.completion) := ⟨rfl⟩
  intro p T hT
  classical
  let DT := AdjointFirstCovariantTensor.firstTensor S.bundle S.adjoint S.metricData.metric
    S.nativeAdjoint.val T hT
  let B : Set (ASDGeometry.Complement S.completion) :=
    {q | sameNativeTensorRead S T q = 0 ∧ sameNativeTensorRead S DT q ≠ 0}
  have hB : S.measure B = 0 := by
    apply measure_null_of_locally_null B
    intro a _
    let c := extChartAt (𝓡 4) a
    let tr := trivializationAt ASDAdjoint.AdjointModel (ASDAdjoint.Fiber S.bundle) a
    let V := c.source ∩ tr.baseSet
    let U := AdjointTensorChartReadout.chartDomain S.bundle S.adjoint a
    let bF := stdOrthonormalBasis ℝ ASDAdjoint.AdjointModel
    let f := AdjointTensorChartReadout.localReadout S.bundle S.adjoint
      S.metricData.metric a bF T
    have hUopen : IsOpen U := AdjointTensorLocalOperator.chartDomain_isOpen S.bundle S.adjoint a
    have hVopen : IsOpen V := (isOpen_extChartAt_source a).inter tr.open_baseSet
    have haV : a ∈ V :=
      ⟨mem_extChartAt_source a, mem_baseSet_trivializationAt ASDAdjoint.AdjointModel
        (ASDAdjoint.Fiber S.bundle) a⟩
    have hU (q : ASDGeometry.Complement S.completion) (hq : q ∈ V) : c q ∈ U := by
      change c q ∈ AdjointTensorChartReadout.chartDomain S.bundle S.adjoint a
      rw [AdjointTensorChartReadout.chartDomain_full_value]
      constructor
      · exact c.map_source hq.1
      · change c.symm (c q) ∈ tr.baseSet
        rw [c.left_inv hq.1]
        exact hq.2
    have hf : ∀ z ∈ U, ContDiffAt ℝ ∞ f z := by
      intro z hz
      exact (AdjointTensorChartReadout.localReadout_smooth S.bundle S.adjoint
        S.metricData.metric a bF T hT).contDiffAt (hUopen.mem_nhds hz)
    have hflat := same_smooth_function_has_all_derivatives_zero_ae_on_its_zero_set
      (volume : Measure (EuclideanSpace ℝ (Fin 4))) f U hf
    have hpull := same_original_chart_pulls_back_volume_ae S hGeom a _ hflat
    have hnorm {k : ℕ} (W : ASDAdjoint.CovariantTensor S.bundle k)
        (q : ASDGeometry.Complement S.completion) (hq : q ∈ V) :
        ‖AdjointTensorChartReadout.localReadout S.bundle S.adjoint
          S.metricData.metric a bF W (c q)‖ = ‖sameNativeTensorRead S W q‖ := by
      have h := AdjointTensorChartReadout.localReadout_norm_oldCFC S.bundle S.adjoint
        S.metricData.metric a bF ASDDomains.coefficientBasis W (c q) (hU q hq)
      change ‖AdjointTensorChartReadout.localReadout S.bundle S.adjoint
        S.metricData.metric a bF W (c q)‖ =
          ‖sameNativeTensorRead S W (c.symm (c q))‖ at h
      rw [c.left_inv hq.1] at h
      exact h
    have hnot : ∀ᵐ q ∂S.measure, q ∉ B ∩ V := by
      filter_upwards [ae_imp_of_ae_restrict hpull] with q hq
      intro hqB
      have hqV := hqB.2
      have hz : f (c q) = 0 := by
        apply norm_eq_zero.mp
        change ‖AdjointTensorChartReadout.localReadout S.bundle S.adjoint
          S.metricData.metric a bF T (c q)‖ = 0
        rw [hnorm T q hqV, hqB.1.1, norm_zero]
      have hd : fderiv ℝ f (c q) = 0 := by
        apply norm_eq_zero.mp
        rw [← norm_iteratedFDeriv_one f, (hq hqV.1) (hU q hqV) hz 1, norm_zero]
      have hDT := same_native_first_tensor_readout_zero_of_value_and_derivative_zero
        S p T hT a (c q) (hU q hqV) hz hd
      apply hqB.1.2
      apply norm_eq_zero.mp
      rw [← hnorm DT q hqV]
      exact norm_eq_zero.mpr hDT
    refine ⟨B ∩ V, inter_mem_nhdsWithin B (hVopen.mem_nhds haV), ?_⟩
    simpa only [not_not, Set.setOf_mem_eq] using ae_iff.mp hnot
  apply ae_iff.mpr
  simpa only [not_imp] using hB

/-- All actual smooth covariant tensors vanish on the same original zero-read
set, outside one common null set. The induction uses the unchanged native
firstTensor and smoothJetTensor successor equation. -/
theorem same_native_all_covariant_tensor_reads_vanish_ae_on_zero_read_set
    (hGeom : S.GeometryConditions) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
    ∀ (p : ℕ) (T : ASDAdjoint.CovariantTensor S.bundle p)
      (hT : CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T),
      ∀ᵐ q ∂S.measure, sameNativeTensorRead S T q = 0 → ∀ j : ℕ,
        sameNativeTensorRead S
          (AdjointHigherCovariantJets.smoothJetTensor S.bundle S.adjoint S.metricData.metric
            S.reference.val.val S.nativeAdjoint T hT j) q = 0 := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
  intro p T hT
  let U := AdjointHigherCovariantJets.smoothJetTensor S.bundle S.adjoint S.metricData.metric
    S.reference.val.val S.nativeAdjoint T hT
  have hstep (j : ℕ) : ∀ᵐ q ∂S.measure,
      sameNativeTensorRead S (U j) q = 0 → sameNativeTensorRead S (U (j + 1)) q = 0 := by
    have h := same_native_first_tensor_vanishes_ae_on_its_same_zero_read_set S hGeom
      (CovariantSobolev.tensorRank p j) (U j)
      (AdjointHigherCovariantJets.smoothJetTensor_smooth S.bundle S.adjoint
        S.metricData.metric S.reference.val.val S.nativeAdjoint T hT j)
    simpa only [U, AdjointHigherCovariantJets.smoothJetTensor_succ] using h
  have hall : ∀ᵐ q ∂S.measure, ∀ j : ℕ,
      sameNativeTensorRead S (U j) q = 0 → sameNativeTensorRead S (U (j + 1)) q = 0 :=
    ae_all_iff.2 hstep
  filter_upwards [hall] with q hq
  intro hz j
  induction j with
  | zero => simpa only [U, AdjointHigherCovariantJets.smoothJetTensor_zero] using hz
  | succ j hj => exact hq j hj

/-- The literal weightedJet is the original read of the actual smooth
covariant tensor multiplied by the same supplied weight. -/
theorem same_original_weighted_jet_is_its_same_native_tensor_read :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    ∀ (p : ℕ) (T : ASDAdjoint.CovariantTensor S.bundle p)
      (hT : CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T)
      (φ : ASDGeometry.Complement S.completion → ℝ) (j : ℕ)
      (q : ASDGeometry.Complement S.completion),
      CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric
        S.nativeAdjoint.val ASDDomains.coefficientBasis φ T j q =
      φ q • sameNativeTensorRead S
        (AdjointHigherCovariantJets.smoothJetTensor S.bundle S.adjoint S.metricData.metric
          S.reference.val.val S.nativeAdjoint T hT j) q := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  intro p T hT φ j q
  apply LiteralJetReadout.weightedJet_eq_smul_originalTensorReadout
    ASDAdjoint.AdjointModel S.metricData.metric S.nativeAdjoint.val
    ASDDomains.coefficientBasis φ T j q
  exact (AdjointHigherCovariantJets.smoothJetTensor_full_value S.bundle S.adjoint
    S.metricData.metric S.reference.val.val S.nativeAdjoint T hT j q).symm

/-- On the same original unweighted zero-jet zero set, all of the original
weighted jets vanish almost everywhere, for any supplied scalar weight. -/
theorem same_original_weighted_jets_vanish_ae_on_original_zero_jet_set
    (hGeom : S.GeometryConditions) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
    ∀ (p : ℕ) (T : ASDAdjoint.CovariantTensor S.bundle p)
      (hT : CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T)
      (φ : ASDGeometry.Complement S.completion → ℝ),
      ∀ᵐ q ∂S.measure,
        CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric
          S.nativeAdjoint.val ASDDomains.coefficientBasis (fun _ => 1) T 0 q = 0 →
        ∀ j : ℕ, CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric
          S.nativeAdjoint.val ASDDomains.coefficientBasis φ T j q = 0 := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
  intro p T hT φ
  filter_upwards [same_native_all_covariant_tensor_reads_vanish_ae_on_zero_read_set S hGeom p T hT]
    with q hq
  intro hz j
  have hz' : sameNativeTensorRead S T q = 0 := by
    simpa only [same_original_weighted_jet_is_its_same_native_tensor_read S p T hT,
      AdjointHigherCovariantJets.smoothJetTensor_zero, one_smul] using hz
  rw [same_original_weighted_jet_is_its_same_native_tensor_read S p T hT, hq hz' j, smul_zero]

/-- The actual original OrbifoldCore L2 rows obey the same zero-set support
condition in every admitted slot. This is a supplier for products on existing
native cores, not admission of an arbitrary physical tensor. -/
theorem same_actual_orbifold_core_slots_vanish_ae_where_the_zero_slot_vanishes
    (hGeom : S.GeometryConditions) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
    ∀ (p k : ℕ)
      (b : ASDDomains.OrbifoldCore S.bundle S.adjoint S.atlas S.metricData.metric S.measure
        S.reference.val.val S.nativeAdjoint p k),
      let x := ASDDomains.jetMap S.bundle S.adjoint S.atlas S.metricData.metric S.measure
        S.reference.val.val S.nativeAdjoint p k b
      ∀ᵐ q ∂S.measure, x 0 q = 0 → ∀ j : Fin (k + 1), x j q = 0 := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
  intro p k b x
  have hrep (j : Fin (k + 1)) :
      (fun q => x j q) =ᵐ[S.measure]
        CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric
          S.nativeAdjoint.val ASDDomains.coefficientBasis (fun _ => 1) b.val.val j :=
    (b.val.property.2 j).coeFn_toLp
  have hall : ∀ᵐ q ∂S.measure, ∀ j : Fin (k + 1), x j q =
      CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric
        S.nativeAdjoint.val ASDDomains.coefficientBasis (fun _ => 1) b.val.val j q :=
    ae_all_iff.2 hrep
  have hzero := same_original_weighted_jets_vanish_ae_on_original_zero_jet_set
    S hGeom p b.val.val b.val.property.1 (fun _ => 1)
  filter_upwards [hall, hzero] with q hq hqzero
  intro hz j
  rw [hq j]
  apply hqzero
  exact (hq 0).symm.trans hz

end KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherNativeVanishingJets
