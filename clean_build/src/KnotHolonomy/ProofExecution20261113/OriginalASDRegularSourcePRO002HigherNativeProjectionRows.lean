import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherNativeOperators
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002LowRealizations
import KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholmNativeHigherLocalRellich

noncomputable section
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
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 300000

/- Exact zero-slot identification for the native completed projector.
Source-only until separately checked. -/
namespace KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherNativeHodgeCompletion

open OriginalASDRegularSourcePRO002HigherNativeSlotReindex
open OriginalASDRegularSourcePRO002HigherHodgeAlgebra
open OriginalASDRegularSourcePRO002RealizationDifferentialRows
open OriginalASDDataToCoulombQuotient
open private wedgeCoeff unitVec from
  KnotHolonomy.ProofExecution20261113.OriginalASDFrozenConnectionHasTheSameCompactNativeGraphDifference

/-- The completed projector's zero slot is exactly the already verified
original physical trace and self-dual exterior row, including its sign. -/
theorem same_native_completed_zero_row_is_the_original_first_row
    (s : ℝ) (u : NativeCoordinate 2) :
    WithLp.toLp 2 (sameNativePhysicalTrace 0 u,
      sameNativeSelfdualAlternatingRows 0 s u) = nativeFirstRows s u := by
  have hPair (i j : Fin 4) : (fun t =>
      Fin.append (Fin.elim0 : Fin 0 → Fin 4) ![i,j]
        (Fin.cast (same_native_tensor_rank 2 0) t)) = ![i,j] := by
    funext t
    fin_cases t <;> rfl
  apply (WithLp.equiv 2 _).injective
  apply Prod.ext
  · apply PiLp.ext
    intro idx
    let pr : EuclideanSpace ℝ (Fin ASDDomains.coefficientDimension) →L[ℝ] ℝ :=
      PiLp.proj 2 (fun _ : Fin ASDDomains.coefficientDimension => ℝ) idx.2
    have hSum : (∑ i : Fin 4, nativeTensorEntry u i i) idx.2 =
        ∑ i : Fin 4, nativeTensorEntry u i i idx.2 := by
      change pr (∑ i : Fin 4, nativeTensorEntry u i i) =
        ∑ i : Fin 4, pr (nativeTensorEntry u i i)
      exact map_sum pr (fun i : Fin 4 => nativeTensorEntry u i i) Finset.univ
    change sameNativePhysicalTrace 0 u idx =
      (∑ i : Fin 4, nativeTensorEntry u i i) idx.2
    have hTrace := sameNativePhysicalTrace_value 0 u Fin.elim0 idx.2
    have hScalarIndex : (fun t => (Fin.elim0 : Fin 0 → Fin 4)
        (Fin.cast (Nat.add_zero 0) (Fin.cast (same_native_tensor_rank 0 0) t))) =
        idx.1 := by
      funext t
      exact Fin.elim0 (Fin.cast (rfl : CovariantSobolev.tensorRank 0 0 = 0) t)
    rw [hScalarIndex] at hTrace
    rw [hSum,hTrace]
    apply Finset.sum_congr rfl
    intro i _
    rw [hPair]
    rfl
  · apply PiLp.ext
    intro idx
    let a : Fin 2 → Fin 4 := idx.1
    let f : Fin 4 → Fin 4 → ℝ := fun i j => u (![i,j],idx.2)
    let pr : EuclideanSpace ℝ (Fin ASDDomains.coefficientDimension) →L[ℝ] ℝ :=
      PiLp.proj 2 (fun _ : Fin ASDDomains.coefficientDimension => ℝ) idx.2
    have hIndex : (fun t => Fin.append (Fin.elim0 : Fin 0 → Fin 4)
        ![a 0,a 1] (Fin.cast (same_native_tensor_rank 2 0) t)) = idx.1 := by
      rw [hPair]
      funext t
      fin_cases t <;> rfl
    have h := sameNativeSelfdualAlternatingRows_value 0 s u Fin.elim0
      idx.2 (a 0) (a 1)
    rw [hIndex] at h
    have h' : sameNativeSelfdualAlternatingRows 0 s u idx =
        (1 / 2 : ℝ) * (antisymmetricRow f (a 0) (a 1) +
          s * hodgeRow (antisymmetricRow f) (a 0) (a 1)) := by
      have hf : (fun i j : Fin 4 => u
          ((fun t => Fin.append (Fin.elim0 : Fin 0 → Fin 4) ![i,j]
            (Fin.cast (same_native_tensor_rank 2 0) t)),idx.2)) = f := by
        funext i j
        rw [hPair]
      rw [hf] at h
      exact h
    let rows : Fin 6 → EuclideanSpace ℝ (Fin ASDDomains.coefficientDimension) := fun k =>
      wedgeCoeff (unitVec (a 0)) (unitVec (a 1)) k • nativeTensorExterior u
        (ASDGeometry.pairFirst (ASDGeometry.complementaryPair k))
        (ASDGeometry.pairSecond (ASDGeometry.complementaryPair k))
    have hSum : (∑ k : Fin 6, rows k) idx.2 = ∑ k : Fin 6, rows k idx.2 := by
      change pr (∑ k : Fin 6, rows k) = ∑ k : Fin 6, pr (rows k)
      exact map_sum pr rows Finset.univ
    have hExt (i j : Fin 4) : nativeTensorExterior u i j idx.2 = antisymmetricRow f i j := rfl
    change sameNativeSelfdualAlternatingRows 0 s u idx =
      (1 / 2 : ℝ) * (nativeTensorExterior u (a 0) (a 1) idx.2 +
        s * (∑ k : Fin 6, rows k) idx.2)
    rw [h',hSum,hExt]
    simp only [rows, PiLp.smul_apply, smul_eq_mul, hExt, hodgeRow]

end KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherNativeHodgeCompletion

/- Exact zero-row read of the native higher projector. Source-only. -/
namespace KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherNativeProjectionReads

open OriginalASDRegularSourcePRO002HigherNativeSlotReindex
open OriginalASDRegularSourcePRO002HigherNativeHodgeCompletion
open OriginalASDRegularSourcePRO002RealizationDifferentialRows

universe u

theorem same_original_zero_jet_is_its_actual_CFC_readout
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) :
    letI := S.completion.ambientCharts;
    letI := S.completion.ambientManifold;
    letI := S.adjoint.fiberBundle;
    letI := S.adjoint.vectorBundle;
    letI := S.adjoint.smoothBundle;
    ∀ (p : ℕ) (T : ASDAdjoint.CovariantTensor S.bundle p)
      (q : ASDGeometry.Complement S.completion),
      CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric
          S.nativeAdjoint.val ASDDomains.coefficientBasis (fun _ => 1) T 0 q =
        CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel
          S.metricData.metric q ASDDomains.coefficientBasis (T q) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  intro p T q
  ext i
  simp [CovariantSobolev.weightedJet,CovariantSobolev.jetAt,
    CovariantSobolev.iteratedCovariantJet,CovariantSobolev.tensorRank,
    CFCMetricReadout.originalTensorReadout]

/-- The exact native all-slot projector reads at order zero as the same
physical trace/self-dual map used by the original low operator. -/
theorem same_native_jet_projector_has_the_original_zero_row
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) :
    letI := S.completion.ambientCharts;
    letI := S.completion.ambientManifold;
    letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _;
    ∀ (m : ℕ) (s : ASDGeometry.Complement S.completion → ℝ)
      (L : ASDDomains.JetSpace S.measure 2 (m-1) →L[ℝ]
        ASDLinearization.TargetSpace S.measure m),
      (∀ (x : ASDDomains.JetSpace S.measure 2 (m-1)) (j : Fin ((m-1)+1)),
        (fun q => (WithLp.ofLp (L x)).1 j q) =ᵐ[S.measure]
          (fun q => sameNativePhysicalTrace j.val (x j q)) ∧
        (fun q => (WithLp.ofLp (L x)).2 j q) =ᵐ[S.measure]
          (fun q => sameNativeSelfdualAlternatingRows j.val (s q) (x j q))) →
      ∀ x : ASDDomains.JetSpace S.measure 2 (m-1),
        (fun q => WithLp.toLp 2 ((WithLp.ofLp (L x)).1 0 q,
          (WithLp.ofLp (L x)).2 0 q)) =ᵐ[S.measure]
            fun q => nativeFirstRows (s q) (x 0 q) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
  intro m s L hL x
  filter_upwards [(hL x 0).1,(hL x 0).2] with q h0 h2
  rw [h0,h2]
  exact same_native_completed_zero_row_is_the_original_first_row (s q) (x 0 q)

end KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherNativeProjectionReads

/- The exact original higher bracket and its original low physical rows.
Source-only until its immutable candidate is checked. -/
open private preferredOrientationSign modelRows bracketTensor oneSlot oneSlot_read from
  KnotHolonomy.ProofExecution20261113.OriginalASDFrozenConnectionHasTheSameCompactNativeGraphDifference

namespace KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherOriginalBracketRows

open OriginalASDDataToCoulombQuotient
open OriginalASDRegularSourcePRO002RealizationDifferentialRows
open OriginalASDRegularSourcePRO002RealizationConnectionRows

universe u

/-- The exact block returned by the original all-rank bracket parent has the
same physical native trace and self-dual rows used by the original connection. -/
theorem same_original_bracket_block_has_the_same_actual_native_point_rows
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) :
    let G := S.completion;
    let P := ASDGeometry.Complement G;
    letI := G.ambientCharts;
    letI := G.ambientManifold;
    letI := S.adjoint.fiberBundle;
    letI := S.adjoint.vectorBundle;
    letI := S.adjoint.smoothBundle;
    ∀ (block : ASDAdjoint.CovariantTensor S.bundle 1 →
        ASDAdjoint.CovariantTensor S.bundle 1 → ASDAdjoint.CovariantTensor S.bundle 2),
      (∀ (a b : ASDAdjoint.CovariantTensor S.bundle 1) (q : P)
          (v w : Fin 1 → TangentSpace (𝓡 4) q),
        block a b q (Fin.append v w) =
          originalAdjointCommutator (S.bundle.Fiber q) (a q v) (b q w)) →
      ∀ (a b : ASDAdjoint.CovariantTensor S.bundle 1) (q : P),
        nativeFirstRows (preferredOrientationSign G q)
          (CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel
            S.metricData.metric q ASDDomains.coefficientBasis (block a b q)) =
          modelRows ASDDomains.coefficientDimension ASDDomains.coefficientBasis
            (preferredOrientationSign G q)
            (CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel
              S.metricData.metric q ASDDomains.coefficientBasis (a q))
            (CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel
              S.metricData.metric q ASDDomains.coefficientBasis (b q)) := by
  intro G P
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  intro block hBlock a b q
  obtain ⟨C,hC,_hNorm,_hRows⟩ :=
    OriginalASDLinearizationHasItsActualPointwiseNativeRows.the_original_weighted_variation_has_actual_trace_and_exterior_rows_on_its_core S
  have hComm (q : P) (x y : ASDAdjoint.Fiber S.bundle q) :
      C q x y = originalAdjointCommutator (S.bundle.Fiber q) x y := by
    apply Subtype.ext
    apply ContinuousLinearMap.ext
    intro t
    exact hC q x y t
  have hTensor : block a b q = bracketTensor (C q) (a q) (b q) := by
    apply ContinuousMultilinearMap.ext
    intro w
    have hw : w = Fin.append ![w 0] ![w 1] := by
      funext i
      fin_cases i <;> rfl
    rw [hw,hBlock]
    change originalAdjointCommutator (S.bundle.Fiber q) (a q ![w 0]) (b q ![w 1]) =
      C q (oneSlot (a q) (w 0)) (oneSlot (b q) (w 1))
    rw [oneSlot_read,oneSlot_read]
    exact (hComm q _ _).symm
  rw [hTensor]
  exact same_bracket_tensor_has_the_original_model_rows S C hC a b q

/-- Every original core itself represents its literal original physical
tensor in the unweighted native completion. -/
theorem same_original_core_has_its_literal_unweighted_physical_realization
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) :
    letI := S.completion.ambientCharts;
    letI := S.completion.ambientManifold;
    letI := S.adjoint.fiberBundle;
    letI := S.adjoint.vectorBundle;
    letI := S.adjoint.smoothBundle;
    letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _;
    ∀ (p k : ℕ)
      (b : ASDDomains.OrbifoldCore S.bundle S.adjoint S.atlas S.metricData.metric S.measure
        S.reference.val.val S.nativeAdjoint p k)
      (x : ASDDomains.Sobolev S.bundle S.adjoint S.atlas S.metricData.metric S.measure
        S.reference.val.val S.nativeAdjoint p k),
      x.val = ASDDomains.jetMap S.bundle S.adjoint S.atlas S.metricData.metric S.measure
        S.reference.val.val S.nativeAdjoint p k b →
      ASDDomains.PhysicalRealization S.bundle S.adjoint S.atlas S.metricData.metric S.measure
        S.reference.val.val S.nativeAdjoint p k (fun _ => 1) x b.val.val := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
  intro p k b x hx
  unfold ASDDomains.PhysicalRealization
  change (fun q => CovariantWeakSobolev.weightedTensor ASDAdjoint.AdjointModel
      S.metricData.metric ASDDomains.coefficientBasis (fun _ => 1) b.val.val q) =ᵐ[S.measure]
    fun q => (1 : ℝ) • x.val 0 q
  rw [hx]
  filter_upwards [(b.val.property.2 (0 : Fin (k+1))).coeFn_toLp] with q hq
  rw [one_smul]
  change CovariantWeakSobolev.weightedTensor ASDAdjoint.AdjointModel
    S.metricData.metric ASDDomains.coefficientBasis (fun _ => 1) b.val.val q =
      ((b.val.property.2 (0 : Fin (k+1))).toLp _) q
  rw [hq]
  ext i
  simp [CovariantWeakSobolev.weightedTensor,CovariantSobolev.weightedJet,
    CovariantSobolev.jetAt,CovariantSobolev.iteratedCovariantJet,
    CovariantSobolev.tensorRank]

/-- The literal original unweighted physical representative is exactly the
zeroth native read of its unchanged completed jet. -/
theorem same_original_unweighted_physical_realization_has_its_actual_zero_read
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) :
    letI := S.completion.ambientCharts;
    letI := S.completion.ambientManifold;
    letI := S.adjoint.fiberBundle;
    letI := S.adjoint.vectorBundle;
    letI := S.adjoint.smoothBundle;
    letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _;
    ∀ (p k : ℕ)
      (x : ASDDomains.Sobolev S.bundle S.adjoint S.atlas S.metricData.metric S.measure
        S.reference.val.val S.nativeAdjoint p k)
      (T : ASDAdjoint.CovariantTensor S.bundle p),
      ASDDomains.PhysicalRealization S.bundle S.adjoint S.atlas S.metricData.metric S.measure
        S.reference.val.val S.nativeAdjoint p k (fun _ => 1) x T →
      (fun q => x.val 0 q) =ᵐ[S.measure] fun q =>
        CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel S.metricData.metric q
          ASDDomains.coefficientBasis (T q) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
  intro p k x T hPhys
  unfold ASDDomains.PhysicalRealization at hPhys
  filter_upwards [hPhys] with q hq
  change CovariantWeakSobolev.weightedTensor ASDAdjoint.AdjointModel S.metricData.metric
    ASDDomains.coefficientBasis (fun _ => 1) T q = (1 : ℝ) • x.val 0 q at hq
  apply PiLp.ext
  intro idx
  have hi := congrArg
    (fun z : CovariantSobolev.JetValue (n := 4)
      (r := ASDDomains.coefficientDimension) p 0 => z idx) hq
  simpa [CovariantWeakSobolev.weightedTensor,CFCMetricReadout.originalTensorReadout,
    CovariantSobolev.tensorRank] using hi.symm

end KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherOriginalBracketRows

/- The actual all-order metric-trace parent in the unchanged native slots.
Source-only until its exact original gate passes. -/
open private tracePart from
  KnotHolonomy.ProofExecution20261113.OriginalASDFrozenNativeCutoffHasItsActualTwoCompactCommutatorRows

namespace KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherNativePhysicalTraceJets

open OriginalASDDataToCoulombQuotient
open OriginalASDRegularSourcePRO002RealizationSmoothDifferential
open OriginalASDRegularSourcePRO002HigherNativeHodgeCompletion
open OriginalASDRegularSourcePRO002HigherNativeSlotReindex

universe u

/-- Negation commutes with every actual smooth native jet, by the already
fixed linear native higher-jet map and its literal CFC readout theorem. -/
theorem same_original_smooth_native_jets_respect_negation
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) :
    letI := S.completion.ambientCharts;
    letI := S.completion.ambientManifold;
    letI := S.adjoint.fiberBundle;
    letI := S.adjoint.vectorBundle;
    letI := S.adjoint.smoothBundle;
    ∀ (p : ℕ) (T : ASDAdjoint.CovariantTensor S.bundle p),
      CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T →
      ∀ (j : ℕ) (q : ASDGeometry.Complement S.completion),
        CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric
            S.nativeAdjoint.val ASDDomains.coefficientBasis (fun _ => 1) (fun q => -T q) j q =
          -CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric
            S.nativeAdjoint.val ASDDomains.coefficientBasis (fun _ => 1) T j q := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  intro p T hT j q
  let b : actualOriginalNativeSmoothTensors S p := ⟨T,hT⟩
  have hNeg : (actualOriginalNativeSmoothJetLinear S p j (-b)).val q =
      -(actualOriginalNativeSmoothJetLinear S p j b).val q :=
    congrArg (fun z : actualOriginalNativeSmoothTensors S
        (CovariantSobolev.tensorRank p j) => z.val q)
      (map_neg (actualOriginalNativeSmoothJetLinear S p j) b)
  calc
    _ = CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel S.metricData.metric q
        ASDDomains.coefficientBasis ((actualOriginalNativeSmoothJetLinear S p j (-b)).val q) :=
      actual_original_native_higher_jet_linear_readout S p j (-b) q
    _ = CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel S.metricData.metric q
        ASDDomains.coefficientBasis (-(actualOriginalNativeSmoothJetLinear S p j b).val q) :=
      congrArg (CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel S.metricData.metric q
        ASDDomains.coefficientBasis) hNeg
    _ = -(CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel S.metricData.metric q
        ASDDomains.coefficientBasis ((actualOriginalNativeSmoothJetLinear S p j b).val q)) :=
      map_neg _ _
    _ = _ := congrArg Neg.neg
      (actual_original_native_higher_jet_linear_readout S p j b q).symm

private theorem append_under_exact_rank_cast
    {A : Type*} {n m p : ℕ} (h : n = m) (v : Fin n → A) (w : Fin p → A)
    (t : Fin (n+p)) :
    Fin.append v w t = Fin.append (fun i => v (Fin.cast h.symm i)) w
      (Fin.cast (congrArg (fun n => n+p) h) t) := by
  cases h
  rfl

/-- Every original jet of the physical positive trace is precisely the
same native finite contraction of the original two-tensor jet. -/
theorem same_physical_trace_has_all_original_native_contraction_rows
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hGeom : S.GeometryConditions) :
    letI := S.completion.ambientCharts;
    letI := S.completion.ambientManifold;
    letI := S.adjoint.fiberBundle;
    letI := S.adjoint.vectorBundle;
    letI := S.adjoint.smoothBundle;
    ∀ (T : ASDAdjoint.CovariantTensor S.bundle 2),
      CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T →
      let tr : ASDAdjoint.CovariantTensor S.bundle 0 := fun q =>
        tracePart (CovariantSobolev.tangentFrame q)
          (CovariantSobolev.metricGram S.metricData.metric q)⁻¹ (T q);
      ∀ (j : ℕ) (q : ASDGeometry.Complement S.completion),
        CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric
            S.nativeAdjoint.val ASDDomains.coefficientBasis (fun _ => 1) tr j q =
          sameNativePhysicalTrace j
            (CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric
              S.nativeAdjoint.val ASDDomains.coefficientBasis (fun _ => 1) T j q) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  intro T hT tr j q
  have hParent :=
    OriginalASDActualMetricTraceCommutesWithHigherCovariantJets.the_same_original_metric_trace_of_a_native_two_tensor_commutes_with_every_covariant_jet
      S hGeom T hT
  have hTr : tr = -originalScalarMetricTrace S.bundle S.metricData.metric T :=
    same_physical_trace_is_negative_original_scalar_trace S T
  have hTrJet : CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric
      S.nativeAdjoint.val ASDDomains.coefficientBasis (fun _ => 1) tr j q =
      -CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric
        S.nativeAdjoint.val ASDDomains.coefficientBasis (fun _ => 1)
          (originalScalarMetricTrace S.bundle S.metricData.metric T) j q := by
    rw [hTr]
    exact same_original_smooth_native_jets_respect_negation S 0 _ hParent.1 j q
  rw [hTrJet]
  apply PiLp.ext
  intro idx
  change -(CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric
    S.nativeAdjoint.val ASDDomains.coefficientBasis (fun _ => 1)
      (originalScalarMetricTrace S.bundle S.metricData.metric T) j q).ofLp idx = _
  rw [hParent.2.2.2 j q idx,neg_neg]
  let J := CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric
    S.nativeAdjoint.val ASDDomains.coefficientBasis (fun _ => 1) T j q
  have hRank0 : CovariantSobolev.tensorRank 0 j = j := by
    simpa only [Nat.add_zero] using same_native_tensor_rank 0 j
  let d : Fin j → Fin 4 := fun t => idx.1 (Fin.cast hRank0.symm t)
  have hScalarIndex : (fun t => d
      (Fin.cast (Nat.add_zero j) (Fin.cast (same_native_tensor_rank 0 j) t))) = idx.1 := by
    funext t
    simp only [d,Fin.cast_cast,Fin.cast_eq_self]
  have hRead := sameNativePhysicalTrace_value j J d idx.2
  rw [hScalarIndex] at hRead
  rw [hRead]
  apply Finset.sum_congr rfl
  intro i _
  apply congrArg (fun z => J z)
  apply Prod.ext
  · funext t
    have hParentRank : CovariantSobolev.tensorRank 2 j =
        CovariantSobolev.tensorRank 0 j + 2 :=
      (same_native_tensor_rank 2 j).trans (congrArg (fun n => n+2) hRank0.symm)
    change Fin.append idx.1 (fun _ : Fin 2 => i) (Fin.cast hParentRank t) =
      Fin.append d ![i,i] (Fin.cast (same_native_tensor_rank 2 j) t)
    refine (append_under_exact_rank_cast hRank0 idx.1 (fun _ : Fin 2 => i)
      (Fin.cast hParentRank t)).trans ?_
    apply congrArg₂ (fun (v : Fin 2 → Fin 4) (z : Fin (j+2)) => Fin.append d v z)
    · funext l
      fin_cases l <;> rfl
    · exact Fin.ext rfl
  · rfl

end KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherNativePhysicalTraceJets

end
