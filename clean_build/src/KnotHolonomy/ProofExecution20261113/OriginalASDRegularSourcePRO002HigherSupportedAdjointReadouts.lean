import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002LowRealizations
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002RealizationScalarExpansion
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherSupportedTensorReadouts
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherSourceSupport
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherTargetDensityFromMeasuredJets
import KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholmNativeOrderAndCompactCutoff

noncomputable section

section HigherSupportedPart1

open Set Filter Function MeasureTheory Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SingularAnalysis
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open ASDSectors
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm
open KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002Higher
open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherCorePairings
open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherNativeTarget
open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherNativeFrame
open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002RealizationNativeTargetDimension
open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002RealizationOutputMeasurability
open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002RealizationIntrinsicPairings
open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherSupportGeometry
open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherNativeVanishingJets
open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherSupportedTensorReadouts
open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002RealizationScalarExpansion
open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002RealizationHigherScalarReadouts
open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002CoordinateFrameExpansion
open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002CoordinateCutoffs
open scoped Topology ContDiff Manifold ENNReal BigOperators InnerProductSpace
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherSupportedAdjointReadouts

universe u

/-- The scalar zero-row copy uses the original empty tensor index. -/
def sameNativeScalarCopy (v : EuclideanSpace ℝ (Fin ASDDomains.coefficientDimension)) :
    CovariantSobolev.JetValue (n := 4) (r := ASDDomains.coefficientDimension) 0 0 :=
  WithLp.toLp 2 (fun i => v i.2)

theorem sameNativeScalarCopy_inner
    (v w : EuclideanSpace ℝ (Fin ASDDomains.coefficientDimension)) :
    inner ℝ (sameNativeScalarCopy v) (sameNativeScalarCopy w) = inner ℝ v w := by
  rw [PiLp.inner_apply, PiLp.inner_apply]
  change (∑ i : (Fin 0 → Fin 4) × Fin ASDDomains.coefficientDimension,
    inner ℝ (v i.2) (w i.2)) = ∑ c, inner ℝ (v c) (w c)
  rw [Fintype.sum_prod_type]
  simp

theorem same_original_scalar_zero_read_is_its_literal_fiber_copy
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega)
    (B : ASDAdjoint.CovariantTensor S.bundle 0) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    ∀ q : ASDGeometry.Complement S.completion,
      originalZeroRead S 0 B q = sameNativeScalarCopy
        (CFCMetricReadout.originalFiberIsometry (V := ASDAdjoint.Fiber S.bundle)
          ASDAdjoint.AdjointModel q ASDDomains.coefficientBasis (B q (fun i => Fin.elim0 i))) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  intro q
  apply PiLp.ext
  intro i
  have he : (fun j : Fin 0 => CovariantSobolev.metricFrame S.metricData.metric q (i.1 j)) =
      (fun j => Fin.elim0 j) := by
    funext j
    exact Fin.elim0 j
  change (CFCMetricReadout.originalFiberIsometry (V := ASDAdjoint.Fiber S.bundle)
      ASDAdjoint.AdjointModel q ASDDomains.coefficientBasis
        (B q (fun j => CovariantSobolev.metricFrame S.metricData.metric q (i.1 j)))) i.2 = _
  rw [he]
  rfl

/-- The original anchored adjoint coordinates preserve the same fiber inner
product. The original unitary frame is used at its actual anchor and point. -/
theorem same_original_anchored_adjoint_coordinates_preserve_inner
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    ∀ (a q : ASDGeometry.Complement S.completion)
      (hq : q ∈ (trivializationAt ASDAdjoint.AdjointModel
        (ASDAdjoint.Fiber S.bundle) a).baseSet)
      (x y : ASDAdjoint.Fiber S.bundle q),
      inner ℝ
        ((trivializationAt ASDAdjoint.AdjointModel (ASDAdjoint.Fiber S.bundle) a) ⟨q,x⟩).2
        ((trivializationAt ASDAdjoint.AdjointModel (ASDAdjoint.Fiber S.bundle) a) ⟨q,y⟩).2 =
        inner ℝ x y := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  intro a q hq x y
  let t := trivializationAt ASDAdjoint.AdjointModel (ASDAdjoint.Fiber S.bundle) a
  let U := S.adjoint.unitaryFrame a q hq
  let L := AdjointUnitaryConjugation.adjointConjugation S.bundle q U
  have hx : (t ⟨q,x⟩).2 = L x := by
    simpa only [Trivialization.continuousLinearEquivAt_apply] using
      (original_actual_native_adjoint_trivialization_equals_unitary_conjugation
        S.bundle S.adjoint a q hq x)
  have hy : (t ⟨q,y⟩).2 = L y := by
    simpa only [Trivialization.continuousLinearEquivAt_apply] using
      (original_actual_native_adjoint_trivialization_equals_unitary_conjugation
        S.bundle S.adjoint a q hq y)
  rw [hx, hy]
  exact L.inner_map_map x y

/-- A physical tensor component pairs continuously with a smooth scalar
adjoint field on the same anchored chart and adjoint trivialization overlap.
Only anchored coordinates enter this continuity assertion. -/
theorem same_original_anchored_tensor_scalar_pairing_is_continuousOn
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    ∀ (p : ℕ) (T : ASDAdjoint.CovariantTensor S.bundle p)
      (B : ASDAdjoint.CovariantTensor S.bundle 0),
      CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T →
      CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel B →
      ∀ (a : ASDGeometry.Complement S.completion) (β : Fin p → Fin 4),
        ContinuousOn (fun q => inner ℝ
          (T q (fun j => chartFrame a (extChartAt (𝓡 4) a q) (β j)))
          (B q (fun i => Fin.elim0 i)))
          ((extChartAt (𝓡 4) a).source ∩
            (trivializationAt ASDAdjoint.AdjointModel (ASDAdjoint.Fiber S.bundle) a).baseSet) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  intro p T B hT hB a β
  let c := extChartAt (𝓡 4) a
  let t := trivializationAt ASDAdjoint.AdjointModel (ASDAdjoint.Fiber S.bundle) a
  let D := c.target ∩ c.symm ⁻¹' t.baseSet
  let U := c.source ∩ t.baseSet
  let f (z : Model 4) : ASDAdjoint.AdjointModel :=
    (t ⟨c.symm z,T (c.symm z) (fun j => chartFrame a z (β j))⟩).2
  let g (z : Model 4) : ASDAdjoint.AdjointModel :=
    (t ⟨c.symm z,B (c.symm z) (fun i => Fin.elim0 i)⟩).2
  have hf : ContinuousOn f D := (hT a β).continuousOn
  have hg : ContinuousOn g D := by
    apply (hB a (fun i => Fin.elim0 i)).continuousOn.congr
    intro z hz
    change (t ⟨c.symm z, B (c.symm z) (fun i => Fin.elim0 i)⟩).2 =
      (t ⟨c.symm z, B (c.symm z) (fun j : Fin 0 => chartFrame a z (Fin.elim0 j))⟩).2
    have he : (fun j : Fin 0 => chartFrame a z (Fin.elim0 j)) =
        (fun j => Fin.elim0 j) := by
      funext j
      exact Fin.elim0 j
    rw [he]
  have hc : ContinuousOn (fun q => inner ℝ (f (c q)) (g (c q))) U :=
    (hf.inner hg).comp ((continuousOn_extChartAt a).mono inter_subset_left) (by
      intro q hq
      refine ⟨c.map_source hq.1, ?_⟩
      simpa only [Set.mem_preimage, c.left_inv hq.1] using hq.2)
  apply hc.congr
  intro q hq
  dsimp only [f, g]
  rw [c.left_inv hq.1]
  exact (same_original_anchored_adjoint_coordinates_preserve_inner S a q hq.2 _ _).symm

/-- Finite tensor pairing expansion is algebraic; tangent norms and all
manifold-dependent typeclass reductions are kept outside this calculation. -/
theorem same_algebraic_tensor_pair_has_its_finite_coordinate_expansion
    {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {p n : ℕ} (T : MultilinearMap ℝ (fun _ : Fin p => E) F) (w : F)
    (e : Fin n → E) (v : Fin p → E) (d : Fin p → Fin n → ℝ)
    (hv : ∀ j, v j = ∑ i, d j i • e i) :
    inner ℝ (T v) w =
      ∑ β : Fin p → Fin n, (∏ j, d j (β j)) * inner ℝ (T (fun j => e (β j))) w := by
  let H : MultilinearMap ℝ (fun _ : Fin p => E) ℝ :=
    (innerSL ℝ w).toLinearMap.compMultilinearMap T
  have h := same_algebraic_real_tensor_has_its_finite_coordinate_expansion H e v d hv
  change inner ℝ w (T v) =
    ∑ β : Fin p → Fin n, (∏ j, d j (β j)) * inner ℝ w (T (fun j => e (β j))) at h
  simpa only [real_inner_comm] using h

/-- Every preferred component of the same smooth adjoint tensor pairs
measurably with a same smooth scalar adjoint field on the actual source
support. The finite tangent expansion uses only the original coordinate
cutoffs and the original supported real covariant jets. -/
theorem same_smooth_adjoint_tensor_pairs_measurably_with_smooth_scalar_on_source_support
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hGeom : S.GeometryConditions) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
    ∀ (TY : Submodule ℝ (ASDLinearization.TargetSpace S.measure 1))
      (hTY : (TY : Set (ASDLinearization.TargetSpace S.measure 1)) =
        ASDLinearization.TargetSet S.bundle S.adjoint S.atlas S.metricData.metric
          S.measure S.reference S.nativeAdjoint 1)
      (IY : Lp (EuclideanSpace ℝ (Fin 12)) 2 S.measure ≃L[ℝ] TY)
      (targetFrame : ASDGeometry.Complement S.completion →
        EuclideanSpace ℝ (Fin 12) →ₗᵢ[ℝ] OriginalLowTargetValue)
      (hRead : ∀ f : Lp (EuclideanSpace ℝ (Fin 12)) 2 S.measure,
        (fun q => WithLp.toLp 2
          ((WithLp.ofLp (IY f : ASDLinearization.TargetSpace S.measure 1)).1 0 q,
            (WithLp.ofLp (IY f : ASDLinearization.TargetSpace S.measure 1)).2 0 q))
          =ᵐ[S.measure] fun q => targetFrame q (f q))
      (m p : ℕ) (T : ASDAdjoint.CovariantTensor S.bundle p)
      (B : ASDAdjoint.CovariantTensor S.bundle 0),
      CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T →
      CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel B →
      ∀ α : Fin p → Fin 4,
        AEStronglyMeasurable (fun q => inner ℝ
          (T q (fun j => CovariantSobolev.metricFrame S.metricData.metric q (α j)))
          (B q (fun i => Fin.elim0 i)))
          (S.measure.restrict (actualSourceCoreCommonZeroSet S m)ᶜ) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.completion.ambientT2
  letI := S.completion.ambientSecondCountable
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
  letI : BorelSpace (ASDGeometry.Complement S.completion) := ⟨rfl⟩
  intro TY hTY IY targetFrame hRead m p T B hT hB α
  classical
  let P := ASDGeometry.Complement S.completion
  let μ := S.measure.restrict (actualSourceCoreCommonZeroSet S m)ᶜ
  apply aestronglyMeasurable_of_same_local_open_restrictions μ
  intro a
  obtain ⟨U, χ, hU, haU, hSub, hχ, hCoordinates⟩ :=
    the_same_fixed_chart_has_four_actual_smooth_coordinate_cutoffs P a
  let t := trivializationAt ASDAdjoint.AdjointModel (ASDAdjoint.Fiber S.bundle) a
  let W := U ∩ t.baseSet
  have hW : IsOpen W := hU.inter t.open_baseSet
  have haW : a ∈ W := ⟨haU, mem_baseSet_trivializationAt _ _ a⟩
  let ξ (i : Fin 4) (q : P) (l : Fin 4) : ℝ :=
    mvfderiv (𝓡 4) (χ i) q (CovariantSobolev.metricFrame S.metricData.metric q l)
  have hξ (i l : Fin 4) : AEStronglyMeasurable (fun q => ξ i q l) μ := by
    have h := same_smooth_real_tensor_coordinate_is_measurable_on_actual_source_support
      S hGeom TY hTY IY targetFrame hRead m (CovariantSobolev.tensorRank 0 1)
        (originalRealScalarJet S.metricData.metric (χ i) (hχ i).1 1)
        (original_real_scalar_jet_smooth S.metricData.metric (χ i) (hχ i).1 1)
        (fun _ => l)
    apply h.congr
    exact Eventually.of_forall fun q => by
      have he : (fun j : Fin 1 => CovariantSobolev.metricFrame S.metricData.metric q l) =
          ![CovariantSobolev.metricFrame S.metricData.metric q l] := by
        funext j
        fin_cases j
        rfl
      change originalRealScalarJet S.metricData.metric (χ i) (hχ i).1 1 q
        (fun j : Fin 1 => CovariantSobolev.metricFrame S.metricData.metric q l) = ξ i q l
      rw [he, original_real_first_scalar_jet_eq_native_differential]
  let coeff (β : Fin p → Fin 4) (q : P) : ℝ := inner ℝ
    (T q (fun j => chartFrame a (extChartAt (𝓡 4) a q) (β j)))
    (B q (fun i => Fin.elim0 i))
  have hCoeff (β : Fin p → Fin 4) : AEStronglyMeasurable (coeff β) (μ.restrict W) :=
    ((same_original_anchored_tensor_scalar_pairing_is_continuousOn S p T B hT hB a β).mono
      (fun q hq => ⟨hSub hq.1, hq.2⟩)).aestronglyMeasurable hW.measurableSet
  have hSum : AEStronglyMeasurable (fun q =>
      ∑ β : Fin p → Fin 4, (∏ j, ξ (β j) q (α j)) * coeff β q) (μ.restrict W) := by
    apply Finset.aestronglyMeasurable_fun_sum
    intro β _
    apply AEStronglyMeasurable.mul ?_ (hCoeff β)
    apply Finset.aestronglyMeasurable_fun_prod
    intro j _
    exact (hξ (β j) (α j)).restrict
  refine ⟨W, hW, haW, hSum.congr ?_⟩
  filter_upwards [ae_restrict_mem hW.measurableSet] with q hq
  let e : Fin 4 → TangentSpace (𝓡 4) q :=
    fun i => chartFrame a (extChartAt (𝓡 4) a q) i
  have hVectors (j : Fin p) :
      CovariantSobolev.metricFrame S.metricData.metric q (α j) =
        ∑ i : Fin 4, ξ i q (α j) • e i := by
    refine (the_same_actual_chartFrame_expands_every_tangent_vector a q (hSub hq.1)
      (CovariantSobolev.metricFrame S.metricData.metric q (α j))).trans ?_
    apply Finset.sum_congr rfl
    intro i _
    apply congrArg (fun z : ℝ => z • e i)
    have hd := congrArg (fun L => L
      (CovariantSobolev.metricFrame S.metricData.metric q (α j)))
      (hCoordinates q hq.1 i).2
    exact hd.symm
  have hExpansion := same_algebraic_tensor_pair_has_its_finite_coordinate_expansion
    (E := TangentSpace (𝓡 4) q) (T q).toMultilinearMap
    (B q (fun i => Fin.elim0 i)) e
    (fun j => CovariantSobolev.metricFrame S.metricData.metric q (α j))
    (fun j i => ξ i q (α j)) hVectors
  change inner ℝ
      (T q (fun j => CovariantSobolev.metricFrame S.metricData.metric q (α j)))
      (B q (fun i => Fin.elim0 i)) =
    ∑ β : Fin p → Fin 4, (∏ j, ξ (β j) q (α j)) *
      inner ℝ (T q (fun j => e (β j))) (B q (fun i => Fin.elim0 i)) at hExpansion
  change (∑ β : Fin p → Fin 4, (∏ j, ξ (β j) q (α j)) * coeff β q) = _
  exact hExpansion.symm

/-- The actual target core pairings determine measurability of any scalar
native field, because the same IY spans the original scalar plus self-dual
fiber. No regularity or measurability of the tested field is assumed here. -/
theorem same_actual_target_core_pairings_measure_native_scalar_fields
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hGeom : S.GeometryConditions) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
    let J0 := CovariantSobolev.JetValue (n := 4)
      (r := ASDDomains.coefficientDimension) 0 0
    ∀ (TY : Submodule ℝ (ASDLinearization.TargetSpace S.measure 1))
      (hTY : (TY : Set (ASDLinearization.TargetSpace S.measure 1)) =
        ASDLinearization.TargetSet S.bundle S.adjoint S.atlas S.metricData.metric
          S.measure S.reference S.nativeAdjoint 1)
      (IY : Lp (EuclideanSpace ℝ (Fin 12)) 2 S.measure ≃L[ℝ] TY)
      (targetFrame : ASDGeometry.Complement S.completion →
        EuclideanSpace ℝ (Fin 12) →ₗᵢ[ℝ] OriginalLowTargetValue)
      (hRead : ∀ f : Lp (EuclideanSpace ℝ (Fin 12)) 2 S.measure,
        (fun q => WithLp.toLp 2
          ((WithLp.ofLp (IY f : ASDLinearization.TargetSpace S.measure 1)).1 0 q,
            (WithLp.ofLp (IY f : ASDLinearization.TargetSpace S.measure 1)).2 0 q))
          =ᵐ[S.measure] fun q => targetFrame q (f q))
      (r : ASDGeometry.Complement S.completion → J0),
      (∀ y : ASDLinearization.TargetSpace S.measure 1,
        y ∈ ASDLinearization.TargetCoreSet S.bundle S.adjoint S.atlas S.metricData.metric
          S.measure S.reference S.nativeAdjoint 1 →
        AEStronglyMeasurable (fun q => inner ℝ (r q) ((WithLp.ofLp y).1 0 q)) S.measure) →
      AEStronglyMeasurable r S.measure := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
  intro J0 TY hTY IY targetFrame hRead r hcore
  let row (q : ASDGeometry.Complement S.completion) : OriginalLowTargetValue :=
    WithLp.toLp 2 (r q, 0)
  have hcoreRow : ∀ y : ASDLinearization.TargetSpace S.measure 1,
      y ∈ ASDLinearization.TargetCoreSet S.bundle S.adjoint S.atlas S.metricData.metric
        S.measure S.reference S.nativeAdjoint 1 →
      AEStronglyMeasurable (fun q => inner ℝ (row q)
        (WithLp.toLp 2 ((WithLp.ofLp y).1 0 q, (WithLp.ofLp y).2 0 q))) S.measure := by
    intro y hy
    change AEStronglyMeasurable (fun q =>
      inner ℝ (r q) ((WithLp.ofLp y).1 0 q) +
        inner ℝ (0 : CovariantSobolev.JetValue (n := 4)
          (r := ASDDomains.coefficientDimension) 2 0) ((WithLp.ofLp y).2 0 q)) S.measure
    simpa only [inner_zero_left, add_zero] using hcore y hy
  let b := EuclideanSpace.basisFun (Fin 12) ℝ
  have hColumns := original_target_frame_columns_are_aestronglyMeasurable
    S hGeom TY IY targetFrame hRead
  have hPair := same_actual_core_pairings_recover_original_target_frame_pairings
    S hGeom TY hTY IY targetFrame hRead row hcoreRow
  have hFiber := original_target_frame_range_is_in_same_selfdual_fiber_ae S targetFrame
    (original_target_frame_columns_have_same_selfdual_two_row
      S hGeom TY hTY IY targetFrame hRead)
  have hRow : AEStronglyMeasurable row S.measure := by
    apply aestronglyMeasurable_of_same_frame_columns_and_pairings
      S.measure b targetFrame row (fun i => hColumns (b i)) ?_ ?_
    · intro i
      simpa only [real_inner_comm] using hPair (b i)
    · filter_upwards [hFiber] with q hq
      rw [same_twelve_frame_range_is_the_native_target_fiber S q (targetFrame q) hq]
      exact (nativeSelfDualValues S q).zero_mem
  exact (WithLp.fstL 2 ℝ J0 _).continuous.comp_aestronglyMeasurable hRow

/-- Every same smooth adjoint tensor has its literal preferred CFC readout
measurable on the actual support of the admitted source cores. The scalar
coefficient reconstruction uses the original target core and the same IY. -/
theorem same_smooth_adjoint_tensor_has_its_original_readout_measurable_on_source_support
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hGeom : S.GeometryConditions) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
    ∀ (TY : Submodule ℝ (ASDLinearization.TargetSpace S.measure 1))
      (hTY : (TY : Set (ASDLinearization.TargetSpace S.measure 1)) =
        ASDLinearization.TargetSet S.bundle S.adjoint S.atlas S.metricData.metric
          S.measure S.reference S.nativeAdjoint 1)
      (IY : Lp (EuclideanSpace ℝ (Fin 12)) 2 S.measure ≃L[ℝ] TY)
      (targetFrame : ASDGeometry.Complement S.completion →
        EuclideanSpace ℝ (Fin 12) →ₗᵢ[ℝ] OriginalLowTargetValue)
      (hRead : ∀ f : Lp (EuclideanSpace ℝ (Fin 12)) 2 S.measure,
        (fun q => WithLp.toLp 2
          ((WithLp.ofLp (IY f : ASDLinearization.TargetSpace S.measure 1)).1 0 q,
            (WithLp.ofLp (IY f : ASDLinearization.TargetSpace S.measure 1)).2 0 q))
          =ᵐ[S.measure] fun q => targetFrame q (f q))
      (m p : ℕ) (T : ASDAdjoint.CovariantTensor S.bundle p),
      CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T →
      AEStronglyMeasurable (originalZeroRead S p T)
        (S.measure.restrict (actualSourceCoreCommonZeroSet S m)ᶜ) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
  letI : BorelSpace (ASDGeometry.Complement S.completion) := ⟨rfl⟩
  intro TY hTY IY targetFrame hRead m p T hT
  classical
  let P := ASDGeometry.Complement S.completion
  let U := (actualSourceCoreCommonZeroSet S m)ᶜ
  have hU : MeasurableSet U :=
    (same_actual_source_core_common_zero_set_is_closed S m).isOpen_compl.measurableSet
  let I (q : P) := CFCMetricReadout.originalFiberIsometry (V := ASDAdjoint.Fiber S.bundle)
    ASDAdjoint.AdjointModel q ASDDomains.coefficientBasis
  let r (α : Fin p → Fin 4) (q : P) := sameNativeScalarCopy
    (I q (T q (fun j => CovariantSobolev.metricFrame S.metricData.metric q (α j))))
  have hScalar (α : Fin p → Fin 4) : AEStronglyMeasurable (r α) (S.measure.restrict U) := by
    have hGlobal : AEStronglyMeasurable (U.indicator (r α)) S.measure := by
      apply same_actual_target_core_pairings_measure_native_scalar_fields
        S hGeom TY hTY IY targetFrame hRead
      intro y hy
      obtain ⟨b₀, b₂, F, rfl, hF⟩ := hy
      have hPhysical :=
        same_smooth_adjoint_tensor_pairs_measurably_with_smooth_scalar_on_source_support
          S hGeom TY hTY IY targetFrame hRead m p T b₀.val.val hT b₀.val.property.1 α
      have hIndicator : AEStronglyMeasurable
          (U.indicator (fun q => inner ℝ
            (T q (fun j => CovariantSobolev.metricFrame S.metricData.metric q (α j)))
            (b₀.val.val q (fun i => Fin.elim0 i)))) S.measure :=
        (aestronglyMeasurable_indicator_iff hU).2 hPhysical
      apply hIndicator.congr
      filter_upwards [(b₀.val.property.2 (0 : Fin 1)).coeFn_toLp] with q hq
      by_cases hqU : q ∈ U
      · rw [Set.indicator_of_mem hqU, Set.indicator_of_mem hqU]
        change inner ℝ
          (T q (fun j => CovariantSobolev.metricFrame S.metricData.metric q (α j)))
          (b₀.val.val q (fun i => Fin.elim0 i)) =
          inner ℝ (r α q)
            ((ASDDomains.jetMap S.bundle S.adjoint S.atlas S.metricData.metric
              S.measure S.reference.val.val S.nativeAdjoint 0 0 b₀) 0 q)
        have hZero :
            ((ASDDomains.jetMap S.bundle S.adjoint S.atlas S.metricData.metric
              S.measure S.reference.val.val S.nativeAdjoint 0 0 b₀) 0 q) =
              originalZeroRead S 0 b₀.val.val q := by
          change ((ASDDomains.jetMap S.bundle S.adjoint S.atlas S.metricData.metric
            S.measure S.reference.val.val S.nativeAdjoint 0 0 b₀) 0 q) =
            CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric
              S.nativeAdjoint.val ASDDomains.coefficientBasis (fun _ => 1)
              b₀.val.val 0 q at hq
          exact hq.trans (originalZeroRead_eq_zero_weightedJet S 0 b₀.val.val q).symm
        apply Eq.trans ?_ (congrArg (inner ℝ (r α q)) hZero.symm)
        rw [same_original_scalar_zero_read_is_its_literal_fiber_copy]
        change inner ℝ _ _ = inner ℝ (sameNativeScalarCopy _) (sameNativeScalarCopy _)
        rw [sameNativeScalarCopy_inner]
        exact ((I q).inner_map_map _ _).symm
      · simp only [Set.indicator_of_notMem hqU, inner_zero_left]
    apply hGlobal.restrict.congr
    filter_upwards [ae_restrict_mem hU] with q hq
    exact Set.indicator_of_mem hq (r α)
  have hCoordinate (i : CovariantSobolev.JetIndex (n := 4)
      (r := ASDDomains.coefficientDimension) p 0) :
      AEStronglyMeasurable (fun q => originalZeroRead S p T q i) (S.measure.restrict U) := by
    have h := (PiLp.proj (𝕜 := ℝ) 2
      (fun _ : CovariantSobolev.JetIndex (n := 4)
        (r := ASDDomains.coefficientDimension) 0 0 => ℝ)
      ((fun j => Fin.elim0 j), i.2)).continuous.comp_aestronglyMeasurable (hScalar i.1)
    change AEStronglyMeasurable (fun q =>
      (I q (T q (fun j => CovariantSobolev.metricFrame S.metricData.metric q (i.1 j)))) i.2)
      (S.measure.restrict U)
    exact h
  have hPi : AEStronglyMeasurable (fun q => (originalZeroRead S p T q).ofLp)
      (S.measure.restrict U) :=
    (aemeasurable_pi_iff.mpr (fun i => (hCoordinate i).aemeasurable)).aestronglyMeasurable
  exact (PiLp.continuousLinearEquiv 2 ℝ
    (fun _ : CovariantSobolev.JetIndex (n := 4)
      (r := ASDDomains.coefficientDimension) p 0 => ℝ)).symm.continuous.comp_aestronglyMeasurable hPi

/-- Every actual native covariant jet of a same smooth tensor is measurable
on the common source support, using its same smoothJetTensor representative. -/
theorem same_original_covariant_jets_are_measurable_on_actual_source_support
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hGeom : S.GeometryConditions) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
    ∀ (TY : Submodule ℝ (ASDLinearization.TargetSpace S.measure 1))
      (hTY : (TY : Set (ASDLinearization.TargetSpace S.measure 1)) =
        ASDLinearization.TargetSet S.bundle S.adjoint S.atlas S.metricData.metric
          S.measure S.reference S.nativeAdjoint 1)
      (IY : Lp (EuclideanSpace ℝ (Fin 12)) 2 S.measure ≃L[ℝ] TY)
      (targetFrame : ASDGeometry.Complement S.completion →
        EuclideanSpace ℝ (Fin 12) →ₗᵢ[ℝ] OriginalLowTargetValue)
      (hRead : ∀ f : Lp (EuclideanSpace ℝ (Fin 12)) 2 S.measure,
        (fun q => WithLp.toLp 2
          ((WithLp.ofLp (IY f : ASDLinearization.TargetSpace S.measure 1)).1 0 q,
            (WithLp.ofLp (IY f : ASDLinearization.TargetSpace S.measure 1)).2 0 q))
          =ᵐ[S.measure] fun q => targetFrame q (f q))
      (m p : ℕ) (T : ASDAdjoint.CovariantTensor S.bundle p),
      CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T →
      ∀ j : ℕ, AEStronglyMeasurable
        (CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric
          S.nativeAdjoint.val ASDDomains.coefficientBasis (fun _ => 1) T j)
        (S.measure.restrict (actualSourceCoreCommonZeroSet S m)ᶜ) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
  intro TY hTY IY targetFrame hRead m p T hT j
  let JT := AdjointHigherCovariantJets.smoothJetTensor S.bundle S.adjoint
    S.metricData.metric S.reference.val.val S.nativeAdjoint T hT j
  have hJT := AdjointHigherCovariantJets.smoothJetTensor_smooth S.bundle S.adjoint
    S.metricData.metric S.reference.val.val S.nativeAdjoint T hT j
  have h := same_smooth_adjoint_tensor_has_its_original_readout_measurable_on_source_support
    S hGeom TY hTY IY targetFrame hRead m (CovariantSobolev.tensorRank p j) JT hJT
  apply h.congr
  exact Eventually.of_forall fun q => by
    have he := same_original_weighted_jet_is_its_same_native_tensor_read
      S p T hT (fun _ => 1) j q
    rw [one_smul] at he
    change sameNativeTensorRead S JT q = _
    exact he.symm

/-- A same smooth tensor whose zero row vanishes on the common source-zero
set has every original covariant jet measurable globally. Actual native
vanishing propagates this supplied zero-row identity to all its higher jets. -/
theorem same_smooth_tensor_with_zero_row_on_source_zero_set_has_all_jets_measurable
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hGeom : S.GeometryConditions) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
    ∀ (TY : Submodule ℝ (ASDLinearization.TargetSpace S.measure 1))
      (hTY : (TY : Set (ASDLinearization.TargetSpace S.measure 1)) =
        ASDLinearization.TargetSet S.bundle S.adjoint S.atlas S.metricData.metric
          S.measure S.reference S.nativeAdjoint 1)
      (IY : Lp (EuclideanSpace ℝ (Fin 12)) 2 S.measure ≃L[ℝ] TY)
      (targetFrame : ASDGeometry.Complement S.completion →
        EuclideanSpace ℝ (Fin 12) →ₗᵢ[ℝ] OriginalLowTargetValue)
      (hRead : ∀ f : Lp (EuclideanSpace ℝ (Fin 12)) 2 S.measure,
        (fun q => WithLp.toLp 2
          ((WithLp.ofLp (IY f : ASDLinearization.TargetSpace S.measure 1)).1 0 q,
            (WithLp.ofLp (IY f : ASDLinearization.TargetSpace S.measure 1)).2 0 q))
          =ᵐ[S.measure] fun q => targetFrame q (f q))
      (m p : ℕ) (T : ASDAdjoint.CovariantTensor S.bundle p),
      CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T →
      (∀ᵐ q ∂S.measure, q ∈ actualSourceCoreCommonZeroSet S m →
        originalZeroRead S p T q = 0) →
      ∀ j : ℕ, AEStronglyMeasurable
        (CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric
          S.nativeAdjoint.val ASDDomains.coefficientBasis (fun _ => 1) T j) S.measure := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
  letI : BorelSpace (ASDGeometry.Complement S.completion) := ⟨rfl⟩
  intro TY hTY IY targetFrame hRead m p T hT hZero j
  let U := (actualSourceCoreCommonZeroSet S m)ᶜ
  let w := CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric
    S.nativeAdjoint.val ASDDomains.coefficientBasis (fun _ => 1) T j
  have hU : MeasurableSet U :=
    (same_actual_source_core_common_zero_set_is_closed S m).isOpen_compl.measurableSet
  have hSupported := same_original_covariant_jets_are_measurable_on_actual_source_support
    S hGeom TY hTY IY targetFrame hRead m p T hT j
  have hIndicator : AEStronglyMeasurable (U.indicator w) S.measure :=
    (aestronglyMeasurable_indicator_iff hU).2 hSupported
  apply hIndicator.congr
  have hz := same_original_weighted_jets_vanish_ae_on_original_zero_jet_set
    S hGeom p T hT (fun _ => 1)
  filter_upwards [hz, hZero] with q hq hZeroq
  by_cases hqU : q ∈ U
  · exact Set.indicator_of_mem hqU w
  · have hA : q ∈ actualSourceCoreCommonZeroSet S m := by
      simpa only [U, Set.mem_compl_iff, not_not] using hqU
    have hT0 := (originalZeroRead_eq_zero_weightedJet S p T q).symm.trans (hZeroq hA)
    rw [Set.indicator_of_notMem hqU]
    exact (hq hT0 j).symm

/-- Every original higher jet of an already admitted source core is globally
measurable. On the actual common zero set the same native vanishing-jet theorem
supplies zero; elsewhere the unchanged supported adjoint readout applies.
This statement supplies measurability, with no unproved high L2 bound. -/
theorem same_existing_source_core_has_all_its_original_higher_jets_measurable
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hGeom : S.GeometryConditions) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
    ∀ (TY : Submodule ℝ (ASDLinearization.TargetSpace S.measure 1))
      (hTY : (TY : Set (ASDLinearization.TargetSpace S.measure 1)) =
        ASDLinearization.TargetSet S.bundle S.adjoint S.atlas S.metricData.metric
          S.measure S.reference S.nativeAdjoint 1)
      (IY : Lp (EuclideanSpace ℝ (Fin 12)) 2 S.measure ≃L[ℝ] TY)
      (targetFrame : ASDGeometry.Complement S.completion →
        EuclideanSpace ℝ (Fin 12) →ₗᵢ[ℝ] OriginalLowTargetValue)
      (hRead : ∀ f : Lp (EuclideanSpace ℝ (Fin 12)) 2 S.measure,
        (fun q => WithLp.toLp 2
          ((WithLp.ofLp (IY f : ASDLinearization.TargetSpace S.measure 1)).1 0 q,
            (WithLp.ofLp (IY f : ASDLinearization.TargetSpace S.measure 1)).2 0 q))
          =ᵐ[S.measure] fun q => targetFrame q (f q))
      (m : ℕ)
      (b : ASDLinearization.InputCore S.bundle S.adjoint S.atlas S.metricData.metric
        S.measure S.reference S.nativeAdjoint m),
      ∀ j : ℕ, AEStronglyMeasurable
        (CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric
          S.nativeAdjoint.val ASDDomains.coefficientBasis (fun _ => 1) b.val.val j) S.measure := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
  letI : BorelSpace (ASDGeometry.Complement S.completion) := ⟨rfl⟩
  intro TY hTY IY targetFrame hRead m b j
  apply same_smooth_tensor_with_zero_row_on_source_zero_set_has_all_jets_measurable
    S hGeom TY hTY IY targetFrame hRead m 1 b.val.val b.val.property.1
  exact Eventually.of_forall fun q hq => hq b

/-- Full actual source support supplies measurability of every original
smooth covariant jet, retaining its literal preferred values. The null-set
premise is separate from the genuine right-parametrix construction that can
supply it; it is never used to justify that construction. -/
theorem same_full_actual_source_support_measures_all_original_smooth_jets
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hGeom : S.GeometryConditions) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
    ∀ (TY : Submodule ℝ (ASDLinearization.TargetSpace S.measure 1))
      (hTY : (TY : Set (ASDLinearization.TargetSpace S.measure 1)) =
        ASDLinearization.TargetSet S.bundle S.adjoint S.atlas S.metricData.metric
          S.measure S.reference S.nativeAdjoint 1)
      (IY : Lp (EuclideanSpace ℝ (Fin 12)) 2 S.measure ≃L[ℝ] TY)
      (targetFrame : ASDGeometry.Complement S.completion →
        EuclideanSpace ℝ (Fin 12) →ₗᵢ[ℝ] OriginalLowTargetValue)
      (hRead : ∀ f : Lp (EuclideanSpace ℝ (Fin 12)) 2 S.measure,
        (fun q => WithLp.toLp 2
          ((WithLp.ofLp (IY f : ASDLinearization.TargetSpace S.measure 1)).1 0 q,
            (WithLp.ofLp (IY f : ASDLinearization.TargetSpace S.measure 1)).2 0 q))
          =ᵐ[S.measure] fun q => targetFrame q (f q))
      (m : ℕ), S.measure (actualSourceCoreCommonZeroSet S m) = 0 →
      ∀ (p : ℕ) (T : ASDAdjoint.CovariantTensor S.bundle p),
        CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T →
        ∀ j : ℕ, AEStronglyMeasurable
          (CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric
            S.nativeAdjoint.val ASDDomains.coefficientBasis (fun _ => 1) T j) S.measure := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
  intro TY hTY IY targetFrame hRead m hNull p T hT j
  have hU : ∀ᵐ q ∂S.measure, q ∈ (actualSourceCoreCommonZeroSet S m)ᶜ := by
    apply ae_iff.mpr
    simpa only [Set.mem_compl_iff, not_not, Set.ofPred_mem_eq] using hNull
  have hRestrict := Measure.restrict_eq_self_of_ae_mem hU
  have h := same_original_covariant_jets_are_measurable_on_actual_source_support
    S hGeom TY hTY IY targetFrame hRead m p T hT j
  simpa only [hRestrict] using h

end KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherSupportedAdjointReadouts

end HigherSupportedPart1

section HigherSupportedPart2

open Set Filter Function MeasureTheory Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm
open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherFullSupportConditional
open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherSupportedAdjointReadouts
open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherTargetDensityFromMeasuredJets
open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002RealizationDifferentialRows
open scoped Topology ContDiff Manifold ENNReal
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 2500000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherTargetDensityAfterOriginalRightParametrix

universe u v w

/-- After an independently supplied genuine right parametrix of the same Q,
the given original iY has dense range. The actual low indicator first gives
full source support; original supported adjoint jets then measure the same
compact target cores, and their original low density supplies the conclusion.
No new frame, altered iY, or high target density is used to construct R. -/
theorem same_genuine_right_parametrix_supplies_denseRange_of_the_given_original_iY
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
    let μ := S.measure
    let XT := ASDLinearization.SourceSpace μ 1
    let YT := ASDLinearization.TargetSpace μ 1
    let Y := Lp (EuclideanSpace ℝ (Fin 12)) 2 μ
    ∀ (isR : Bool → Prop),
      KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions S isR →
      ∀ (endRegion : Bool → Set P),
        (∀ e, IsOpen (endRegion e)) →
        (∀ e p, p ∈ endRegion e ↔
          ∃ (z : KnotHolonomy.Dots.Development.ImmersedCobordism.UnitS3 × Completion.PositiveTime)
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
      (∀ f : Y,
        (fun q => WithLp.toLp 2
          ((WithLp.ofLp (IY f : YT)).1 0 q, (WithLp.ofLp (IY f : YT)).2 0 q))
          =ᵐ[μ] fun q => targetFrame q (f q)) →
    ∀ (a : ASDAdjoint.CovariantTensor S.bundle 1) (P₀ Q C : X →L[ℝ] Y),
      ASDLinearization.Realizes S.bundle S.adjoint S.atlas S.metricData.metric
        μ S.reference S.nativeAdjoint 1 S.weight a SX TY
        (IY.toContinuousLinearMap.comp (P₀.comp IX.symm.toContinuousLinearMap)) →
      Q - P₀ = C →
      IsCompactOperator (C : X → Y) →
      ∀ (R : Y →L[ℝ] X),
        IsCompactOperator ((ContinuousLinearMap.id ℝ Y - Q.comp R) : Y → Y) →
      ∀ (m : ℕ) (hm : 1 ≤ m)
        (TYm : Submodule ℝ (ASDLinearization.TargetSpace μ m))
        (hTYm : (TYm : Set (ASDLinearization.TargetSpace μ m)) =
          ASDLinearization.TargetSet S.bundle S.adjoint S.atlas S.metricData.metric
            μ S.reference S.nativeAdjoint m)
        (Ym : Type w) [NormedAddCommGroup Ym] [NormedSpace ℝ Ym]
        (IYm : Ym ≃L[ℝ] TYm) (iY : Ym →L[ℝ] Y),
        (∀ y : Ym, (IY (iY y) : YT) =
          actualOriginalTargetJetRestriction S 1 m hm (IYm y).val) →
        DenseRange iY := by
  intro G P
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : MeasurableSpace P := borel P
  intro μ XT YT Y isR hRegular endRegion hOpen hRegion SX TY hSX hTY X _ _
    IX IY targetFrame hRead a P₀ Q C hP₀ hDifference hC R hDR
    m hm TYm hTYm Ym _ _ IYm iY hLiteral
  have hNull := same_genuine_right_parametrix_forces_full_actual_source_support S hGeom
    isR hRegular endRegion hOpen hRegion SX TY hSX hTY X IX IY targetFrame hRead
      a P₀ Q C hP₀ hDifference hC R hDR
  have hMeasured (p : ℕ) (T : ASDAdjoint.CovariantTensor S.bundle p)
      (hT : CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T) (j : ℕ) :=
    same_full_actual_source_support_measures_all_original_smooth_jets
      S hGeom TY hTY IY targetFrame hRead 1 hNull p T hT j
  have hDense := same_actual_measured_target_jets_supply_the_literal_dense_inclusion
    S hGeom (fun p _ T hT j => hMeasured p T hT j)
      m hm TY TYm hTY hTYm Y Ym IY IYm
  rw [same_literal_target_read_identifies_the_given_inclusion
    S m hm TY TYm hTY hTYm Y Ym IY IYm iY hLiteral]
  exact hDense

end KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherTargetDensityAfterOriginalRightParametrix

end HigherSupportedPart2

section HigherSupportedPart3

open Set Filter Function MeasureTheory Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm
open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherNativeTarget
open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002RealizationIntrinsicPairings
open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherSupportedAdjointReadouts
open scoped Topology ContDiff Manifold ENNReal
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherCompactSourceCoreLift

universe u

/-- An already admitted compact original source core lifts to every higher
order with exactly the same physical tensor and original lower jet map.
The original low target read supplies supported jet measurability, and the
fixed compact native norm bound supplies integrability. This does not admit
a fresh physical inverse output and does not assert a lift of an arbitrary
completed source solution. -/
theorem same_existing_compact_source_core_lifts_to_all_higher_original_orders
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hGeom : S.GeometryConditions) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
    ∀ (TY : Submodule ℝ (ASDLinearization.TargetSpace S.measure 1))
      (hTY : (TY : Set (ASDLinearization.TargetSpace S.measure 1)) =
        ASDLinearization.TargetSet S.bundle S.adjoint S.atlas S.metricData.metric
          S.measure S.reference S.nativeAdjoint 1)
      (IY : Lp (EuclideanSpace ℝ (Fin 12)) 2 S.measure ≃L[ℝ] TY)
      (targetFrame : ASDGeometry.Complement S.completion →
        EuclideanSpace ℝ (Fin 12) →ₗᵢ[ℝ] OriginalLowTargetValue)
      (hRead : ∀ f : Lp (EuclideanSpace ℝ (Fin 12)) 2 S.measure,
        (fun q => WithLp.toLp 2
          ((WithLp.ofLp (IY f : ASDLinearization.TargetSpace S.measure 1)).1 0 q,
            (WithLp.ofLp (IY f : ASDLinearization.TargetSpace S.measure 1)).2 0 q))
          =ᵐ[S.measure] fun q => targetFrame q (f q))
      (m k : ℕ) (hmk : m ≤ k)
      (b : ASDLinearization.InputCore S.bundle S.adjoint S.atlas S.metricData.metric
        S.measure S.reference S.nativeAdjoint m)
      (L : Set (ASDGeometry.Complement S.completion)),
      IsCompact L → (∀ q ∉ L, b.val.val q = 0) →
      ∃ bh : ASDLinearization.InputCore S.bundle S.adjoint S.atlas S.metricData.metric
        S.measure S.reference S.nativeAdjoint k,
        bh.val.val = b.val.val ∧
        actualOriginalCoreRestriction S 1 m k hmk bh = b ∧
        actualOriginalJetRestriction S 1 m k hmk
          (ASDDomains.jetMap S.bundle S.adjoint S.atlas S.metricData.metric
            S.measure S.reference.val.val S.nativeAdjoint 1 k bh) =
          ASDDomains.jetMap S.bundle S.adjoint S.atlas S.metricData.metric
            S.measure S.reference.val.val S.nativeAdjoint 1 m b := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
  intro TY hTY IY targetFrame hRead m k hmk b L hL hZero
  have hMeasured := same_existing_source_core_has_all_its_original_higher_jets_measurable
    S hGeom TY hTY IY targetFrame hRead m b
  let bh := actualOriginalCompactNativeOrbifoldCoreOfOldJetMeasurability
    S hGeom 1 k b.val.val b.val.property.1 b.property L hL hZero
      (fun j => hMeasured j.val)
  have hCore : actualOriginalCoreRestriction S 1 m k hmk bh = b := by
    apply Subtype.ext
    apply Subtype.ext
    rfl
  refine ⟨bh, rfl, hCore, ?_⟩
  rw [actual_original_core_restriction_jet_value, hCore]

end KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherCompactSourceCoreLift

end HigherSupportedPart3
