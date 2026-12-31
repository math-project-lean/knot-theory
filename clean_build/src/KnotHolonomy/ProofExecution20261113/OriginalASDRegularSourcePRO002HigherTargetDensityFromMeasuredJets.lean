import KnotHolonomy.ProofExecution20261113.OriginalASDLowTargetHasItsCompactPhysicalCoreDense
import KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholmNativeOrderAndCompactCutoff
import KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholmNativeCoreTransport

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm
open scoped Topology ContDiff Manifold ENNReal
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 2500000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherTargetDensityFromMeasuredJets

universe u v

/-- A compact original scalar or two-form core lifts to every higher order
once the actual original jet values are measurable. The fixed physical tensor,
its orbifold witness and every existing low coordinate are retained. -/
theorem same_compact_original_core_lifts_when_its_actual_jets_are_measured
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hGeom : S.GeometryConditions) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
    ∀ (p k : ℕ)
      (b : ASDDomains.OrbifoldCore S.bundle S.adjoint S.atlas S.metricData.metric
        S.measure S.reference.val.val S.nativeAdjoint p 0)
      (K₀ : Set (ASDGeometry.Complement S.completion)),
      IsCompact K₀ → (∀ q ∉ K₀, b.val.val q = 0) →
      (∀ j : ℕ, AEStronglyMeasurable
        (CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric
          S.nativeAdjoint.val ASDDomains.coefficientBasis (fun _ => 1) b.val.val j) S.measure) →
      ∃ bh : ASDDomains.OrbifoldCore S.bundle S.adjoint S.atlas S.metricData.metric
        S.measure S.reference.val.val S.nativeAdjoint p k,
        bh.val.val = b.val.val ∧
        actualOriginalCoreRestriction S p 0 k (Nat.zero_le k) bh = b := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
  intro p k b K₀ hCompact hZero hMeasured
  have hLp (j : Fin (k + 1)) : MemLp
      (CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric
        S.nativeAdjoint.val ASDDomains.coefficientBasis (fun _ => 1) b.val.val j.val)
      2 S.measure :=
    (memLp_norm_iff (hMeasured j.val)).mp
      (actual_original_compact_native_smooth_jet_norm_memLp S hGeom
        b.val.val b.val.property.1 K₀ hCompact hZero j.val)
  let bh : ASDDomains.OrbifoldCore S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference.val.val S.nativeAdjoint p k :=
    ⟨⟨b.val.val, b.val.property.1, hLp⟩, b.property⟩
  refine ⟨bh, rfl, ?_⟩
  apply Subtype.ext
  apply Subtype.ext
  rfl

/-- The exact original higher target inclusion has dense range once the
original scalar and two-form jets have their actual measurability supplier.
The low dense compact-core parent is called on the same S, and the same b₀,
b₂ and self-dual F are lifted. No selected-frame substitution is made. -/
theorem same_actual_measured_target_jets_supply_the_literal_dense_inclusion
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hGeom : S.GeometryConditions) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
    (∀ (p : ℕ), p = 0 ∨ p = 2 →
      ∀ (T : ASDAdjoint.CovariantTensor S.bundle p),
        CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T →
        ∀ j : ℕ, AEStronglyMeasurable
          (CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric
            S.nativeAdjoint.val ASDDomains.coefficientBasis (fun _ => 1) T j) S.measure) →
    ∀ (m : ℕ) (hm : 1 ≤ m)
      (TY₁ : Submodule ℝ (ASDLinearization.TargetSpace S.measure 1))
      (TYm : Submodule ℝ (ASDLinearization.TargetSpace S.measure m))
      (hTY₁ : (TY₁ : Set (ASDLinearization.TargetSpace S.measure 1)) =
        ASDLinearization.TargetSet S.bundle S.adjoint S.atlas S.metricData.metric
          S.measure S.reference S.nativeAdjoint 1)
      (hTYm : (TYm : Set (ASDLinearization.TargetSpace S.measure m)) =
        ASDLinearization.TargetSet S.bundle S.adjoint S.atlas S.metricData.metric
          S.measure S.reference S.nativeAdjoint m)
      (Y : Type) [NormedAddCommGroup Y] [NormedSpace ℝ Y]
      (Ym : Type v) [NormedAddCommGroup Ym] [NormedSpace ℝ Ym]
      (IY : Y ≃L[ℝ] TY₁) (IYm : Ym ≃L[ℝ] TYm),
      DenseRange (actualOriginalTargetOrderInclusion S 1 m hm TY₁ TYm hTY₁ hTYm
        Y Ym IY IYm) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
  intro hMeasured m hm TY₁ TYm hTY₁ hTYm Y _ _ Ym _ _ IY IYm
  let R := actualOriginalTargetCarrierRestriction S 1 m hm TY₁ TYm hTY₁ hTYm
  let C₀ := ASDLinearization.ScalarCore S.bundle S.adjoint S.atlas S.metricData.metric
    S.measure S.reference S.nativeAdjoint 1
  let C₂ := ASDLinearization.TwoFormCore S.bundle S.adjoint S.atlas S.metricData.metric
    S.measure S.reference S.nativeAdjoint 1
  let Kcore : Set (ASDLinearization.TargetSpace S.measure 1) :=
    {y | ∃ (b₀ : C₀) (b₂ : C₂) (F : ASDClosedGraph.TwoForm S.bundle)
      (K₀ : Set (ASDGeometry.Complement S.completion)),
      IsCompact K₀ ∧ (∀ q ∉ K₀, b₀.val.val q = 0 ∧ b₂.val.val q = 0) ∧
      y = WithLp.toLp 2
        (ASDDomains.jetMap S.bundle S.adjoint S.atlas S.metricData.metric
          S.measure S.reference.val.val S.nativeAdjoint 0 0 b₀,
         ASDDomains.jetMap S.bundle S.adjoint S.atlas S.metricData.metric
          S.measure S.reference.val.val S.nativeAdjoint 2 0 b₂) ∧
      ∀ q, b₂.val.val q = (F q).toContinuousMultilinearMap ∧
        ASDGeometry.hodgeAt S.completion S.metricData.metric q (F q) = F q}
  have hCompactCore : closure Kcore = (TY₁ : Set (ASDLinearization.TargetSpace S.measure 1)) := by
    rw [hTY₁]
    exact OriginalASDLowTargetHasItsCompactPhysicalCoreDense.the_original_low_target_is_the_closure_of_its_actual_compact_core S
  have hSubset : Kcore ⊆ Subtype.val '' Set.range R := by
    rintro y ⟨b₀, b₂, F, K₀, hK, hZero, rfl, hF⟩
    obtain ⟨bh₀, hb₀, hR₀⟩ :=
      same_compact_original_core_lifts_when_its_actual_jets_are_measured S hGeom
        0 (m - 1) b₀ K₀ hK (fun q hq => (hZero q hq).1)
        (hMeasured 0 (Or.inl rfl) b₀.val.val b₀.val.property.1)
    obtain ⟨bh₂, hb₂, hR₂⟩ :=
      same_compact_original_core_lifts_when_its_actual_jets_are_measured S hGeom
        2 (m - 1) b₂ K₀ hK (fun q hq => (hZero q hq).2)
        (hMeasured 2 (Or.inr rfl) b₂.val.val b₂.val.property.1)
    let z : ASDLinearization.TargetSpace S.measure m := WithLp.toLp 2
      (ASDDomains.jetMap S.bundle S.adjoint S.atlas S.metricData.metric
        S.measure S.reference.val.val S.nativeAdjoint 0 (m - 1) bh₀,
       ASDDomains.jetMap S.bundle S.adjoint S.atlas S.metricData.metric
        S.measure S.reference.val.val S.nativeAdjoint 2 (m - 1) bh₂)
    have hzCore : z ∈ ASDLinearization.TargetCoreSet S.bundle S.adjoint S.atlas
        S.metricData.metric S.measure S.reference S.nativeAdjoint m := by
      refine ⟨bh₀, bh₂, F, rfl, ?_⟩
      intro q
      rw [hb₂]
      exact hF q
    have hz : z ∈ TYm := by
      change z ∈ (TYm : Set (ASDLinearization.TargetSpace S.measure m))
      rw [hTYm]
      exact subset_closure hzCore
    refine ⟨R ⟨z,hz⟩, ⟨⟨z,hz⟩, rfl⟩, ?_⟩
    change actualOriginalTargetJetRestriction S 1 m hm z = _
    rw [actual_original_target_jet_restriction_value]
    change WithLp.toLp 2
      (actualOriginalJetRestriction S 0 0 (m - 1) (Nat.zero_le _)
        (ASDDomains.jetMap S.bundle S.adjoint S.atlas S.metricData.metric S.measure
          S.reference.val.val S.nativeAdjoint 0 (m - 1) bh₀),
       actualOriginalJetRestriction S 2 0 (m - 1) (Nat.zero_le _)
        (ASDDomains.jetMap S.bundle S.adjoint S.atlas S.metricData.metric S.measure
          S.reference.val.val S.nativeAdjoint 2 (m - 1) bh₂)) = _
    rw [actual_original_core_restriction_jet_value,
      actual_original_core_restriction_jet_value, hR₀, hR₂]
  have hR : DenseRange R := by
    change Dense (Set.range R)
    rw [Subtype.dense_iff]
    exact hCompactCore.ge.trans (closure_mono hSubset)
  have hCompose := IY.symm.surjective.denseRange.comp
    (hR.comp IYm.surjective.denseRange R.continuous) IY.symm.continuous
  exact hCompose

/-- An inclusion already supplied by the same global construction is exactly
this original order restriction if it has the prescribed literal target read.
Thus a density proof for the original restriction applies to the same iY,
without selecting another inclusion or changing either target equivalence. -/
theorem same_literal_target_read_identifies_the_given_inclusion
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
    ∀ (m : ℕ) (hm : 1 ≤ m)
      (TY₁ : Submodule ℝ (ASDLinearization.TargetSpace S.measure 1))
      (TYm : Submodule ℝ (ASDLinearization.TargetSpace S.measure m))
      (hTY₁ : (TY₁ : Set (ASDLinearization.TargetSpace S.measure 1)) =
        ASDLinearization.TargetSet S.bundle S.adjoint S.atlas S.metricData.metric
          S.measure S.reference S.nativeAdjoint 1)
      (hTYm : (TYm : Set (ASDLinearization.TargetSpace S.measure m)) =
        ASDLinearization.TargetSet S.bundle S.adjoint S.atlas S.metricData.metric
          S.measure S.reference S.nativeAdjoint m)
      (Y : Type) [NormedAddCommGroup Y] [NormedSpace ℝ Y]
      (Ym : Type v) [NormedAddCommGroup Ym] [NormedSpace ℝ Ym]
      (IY : Y ≃L[ℝ] TY₁) (IYm : Ym ≃L[ℝ] TYm) (iY : Ym →L[ℝ] Y),
      (∀ y : Ym, (IY (iY y) : ASDLinearization.TargetSpace S.measure 1) =
        actualOriginalTargetJetRestriction S 1 m hm (IYm y).val) →
      iY = actualOriginalTargetOrderInclusion S 1 m hm TY₁ TYm hTY₁ hTYm
        Y Ym IY IYm := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
  intro m hm TY₁ TYm hTY₁ hTYm Y _ _ Ym _ _ IY IYm iY hLiteral
  apply ContinuousLinearMap.ext
  intro y
  apply IY.injective
  apply Subtype.ext
  exact (hLiteral y).trans
    (actual_original_target_order_inclusion_jet_value S 1 m hm TY₁ TYm
      hTY₁ hTYm Y Ym IY IYm y).symm

end KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherTargetDensityFromMeasuredJets
