import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherNativeScalarCutoffs
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherCompletedBodyAdmission
import KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalEndStripCutoffsMultiplyEveryNativeJetWithUniformLocalEnergy

/- Uncompiled EndTime split candidate; canonical source SHA cc0ddebea1a8eb09c2c57bbd113f91508bdb5865497fb62d546e33cb498ba9d4.
   Literal body lines 626--915; declarations and proofs below are unchanged. -/
noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open OriginalASDLinearizationToNativeFredholm
open OriginalASDRegularSourcePRO002RealizationDifferentialRows
open OriginalASDRegularSourcePRO002RealizationOrderedScalarProducts
open OriginalASDRegularSourcePRO002HigherNativeScalarCutoffs
open scoped Topology ContDiff Manifold ENNReal BigOperators InnerProductSpace
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 8192
set_option maxHeartbeats 5000000

open private jet_local_energy_of_pointwise supported_strip_bound_of_dense_core
  sum_sq_le_of_leibniz_slot_bound from
  KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalEndStripCutoffsMultiplyEveryNativeJetWithUniformLocalEnergy

namespace Pro002V004.OriginalEndHigherSupportedScalarMultipliers
universe u v

/-- A family bound on the actual scalar jets gives one supported native
multiplier bound before the family index is chosen. The operator acts on the
unchanged original SourceSet. Its all-order support and local energy estimate
come from the actual scalar-product cores and their dense completion. -/
theorem same_uniform_actual_scalar_jets_supply_supported_original_source_multipliers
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
    ∀ (TY : Submodule ℝ (ASDLinearization.TargetSpace S.measure 1))
      (hTY : (TY : Set (ASDLinearization.TargetSpace S.measure 1)) =
        ASDLinearization.TargetSet S.bundle S.adjoint S.atlas S.metricData.metric
          S.measure S.reference S.nativeAdjoint 1)
      (IY : Lp (EuclideanSpace ℝ (Fin 12)) 2 S.measure ≃L[ℝ] TY)
      (targetFrame : P → EuclideanSpace ℝ (Fin 12) →ₗᵢ[ℝ] NativePointRows),
      (∀ f : Lp (EuclideanSpace ℝ (Fin 12)) 2 S.measure,
        (fun q => WithLp.toLp 2
          ((WithLp.ofLp (IY f : ASDLinearization.TargetSpace S.measure 1)).1 0 q,
            (WithLp.ofLp (IY f : ASDLinearization.TargetSpace S.measure 1)).2 0 q))
          =ᵐ[S.measure] fun q => targetFrame q (f q)) →
    ∀ (k : ℕ) (SX : Submodule ℝ (ASDLinearization.SourceSpace S.measure k))
      (hSX : (SX : Set (ASDLinearization.SourceSpace S.measure k)) =
        ASDLinearization.SourceSet S.bundle S.adjoint S.atlas S.metricData.metric
          S.measure S.reference S.nativeAdjoint k)
      (A : Type v) (phi : A → P → ℝ)
      (hphi : ∀ a, ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ (phi a))
      (hOrb : ∀ a, ASDDomains.OrbifoldScalar S.bundle S.atlas (phi a))
      (closedStrip openStrip : A → Set P)
      (hClosed : ∀ a, IsClosed (closedStrip a))
      (hOpen : ∀ a, MeasurableSet (openStrip a))
      (hInside : ∀ a, closedStrip a ⊆ openStrip a)
      (hZero : ∀ a q, q ∉ closedStrip a → phi a q = 0)
      (hValue : ∀ a q, ‖phi a q‖ ≤ 1)
      (C : ℝ) (hC : 0 ≤ C),
      (∀ a n, n ≤ k → ∀ (q : P)
        (alpha : Fin (CovariantSobolev.tensorRank 0 n) → Fin 4),
        ‖OriginalASDDataToCoulombQuotient.originalRealScalarJet S.metricData.metric
          (phi a) (hphi a) n q
            (fun i => CovariantSobolev.metricFrame S.metricData.metric q (alpha i))‖ ≤ C) →
    ∃ D : ℝ, 0 < D ∧ ∀ a : A, ∃ M : SX →L[ℝ] SX,
      ‖M‖ ≤ D ∧
      (∀ b : ASDLinearization.InputCore S.bundle S.adjoint S.atlas S.metricData.metric
          S.measure S.reference S.nativeAdjoint k,
        ∃ c : ASDLinearization.InputCore S.bundle S.adjoint S.atlas S.metricData.metric
            S.measure S.reference S.nativeAdjoint k,
          c.val.val = (fun q => phi a q • b.val.val q) ∧
          M (actualOriginalCoreInSourceSubmodule S k SX hSX b) =
            actualOriginalCoreInSourceSubmodule S k SX hSX c) ∧
      ∀ x : SX,
        ((fun q => (M x : ASDLinearization.SourceSpace S.measure k) 0 q) =ᵐ[S.measure]
          fun q => phi a q • (x : ASDLinearization.SourceSpace S.measure k) 0 q) ∧
        (∀ j : Fin (k+1), ∀ᵐ q ∂S.measure, q ∉ openStrip a →
          (M x : ASDLinearization.SourceSpace S.measure k) j q = 0) ∧
        ‖M x‖ ^ 2 ≤ D ^ 2 * ∑ j : Fin (k+1),
          ∫ q in openStrip a, ‖(x : ASDLinearization.SourceSpace S.measure k) j q‖ ^ 2
            ∂S.measure := by
  classical
  intro G P
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : MeasurableSpace P := borel P
  letI : BorelSpace P := ⟨rfl⟩
  intro TY hTY IY targetFrame hRead k SX hSX A phi hphi hOrb
    closedStrip openStrip hClosed hOpen hInside hZero hValue C hC hCoeff
  let up := actualOriginalCoreInSourceSubmodule S k SX hSX
  let Core := ASDLinearization.InputCore S.bundle S.adjoint S.atlas S.metricData.metric
    S.measure S.reference S.nativeAdjoint k
  let d (j : Fin (k+1)) : ℝ :=
    (Fintype.card (CovariantSobolev.JetIndex (n := 4)
      (r := ASDDomains.coefficientDimension) 1 j.val) : ℝ) *
      (orderedParts (List.finRange j.val)).length * C
  have hd (j : Fin (k+1)) : 0 ≤ d j :=
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) hC
  let B : ℝ := 1 + ∑ j, d j
  have hB : 0 < B := by
    dsimp [B]
    linarith [Finset.sum_nonneg (fun j (_ : j ∈ Finset.univ) => hd j)]
  have hdB (j : Fin (k+1)) : d j ≤ B := by
    have hj : d j ≤ ∑ l, d l :=
      Finset.single_le_sum (fun l (_ : l ∈ Finset.univ) => hd l) (Finset.mem_univ j)
    dsimp [B]
    linarith
  let D : ℝ := (k+1 : ℕ) * B
  have hD : 0 < D := mul_pos (by exact_mod_cast Nat.succ_pos k) hB
  refine ⟨D,hD,?_⟩
  intro a
  obtain ⟨M,hCore,hReadM⟩ :=
    same_bounded_smooth_orbifold_scalar_acts_on_every_original_completed_source
      S hGeom TY hTY IY targetFrame hRead k SX hSX (phi a) (hphi a) (hOrb a)
      1 C (hValue a) hC (hCoeff a)
  have hCoreSupport (b c : Core) (hc : c.val.val = (fun q => phi a q • b.val.val q))
      (j : Fin (k+1)) : ∀ᵐ q ∂S.measure, q ∉ openStrip a →
        (up c : ASDLinearization.SourceSpace S.measure k) j q = 0 := by
    filter_upwards [(c.val.property.2 j).coeFn_toLp] with q hq hqOut
    change (ASDDomains.jetMap S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint 1 k c) j q = _
    change (ASDDomains.jetMap S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint 1 k c) j q = _ at hq
    rw [hq]
    apply actual_native_weighted_jet_zero_off_closed_support ASDAdjoint.AdjointModel
      S.metricData.metric S.nativeAdjoint.val ASDDomains.coefficientBasis (fun _ => 1)
      c.val.val (closedStrip a) (hClosed a)
    · intro z hz
      rw [hc]
      change phi a z • b.val.val z = 0
      rw [hZero a z hz]
      exact zero_smul ℝ (b.val.val z)
    · exact fun hqIn => hqOut (hInside a hqIn)
  have hCoreEnergy (b c : Core) (hc : c.val.val = (fun q => phi a q • b.val.val q)) :
      ‖up c‖ ^ 2 ≤ D ^ 2 * ∑ j : Fin (k+1),
        ∫ q in openStrip a, ‖(up b : ASDLinearization.SourceSpace S.measure k) j q‖ ^ 2
          ∂S.measure := by
    refine jet_local_energy_of_pointwise (μ := S.measure) (s := openStrip a) (ι := Fin (k+1)) (F := fun j : Fin (k+1) => CovariantSobolev.JetValue (n := 4) (r := ASDDomains.coefficientDimension) 1 j.val) (hOpen a)
      (up b).val (up c).val D ?_ ?_
    · have hbRead : ∀ᵐ q ∂S.measure, ∀ j : Fin (k+1),
          (up b : ASDLinearization.SourceSpace S.measure k) j q =
            CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric
              S.nativeAdjoint.val ASDDomains.coefficientBasis (fun _ => 1) b.val.val j q :=
        ae_all_iff.mpr (fun j => (b.val.property.2 j).coeFn_toLp)
      have hcRead : ∀ᵐ q ∂S.measure, ∀ j : Fin (k+1),
          (up c : ASDLinearization.SourceSpace S.measure k) j q =
            CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric
              S.nativeAdjoint.val ASDDomains.coefficientBasis (fun _ => 1) c.val.val j q :=
        ae_all_iff.mpr (fun j => (c.val.property.2 j).coeFn_toLp)
      apply ae_restrict_of_ae
      filter_upwards [hbRead,hcRead] with q hbq hcq
      have hSlots (j : Fin (k+1)) :
          ‖(up c : ASDLinearization.SourceSpace S.measure k) j q‖ ≤
            B * ∑ l : Fin (k+1), ‖(up b : ASDLinearization.SourceSpace S.measure k) l q‖ := by
        have h := same_literal_scalar_product_jets_have_the_actual_uniform_pointwise_bound
          S hGeom (phi a) (fun _ => 1) b.val.val (hphi a) b.val.property.1 k
          C hC (by simpa only [one_mul] using hCoeff a) j q
        simp only [one_smul] at h
        rw [hcq j,hc]
        refine h.trans ?_
        have hSum : (∑ l : Fin (k+1), ‖CovariantSobolev.weightedJet ASDAdjoint.AdjointModel
            S.metricData.metric S.nativeAdjoint.val ASDDomains.coefficientBasis
            (fun _ => 1) b.val.val l q‖) =
            ∑ l : Fin (k+1), ‖(up b : ASDLinearization.SourceSpace S.measure k) l q‖ :=
          Finset.sum_congr rfl (fun l _ => congrArg norm (hbq l).symm)
        rw [hSum]
        exact mul_le_mul_of_nonneg_right (hdB j) (Finset.sum_nonneg (fun l _ => norm_nonneg _))
      simpa only [Fintype.card_fin] using sum_sq_le_of_leibniz_slot_bound
        (fun j : Fin (k+1) => ‖(up b : ASDLinearization.SourceSpace S.measure k) j q‖)
        (fun j : Fin (k+1) => ‖(up c : ASDLinearization.SourceSpace S.measure k) j q‖)
        B (fun j => norm_nonneg _) (fun j => norm_nonneg _) hB.le hSlots
    · intro j
      have h := hCoreSupport b c hc j
      filter_upwards [ae_restrict_of_ae h,ae_restrict_mem (hOpen a).compl] with q hq hqOut
      exact hq hqOut
  have hEnergyM (b : Core) :
      ‖M (up b)‖ ^ 2 ≤ D ^ 2 * ∑ j : Fin (k+1),
        ∫ q in openStrip a, ‖(up b : ASDLinearization.SourceSpace S.measure k) j q‖ ^ 2
          ∂S.measure := by
    obtain ⟨c,hc,hM⟩ := hCore b
    rw [hM]
    exact hCoreEnergy b c hc
  have hSupportM (b : Core) (j : Fin (k+1)) :
      ∀ᵐ q ∂S.measure, q ∉ openStrip a →
        (M (up b) : ASDLinearization.SourceSpace S.measure k) j q = 0 := by
    obtain ⟨c,hc,hM⟩ := hCore b
    rw [hM]
    exact hCoreSupport b c hc j
  obtain ⟨hNorm,hAll⟩ := supported_strip_bound_of_dense_core (μ := S.measure) (s := openStrip a) (ι := Fin (k+1)) (F := fun j : Fin (k+1) => CovariantSobolev.JetValue (n := 4) (r := ASDDomains.coefficientDimension) 1 j.val) (Core := Core)
    (hOpen a) SX up (actual_original_core_in_source_submodule_denseRange S k SX hSX)
    M D hD.le hEnergyM hSupportM
  exact ⟨M,hNorm,hCore,fun x => ⟨hReadM x,(hAll x).1,(hAll x).2⟩⟩

/-- The same bound stated on physical unit vectors supplies the actual CFC coefficients. -/
theorem same_uniform_physical_scalar_jet_bounds_supply_supported_original_source_multipliers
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
    ∀ (TY : Submodule ℝ (ASDLinearization.TargetSpace S.measure 1))
      (hTY : (TY : Set (ASDLinearization.TargetSpace S.measure 1)) =
        ASDLinearization.TargetSet S.bundle S.adjoint S.atlas S.metricData.metric
          S.measure S.reference S.nativeAdjoint 1)
      (IY : Lp (EuclideanSpace ℝ (Fin 12)) 2 S.measure ≃L[ℝ] TY)
      (targetFrame : P → EuclideanSpace ℝ (Fin 12) →ₗᵢ[ℝ] NativePointRows),
      (∀ f : Lp (EuclideanSpace ℝ (Fin 12)) 2 S.measure,
        (fun q => WithLp.toLp 2
          ((WithLp.ofLp (IY f : ASDLinearization.TargetSpace S.measure 1)).1 0 q,
            (WithLp.ofLp (IY f : ASDLinearization.TargetSpace S.measure 1)).2 0 q))
          =ᵐ[S.measure] fun q => targetFrame q (f q)) →
    ∀ (k : ℕ) (SX : Submodule ℝ (ASDLinearization.SourceSpace S.measure k))
      (hSX : (SX : Set (ASDLinearization.SourceSpace S.measure k)) =
        ASDLinearization.SourceSet S.bundle S.adjoint S.atlas S.metricData.metric
          S.measure S.reference S.nativeAdjoint k)
      (A : Type v) (phi : A → P → ℝ)
      (hphi : ∀ a, ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ (phi a))
      (hOrb : ∀ a, ASDDomains.OrbifoldScalar S.bundle S.atlas (phi a))
      (closedStrip openStrip : A → Set P)
      (hClosed : ∀ a, IsClosed (closedStrip a))
      (hOpen : ∀ a, MeasurableSet (openStrip a))
      (hInside : ∀ a, closedStrip a ⊆ openStrip a)
      (hZero : ∀ a q, q ∉ closedStrip a → phi a q = 0)
      (hValue : ∀ a q, ‖phi a q‖ ≤ 1)
      (C : ℝ) (hC : 0 ≤ C),
      (∀ a n, n ≤ k → ∀ (q : P)
        (v : Fin (CovariantSobolev.tensorRank 0 n) → TangentSpace (𝓡 4) q),
        (∀ i, S.metricData.metric.tensor q (v i) (v i) ≤ 1) →
        ‖OriginalASDDataToCoulombQuotient.originalRealScalarJet S.metricData.metric
          (phi a) (hphi a) n q v‖ ≤ C) →
    ∃ D : ℝ, 0 < D ∧ ∀ a : A, ∃ M : SX →L[ℝ] SX,
      ‖M‖ ≤ D ∧
      (∀ b : ASDLinearization.InputCore S.bundle S.adjoint S.atlas S.metricData.metric
          S.measure S.reference S.nativeAdjoint k,
        ∃ c : ASDLinearization.InputCore S.bundle S.adjoint S.atlas S.metricData.metric
            S.measure S.reference S.nativeAdjoint k,
          c.val.val = (fun q => phi a q • b.val.val q) ∧
          M (actualOriginalCoreInSourceSubmodule S k SX hSX b) =
            actualOriginalCoreInSourceSubmodule S k SX hSX c) ∧
      ∀ x : SX,
        ((fun q => (M x : ASDLinearization.SourceSpace S.measure k) 0 q) =ᵐ[S.measure]
          fun q => phi a q • (x : ASDLinearization.SourceSpace S.measure k) 0 q) ∧
        (∀ j : Fin (k+1), ∀ᵐ q ∂S.measure, q ∉ openStrip a →
          (M x : ASDLinearization.SourceSpace S.measure k) j q = 0) ∧
        ‖M x‖ ^ 2 ≤ D ^ 2 * ∑ j : Fin (k+1),
          ∫ q in openStrip a, ‖(x : ASDLinearization.SourceSpace S.measure k) j q‖ ^ 2
            ∂S.measure := by
  classical
  intro G P
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : MeasurableSpace P := borel P
  letI : BorelSpace P := ⟨rfl⟩
  intro TY hTY IY targetFrame hRead k SX hSX A phi hphi hOrb
    closedStrip openStrip hClosed hOpen hInside hZero hValue C hC hCoeff
  have hUnit (q : P) (i : Fin 4) :
      S.metricData.metric.tensor q (CovariantSobolev.metricFrame S.metricData.metric q i)
        (CovariantSobolev.metricFrame S.metricData.metric q i) = 1 := by
    let b := CFCMetricReadout.originalMetricONB S.metricData.metric q
    let tn := PhysicalTangentMetric.PhysicalTangent.toNative S.metricData.metric q
    have hb (l : Fin 4) : tn (b l) = CovariantSobolev.metricFrame S.metricData.metric q l := by
      simp [b,tn,CFCMetricReadout.originalMetricONB_full_value]
    rw [← hb i]
    change ⟪b i,b i⟫_ℝ = 1
    simpa using b.inner_eq_ite i i
  exact same_uniform_actual_scalar_jets_supply_supported_original_source_multipliers
    S hGeom TY hTY IY targetFrame hRead k SX hSX A phi hphi hOrb
      closedStrip openStrip hClosed hOpen hInside hZero hValue C hC
      (fun a n hn q alpha => hCoeff a n hn q
        (fun i => CovariantSobolev.metricFrame S.metricData.metric q (alpha i))
        (fun i => (hUnit q (alpha i)).le))

end Pro002V004.OriginalEndHigherSupportedScalarMultipliers
end

