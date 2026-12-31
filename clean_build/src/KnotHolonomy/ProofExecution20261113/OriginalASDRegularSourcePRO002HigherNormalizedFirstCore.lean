import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherOrderedTensorProducts
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherNativeOperators
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherNativeTupleBound
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002RealizationHigherScalarReadouts
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002RealizationFirstOrderBounds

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

section NormalizedFirstFragment1
/- Actual reciprocal-normalized first tensor admission using the same existing
rank-one core. Source-only until separately checked. -/
namespace KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002RealizationHigherNormalizedFirstCore

open OriginalASDRegularSourcePRO002RealizationOrderedScalarProducts
open OriginalASDRegularSourcePRO002RealizationHigherScalarReadouts
open OriginalASDRegularSourcePRO002RealizationHigherFirstJetShift
open OriginalASDRegularSourcePRO002RealizationDifferentialRows

universe u

/-- The original first tensor, normalized by the reciprocal of the same
positive scalar, enters the unchanged rank-two native core. Its measurable
products are read from the actual next slots of the same admitted one-form. -/
theorem same_normalized_first_tensor_enters_the_original_rank_two_core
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
    ∀ (k : ℕ) (φ : P → ℝ) (hpos : ∀ q, 0 < φ q)
      (hiφ : ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ (fun q => (φ q)⁻¹)),
      ASDDomains.OrbifoldScalar S.bundle S.atlas (fun q => (φ q)⁻¹) →
      let Jiφ := OriginalASDDataToCoulombQuotient.originalRealScalarJet
        S.metricData.metric (fun q => (φ q)⁻¹) hiφ;
      (∀ n, n ≤ k → ∃ C : ℝ, 0 ≤ C ∧ ∀ (q : P)
          (α : Fin (CovariantSobolev.tensorRank 0 n) → Fin 4),
        ‖φ q * Jiφ n q (fun i => CovariantSobolev.metricFrame S.metricData.metric q (α i))‖ ≤ C) →
      ∀ (b : ASDDomains.OrbifoldCore S.bundle S.adjoint S.atlas S.metricData.metric S.measure
        S.reference.val.val S.nativeAdjoint 1 (k+1)),
      (∀ j : Fin (k+1+1), MemLp (fun q => (φ q)⁻¹ •
        CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric
          S.nativeAdjoint.val ASDDomains.coefficientBasis (fun _ => 1) b.val.val j q) 2 S.measure) →
      ∃ U : ASDDomains.OrbifoldCore S.bundle S.adjoint S.atlas S.metricData.metric S.measure
          S.reference.val.val S.nativeAdjoint 2 k,
        U.val.val = fun q => (φ q)⁻¹ •
          AdjointHigherCovariantJets.smoothJetTensor S.bundle S.adjoint S.metricData.metric
            S.reference.val.val S.nativeAdjoint b.val.val b.val.property.1 1 q := by
  intro G P
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : MeasurableSpace P := borel P
  intro TY hTY IY targetFrame hRead k φ hpos hiφ hiOrb Jiφ hBound b hNormalized
  let T : ASDAdjoint.CovariantTensor S.bundle 2 :=
    AdjointHigherCovariantJets.smoothJetTensor S.bundle S.adjoint S.metricData.metric
      S.reference.val.val S.nativeAdjoint b.val.val b.val.property.1 1
  obtain ⟨hTsmooth,hTorb,hShift⟩ := same_actual_first_tensor_has_exact_shifted_native_jets
    S hGeom b.val.val b.val.property.1 b.property
  have hTLp := same_actual_first_tensor_inherits_every_normalized_L2_slot
    S hGeom k b (fun q => (φ q)⁻¹) hNormalized
  let U : ASDAdjoint.CovariantTensor S.bundle 2 := fun q => (φ q)⁻¹ • T q
  have hUsmooth : CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel U :=
    actual_original_native_smooth_tensor_scalar_mul S 2 (fun q => (φ q)⁻¹) T hiφ hTsmooth
  have hUorb : ASDAdjoint.OrbifoldSmoothTensor S.bundle S.atlas 2 U :=
    actual_original_orbifold_smooth_tensor_scalar_mul S 2 (fun q => (φ q)⁻¹) hiOrb T hTorb
  have hULp (j : Fin (k+1)) : MemLp
      (CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric
        S.nativeAdjoint.val ASDDomains.coefficientBasis (fun _ => 1) U j) 2 S.measure := by
    have h := same_literal_scalar_product_all_rank_jets_have_normalized_memLp
      S hGeom 2 (fun q => (φ q)⁻¹) (fun _ => 1) T hiφ hTsmooth k
    apply (show MemLp (fun q => (1 : ℝ) •
        CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric
          S.nativeAdjoint.val ASDDomains.coefficientBasis (fun _ => 1) U j q)
        2 S.measure → MemLp
        (CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric
          S.nativeAdjoint.val ASDDomains.coefficientBasis (fun _ => 1) U j) 2 S.measure
      from by intro h; simpa only [one_smul] using h)
    apply h
    intro n l hn hl α idx
    let z : Fin (k+1+1) := ⟨1+l, by omega⟩
    let zl : Fin (k+1) := ⟨l, by omega⟩
    let E := (sameFirstJetShift l).toContinuousLinearEquiv.toContinuousLinearMap
    let L : CovariantSobolev.JetValue (n := 4) (r := ASDDomains.coefficientDimension)
        1 z.val →L[ℝ] ℝ :=
      (PiLp.proj 2 (fun _ : CovariantSobolev.JetIndex (n := 4)
        (r := ASDDomains.coefficientDimension) 2 l => ℝ) idx).comp E
    have hScalar := same_smooth_scalar_tensor_multiplies_every_admitted_original_jet_measurably
      S hGeom TY hTY IY targetFrame hRead (k+1) b
        (CovariantSobolev.tensorRank 0 n) (Jiφ n)
        (OriginalASDDataToCoulombQuotient.original_real_scalar_jet_smooth
          S.metricData.metric (fun q => (φ q)⁻¹) hiφ n) α z ℝ L
    let a := fun q => Jiφ n q (fun i => CovariantSobolev.metricFrame S.metricData.metric q (α i))
    let v := CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric
      S.nativeAdjoint.val ASDDomains.coefficientBasis (fun _ => 1) T l
    have hMeas : AEStronglyMeasurable (fun q => (1 * a q) * (v q).ofLp idx) S.measure := by
      apply hScalar.congr
      filter_upwards [] with q
      change a q * sameFirstJetShift l
          (CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric
            S.nativeAdjoint.val ASDDomains.coefficientBasis (fun _ => 1) b.val.val (1+l) q) idx = _
      rw [hShift l q]
      simp only [one_mul, v, T]
    obtain ⟨C,hC,hCbound⟩ := hBound n hn
    apply (hTLp zl).of_le_mul hMeas
    filter_upwards [] with q
    have hEq : (1 * a q) * (v q).ofLp idx =
        (φ q * a q) * ((φ q)⁻¹ • v q).ofLp idx := by
      simp only [PiLp.smul_apply, smul_eq_mul, one_mul]
      field_simp [ne_of_gt (hpos q)] <;> ring
    rw [hEq, norm_mul]
    exact mul_le_mul (hCbound q α) (PiLp.norm_apply_le _ _)
      (norm_nonneg _) hC
  exact ⟨⟨⟨U,hUsmooth,hULp⟩,hUorb⟩,rfl⟩

end KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002RealizationHigherNormalizedFirstCore

end NormalizedFirstFragment1

section NormalizedFirstFragment2
/- Uniform actual-core estimate for reciprocal-normalized first tensors.
Source-only until checked together with its exact all-order suppliers. -/
namespace KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002RealizationHigherNormalizedFirstCore

open OriginalASDRegularSourcePRO002RealizationOrderedScalarProducts
open OriginalASDRegularSourcePRO002RealizationHigherFirstJetShift
open OriginalASDRegularSourcePRO002RealizationFiniteJetBound

universe u

/-- Both normalized scalar jet families control the same physical normalized
first tensor in the unchanged higher native norm, uniformly in the input core. -/
theorem same_normalized_first_tensor_has_a_uniform_original_core_bound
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
    ∀ (k : ℕ) (φ : P → ℝ) (hpos : ∀ q, 0 < φ q)
      (hφ : ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ φ)
      (hiφ : ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ (fun q => (φ q)⁻¹)),
      let Jφ := OriginalASDDataToCoulombQuotient.originalRealScalarJet S.metricData.metric φ hφ;
      let Jiφ := OriginalASDDataToCoulombQuotient.originalRealScalarJet
        S.metricData.metric (fun q => (φ q)⁻¹) hiφ;
      ∀ C : ℝ, 0 ≤ C →
      (∀ n, n ≤ k+1 → ∀ (q : P)
          (α : Fin (CovariantSobolev.tensorRank 0 n) → Fin 4),
        ‖(φ q)⁻¹ * Jφ n q (fun i => CovariantSobolev.metricFrame S.metricData.metric q (α i))‖ ≤ C) →
      (∀ n, n ≤ k → ∀ (q : P)
          (α : Fin (CovariantSobolev.tensorRank 0 n) → Fin 4),
        ‖φ q * Jiφ n q (fun i => CovariantSobolev.metricFrame S.metricData.metric q (α i))‖ ≤ C) →
      ∃ D : ℝ, 0 ≤ D ∧
      ∀ (b cb : ASDDomains.OrbifoldCore S.bundle S.adjoint S.atlas S.metricData.metric S.measure
          S.reference.val.val S.nativeAdjoint 1 (k+1))
        (U : ASDDomains.OrbifoldCore S.bundle S.adjoint S.atlas S.metricData.metric S.measure
          S.reference.val.val S.nativeAdjoint 2 k),
        cb.val.val = (fun q => φ q • b.val.val q) →
        U.val.val = (fun q => (φ q)⁻¹ •
          AdjointHigherCovariantJets.smoothJetTensor S.bundle S.adjoint S.metricData.metric
            S.reference.val.val S.nativeAdjoint cb.val.val cb.val.property.1 1 q) →
        ‖ASDDomains.jetMap S.bundle S.adjoint S.atlas S.metricData.metric S.measure
          S.reference.val.val S.nativeAdjoint 2 k U‖ ≤
          D * ‖ASDDomains.jetMap S.bundle S.adjoint S.atlas S.metricData.metric S.measure
            S.reference.val.val S.nativeAdjoint 1 (k+1) b‖ := by
  classical
  intro G P
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : MeasurableSpace P := borel P
  intro k φ hpos hφ hiφ Jφ Jiφ C hC hPlus hMinus
  let Din (n : ℕ) : ℝ :=
    (Fintype.card (CovariantSobolev.JetIndex (n := 4)
      (r := ASDDomains.coefficientDimension) 1 n) : ℝ) *
      (orderedParts (List.finRange n)).length * C
  let Dout (n : ℕ) : ℝ :=
    (Fintype.card (CovariantSobolev.JetIndex (n := 4)
      (r := ASDDomains.coefficientDimension) 2 n) : ℝ) *
      (orderedParts (List.finRange n)).length * C
  have hDin (n : ℕ) : 0 ≤ Din n :=
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) hC
  have hDout (n : ℕ) : 0 ≤ Dout n :=
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) hC
  let Dsum := ∑ l : Fin (k+1), Din (1+l.val)
  have hDsum : 0 ≤ Dsum := Finset.sum_nonneg (fun l _ => hDin (1+l.val))
  let E (i : Fin (k+1+1)) := CovariantSobolev.JetValue (n := 4)
    (r := ASDDomains.coefficientDimension) 1 i.val
  let F (j : Fin (k+1)) := CovariantSobolev.JetValue (n := 4)
    (r := ASDDomains.coefficientDimension) 2 j.val
  obtain ⟨D,hD,hBound⟩ := same_finite_native_jetwise_bounds_control_the_whole_tuple
    (E := E) (F := F) S.measure (fun j => Dout j.val * Dsum)
      (fun j => mul_nonneg (hDout j.val) hDsum)
  refine ⟨D,hD,?_⟩
  intro b cb U hc hU
  let T : ASDAdjoint.CovariantTensor S.bundle 2 :=
    AdjointHigherCovariantJets.smoothJetTensor S.bundle S.adjoint S.metricData.metric
      S.reference.val.val S.nativeAdjoint cb.val.val cb.val.property.1 1
  obtain ⟨hTsmooth,_hTorb,hShift⟩ := same_actual_first_tensor_has_exact_shifted_native_jets
    S hGeom cb.val.val cb.val.property.1 cb.property
  let total (q : P) := ∑ i : Fin (k+1+1),
    ‖CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric
      S.nativeAdjoint.val ASDDomains.coefficientBasis (fun _ => 1) b.val.val i q‖
  have hFirst (l : Fin (k+1)) (q : P) :
      ‖(φ q)⁻¹ • CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric
        S.nativeAdjoint.val ASDDomains.coefficientBasis (fun _ => 1) T l q‖ ≤
          Din (1+l.val) * total q := by
    let z : Fin (k+1+1) := ⟨1+l.val, by omega⟩
    have h := same_literal_scalar_product_jets_have_the_actual_uniform_pointwise_bound
      S hGeom φ (fun q => (φ q)⁻¹) b.val.val hφ b.val.property.1 (k+1) C hC hPlus z q
    change ‖(φ q)⁻¹ • CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric
      S.nativeAdjoint.val ASDDomains.coefficientBasis (fun _ => 1) T l.val q‖ ≤ _
    rw [← hShift l.val q, ← map_smul, (sameFirstJetShift l.val).norm_map]
    rw [hc]
    exact h
  have hPoint (j : Fin (k+1)) (q : P) :
      ‖CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric
        S.nativeAdjoint.val ASDDomains.coefficientBasis (fun _ => 1) U.val.val j q‖ ≤
          (Dout j.val * Dsum) * total q := by
    have h := same_literal_all_rank_scalar_product_jets_have_the_actual_normalized_pointwise_bound
      S hGeom 2 (fun q => (φ q)⁻¹) (fun _ => 1) φ (fun q => (φ q)⁻¹)
        (fun q => mul_inv_cancel₀ (ne_of_gt (hpos q))) T hiφ hTsmooth k C hC hMinus j q
    simp only [one_smul] at h
    rw [hU]
    refine h.trans ?_
    have hSum : (∑ l : Fin (k+1),
        ‖(φ q)⁻¹ • CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric
          S.nativeAdjoint.val ASDDomains.coefficientBasis (fun _ => 1) T l q‖) ≤
          Dsum * total q := by
      calc
        _ ≤ ∑ l : Fin (k+1), Din (1+l.val) * total q :=
          Finset.sum_le_sum (fun l _ => hFirst l q)
        _ = _ := (Finset.sum_mul _ _ _).symm
    exact (mul_le_mul_of_nonneg_left hSum (hDout j.val)).trans_eq
      (mul_assoc (Dout j.val) Dsum (total q)).symm
  apply hBound
  intro j
  have hbRead : ∀ᵐ q ∂S.measure, ∀ i : Fin (k+1+1),
      (ASDDomains.jetMap S.bundle S.adjoint S.atlas S.metricData.metric S.measure
        S.reference.val.val S.nativeAdjoint 1 (k+1) b) i q =
        CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric
          S.nativeAdjoint.val ASDDomains.coefficientBasis (fun _ => 1) b.val.val i q :=
    ae_all_iff.mpr (fun i => (b.val.property.2 i).coeFn_toLp)
  filter_upwards [hbRead, (U.val.property.2 j).coeFn_toLp] with q hbq hUq
  change ‖(ASDDomains.jetMap S.bundle S.adjoint S.atlas S.metricData.metric S.measure
    S.reference.val.val S.nativeAdjoint 2 k U) j q‖ ≤ _
  change (ASDDomains.jetMap S.bundle S.adjoint S.atlas S.metricData.metric S.measure
    S.reference.val.val S.nativeAdjoint 2 k U) j q = _ at hUq
  erw [hUq]
  refine (hPoint j q).trans_eq ?_
  apply congrArg ((Dout j.val * Dsum) * ·)
  exact Finset.sum_congr rfl (fun i _ => congrArg norm (hbq i).symm)

end KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002RealizationHigherNormalizedFirstCore

end NormalizedFirstFragment2

section NormalizedFirstFragment3
/- Exact regular SOURCE call for the normalized higher principal tensor.
Source-only until its suppliers and this consumer pass the same gate. -/
namespace KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002RealizationHigherNormalizedFirstCore

open OriginalASDRegularSourcePRO002HigherWeightCoordinates
open OriginalASDRegularSourcePRO002RealizationHigherWeightCore
open OriginalASDRegularSourcePRO002RealizationFirstOrderBounds
open OriginalASDRegularSourcePRO002RealizationDifferentialRows

universe u

/-- The same regular SOURCE supplies the original normalized principal
rank-two core and a bound uniform over every original high source core. -/
theorem same_regular_source_constructs_its_bounded_original_normalized_first_cores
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
    ∀ (isR : Bool → Prop),
      KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions S isR →
      ∀ (endRegion : Bool → Set P),
        (∀ e, IsOpen (endRegion e)) →
        (∀ e q, q ∈ endRegion e ↔
          ∃ (z : KnotHolonomy.Dots.Development.ImmersedCobordism.UnitS3 × Completion.PositiveTime)
            (hz : ASDGeometry.openEndMap (d := disk) e z ∉ Set.range (Completion.surfaceMap disk)),
            1 < z.2.val ∧ ASDGeometry.endPoint G e z hz = q) →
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
    ∀ k : ℕ, ∃ D : ℝ, 0 ≤ D ∧
      ∀ b : ASDDomains.OrbifoldCore S.bundle S.adjoint S.atlas S.metricData.metric S.measure
          S.reference.val.val S.nativeAdjoint 1 (k+1),
      ∃ (cb : ASDDomains.OrbifoldCore S.bundle S.adjoint S.atlas S.metricData.metric S.measure
          S.reference.val.val S.nativeAdjoint 1 (k+1))
        (U : ASDDomains.OrbifoldCore S.bundle S.adjoint S.atlas S.metricData.metric S.measure
          S.reference.val.val S.nativeAdjoint 2 k),
        cb.val.val = (fun q => S.weight q • b.val.val q) ∧
        U.val.val = (fun q => (S.weight q)⁻¹ •
          AdjointHigherCovariantJets.smoothJetTensor S.bundle S.adjoint S.metricData.metric
            S.reference.val.val S.nativeAdjoint cb.val.val cb.val.property.1 1 q) ∧
        ‖ASDDomains.jetMap S.bundle S.adjoint S.atlas S.metricData.metric S.measure
          S.reference.val.val S.nativeAdjoint 2 k U‖ ≤
          D * ‖ASDDomains.jetMap S.bundle S.adjoint S.atlas S.metricData.metric S.measure
            S.reference.val.val S.nativeAdjoint 1 (k+1) b‖ := by
  classical
  intro G P
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : MeasurableSpace P := borel P
  intro isR hRegular endRegion hOpen hRegion TY hTY IY targetFrame hRead k
  obtain ⟨hφ,hiφ,hAll⟩ := same_regular_source_bounds_every_original_normalized_scalar_jet_coordinate
    S hGeom isR hRegular endRegion hOpen hRegion
  obtain ⟨_hEnd,hPositive,_⟩ :=
    OriginalASDRegularSourcePRO002Realizations.regular_source_has_the_actual_all_order_weight_and_reciprocal_bounds
      S hGeom isR hRegular endRegion hOpen hRegion
  choose Cn hCn hCoef using hAll
  let C : ℝ := ∑ n : Fin (k+1+1), Cn n.val
  have hC : 0 ≤ C := Finset.sum_nonneg (fun n _ => (hCn n.val).le)
  have hCnC (n : ℕ) (hn : n ≤ k+1) : Cn n ≤ C :=
    Finset.single_le_sum (fun l _ => (hCn l.val).le)
      (Finset.mem_univ (⟨n, Nat.lt_succ_of_le hn⟩ : Fin (k+1+1)))
  have hp (n : ℕ) (hn : n ≤ k+1) (q : P)
      (α : Fin (CovariantSobolev.tensorRank 0 n) → Fin 4) :=
    (hCoef n q α).1.trans (hCnC n hn)
  have hm (n : ℕ) (hn : n ≤ k) (q : P)
      (α : Fin (CovariantSobolev.tensorRank 0 n) → Fin 4) :=
    (hCoef n q α).2.trans (hCnC n (by omega))
  obtain ⟨D,hD,hNorm⟩ := same_normalized_first_tensor_has_a_uniform_original_core_bound
    S hGeom k S.weight hPositive hφ hiφ C hC hp hm
  refine ⟨D,hD,?_⟩
  intro b
  obtain ⟨cb,hcb,hNormalized⟩ := same_regular_weight_multiplies_every_original_rank_one_core
    S hGeom isR hRegular endRegion hOpen hRegion TY hTY IY targetFrame hRead (k+1) b
  obtain ⟨U,hU⟩ := same_normalized_first_tensor_enters_the_original_rank_two_core
    S hGeom TY hTY IY targetFrame hRead k S.weight hPositive hiφ
      (same_regular_weight_and_reciprocal_are_original_orbifold_scalars S isR hRegular).2
      (fun n hn => ⟨C,hC,hm n hn⟩) cb hNormalized
  exact ⟨cb,U,hcb,hU,hNorm b cb U hcb hU⟩

end KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002RealizationHigherNormalizedFirstCore

end NormalizedFirstFragment3

end
