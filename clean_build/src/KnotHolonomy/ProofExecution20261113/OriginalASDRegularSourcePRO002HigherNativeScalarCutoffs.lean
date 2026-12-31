import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherWeightOperators

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open OriginalASDLinearizationToNativeFredholm
open OriginalASDRegularSourcePRO002RealizationDifferentialRows
open OriginalASDRegularSourcePRO002RealizationHigherScalarReadouts
open OriginalASDRegularSourcePRO002RealizationOrderedScalarProducts
open OriginalASDRegularSourcePRO002RealizationHigherWeightCore
open OriginalASDRegularSourcePRO002RealizationScalarCoreExtension
open scoped Topology ContDiff Manifold ENNReal BigOperators
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 8192
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 200000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherNativeScalarCutoffs
universe u

/-- A smooth original orbifold scalar with bounded literal scalar jets acts
on every already admitted original rank-one core, at every fixed order.
Measurability follows from the same low target and the actual core products;
neither preferred-frame measurability nor a right inverse is assumed. -/
theorem same_bounded_smooth_orbifold_scalar_multiplies_every_original_higher_core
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
    ∀ (k : ℕ) (phi : P → ℝ)
      (hphi : ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ phi),
      ASDDomains.OrbifoldScalar S.bundle S.atlas phi →
      let Jphi := OriginalASDDataToCoulombQuotient.originalRealScalarJet
        S.metricData.metric phi hphi
      ∀ C : ℝ, 0 ≤ C →
        (∀ n, n ≤ k → ∀ (q : P)
          (alpha : Fin (CovariantSobolev.tensorRank 0 n) → Fin 4),
          ‖Jphi n q (fun i => CovariantSobolev.metricFrame S.metricData.metric q (alpha i))‖ ≤ C) →
      ∀ b : ASDDomains.OrbifoldCore S.bundle S.adjoint S.atlas S.metricData.metric
          S.measure S.reference.val.val S.nativeAdjoint 1 k,
        ∃ c : ASDDomains.OrbifoldCore S.bundle S.adjoint S.atlas S.metricData.metric
            S.measure S.reference.val.val S.nativeAdjoint 1 k,
          c.val.val = (fun q => phi q • b.val.val q) := by
  intro G P
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : MeasurableSpace P := borel P
  intro TY hTY IY targetFrame hRead k phi hphi hOrb Jphi C hC hCoeff b
  let cb : ASDAdjoint.CovariantTensor S.bundle 1 := fun q => phi q • b.val.val q
  have hSmooth : CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel cb :=
    actual_original_native_smooth_tensor_scalar_mul S 1 phi b.val.val hphi b.val.property.1
  have hOrbCb : ASDAdjoint.OrbifoldSmoothTensor S.bundle S.atlas 1 cb :=
    actual_original_orbifold_smooth_tensor_scalar_mul S 1 phi hOrb b.val.val b.property
  have hLp : ∀ j : Fin (k+1), MemLp
      (CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric
        S.nativeAdjoint.val ASDDomains.coefficientBasis (fun _ => 1) cb j) 2 S.measure := by
    have hNormalized := same_literal_scalar_product_jets_have_normalized_memLp
      S hGeom phi (fun _ => 1) b.val.val hphi b.val.property.1 k
    have hProducts : ∀ (n l : ℕ), n ≤ k → l ≤ k →
        ∀ (alpha : Fin (CovariantSobolev.tensorRank 0 n) → Fin 4)
          (idx : CovariantSobolev.JetIndex (n := 4)
            (r := ASDDomains.coefficientDimension) 1 l),
          MemLp (fun q =>
            (1 * Jphi n q (fun i => CovariantSobolev.metricFrame S.metricData.metric q (alpha i))) *
            (CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric
              S.nativeAdjoint.val ASDDomains.coefficientBasis (fun _ => 1) b.val.val l q).ofLp idx)
            2 S.measure := by
      intro n l hn hl alpha idx
      let jl : Fin (k+1) := ⟨l,Nat.lt_succ_of_le hl⟩
      let L : CovariantSobolev.JetValue (n := 4)
          (r := ASDDomains.coefficientDimension) 1 l →L[ℝ] ℝ :=
        PiLp.proj 2 (fun _ : CovariantSobolev.JetIndex (n := 4)
          (r := ASDDomains.coefficientDimension) 1 l => ℝ) idx
      let w := CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric
        S.nativeAdjoint.val ASDDomains.coefficientBasis (fun _ => 1) b.val.val l
      let c := fun q => Jphi n q
        (fun i => CovariantSobolev.metricFrame S.metricData.metric q (alpha i))
      have hMeasured : AEStronglyMeasurable (fun q => c q • L (w q)) S.measure :=
        same_smooth_scalar_tensor_multiplies_every_admitted_original_jet_measurably
          S hGeom TY hTY IY targetFrame hRead k b (CovariantSobolev.tensorRank 0 n)
          (Jphi n) (OriginalASDDataToCoulombQuotient.original_real_scalar_jet_smooth
            S.metricData.metric phi hphi n) alpha jl ℝ L
      have hBound (q : P) : ‖c q • L (w q)‖ ≤ (C * ‖L‖) * ‖w q‖ := by
        rw [norm_smul]
        exact (mul_le_mul (hCoeff n hn q alpha) (L.le_opNorm (w q))
          (norm_nonneg _) hC).trans_eq (mul_assoc C ‖L‖ ‖w q‖).symm
      have hp : MemLp (fun q => c q • L (w q)) 2 S.measure :=
        (b.val.property.2 jl).of_le_mul hMeasured (Eventually.of_forall hBound)
      change MemLp (fun q => c q * (w q).ofLp idx) 2 S.measure at hp
      simpa only [one_mul] using hp
    intro j
    simpa only [one_smul] using hNormalized hProducts j
  exact ⟨⟨⟨cb,hSmooth,hLp⟩,hOrbCb⟩,rfl⟩

/-- The same scalar core action extends boundedly on the exact original
SourceSet at every order and retains its literal zero-slot multiplier.
Actual scalar jet bounds remain explicit until supplied for the chosen
geometric cutoff; this does not admit any new source core. -/
theorem same_bounded_smooth_orbifold_scalar_acts_on_every_original_completed_source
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
    ∀ (k : ℕ)
      (SX : Submodule ℝ (ASDLinearization.SourceSpace S.measure k))
      (hSX : (SX : Set (ASDLinearization.SourceSpace S.measure k)) =
        ASDLinearization.SourceSet S.bundle S.adjoint S.atlas S.metricData.metric
          S.measure S.reference S.nativeAdjoint k)
      (phi : P → ℝ) (hphi : ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ phi),
      ASDDomains.OrbifoldScalar S.bundle S.atlas phi →
      let Jphi := OriginalASDDataToCoulombQuotient.originalRealScalarJet
        S.metricData.metric phi hphi
      ∀ (B C : ℝ), (∀ q, ‖phi q‖ ≤ B) → 0 ≤ C →
        (∀ n, n ≤ k → ∀ (q : P)
          (alpha : Fin (CovariantSobolev.tensorRank 0 n) → Fin 4),
          ‖Jphi n q (fun i => CovariantSobolev.metricFrame S.metricData.metric q (alpha i))‖ ≤ C) →
      ∃ M : SX →L[ℝ] SX,
        (∀ b : ASDLinearization.InputCore S.bundle S.adjoint S.atlas S.metricData.metric
            S.measure S.reference S.nativeAdjoint k,
          ∃ c : ASDLinearization.InputCore S.bundle S.adjoint S.atlas S.metricData.metric
              S.measure S.reference S.nativeAdjoint k,
            c.val.val = (fun q => phi q • b.val.val q) ∧
            M (actualOriginalCoreInSourceSubmodule S k SX hSX b) =
              actualOriginalCoreInSourceSubmodule S k SX hSX c) ∧
        (∀ x : SX, (fun q => (M x : ASDLinearization.SourceSpace S.measure k)
            (0 : Fin (k+1)) q) =ᵐ[S.measure]
          fun q => phi q • (x : ASDLinearization.SourceSpace S.measure k)
            (0 : Fin (k+1)) q) := by
  intro G P
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : MeasurableSpace P := borel P
  intro TY hTY IY targetFrame hRead k SX hSX phi hphi hOrb Jphi B C hB hC hCoeff
  obtain ⟨Cb,hCb,hNorm⟩ := same_literal_scalar_core_images_have_a_uniform_native_bound
    S hGeom k SX hSX phi hphi C hC hCoeff
  apply same_literal_scalar_core_action_extends_on_the_original_source
    S k SX hSX phi hphi B Cb hB
  intro b
  obtain ⟨c,hc⟩ := same_bounded_smooth_orbifold_scalar_multiplies_every_original_higher_core
    S hGeom TY hTY IY targetFrame hRead k phi hphi hOrb C hC hCoeff b
  exact ⟨c,hc,hNorm b c hc⟩

end KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherNativeScalarCutoffs
