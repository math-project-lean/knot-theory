import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002NativeCutoffRows

noncomputable section
open Set Function Filter MeasureTheory Manifold Bundle ContinuousLinearMap
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm
open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002RealizationIntrinsicPairings
open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002NativeCutoffRows
open scoped Topology Manifold ContDiff
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 200000
set_option linter.style.haveILetI false

namespace KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002OrdinaryNativeCutoffUniqueness
universe u

/-- The scalar action on the unchanged original InputCore determines its
bounded cutoff on the unchanged SourceSet. In particular separate geometric
and compact-commutator constructions cannot supply different native cutoffs
when they have this same literal core action. -/
theorem same_original_scalar_core_action_determines_its_native_cutoff
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
    ∀ (SX : Submodule ℝ (ASDLinearization.SourceSpace S.measure 1))
      (hSX : (SX : Set _) = ASDLinearization.SourceSet S.bundle S.adjoint S.atlas
        S.metricData.metric S.measure S.reference S.nativeAdjoint 1)
      (χ : ASDGeometry.Complement S.completion → ℝ)
      (M₁ M₂ : SX →L[ℝ] SX),
      (∀ b : ASDLinearization.InputCore S.bundle S.adjoint S.atlas S.metricData.metric
          S.measure S.reference S.nativeAdjoint 1,
        ∃ bχ : ASDLinearization.InputCore S.bundle S.adjoint S.atlas S.metricData.metric
            S.measure S.reference S.nativeAdjoint 1,
          bχ.val.val = (fun q => χ q • b.val.val q) ∧
          M₁ (actualOriginalCoreInSourceSubmodule S 1 SX hSX b) =
            actualOriginalCoreInSourceSubmodule S 1 SX hSX bχ) →
      (∀ b : ASDLinearization.InputCore S.bundle S.adjoint S.atlas S.metricData.metric
          S.measure S.reference S.nativeAdjoint 1,
        ∃ bχ : ASDLinearization.InputCore S.bundle S.adjoint S.atlas S.metricData.metric
            S.measure S.reference S.nativeAdjoint 1,
          bχ.val.val = (fun q => χ q • b.val.val q) ∧
          M₂ (actualOriginalCoreInSourceSubmodule S 1 SX hSX b) =
            actualOriginalCoreInSourceSubmodule S 1 SX hSX bχ) →
      M₁ = M₂ := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
  intro SX hSX χ M₁ M₂ hM₁ hM₂
  let up := actualOriginalCoreInSourceSubmodule S 1 SX hSX
  have hDense : DenseRange up :=
    actual_original_core_in_source_submodule_denseRange S 1 SX hSX
  have hOn (b : ASDLinearization.InputCore S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference S.nativeAdjoint 1) : M₁ (up b) = M₂ (up b) := by
    obtain ⟨b₁, hTensor₁, h₁⟩ := hM₁ b
    obtain ⟨b₂, hTensor₂, h₂⟩ := hM₂ b
    have hCore : b₁ = b₂ := Subtype.ext (Subtype.ext (hTensor₁.trans hTensor₂.symm))
    change M₁ (up b) = up b₁ at h₁
    change M₂ (up b) = up b₂ at h₂
    exact h₁.trans ((congrArg up hCore).trans h₂.symm)
  have hClosed : IsClosed {x : SX | M₁ x = M₂ x} :=
    isClosed_eq M₁.continuous M₂.continuous
  apply ContinuousLinearMap.ext
  intro x
  exact closure_minimal (range_subset_iff.mpr hOn) hClosed (hDense x)

/-- The existing original compact commutator applies to any construction of
this exact native cutoff, including the cutoff used by the ordinary physical
left estimate. The conclusion keeps its actual target cutoff and factorization
through the original physical compact read. -/
theorem same_given_native_cutoff_has_the_original_compact_commutator
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hGeom : S.GeometryConditions) :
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
    let φ := S.weight
    let XT := ASDLinearization.SourceSpace μ 1
    let YT := ASDLinearization.TargetSpace μ 1
    let U0 := CovariantSobolev.JetValue (n := 4)
      (r := ASDDomains.coefficientDimension) 1 0
    let Core := ASDLinearization.InputCore S.bundle S.adjoint S.atlas S.metricData.metric
      μ S.reference S.nativeAdjoint 1
    let jet := ASDDomains.jetMap S.bundle S.adjoint S.atlas S.metricData.metric
      μ S.reference.val.val S.nativeAdjoint 1 1
    let CG := ASDLinearization.CoreGraph S.bundle S.adjoint S.atlas S.metricData.metric
      μ S.reference S.nativeAdjoint 1 φ
    let R := fun (y : YT) (q : P) => WithLp.toLp 2
      (y.ofLp.1 (0 : Fin 1) q, y.ofLp.2 (0 : Fin 1) q)
    0 < (ν : ℝ) → ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ φ → (∀ q, 0 < φ q) →
    ∀ (a : ASDAdjoint.CovariantTensor S.bundle 1)
      (SX : Submodule ℝ XT) (TY : Submodule ℝ YT) (Pop : SX →L[ℝ] TY)
      (hPop : ASDLinearization.Realizes S.bundle S.adjoint S.atlas S.metricData.metric
        μ S.reference S.nativeAdjoint 1 φ a SX TY Pop),
      (∀ b : Core, ∃ y : YT, (jet b,y) ∈ CG a) →
      ∀ (IY : Lp (EuclideanSpace ℝ (Fin 12)) 2 μ ≃L[ℝ] TY)
        (targetFrame : P → EuclideanSpace ℝ (Fin 12) →ₗᵢ[ℝ] OriginalLowTargetValue),
        (∀ f, R (IY f) =ᵐ[μ] fun q => targetFrame q (f q)) →
      ∀ (χ : P → ℝ), ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ χ →
        ASDDomains.OrbifoldScalar S.bundle S.atlas χ →
      ∀ (B0 B1 : ℝ), 0 ≤ B0 → 0 ≤ B1 →
        (∀ q, ‖χ q‖ ≤ B0) →
        (∀ q, ‖(WithLp.toLp 2 (fun i : Fin 4 =>
          mvfderiv (𝓡 4) χ q (CovariantSobolev.metricFrame S.metricData.metric q i)) :
          EuclideanSpace ℝ (Fin 4))‖ ≤ B1) →
      ∀ (B : Set P), MeasurableSet B →
        IsCompact (closure ((fun q : P => q.val) '' B)) →
        (∀ q ∉ B, mvfderiv (𝓡 4) χ q = 0) →
      ∀ (M : SX →L[ℝ] SX),
        (∀ b : Core, ∃ bχ : Core,
          bχ.val.val = (fun q => χ q • b.val.val q) ∧
          M (actualOriginalCoreInSourceSubmodule S 1 SX hPop.1 b) =
            actualOriginalCoreInSourceSubmodule S 1 SX hPop.1 bχ) →
      ∃ (MY : TY →L[ℝ] TY) (JB : SX →L[ℝ] Lp U0 2 μ)
        (Dcut : Lp U0 2 μ →L[ℝ] TY),
        (∀ y : TY, R (MY y) =ᵐ[μ] fun q => χ q • R y q) ∧
        IsCompactOperator JB ∧
        (∀ x : SX, (fun q => JB x q) =ᵐ[μ]
          B.indicator (fun q => (x : XT) (0 : Fin 2) q)) ∧
        Dcut.comp JB = Pop.comp M - MY.comp Pop ∧
        IsCompactOperator (Pop.comp M - MY.comp Pop) ∧
        Pop.comp M = MY.comp Pop + Dcut.comp JB := by
  intro G P
  letI := G.ambientT2
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : MeasurableSpace P := borel P
  intro μ φ XT YT U0 Core jet CG R hν hφ hpos a SX TY Pop hPop hOutputs
    IY targetFrame hRead χ hχ hOrb B0 B1 hB0 hB1 hχBound hdχBound B hB hCompact hdOff M hM
  obtain ⟨MX, MY, JB, Dcut, hMX, _hMXRead, hMY, hJB, hJBRead, hDefect,
      hCompactDefect, _hLeft, hRight⟩ :=
    same_original_realization_and_IY_supply_the_compact_native_cutoff_commutator
      S hGeom hν hφ hpos a SX TY Pop hPop hOutputs IY targetFrame hRead χ hχ hOrb
      B0 B1 hB0 hB1 hχBound hdχBound B hB hCompact hdOff
  have hSame : MX = M :=
    same_original_scalar_core_action_determines_its_native_cutoff
      S SX hPop.1 χ MX M hMX hM
  rw [hSame] at hDefect hCompactDefect hRight
  exact ⟨MY, JB, Dcut, hMY, hJB, hJBRead, hDefect, hCompactDefect, hRight⟩

end KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002OrdinaryNativeCutoffUniqueness
