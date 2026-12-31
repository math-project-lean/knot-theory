import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002NativeCutoffs
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002LowRealizations
import KnotHolonomy.ProofExecution20261113.OriginalASDActualWeightedAtlasAndFredholm

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm
open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002NativeCutoffTensor
open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002RealizationSmoothDifferential
open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002RealizationSmoothLowRows
open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002RealizationIntrinsicPairings
open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherNativeTarget
open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherNativeOrientation
open scoped Topology ContDiff Manifold BigOperators InnerProductSpace ENNReal
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 300000

open private modelRows cutoffTensor tracePart antisymmetricPart literal_cutoff_rows from
  KnotHolonomy.ProofExecution20261113.OriginalASDFrozenNativeCutoffHasItsActualTwoCompactCommutatorRows
open private preferredOrientationSign from
  KnotHolonomy.ProofExecution20261113.OriginalASDFrozenConnectionHasTheSameCompactNativeGraphDifference
open private lp_square_sum from
  KnotHolonomy.ProofExecution20261113.OriginalASDActualWeightedAtlasAndFredholm

namespace KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002NativeCutoffRows

universe u v

/-- The supplied original IY measures the literal cutoff symbol on every
smooth rank-one tensor. This precedes and does not assume native core admission
of the multiplied tensor. The same physical cutoffTensor, trace and self-dual
projection are retained throughout. -/
theorem same_original_low_target_supplies_the_actual_cutoff_symbol_measurability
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
      (χ : ASDGeometry.Complement S.completion → ℝ)
      (b : ASDAdjoint.CovariantTensor S.bundle 1),
      ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ χ →
      CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel b →
      AEStronglyMeasurable (fun q =>
        modelRows (preferredOrientationSign S.completion q)
          (fun i => mvfderiv (𝓡 4) χ q (CovariantSobolev.metricFrame S.metricData.metric q i))
          (CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric
            S.nativeAdjoint.val ASDDomains.coefficientBasis (fun _ => 1) b 0 q)) S.measure := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
  letI : BorelSpace (ASDGeometry.Complement S.completion) := ⟨rfl⟩
  intro TY₁ hTY₁ IY targetFrame hRead χ b hχ hb
  let d := fun q => mvfderiv (𝓡 4) χ q
  let T : ASDAdjoint.CovariantTensor S.bundle 2 := fun q => cutoffTensor (d q) (b q)
  have hT : CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T :=
    the_same_original_cutoff_product_tensor_is_smooth S hGeom χ b hχ hb
  let tr : ASDAdjoint.CovariantTensor S.bundle 0 := fun q =>
    tracePart (CovariantSobolev.tangentFrame q)
      (CovariantSobolev.metricGram S.metricData.metric q)⁻¹ (T q)
  let F : ASDClosedGraph.TwoForm S.bundle := fun q => antisymmetricPart (T q)
  let sd : ASDAdjoint.CovariantTensor S.bundle 2 := fun q =>
    (ASDClosedGraph.selfDualPart S.bundle S.metricData.metric F q).toContinuousMultilinearMap
  have hSmooth := same_smooth_tensor_has_smooth_trace_and_selfdual_exterior S hGeom T hT
  have hSD (q : ASDGeometry.Complement S.completion) :
      originalZeroRead S 2 sd q ∈ nativeSelfDualValues S q :=
    original_selfdual_projection_value_mem_native_fiber S q (F q)
  have hMeas := same_original_smooth_selfdual_low_row_is_aestronglyMeasurable
    S hGeom TY₁ hTY₁ IY targetFrame hRead tr sd hSmooth.1 hSmooth.2 hSD
  apply hMeas.congr
  exact Eventually.of_forall fun q => by
    change originalLowTargetRead S tr sd q =
      modelRows (preferredOrientationSign S.completion q)
        (fun i => d q (CovariantSobolev.metricFrame S.metricData.metric q i))
        (CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric
          S.nativeAdjoint.val ASDDomains.coefficientBasis (fun _ => 1) b 0 q)
    erw [actual_original_native_zero_jet_readout S 1 b q]
    exact (literal_cutoff_rows S.bundle S.adjoint S.metricData.metric d b q).symm

/-- Under the same actual IY hypothesis, the literal cutoff acts on the same
completed rank-one SourceSet and agrees with its physical scalar action on
every original core and on the entire completed zero read. -/
theorem same_original_low_target_supplies_the_actual_native_source_cutoff
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hGeom : S.GeometryConditions) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
    let P := ASDGeometry.Complement S.completion
    let XT := ASDLinearization.SourceSpace S.measure 1
    let Core := ASDLinearization.InputCore S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference S.nativeAdjoint 1
    ∀ (TY₁ : Submodule ℝ (ASDLinearization.TargetSpace S.measure 1))
      (hTY₁ : (TY₁ : Set (ASDLinearization.TargetSpace S.measure 1)) =
        ASDLinearization.TargetSet S.bundle S.adjoint S.atlas S.metricData.metric
          S.measure S.reference S.nativeAdjoint 1)
      (IY : Lp (EuclideanSpace ℝ (Fin 12)) 2 S.measure ≃L[ℝ] TY₁)
      (targetFrame : P → EuclideanSpace ℝ (Fin 12) →ₗᵢ[ℝ] OriginalLowTargetValue)
      (hRead : ∀ f : Lp (EuclideanSpace ℝ (Fin 12)) 2 S.measure,
        (fun q => WithLp.toLp 2
          ((WithLp.ofLp (IY f : ASDLinearization.TargetSpace S.measure 1)).1 0 q,
            (WithLp.ofLp (IY f : ASDLinearization.TargetSpace S.measure 1)).2 0 q))
          =ᵐ[S.measure] fun q => targetFrame q (f q))
      (χ : P → ℝ), ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ χ →
      ASDDomains.OrbifoldScalar S.bundle S.atlas χ →
      ∀ (B0 B1 : ℝ), 0 ≤ B0 → 0 ≤ B1 →
      (∀ q, ‖χ q‖ ≤ B0) →
      (∀ q, ‖(WithLp.toLp 2 (fun i : Fin 4 =>
        mvfderiv (𝓡 4) χ q (CovariantSobolev.metricFrame S.metricData.metric q i)) :
        EuclideanSpace ℝ (Fin 4))‖ ≤ B1) →
      ∀ (SX : Submodule ℝ XT)
        (hSX : (SX : Set XT) = ASDLinearization.SourceSet S.bundle S.adjoint S.atlas
          S.metricData.metric S.measure S.reference S.nativeAdjoint 1),
      ∃ MX : SX →L[ℝ] SX,
        (∀ b : Core, ∃ bχ : Core,
          bχ.val.val = (fun q => χ q • b.val.val q) ∧
          MX (actualOriginalCoreInSourceSubmodule S 1 SX hSX b) =
            actualOriginalCoreInSourceSubmodule S 1 SX hSX bχ) ∧
        (∀ x : SX, (fun q => (MX x : XT) (0 : Fin 2) q) =ᵐ[S.measure]
          fun q => χ q • (x : XT) (0 : Fin 2) q) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
  letI : BorelSpace (ASDGeometry.Complement S.completion) := ⟨rfl⟩
  intro P XT Core TY₁ hTY₁ IY targetFrame hRead χ hχ hOrb B0 B1 hB0n hB1n hB0 hB1 SX hSX
  apply OriginalASDRegularSourcePRO002NativeCutoffOperator.the_same_native_core_cutoff_extends_on_its_original_source_set
    S hGeom χ hχ hOrb B0 B1 hB0n hB1n hB0 hB1 _ SX hSX
  intro b
  exact same_original_low_target_supplies_the_actual_cutoff_symbol_measurability
    S hGeom TY₁ hTY₁ IY targetFrame hRead χ b.val.val hχ b.val.property.1

/-- The same supplied IY transports scalar multiplication to the actual native
target, with its literal scalar/self-dual row action. -/
theorem same_original_low_target_has_the_literal_scalar_cutoff
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) :
    letI := S.completion.ambientCharts;
    letI := S.completion.ambientManifold;
    letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _;
    let P := ASDGeometry.Complement S.completion;
    let YT := ASDLinearization.TargetSpace S.measure 1;
    let Y := Lp (EuclideanSpace ℝ (Fin 12)) 2 S.measure;
    let R := fun (y : YT) (q : P) => WithLp.toLp 2
      ((WithLp.ofLp y).1 0 q,(WithLp.ofLp y).2 0 q);
    ∀ (TY : Submodule ℝ YT) (IY : Y ≃L[ℝ] TY)
      (targetFrame : P → EuclideanSpace ℝ (Fin 12) →ₗᵢ[ℝ] OriginalLowTargetValue),
      (∀ f : Y, R (IY f) =ᵐ[S.measure] fun q => targetFrame q (f q)) →
      ∀ (χ : P → ℝ), MemLp χ ∞ S.measure →
      ∃ MY : TY →L[ℝ] TY,
        ∀ y : TY, R (MY y) =ᵐ[S.measure] fun q => χ q • R y q := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
  letI : BorelSpace (ASDGeometry.Complement S.completion) := ⟨rfl⟩
  intro P YT Y R TY IY targetFrame hRead χ hχ
  letI : ENNReal.HolderTriple ∞ 2 2 := ⟨by simp⟩
  let N := EuclideanSpace ℝ (Fin 12)
  let SM : ℝ →L[ℝ] N →L[ℝ] N := ContinuousLinearMap.lsmul ℝ ℝ
  let M : Y →L[ℝ] Y := SM.holderL S.measure ∞ 2 2 (hχ.toLp χ)
  let MY : TY →L[ℝ] TY := IY.toContinuousLinearMap.comp
    (M.comp IY.symm.toContinuousLinearMap)
  refine ⟨MY,?_⟩
  intro y
  let f : Y := IY.symm y
  filter_upwards [hRead (M f), hRead f,
    SM.coeFn_holder (r := 2) (hχ.toLp χ) f, hχ.coeFn_toLp] with q hM hF hMul hc
  change R (IY (M f)) q = _
  rw [hM]
  have hMf : M f q = χ q • f q := by
    change SM.holder 2 (hχ.toLp χ) f q = _
    rw [hMul,hc]
    rfl
  rw [hMf,map_smul]
  have hFy : R y q = targetFrame q (f q) := by
    simpa only [f,IY.apply_symm_apply] using hF
  rw [hFy]

/-- Actual source cutoff admission, the actual IY target cutoff, the original
core commutator formula and physical Rellich now give the literal compact
commutator of the same realized native operator. No ambient frame-measurability
premise and no new source carrier are introduced. -/
theorem same_original_realization_and_IY_supply_the_compact_native_cutoff_commutator
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hGeom : S.GeometryConditions) :
    let G := S.completion;
    let P := ASDGeometry.Complement G;
    letI := G.ambientT2;
    letI := G.ambientCharts;
    letI := G.ambientManifold;
    letI := S.adjoint.fiberBundle;
    letI := S.adjoint.vectorBundle;
    letI := S.adjoint.smoothBundle;
    letI : MeasurableSpace P := borel P;
    let μ := S.measure;
    let φ := S.weight;
    let XT := ASDLinearization.SourceSpace μ 1;
    let YT := ASDLinearization.TargetSpace μ 1;
    let U0 := CovariantSobolev.JetValue (n := 4)
      (r := ASDDomains.coefficientDimension) 1 0;
    let Core := ASDLinearization.InputCore S.bundle S.adjoint S.atlas S.metricData.metric
      μ S.reference S.nativeAdjoint 1;
    let jet := ASDDomains.jetMap S.bundle S.adjoint S.atlas S.metricData.metric
      μ S.reference.val.val S.nativeAdjoint 1 1;
    let CG := ASDLinearization.CoreGraph S.bundle S.adjoint S.atlas S.metricData.metric
      μ S.reference S.nativeAdjoint 1 φ;
    let R := fun (y : YT) (q : P) => WithLp.toLp 2
      (y.ofLp.1 (0 : Fin 1) q,y.ofLp.2 (0 : Fin 1) q);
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
      ∃ (MX : SX →L[ℝ] SX) (MY : TY →L[ℝ] TY)
        (JB : SX →L[ℝ] Lp U0 2 μ) (Dcut : Lp U0 2 μ →L[ℝ] TY),
        (∀ b : Core, ∃ bχ : Core,
          bχ.val.val = (fun q => χ q • b.val.val q) ∧
          MX (actualOriginalCoreInSourceSubmodule S 1 SX hPop.1 b) =
            actualOriginalCoreInSourceSubmodule S 1 SX hPop.1 bχ) ∧
        (∀ x : SX, (fun q => (MX x : XT) (0 : Fin 2) q) =ᵐ[μ]
          fun q => χ q • (x : XT) (0 : Fin 2) q) ∧
        (∀ y : TY, R (MY y) =ᵐ[μ] fun q => χ q • R y q) ∧
        IsCompactOperator JB ∧
        (∀ x : SX, (fun q => JB x q) =ᵐ[μ]
          B.indicator (fun q => (x : XT) (0 : Fin 2) q)) ∧
        Dcut.comp JB = Pop.comp MX - MY.comp Pop ∧
        IsCompactOperator (Pop.comp MX - MY.comp Pop) ∧
        MY.comp Pop = Pop.comp MX - Dcut.comp JB ∧
        Pop.comp MX = MY.comp Pop + Dcut.comp JB := by
  intro G P
  letI := G.ambientT2
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : MeasurableSpace P := borel P
  letI : BorelSpace P := ⟨rfl⟩
  intro μ φ XT YT U0 Core jet CG R hν hφ hpos a SX TY Pop hPop hOutputs
    IY targetFrame hRead χ hχ hOrb B0 B1 hB0n hB1n hB0 hB1 B hB hCompact hdOff
  obtain ⟨MX,hMX,hMXRead⟩ := same_original_low_target_supplies_the_actual_native_source_cutoff
    S hGeom TY hPop.2.1 IY targetFrame hRead χ hχ hOrb B0 B1 hB0n hB1n hB0 hB1 SX hPop.1
  have hχLp : MemLp χ ∞ μ := memLp_top_of_bound
    hχ.continuous.measurable.aestronglyMeasurable B0 (Eventually.of_forall hB0)
  obtain ⟨MY,hMY⟩ := same_original_low_target_has_the_literal_scalar_cutoff
    S TY IY targetFrame hRead χ hχLp
  have hBd (q : P) : ‖fun i : Fin 4 => mvfderiv (𝓡 4) χ q
      (CovariantSobolev.metricFrame S.metricData.metric q i)‖ ≤ B1 := by
    apply (pi_norm_le_iff_of_nonneg hB1n).mpr
    intro i
    exact (PiLp.norm_apply_le (WithLp.toLp 2 (fun j : Fin 4 =>
      mvfderiv (𝓡 4) χ q (CovariantSobolev.metricFrame S.metricData.metric q j))) i).trans (hB1 q)
  have hOff (q : P) (hq : q ∉ B) :
      (fun i : Fin 4 => mvfderiv (𝓡 4) χ q
        (CovariantSobolev.metricFrame S.metricData.metric q i)) = 0 := by
    funext i
    rw [hdOff q hq]
    rfl
  obtain ⟨JB,Dcut,hJ,hJR,hD,hC,hLeft,hRight⟩ :=
    OriginalASDRegularSourcePRO002NativeCutoffCommutator.the_same_actual_native_cutoff_commutator_factors_through_its_compact_read
      S hν hGeom hφ hpos a SX TY Pop hPop hOutputs χ hχ MX MY hMX hMY
        B hB hCompact B1 hB1n hBd hOff
  exact ⟨MX,MY,JB,Dcut,hMX,hMXRead,hMY,hJ,hJR,hD,hC,hLeft,hRight⟩

/-- The native source cutoff transports through the supplied original IX,
preserving its actual twelve-coefficient value and universe-v carrier. -/
theorem same_native_cutoff_has_its_literal_action_on_the_supplied_original_X
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) :
    letI := S.completion.ambientCharts;
    letI := S.completion.ambientManifold;
    letI := S.adjoint.fiberBundle;
    letI := S.adjoint.vectorBundle;
    letI := S.adjoint.smoothBundle;
    letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _;
    let P := ASDGeometry.Complement S.completion;
    let μ := S.measure;
    let XT := ASDLinearization.SourceSpace μ 1;
    let Core := ASDLinearization.InputCore S.bundle S.adjoint S.atlas S.metricData.metric
      μ S.reference S.nativeAdjoint 1;
    ∀ (SX : Submodule ℝ XT)
      (hSX : (SX : Set XT) = ASDLinearization.SourceSet S.bundle S.adjoint S.atlas
        S.metricData.metric μ S.reference S.nativeAdjoint 1)
      (X : Type v) [NormedAddCommGroup X] [NormedSpace ℝ X]
      (IX : X ≃L[ℝ] SX)
      (sourceIndex : CovariantSobolev.JetIndex (n := 4)
        (r := ASDDomains.coefficientDimension) 1 0 ≃ Fin 12)
      (value : X →L[ℝ] Lp (EuclideanSpace ℝ (Fin 12)) 2 μ),
      (∀ x : X, (fun q => value x q) =ᵐ[μ] fun q =>
        (WithLp.toLp 2 (fun j : Fin 12 => ((IX x : XT) 0 q) (sourceIndex.symm j)) :
          EuclideanSpace ℝ (Fin 12))) →
      ∀ (χ : P → ℝ) (MX : SX →L[ℝ] SX),
        (∀ b : Core, ∃ bχ : Core,
          bχ.val.val = (fun q => χ q • b.val.val q) ∧
          MX (actualOriginalCoreInSourceSubmodule S 1 SX hSX b) =
            actualOriginalCoreInSourceSubmodule S 1 SX hSX bχ) →
        (∀ x : SX, (fun q => (MX x : XT) (0 : Fin 2) q) =ᵐ[μ]
          fun q => χ q • (x : XT) (0 : Fin 2) q) →
      ∃ M : X →L[ℝ] X,
        (∀ x : X, (fun q => value (M x) q) =ᵐ[μ] fun q => χ q • value x q) ∧
        (∀ b : Core, ∃ bχ : Core,
          bχ.val.val = (fun q => χ q • b.val.val q) ∧
          M (IX.symm (actualOriginalCoreInSourceSubmodule S 1 SX hSX b)) =
            IX.symm (actualOriginalCoreInSourceSubmodule S 1 SX hSX bχ)) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
  intro P μ XT Core SX hSX X _ _ IX sourceIndex value hValue χ MX hMX hMXRead
  let M : X →L[ℝ] X := IX.symm.toContinuousLinearMap.comp
    (MX.comp IX.toContinuousLinearMap)
  have hIX (x : X) : IX (M x) = MX (IX x) := IX.apply_symm_apply _
  refine ⟨M,?_,?_⟩
  · intro x
    filter_upwards [hValue (M x),hValue x,hMXRead (IX x)] with q hm hx hnative
    rw [hm,hx,hIX,hnative]
    rfl
  · intro b
    obtain ⟨bχ,hbχ,heq⟩ := hMX b
    refine ⟨bχ,hbχ,?_⟩
    change IX.symm (MX (IX (IX.symm (actualOriginalCoreInSourceSubmodule S 1 SX hSX b)))) = _
    rw [IX.apply_symm_apply,heq]

/-- Once the actual scalar cutoff actions have been built, the same square
partition reconstructs the original source via its prescribed injective value
map. This calls the pinned literal L2 square-sum theorem. -/
theorem same_actual_scalar_cutoffs_reconstruct_the_original_source
    {P N X I : Type*} [MeasurableSpace P]
    [NormedAddCommGroup N] [NormedSpace ℝ N]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [Fintype I]
    (μ : Measure P) (value : X →L[ℝ] Lp N 2 μ) (hInjective : Function.Injective value)
    (χ : I → P → ℝ) (hPart : ∀ q, ∑ i : I, χ i q ^ 2 = 1)
    (M : I → X →L[ℝ] X)
    (hM : ∀ i x, (fun q => value (M i x) q) =ᵐ[μ] fun q => χ i q • value x q) :
    (∀ x : X, ∑ i : I, M i (M i x) = x) ∧
      (∑ i : I, (M i).comp (M i)) = ContinuousLinearMap.id ℝ X := by
  classical
  have hSquare (i : I) (x : X) : (fun q => value (M i (M i x)) q) =ᵐ[μ]
      fun q => χ i q ^ 2 • value x q := by
    filter_upwards [hM i (M i x),hM i x] with q hOuter hInner
    rw [hOuter,hInner,smul_smul,pow_two]
  have hSum (x : X) : ∑ i : I, M i (M i x) = x := by
    apply hInjective
    simpa only [map_sum] using
      lp_square_sum μ χ hPart (value x) (fun i => value (M i (M i x)))
        (fun i => hSquare i x)
  refine ⟨hSum,?_⟩
  apply ContinuousLinearMap.ext
  intro x
  simpa only [ContinuousLinearMap.sum_apply,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.id_apply] using hSum x

end KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002NativeCutoffRows
