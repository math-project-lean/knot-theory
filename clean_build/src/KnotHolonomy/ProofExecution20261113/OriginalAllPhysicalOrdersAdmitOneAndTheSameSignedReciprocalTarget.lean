import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherNativeTargetCore
import KnotHolonomy.ProofExecution20261113.OriginalOneCompactLiftWithEveryFiniteActualJetEntersTheOriginalCore
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002RealizationFirstOrderBounds

noncomputable section

open Set Filter Function MeasureTheory Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.FullContracts20261013.ASDSectors
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofExecution20261113
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal InnerProductSpace

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 300000
set_option maxHeartbeats 14000000
set_option linter.style.haveILetI false

open KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm
open KnotHolonomy.Dots.Development.SingularAnalysis
open KnotHolonomy.ProofExecution20261113.OriginalOneCompactLiftWithEveryFiniteActualJetEntersTheOriginalCore
open OriginalASDRegularSourcePRO002RealizationFirstOrderBounds
set_option backward.isDefEq.respectTransparency.types false

open OriginalASDRegularSourcePRO002HigherNativeOrientation
open OriginalASDRegularSourcePRO002HigherNativeProjectedCoreGeometry
open private nativeHodgeLinear from
  KnotHolonomy.ProofExecution20261113.OriginalASDFrozenConnectionHasTheSameCompactNativeGraphDifference

namespace KnotHolonomy.ProofExecution20261113.OriginalAllPhysicalOrdersAdmitOneAndTheSameSignedReciprocalTarget

universe u

private theorem smooth_reciprocal_product
    {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
    (E : FramedSU2Bundle.{u} d G) (J : ASDAdjoint.Geometry E)
    (χ : ASDGeometry.Complement G → ℝ) (T : ASDAdjoint.CovariantTensor E 2) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ χ →
    CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T →
    CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel
      (fun q : ASDGeometry.Complement G => χ q • -(T q)) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  intro hχ hT
  apply (AdjointTensorEvaluation.originalSmoothTensor_iff_local_evaluations E J _).mpr
  intro U hU Y hY q hq
  have hLocal :=
    ((AdjointTensorEvaluation.originalSmoothTensor_iff_local_evaluations E J T).mp hT)
      U hU Y hY q hq
  exact ((hχ q).smul_section
    (hLocal.contMDiffAt (hU.mem_nhds hq)).neg_section).contMDiffWithinAt

/-- Multiply the two supplied chart representatives on the full uniformizer.
Only their off-axis equations are needed to identify the product. -/
private theorem product_lift
    {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
    {ν : ℕ} {omega : ℝ}
    (E : FramedSU2Bundle.{u} d G) (atlas : ASDAdjoint.OrbifoldAtlas E ν omega)
    (χ : ASDGeometry.Complement G → ℝ) (T : ASDAdjoint.CovariantTensor E 2)
    (hχ : ASDDomains.OrbifoldScalar E atlas χ)
    (hT : ASDAdjoint.OrbifoldSmoothTensor E atlas 2 T) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    ∀ s : Completion.Surface d,
      let C := atlas.charts s
      ∃ f : Model 4 → (Model 4 [×2]→L[ℝ] ASDAdjoint.AdjointModel),
        ContDiffOn ℝ ∞ f (ASDGeometry.uniformizingSource G ν C.chart) ∧
        ∀ (z : ASDAdjoint.OffAxisSource ν C.chart) (v : Fin 2 → Model 4),
          f z.val v = C.fiberIsometry z
            ((χ (ASDAdjoint.coverPoint ν C.chart z) • T (ASDAdjoint.coverPoint ν C.chart z))
              (fun i => ASDAdjoint.coverTangent ν C.chart z (v i))) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro s
  let C := atlas.charts s
  obtain ⟨a, ha, haRead, _⟩ := hχ s
  obtain ⟨f, hf, hfRead, _⟩ := hT s
  refine ⟨fun y => a y • f y, ha.smul hf, ?_⟩
  intro z v
  change a z.val • f z.val v = C.fiberIsometry z
    (χ (ASDAdjoint.coverPoint ν C.chart z) • T (ASDAdjoint.coverPoint ν C.chart z)
      (fun i => ASDAdjoint.coverTangent ν C.chart z (v i)))
  rw [haRead z, hfRead z v, map_smul]

/-- The reciprocal acts on the alternating form before forgetting alternation.
Linearity of the native Hodge map preserves the sign and the scalar. -/
private theorem signed_form_fixed
    {K : Representative} {d : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} d ν omega) :
    let G := S.completion
    let E := S.bundle
    let g := S.metricData.metric
    letI := G.ambientCharts
    letI := G.ambientManifold
    ∀ (F : ASDClosedGraph.TwoForm E) (q : ASDGeometry.Complement G) (c : ℝ),
      let B := ASDClosedGraph.selfDualPart E g F q
      ASDGeometry.hodgeAt G g q (c • -B) = c • -B := by
  intro G E g
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro F q c B
  let H := nativeHodgeLinear G g q (ASDAdjoint.Fiber E q)
  have hH : H (H (F q)) = F q :=
    original_native_hodge_twice S q (ASDAdjoint.Fiber S.bundle q) (F q)
  have hB : H B = B := by
    change H ((1 / 2 : ℝ) • (F q + H (F q))) = (1 / 2 : ℝ) • (F q + H (F q))
    rw [map_smul, map_add, hH, add_comm]
  change H (c • -B) = c • -B
  rw [map_smul, map_neg, hB]

/-- The scalar component has an actual smooth chart representative at the
axis too. Use this lift as the input for the rank-zero compact core. -/
private theorem zero_lift
    {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
    {ν : ℕ} {omega : ℝ}
    (E : FramedSU2Bundle.{u} d G) (atlas : ASDAdjoint.OrbifoldAtlas E ν omega) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    ∀ s : Completion.Surface d,
      let C := atlas.charts s
      ∃ f : Model 4 → (Model 4 [×0]→L[ℝ] ASDAdjoint.AdjointModel),
        ContDiffOn ℝ ∞ f (ASDGeometry.uniformizingSource G ν C.chart) ∧
        ∀ (z : ASDAdjoint.OffAxisSource ν C.chart) (v : Fin 0 → Model 4),
          f z.val v = C.fiberIsometry z
            ((0 : ASDAdjoint.CovariantTensor E 0) (ASDAdjoint.coverPoint ν C.chart z)
              (fun i => ASDAdjoint.coverTangent ν C.chart z (v i))) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro s
  refine ⟨0, contDiffOn_const, ?_⟩
  intro z v
  simp only [Pi.zero_apply, zero_apply, map_zero]

theorem all_physical_orders_admit_one_and_the_same_signed_reciprocal_target :
∀ {K : Representative} {d : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} d ν omega),
  let G := S.completion
  let P := ASDGeometry.Complement G
  let E := S.bundle
  let J := S.adjoint
  let g := S.metricData.metric
  let A := S.reference
  let D := S.nativeAdjoint
  let μ := S.measure
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.ambientT2
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  letI : MeasurableSpace P := borel P
  0 < ν → S.GeometryConditions →
  let ad := ASDAdjoint.AdjointModel
  let V := ASDAdjoint.Fiber E
  let Ztan := Model 4
  let Tan := TangentSpace (𝓡 4) (M := P)
  let FiberMap := ad →L[ℝ] ad
  let TangentMap := Ztan →L[ℝ] Ztan
  (∀ a : P,
    @Measurable P FiberMap (borel P) (borel FiberMap)
      (fun q => ((trivializationAt ad V q).continuousLinearMapAt ℝ q).comp
        ((trivializationAt ad V a).symmL ℝ q)) ∧
    @Measurable P FiberMap (borel P) (borel FiberMap)
      (fun q => ((trivializationAt ad V a).continuousLinearMapAt ℝ q).comp
        ((trivializationAt ad V q).symmL ℝ q)) ∧
    @Measurable P TangentMap (borel P) (borel TangentMap)
      (fun q => ((trivializationAt Ztan Tan q).continuousLinearMapAt ℝ q).comp
        ((trivializationAt Ztan Tan a).symmL ℝ q)) ∧
    @Measurable P TangentMap (borel P) (borel TangentMap)
      (fun q => ((trivializationAt Ztan Tan a).continuousLinearMapAt ℝ q).comp
        ((trivializationAt Ztan Tan q).symmL ℝ q))) →
  ∀ isR : Bool → Prop,
    KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions S isR →
    let φ := S.weight
    ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ (fun q : P => (φ q)⁻¹) →
    ∀ F : ASDClosedGraph.TwoForm E,
      let SD : ASDAdjoint.CovariantTensor E 2 := fun q =>
        (ASDClosedGraph.selfDualPart E g F q).toContinuousMultilinearMap
      CovariantSobolev.SmoothTensor ad SD →
      ASDAdjoint.OrbifoldSmoothTensor E S.atlas 2 SD →
      (∃ K₀ : Set (Completion.Ambient d), IsCompact K₀ ∧
        ∀ q : P, q.val ∉ K₀ → SD q = 0) →
      let W : ASDAdjoint.CovariantTensor E 2 := fun q => -(SD q)
      let Z : ASDAdjoint.CovariantTensor E 2 := fun q => (φ q)⁻¹ • W q
      let read := fun q : P =>
        CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber E) (p := 2)
          ad g q ASDDomains.coefficientBasis (W q)
      CovariantSobolev.SmoothTensor ad Z ∧
      ASDAdjoint.OrbifoldSmoothTensor E S.atlas 2 Z ∧
      ∀ m : ℕ, ∃ (b₀ : ASDLinearization.ScalarCore E J S.atlas g μ A D m)
        (b₂ : ASDLinearization.TwoFormCore E J S.atlas g μ A D m),
        b₀.val.val = 0 ∧ b₂.val.val = Z ∧
        let x := ASDDomains.jetMap E J S.atlas g μ A.val.val D 0 (m - 1) b₀
        let y := ASDDomains.jetMap E J S.atlas g μ A.val.val D 2 (m - 1) b₂
        let w := WithLp.toLp 2 (x, y)
        w ∈ ASDLinearization.TargetCoreSet E J S.atlas g μ A D m ∧
        w ∈ ASDLinearization.TargetSet E J S.atlas g μ A D m ∧
        (⇑(x 0) =ᵐ[μ] fun _ => 0) ∧
        (⇑(y 0) =ᵐ[μ] fun q => (φ q)⁻¹ • read q) ∧
        ∀ i : Fin (m - 1 + 1), ⇑(y i) =ᵐ[μ]
          CovariantSobolev.weightedJet ad g D.val ASDDomains.coefficientBasis
            (fun _ => 1) Z i.val := by
  intro K d ν omega S G P E J g A D μ
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.ambientT2
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  letI : MeasurableSpace P := borel P
  intro hν hGeom ad _V _Ztan _Tan _FiberMap _TangentMap hBorel isR hReg φ hiφ
    F SD hSD hOrb hSupp W Z read
  obtain ⟨K₀, hK₀, hOff⟩ := hSupp
  have hScalar :=
    (same_regular_weight_and_reciprocal_are_original_orbifold_scalars S isR hReg).2
  have hW : ASDAdjoint.OrbifoldSmoothTensor E S.atlas 2 W :=
    same_original_orbifold_tensor_has_its_negative S 2 SD hOrb
  have hZ : CovariantSobolev.SmoothTensor ad Z :=
    smooth_reciprocal_product E J (fun q => (φ q)⁻¹) SD hiφ hSD
  have hLift := product_lift E S.atlas (fun q => (φ q)⁻¹) W hScalar hW
  have hOffZ (q : P) (hq : q.val ∉ K₀) : Z q = 0 := by
    change (φ q)⁻¹ • -(SD q) = 0
    rw [hOff q hq, neg_zero]
    exact smul_zero (A := ContinuousMultilinearMap ℝ
      (fun _ : Fin 2 => TangentSpace (𝓡 4) q) (ASDAdjoint.Fiber E q)) (φ q)⁻¹
  obtain ⟨hOrbZ, hJets₂⟩ :=
    one_compact_lift_with_every_finite_actual_jet_enters_the_original_core
      S hν hGeom hBorel 2 Z hZ hLift
  have hZero : CovariantSobolev.SmoothTensor ad (0 : ASDAdjoint.CovariantTensor E 0) :=
    CovariantSobolev.SmoothTensor_zero ad 0
  obtain ⟨_, hJets₀⟩ :=
    one_compact_lift_with_every_finite_actual_jet_enters_the_original_core
      S hν hGeom hBorel 0 0 hZero (zero_lift E S.atlas)
  let F' : ASDClosedGraph.TwoForm E := fun q =>
    (φ q)⁻¹ • -(ASDClosedGraph.selfDualPart E g F q)
  have hFixed (q : P) : ASDGeometry.hodgeAt G g q (F' q) = F' q :=
    signed_form_fixed S F q (φ q)⁻¹
  have hRead (q : P) :
      CovariantSobolev.weightedJet ad g D.val ASDDomains.coefficientBasis
        (fun _ => 1) Z 0 q = (φ q)⁻¹ • read q := by
    calc
      _ = (1 : ℝ) • CFCMetricReadout.originalTensorReadout
          (V := ASDAdjoint.Fiber E) (p := 2) ad g q ASDDomains.coefficientBasis (Z q) :=
        LiteralJetReadout.weightedJet_eq_smul_originalTensorReadout
          ad g D.val ASDDomains.coefficientBasis (fun _ => 1) Z 0 q (Z q) (by
            funext v
            change Z q (fun i => FiberBundle.extend (Model 4) (v i) q) = Z q v
            exact congrArg (Z q) (funext fun i => FiberBundle.extend_apply_self _ _))
      _ = (φ q)⁻¹ • read q := by
        unfold Z read
        rw [one_smul, map_smul]
  refine ⟨hZ, hOrbZ, ?_⟩
  intro m
  obtain ⟨b₀, hb₀, _, hx⟩ := hJets₀ K₀ hK₀ (fun _ _ => rfl) (m - 1)
  obtain ⟨b₂, hb₂, _, hy⟩ := hJets₂ K₀ hK₀ hOffZ (m - 1)
  refine ⟨b₀, b₂, hb₀, hb₂, ?_⟩
  intro x y w
  have hw : w ∈ ASDLinearization.TargetCoreSet E J S.atlas g μ A D m := by
    refine ⟨b₀, b₂, F', rfl, ?_⟩
    intro q
    exact ⟨congrFun hb₂ q, hFixed q⟩
  refine ⟨hw, subset_closure hw, ?_, ?_, hy⟩
  · have hx₀ := hx 0
    rw [CovariantSobolev.weightedJet_zero] at hx₀
    exact hx₀
  · filter_upwards [hy 0] with q hq
    exact hq.trans (hRead q)

private theorem checkedExpected :
  ∀ {K : Representative} {d : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} d ν omega),
  let G := S.completion
  let P := ASDGeometry.Complement G
  let E := S.bundle
  let J := S.adjoint
  let g := S.metricData.metric
  let A := S.reference
  let D := S.nativeAdjoint
  let μ := S.measure
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.ambientT2
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  letI : MeasurableSpace P := borel P
  0 < ν → S.GeometryConditions →
  let ad := ASDAdjoint.AdjointModel
  let V := ASDAdjoint.Fiber E
  let Ztan := Model 4
  let Tan := TangentSpace (𝓡 4) (M := P)
  let FiberMap := ad →L[ℝ] ad
  let TangentMap := Ztan →L[ℝ] Ztan
  (∀ a : P,
    @Measurable P FiberMap (borel P) (borel FiberMap)
      (fun q => ((trivializationAt ad V q).continuousLinearMapAt ℝ q).comp
        ((trivializationAt ad V a).symmL ℝ q)) ∧
    @Measurable P FiberMap (borel P) (borel FiberMap)
      (fun q => ((trivializationAt ad V a).continuousLinearMapAt ℝ q).comp
        ((trivializationAt ad V q).symmL ℝ q)) ∧
    @Measurable P TangentMap (borel P) (borel TangentMap)
      (fun q => ((trivializationAt Ztan Tan q).continuousLinearMapAt ℝ q).comp
        ((trivializationAt Ztan Tan a).symmL ℝ q)) ∧
    @Measurable P TangentMap (borel P) (borel TangentMap)
      (fun q => ((trivializationAt Ztan Tan a).continuousLinearMapAt ℝ q).comp
        ((trivializationAt Ztan Tan q).symmL ℝ q))) →
  ∀ isR : Bool → Prop,
    KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions S isR →
    let φ := S.weight
    ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ (fun q : P => (φ q)⁻¹) →
    ∀ F : ASDClosedGraph.TwoForm E,
      let SD : ASDAdjoint.CovariantTensor E 2 := fun q =>
        (ASDClosedGraph.selfDualPart E g F q).toContinuousMultilinearMap
      CovariantSobolev.SmoothTensor ad SD →
      ASDAdjoint.OrbifoldSmoothTensor E S.atlas 2 SD →
      (∃ K₀ : Set (Completion.Ambient d), IsCompact K₀ ∧
        ∀ q : P, q.val ∉ K₀ → SD q = 0) →
      let W : ASDAdjoint.CovariantTensor E 2 := fun q => -(SD q)
      let Z : ASDAdjoint.CovariantTensor E 2 := fun q => (φ q)⁻¹ • W q
      let read := fun q : P =>
        CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber E) (p := 2)
          ad g q ASDDomains.coefficientBasis (W q)
      CovariantSobolev.SmoothTensor ad Z ∧
      ASDAdjoint.OrbifoldSmoothTensor E S.atlas 2 Z ∧
      ∀ m : ℕ, ∃ (b₀ : ASDLinearization.ScalarCore E J S.atlas g μ A D m)
        (b₂ : ASDLinearization.TwoFormCore E J S.atlas g μ A D m),
        b₀.val.val = 0 ∧ b₂.val.val = Z ∧
        let x := ASDDomains.jetMap E J S.atlas g μ A.val.val D 0 (m - 1) b₀
        let y := ASDDomains.jetMap E J S.atlas g μ A.val.val D 2 (m - 1) b₂
        let w := WithLp.toLp 2 (x, y)
        w ∈ ASDLinearization.TargetCoreSet E J S.atlas g μ A D m ∧
        w ∈ ASDLinearization.TargetSet E J S.atlas g μ A D m ∧
        (⇑(x 0) =ᵐ[μ] fun _ => 0) ∧
        (⇑(y 0) =ᵐ[μ] fun q => (φ q)⁻¹ • read q) ∧
        ∀ i : Fin (m - 1 + 1), ⇑(y i) =ᵐ[μ]
          CovariantSobolev.weightedJet ad g D.val ASDDomains.coefficientBasis
            (fun _ => 1) Z i.val := all_physical_orders_admit_one_and_the_same_signed_reciprocal_target.{u}

end KnotHolonomy.ProofExecution20261113.OriginalAllPhysicalOrdersAdmitOneAndTheSameSignedReciprocalTarget
