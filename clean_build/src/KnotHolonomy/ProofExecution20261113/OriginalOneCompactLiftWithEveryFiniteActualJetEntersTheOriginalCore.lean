import KnotHolonomy.ProofExecution20261113.OriginalASDFlatReferenceGivesItsActualAffineCurvature
import KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalHodgePreservesItsNativeSmoothTwoForms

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

open private smooth_native_cover_read_is_actual_deck_equivariant
  from KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalHodgePreservesItsNativeSmoothTwoForms
open private ambient_compact_smooth_lift_has_all_actual_finite_jets
  smoothJetTensor_eq_zero_on_open
  from KnotHolonomy.ProofExecution20261113.OriginalASDFlatReferenceGivesItsActualAffineCurvature

namespace KnotHolonomy.ProofExecution20261113.OriginalOneCompactLiftWithEveryFiniteActualJetEntersTheOriginalCore

universe u

/-- Vanishing on the open exterior is propagated before the metric and
moving frames are used to take the coefficient readout. -/
private theorem exterior_read_vanishes
    {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
    (E : FramedSU2Bundle.{u} d G) (J : ASDAdjoint.Geometry E)
    (g : ASDGeometry.Metric G) (A : E.NativeConnection)
    (D : ASDAdjoint.NativeAdjointConnection E J A)
    (p : ℕ) (T : ASDAdjoint.CovariantTensor E p) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.ambientT2
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T →
    ∀ C₀ : Set (Completion.Ambient d), IsCompact C₀ →
      (∀ q : ASDGeometry.Complement G, q.val ∉ C₀ → T q = 0) →
      ∀ (m : ℕ) (q : ASDGeometry.Complement G), q.val ∉ C₀ →
        CovariantSobolev.weightedJet ASDAdjoint.AdjointModel g D.val
          ASDDomains.coefficientBasis (fun _ => 1) T m q = 0 := by
  let P := ASDGeometry.Complement G
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.ambientT2
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  intro hT C₀ hC₀ hZero m q hq
  let O : Set P := (Subtype.val : P → Completion.Ambient d) ⁻¹' C₀ᶜ
  have hO : IsOpen O :=
    hC₀.isClosed.isOpen_compl.preimage continuous_subtype_val
  have hOn : ∀ y ∈ O, T y = 0 := fun y hy => hZero y hy
  let Tm := AdjointHigherCovariantJets.smoothJetTensor E J g A D T hT m
  have hVanish : Tm q = 0 :=
    smoothJetTensor_eq_zero_on_open E J g A D T hT hO hOn m q hq
  have hRead := LiteralJetReadout.weightedJet_eq_smul_originalTensorReadout
    ASDAdjoint.AdjointModel g D.val ASDDomains.coefficientBasis
    (fun _ => 1) T m q (Tm q)
    (AdjointHigherCovariantJets.smoothJetTensor_full_value E J g A D T hT m q).symm
  rw [hRead, one_smul, hVanish]
  exact map_zero _

/-- Integrate a single row of arbitrary order. The compact set lives in the
ambient manifold and need not be compact in the complement. -/
private theorem integrable_square_of_row :
∀ {K : Representative} {d : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} d ν omega),
  let G := S.completion
  let P := ASDGeometry.Complement G
  let E := S.bundle
  let J := S.adjoint
  let g := S.metricData.metric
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
  let F := ASDAdjoint.AdjointModel
  let W := ASDAdjoint.Fiber E
  let Z := Model 4
  let Tan := TangentSpace (𝓡 4) (M := P)
  let FiberMap := F →L[ℝ] F
  let TangentMap := Z →L[ℝ] Z
  (∀ a : P,
    @Measurable P FiberMap (borel P) (borel FiberMap)
      (fun q => ((trivializationAt F W q).continuousLinearMapAt ℝ q).comp
        ((trivializationAt F W a).symmL ℝ q)) ∧
    @Measurable P FiberMap (borel P) (borel FiberMap)
      (fun q => ((trivializationAt F W a).continuousLinearMapAt ℝ q).comp
        ((trivializationAt F W q).symmL ℝ q)) ∧
    @Measurable P TangentMap (borel P) (borel TangentMap)
      (fun q => ((trivializationAt Z Tan q).continuousLinearMapAt ℝ q).comp
        ((trivializationAt Z Tan a).symmL ℝ q)) ∧
    @Measurable P TangentMap (borel P) (borel TangentMap)
      (fun q => ((trivializationAt Z Tan a).continuousLinearMapAt ℝ q).comp
        ((trivializationAt Z Tan q).symmL ℝ q))) →
  ∀ (p : ℕ) (T : ASDAdjoint.CovariantTensor E p),
    CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T →
    ASDAdjoint.OrbifoldSmoothTensor E S.atlas p T →
    ∀ C₀ : Set (Completion.Ambient d), IsCompact C₀ →
      (∀ q : P, q.val ∉ C₀ → T q = 0) →
      ∀ m : ℕ, MemLp
        (CovariantSobolev.weightedJet ASDAdjoint.AdjointModel g D.val
          ASDDomains.coefficientBasis (fun _ => 1) T m) 2 μ := by
  intro K d ν omega S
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
  letI : BorelSpace P := ⟨rfl⟩
  dsimp only
  intro hν hGeom hBorel p T hT hOrb C₀ hC₀ hZero m
  have hMeas :=
    OriginalASDNativeSmoothTensorAllPhysicalCFCJetsAreBorel.the_same_smooth_native_tensor_has_borel_original_weighted_CFC_jets
      S (fun a => (hBorel a).1) (fun a => (hBorel a).2.2.2) p T hT
      (fun _ => 1) measurable_const m
  let Y := CovariantSobolev.JetValue (n := 4)
    (r := ASDDomains.coefficientDimension) p m
  letI : MeasurableSpace Y := borel Y
  letI : BorelSpace Y := ⟨rfl⟩
  exact ambient_compact_smooth_lift_has_all_actual_finite_jets
    S hν hGeom p m T C₀ hC₀ hT hOrb hMeas.aestronglyMeasurable
    (exterior_read_vanishes E J g A.val.val D p T hT C₀ hC₀ hZero m)

/-- The point in the closure is the image of the displayed core element.
The representative comparisons are made in its actual L² coordinates. -/
private theorem read_core_image
    {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
    {ν : ℕ} {omega : ℝ}
    (E : FramedSU2Bundle.{u} d G) (J : ASDAdjoint.Geometry E)
    (atlas : ASDAdjoint.OrbifoldAtlas E ν omega)
    (g : ASDGeometry.Metric G) (μ : ASDGeometry.VolumeMeasure G)
    (A : E.NativeConnection) (D : ASDAdjoint.NativeAdjointConnection E J A)
    (p k : ℕ) (b : ASDDomains.OrbifoldCore E J atlas g μ A D p k) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    letI : MeasurableSpace (ASDGeometry.Complement G) :=
      borel (ASDGeometry.Complement G)
    let x := ASDDomains.jetMap E J atlas g μ A D p k b
    x ∈ ASDDomains.SobolevJetSet E J atlas g μ A D p k ∧
    ∀ i : Fin (k + 1), ⇑(x i) =ᵐ[μ]
      CovariantSobolev.weightedJet ASDAdjoint.AdjointModel g D.val
        ASDDomains.coefficientBasis (fun _ => 1) b.val.val i.val := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement G) :=
    borel (ASDGeometry.Complement G)
  let j := ASDDomains.jetMap E J atlas g μ A D p k
  have hRange : j b ∈ Set.range j := ⟨b, rfl⟩
  refine ⟨subset_closure hRange, ?_⟩
  intro i
  exact (b.val.property.2 i).coeFn_toLp

/-- The same smooth off-axis readings supply the genuine deck condition.
Every finite truncation then enters the original core with tensor exactly T. -/
theorem one_compact_lift_with_every_finite_actual_jet_enters_the_original_core :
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
  let F := ASDAdjoint.AdjointModel
  let W := ASDAdjoint.Fiber E
  let Z := Model 4
  let Tan := TangentSpace (𝓡 4) (M := P)
  let FiberMap := F →L[ℝ] F
  let TangentMap := Z →L[ℝ] Z
  (∀ a : P,
    @Measurable P FiberMap (borel P) (borel FiberMap)
      (fun q => ((trivializationAt F W q).continuousLinearMapAt ℝ q).comp
        ((trivializationAt F W a).symmL ℝ q)) ∧
    @Measurable P FiberMap (borel P) (borel FiberMap)
      (fun q => ((trivializationAt F W a).continuousLinearMapAt ℝ q).comp
        ((trivializationAt F W q).symmL ℝ q)) ∧
    @Measurable P TangentMap (borel P) (borel TangentMap)
      (fun q => ((trivializationAt Z Tan q).continuousLinearMapAt ℝ q).comp
        ((trivializationAt Z Tan a).symmL ℝ q)) ∧
    @Measurable P TangentMap (borel P) (borel TangentMap)
      (fun q => ((trivializationAt Z Tan a).continuousLinearMapAt ℝ q).comp
        ((trivializationAt Z Tan q).symmL ℝ q))) →
  ∀ (p : ℕ) (T : ASDAdjoint.CovariantTensor E p),
    CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T →
    (∀ s : Completion.Surface d,
      let C := S.atlas.charts s
      ∃ f : Model 4 → (Model 4 [×p]→L[ℝ] ASDAdjoint.AdjointModel),
        ContDiffOn ℝ ∞ f (ASDGeometry.uniformizingSource G ν C.chart) ∧
        ∀ (z : ASDAdjoint.OffAxisSource ν C.chart) (v : Fin p → Model 4),
          f z.val v = C.fiberIsometry z (T (ASDAdjoint.coverPoint ν C.chart z)
            (fun i => ASDAdjoint.coverTangent ν C.chart z (v i)))) →
    ASDAdjoint.OrbifoldSmoothTensor E S.atlas p T ∧
    ∀ C₀ : Set (Completion.Ambient d), IsCompact C₀ →
      (∀ q : P, q.val ∉ C₀ → T q = 0) →
      ∀ k : ℕ, ∃ b : ASDDomains.OrbifoldCore E J S.atlas g μ A.val.val D p k,
        b.val.val = T ∧
        let x := ASDDomains.jetMap E J S.atlas g μ A.val.val D p k b
        x ∈ ASDDomains.SobolevJetSet E J S.atlas g μ A.val.val D p k ∧
        ∀ i : Fin (k + 1), ⇑(x i) =ᵐ[μ]
          CovariantSobolev.weightedJet ASDAdjoint.AdjointModel g D.val
            ASDDomains.coefficientBasis (fun _ => 1) T i.val := by
  intro K d ν omega S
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
  letI : BorelSpace P := ⟨rfl⟩
  dsimp only
  intro hν hGeom hBorel p T hT hLift
  have hOrb : ASDAdjoint.OrbifoldSmoothTensor E S.atlas p T := by
    intro s
    let C := S.atlas.charts s
    obtain ⟨f, hf, hRead⟩ := hLift s
    exact smooth_native_cover_read_is_actual_deck_equivariant E C p T f hf hRead
  refine ⟨hOrb, ?_⟩
  intro C₀ hC₀ hZero k
  have hRows := integrable_square_of_row S hν hGeom hBorel p T hT hOrb C₀ hC₀ hZero
  have hL2 (i : Fin (k + 1)) : MemLp
      (CovariantSobolev.weightedJet ASDAdjoint.AdjointModel g D.val
        ASDDomains.coefficientBasis (fun _ => 1) T i.val) 2 μ :=
    hRows i.val
  let b : ASDDomains.OrbifoldCore E J S.atlas g μ A.val.val D p k :=
    ⟨⟨T, hT, hL2⟩, hOrb⟩
  exact ⟨b, rfl, read_core_image E J S.atlas g μ A.val.val D p k b⟩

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
  let F := ASDAdjoint.AdjointModel
  let W := ASDAdjoint.Fiber E
  let Z := Model 4
  let Tan := TangentSpace (𝓡 4) (M := P)
  let FiberMap := F →L[ℝ] F
  let TangentMap := Z →L[ℝ] Z
  (∀ a : P,
    @Measurable P FiberMap (borel P) (borel FiberMap)
      (fun q => ((trivializationAt F W q).continuousLinearMapAt ℝ q).comp
        ((trivializationAt F W a).symmL ℝ q)) ∧
    @Measurable P FiberMap (borel P) (borel FiberMap)
      (fun q => ((trivializationAt F W a).continuousLinearMapAt ℝ q).comp
        ((trivializationAt F W q).symmL ℝ q)) ∧
    @Measurable P TangentMap (borel P) (borel TangentMap)
      (fun q => ((trivializationAt Z Tan q).continuousLinearMapAt ℝ q).comp
        ((trivializationAt Z Tan a).symmL ℝ q)) ∧
    @Measurable P TangentMap (borel P) (borel TangentMap)
      (fun q => ((trivializationAt Z Tan a).continuousLinearMapAt ℝ q).comp
        ((trivializationAt Z Tan q).symmL ℝ q))) →
  ∀ (p : ℕ) (T : ASDAdjoint.CovariantTensor E p),
    CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T →
    (∀ s : Completion.Surface d,
      let C := S.atlas.charts s
      ∃ f : Model 4 → (Model 4 [×p]→L[ℝ] ASDAdjoint.AdjointModel),
        ContDiffOn ℝ ∞ f (ASDGeometry.uniformizingSource G ν C.chart) ∧
        ∀ (z : ASDAdjoint.OffAxisSource ν C.chart) (v : Fin p → Model 4),
          f z.val v = C.fiberIsometry z (T (ASDAdjoint.coverPoint ν C.chart z)
            (fun i => ASDAdjoint.coverTangent ν C.chart z (v i)))) →
    ASDAdjoint.OrbifoldSmoothTensor E S.atlas p T ∧
    ∀ C₀ : Set (Completion.Ambient d), IsCompact C₀ →
      (∀ q : P, q.val ∉ C₀ → T q = 0) →
      ∀ k : ℕ, ∃ b : ASDDomains.OrbifoldCore E J S.atlas g μ A.val.val D p k,
        b.val.val = T ∧
        let x := ASDDomains.jetMap E J S.atlas g μ A.val.val D p k b
        x ∈ ASDDomains.SobolevJetSet E J S.atlas g μ A.val.val D p k ∧
        ∀ i : Fin (k + 1), ⇑(x i) =ᵐ[μ]
          CovariantSobolev.weightedJet ASDAdjoint.AdjointModel g D.val
            ASDDomains.coefficientBasis (fun _ => 1) T i.val := one_compact_lift_with_every_finite_actual_jet_enters_the_original_core.{u}

end KnotHolonomy.ProofExecution20261113.OriginalOneCompactLiftWithEveryFiniteActualJetEntersTheOriginalCore
