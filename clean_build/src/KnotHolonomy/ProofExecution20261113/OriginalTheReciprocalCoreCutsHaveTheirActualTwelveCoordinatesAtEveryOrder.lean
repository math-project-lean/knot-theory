import KnotHolonomy.ProofExecution20261113.OriginalEveryBodyCutUsesTheSameSmoothLiftInEveryClosedSourceSpace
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
open KnotHolonomy.ProofExecution20261113.OriginalEveryBodyCutUsesTheSameSmoothLiftInEveryClosedSourceSpace
open OriginalASDRegularSourcePRO002RealizationFirstOrderBounds
set_option backward.isDefEq.respectTransparency.types false

namespace KnotHolonomy.ProofExecution20261113.OriginalTheReciprocalCoreCutsHaveTheirActualTwelveCoordinatesAtEveryOrder

universe u

private theorem smooth_reciprocal_product
    {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
    (E : FramedSU2Bundle.{u} d G) (J : ASDAdjoint.Geometry E)
    (χ : ASDGeometry.Complement G → ℝ) (T : ASDAdjoint.CovariantTensor E 1) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ χ →
    CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T →
    CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel
      (fun q : ASDGeometry.Complement G => χ q • T q) := by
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
    (hLocal.contMDiffAt (hU.mem_nhds hq))).contMDiffWithinAt

/-- Multiply the two supplied chart representatives on the full uniformizer.
Only their off-axis equations are needed to identify the product. -/
private theorem product_lift
    {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
    {ν : ℕ} {omega : ℝ}
    (E : FramedSU2Bundle.{u} d G) (atlas : ASDAdjoint.OrbifoldAtlas E ν omega)
    (χ : ASDGeometry.Complement G → ℝ) (T : ASDAdjoint.CovariantTensor E 1)
    (hχ : ASDDomains.OrbifoldScalar E atlas χ)
    (hT : ASDAdjoint.OrbifoldSmoothTensor E atlas 1 T) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    ∀ s : Completion.Surface d,
      let C := atlas.charts s
      ∃ f : Model 4 → (Model 4 [×1]→L[ℝ] ASDAdjoint.AdjointModel),
        ContDiffOn ℝ ∞ f (ASDGeometry.uniformizingSource G ν C.chart) ∧
        ∀ (z : ASDAdjoint.OffAxisSource ν C.chart) (v : Fin 1 → Model 4),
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

/-- Use the same pointwise reindexing for the actual L² representative. -/
private theorem read_in_L2
    {P U V : Type} [MeasurableSpace P]
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (μ : Measure P) (L : U ≃ₗᵢ[ℝ] V) (z : P → U) (hz : MemLp z 2 μ) :
    ∃ y : Lp V 2 μ, ⇑y =ᵐ[μ] fun q => L (z q) := by
  let A := L.toLinearIsometry.toContinuousLinearMap
  refine ⟨A.compLpL 2 μ (hz.toLp z), ?_⟩
  have ha : ⇑(A.compLpL 2 μ (hz.toLp z)) =ᵐ[μ] fun q => L (hz.toLp z q) :=
    A.coeFn_compLpL (hz.toLp z)
  filter_upwards [ha, hz.coeFn_toLp] with q hq hzq
  exact hq.trans (congrArg L hzq)

/-- A value map that reads the same zero slot therefore reads the cut of
one fixed vector, independently of the order of the ambient source. -/
private theorem read_cut
    {P U V : Type} [MeasurableSpace P]
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {μ : Measure P} (L : U ≃ₗᵢ[ℝ] V) (z : P → U) (y : Lp V 2 μ)
    (hy : ⇑y =ᵐ[μ] fun q => L (z q))
    (κ : P → ℝ) (x : Lp U 2 μ) (v : Lp V 2 μ) (r : P → U)
    (hv : ⇑v =ᵐ[μ] fun q => L (x q))
    (hx : ⇑x =ᵐ[μ] r) (hr : ∀ q, r q = κ q • z q) :
    ⇑v =ᵐ[μ] fun q => κ q • y q := by
  filter_upwards [hv, hx, hy] with q hvq hxq hyq
  change v q = L (x q) at hvq
  change y q = L (z q) at hyq
  rw [hvq, hxq, hr, map_smul, hyq]

theorem the_reciprocal_core_cuts_have_their_actual_twelve_coordinates_at_every_order :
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
  let Ztan := Model 4
  let Tan := TangentSpace (𝓡 4) (M := P)
  let FiberMap := F →L[ℝ] F
  let TangentMap := Ztan →L[ℝ] Ztan
  (∀ a : P,
    @Measurable P FiberMap (borel P) (borel FiberMap)
      (fun q => ((trivializationAt F W q).continuousLinearMapAt ℝ q).comp
        ((trivializationAt F W a).symmL ℝ q)) ∧
    @Measurable P FiberMap (borel P) (borel FiberMap)
      (fun q => ((trivializationAt F W a).continuousLinearMapAt ℝ q).comp
        ((trivializationAt F W q).symmL ℝ q)) ∧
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
    ∀ T : ASDAdjoint.CovariantTensor E 1,
    CovariantSobolev.SmoothTensor F T →
    ASDAdjoint.OrbifoldSmoothTensor E S.atlas 1 T →
    let val := fun q : P =>
      CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber E) (p := 1)
        F g q ASDDomains.coefficientBasis (T q)
    let z := fun q => (φ q)⁻¹ • val q
    let Z : ASDAdjoint.CovariantTensor E 1 := fun q => (φ q)⁻¹ • T q
    MemLp z 2 μ →
    ∀ sourceIndex : CovariantSobolev.JetIndex
        (n := 4) (r := ASDDomains.coefficientDimension) 1 0 ≃ Fin 12,
    let re := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ sourceIndex
    let H := Lp (EuclideanSpace ℝ (Fin 12)) 2 μ
    let κ := fun (n : ℕ) (q : P) =>
      1 - Real.smoothTransition (actualCompletedHeight d q.val - ((n : ℝ) + 2))
    let b : ℕ → ASDAdjoint.CovariantTensor E 1 := fun n q =>
      (φ q)⁻¹ • (κ n q • T q)
    let row := fun (U : ASDAdjoint.CovariantTensor E 1) (j : ℕ) =>
      CovariantSobolev.weightedJet F g D.val ASDDomains.coefficientBasis (fun _ => 1) U j
    CovariantSobolev.SmoothTensor F Z ∧ ASDAdjoint.OrbifoldSmoothTensor E S.atlas 1 Z ∧
    ∃ z₀ : H, (⇑z₀ =ᵐ[μ] fun q => re (z q)) ∧
    ∀ (k : ℕ) (SX : Submodule ℝ (ASDLinearization.SourceSpace μ k)),
      (SX : Set _) = ASDLinearization.SourceSet E J S.atlas g μ A D k →
      ∀ value : SX →L[ℝ] H,
        (∀ x : SX, ⇑(value x) =ᵐ[μ] fun q => re (x.val 0 q)) →
        ∃ x : ℕ → SX,
          (∀ (n : ℕ) (i : Fin (k + 1)), ⇑((x n).val i) =ᵐ[μ] row (b n) i.val) ∧
          (∀ n : ℕ, ⇑(value (x n)) =ᵐ[μ] fun q => κ n q • z₀ q) ∧
          ∀ (n : ℕ) (i : Fin (k + 1)) (q : P), actualCompletedHeight d q.val < (n : ℝ) + 2 →
            row (b n) i.val q = row Z i.val q := by
  intro K d ν omega S G P E J g A D μ
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.ambientT2
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  letI : MeasurableSpace P := borel P
  intro hν hGeom F _W _Ztan _Tan _FiberMap _TangentMap hBorel isR hReg φ hφ
    T hT hOrb val z Z hz sourceIndex re H κ b row
  have hScalar :=
    (same_regular_weight_and_reciprocal_are_original_orbifold_scalars S isR hReg).2
  have hZ : CovariantSobolev.SmoothTensor F Z :=
    smooth_reciprocal_product E J (fun q => (φ q)⁻¹) T hφ hT
  have hLift := product_lift E S.atlas (fun q => (φ q)⁻¹) T hScalar hOrb
  obtain ⟨hOrbZ, hCuts⟩ :=
    every_body_cut_uses_the_same_smooth_lift_in_every_closed_source_space
      S hν hGeom hBorel Z hZ hLift
  obtain ⟨z₀, hz₀⟩ := read_in_L2 μ re z hz
  refine ⟨hZ, hOrbZ, z₀, hz₀, ?_⟩
  intro k SX hSX value hvalue
  have hb (n : ℕ) : (fun q : P => κ n q • Z q) = b n := by
    funext q
    exact smul_comm (κ n q) (φ q)⁻¹ (T q)
  have hOne (n : ℕ) :
      ∃ x : SX, (∀ i : Fin (k + 1), ⇑(x.val i) =ᵐ[μ] row (b n) i.val) ∧
        ∀ (i : Fin (k + 1)) (q : P), actualCompletedHeight d q.val < (n : ℝ) + 2 →
          row (b n) i.val q = row Z i.val q := by
    rw [← hb n]
    exact hCuts k SX hSX n
  choose x hx hplateau using hOne
  refine ⟨x, hx, ?_, hplateau⟩
  intro n
  refine read_cut re z z₀ hz₀ (κ n) ((x n).val 0) (value (x n)) (row (b n) 0)
    (hvalue (x n)) (hx n 0) ?_
  intro q
  calc
    row (b n) 0 q = (1 : ℝ) •
        CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber E) (p := 1)
          F g q ASDDomains.coefficientBasis (b n q) :=
      LiteralJetReadout.weightedJet_eq_smul_originalTensorReadout
        F g D.val ASDDomains.coefficientBasis (fun _ => 1) (b n) 0 q (b n q) (by
          funext v
          change b n q (fun i => FiberBundle.extend (Model 4) (v i) q) = b n q v
          exact congrArg (b n q) (funext fun i => FiberBundle.extend_apply_self _ _))
    _ = (φ q)⁻¹ • (κ n q • val q) := by
      unfold b val
      rw [one_smul, map_smul, map_smul]
    _ = κ n q • z q := smul_comm (φ q)⁻¹ (κ n q) (val q)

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
  let Ztan := Model 4
  let Tan := TangentSpace (𝓡 4) (M := P)
  let FiberMap := F →L[ℝ] F
  let TangentMap := Ztan →L[ℝ] Ztan
  (∀ a : P,
    @Measurable P FiberMap (borel P) (borel FiberMap)
      (fun q => ((trivializationAt F W q).continuousLinearMapAt ℝ q).comp
        ((trivializationAt F W a).symmL ℝ q)) ∧
    @Measurable P FiberMap (borel P) (borel FiberMap)
      (fun q => ((trivializationAt F W a).continuousLinearMapAt ℝ q).comp
        ((trivializationAt F W q).symmL ℝ q)) ∧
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
    ∀ T : ASDAdjoint.CovariantTensor E 1,
    CovariantSobolev.SmoothTensor F T →
    ASDAdjoint.OrbifoldSmoothTensor E S.atlas 1 T →
    let val := fun q : P =>
      CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber E) (p := 1)
        F g q ASDDomains.coefficientBasis (T q)
    let z := fun q => (φ q)⁻¹ • val q
    let Z : ASDAdjoint.CovariantTensor E 1 := fun q => (φ q)⁻¹ • T q
    MemLp z 2 μ →
    ∀ sourceIndex : CovariantSobolev.JetIndex
        (n := 4) (r := ASDDomains.coefficientDimension) 1 0 ≃ Fin 12,
    let re := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ sourceIndex
    let H := Lp (EuclideanSpace ℝ (Fin 12)) 2 μ
    let κ := fun (n : ℕ) (q : P) =>
      1 - Real.smoothTransition (actualCompletedHeight d q.val - ((n : ℝ) + 2))
    let b : ℕ → ASDAdjoint.CovariantTensor E 1 := fun n q =>
      (φ q)⁻¹ • (κ n q • T q)
    let row := fun (U : ASDAdjoint.CovariantTensor E 1) (j : ℕ) =>
      CovariantSobolev.weightedJet F g D.val ASDDomains.coefficientBasis (fun _ => 1) U j
    CovariantSobolev.SmoothTensor F Z ∧ ASDAdjoint.OrbifoldSmoothTensor E S.atlas 1 Z ∧
    ∃ z₀ : H, (⇑z₀ =ᵐ[μ] fun q => re (z q)) ∧
    ∀ (k : ℕ) (SX : Submodule ℝ (ASDLinearization.SourceSpace μ k)),
      (SX : Set _) = ASDLinearization.SourceSet E J S.atlas g μ A D k →
      ∀ value : SX →L[ℝ] H,
        (∀ x : SX, ⇑(value x) =ᵐ[μ] fun q => re (x.val 0 q)) →
        ∃ x : ℕ → SX,
          (∀ (n : ℕ) (i : Fin (k + 1)), ⇑((x n).val i) =ᵐ[μ] row (b n) i.val) ∧
          (∀ n : ℕ, ⇑(value (x n)) =ᵐ[μ] fun q => κ n q • z₀ q) ∧
          ∀ (n : ℕ) (i : Fin (k + 1)) (q : P), actualCompletedHeight d q.val < (n : ℝ) + 2 →
            row (b n) i.val q = row Z i.val q := the_reciprocal_core_cuts_have_their_actual_twelve_coordinates_at_every_order.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTheReciprocalCoreCutsHaveTheirActualTwelveCoordinatesAtEveryOrder
