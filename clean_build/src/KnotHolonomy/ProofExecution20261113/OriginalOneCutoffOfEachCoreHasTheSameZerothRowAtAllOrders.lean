import KnotHolonomy.ProofExecution20261113.OriginalOneCompactLiftWithEveryFiniteActualJetEntersTheOriginalCore
import KnotHolonomy.ProofExecution20261113.OriginalASDFiniteCompactAdjointPartitionGivesSameSobolevAdmission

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
set_option backward.isDefEq.respectTransparency.types false

open KnotHolonomy.ProofExecution20261113.OriginalOneCompactLiftWithEveryFiniteActualJetEntersTheOriginalCore

namespace KnotHolonomy.ProofExecution20261113.OriginalOneCutoffOfEachCoreHasTheSameZerothRowAtAllOrders

universe u

/-- Smoothness on the complement follows by evaluating on arbitrary local
smooth vector fields, also for the empty tuple of fields in degree zero. -/
private theorem smooth_cutoff_product
    {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
    (E : FramedSU2Bundle.{u} d G) (J : ASDAdjoint.Geometry E)
    (p : ℕ) (χ : ASDGeometry.Complement G → ℝ) (T : ASDAdjoint.CovariantTensor E p) :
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

/-- Multiply on the full uniformizing source. The off-axis formula then uses
linearity in the target of the very same chart isometry. -/
private theorem cutoff_product_lift
    {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
    {ν : ℕ} {omega : ℝ}
    (E : FramedSU2Bundle.{u} d G) (atlas : ASDAdjoint.OrbifoldAtlas E ν omega)
    (p : ℕ) (χ : ASDGeometry.Complement G → ℝ) (Z : ASDAdjoint.CovariantTensor E p)
    (hc : ASDDomains.OrbifoldScalar E atlas χ)
    (hZ : ASDAdjoint.OrbifoldSmoothTensor E atlas p Z) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    let T : ASDAdjoint.CovariantTensor E p := fun q => χ q • Z q
    ∀ s : Completion.Surface d,
      let C := atlas.charts s
      ∃ f : Model 4 → (Model 4 [×p]→L[ℝ] ASDAdjoint.AdjointModel),
        ContDiffOn ℝ ∞ f (ASDGeometry.uniformizingSource G ν C.chart) ∧
        ∀ (z : ASDAdjoint.OffAxisSource ν C.chart) (v : Fin p → Model 4),
          f z.val v = C.fiberIsometry z (T (ASDAdjoint.coverPoint ν C.chart z)
            (fun i => ASDAdjoint.coverTangent ν C.chart z (v i))) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro T s
  let C := atlas.charts s
  obtain ⟨a, ha, haRead, _⟩ := hc s
  obtain ⟨f, hf, hfRead, _⟩ := hZ s
  refine ⟨fun y => a y • f y, ha.smul hf, ?_⟩
  intro z v
  change a z.val • f z.val v = C.fiberIsometry z
    (χ (ASDAdjoint.coverPoint ν C.chart z) • Z (ASDAdjoint.coverPoint ν C.chart z)
      (fun i => ASDAdjoint.coverTangent ν C.chart z (v i)))
  rw [haRead z, hfRead z v, map_smul]

/-- At order zero the native smooth jet is read by the fiberwise CFC linear
map. Both weights here are exactly one, independently of the cutoff. -/
private theorem smooth_zeroth_product
    {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
    (E : FramedSU2Bundle.{u} d G) (J : ASDAdjoint.Geometry E)
    (g : ASDGeometry.Metric G) (A : E.NativeConnection)
    (D : ASDAdjoint.NativeAdjointConnection E J A)
    (p : ℕ) (χ : ASDGeometry.Complement G → ℝ) (Z : ASDAdjoint.CovariantTensor E p) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    let F := ASDAdjoint.AdjointModel
    let B := ASDDomains.coefficientBasis
    let T : ASDAdjoint.CovariantTensor E p := fun q => χ q • Z q
    ∀ q : ASDGeometry.Complement G,
      CovariantSobolev.weightedJet F g D.val B (fun _ => 1) T 0 q =
        χ q • CovariantSobolev.weightedJet F g D.val B (fun _ => 1) Z 0 q := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  intro F B T q
  let R := CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber E) (p := p)
    F g q B
  have hRead (Y : ASDAdjoint.CovariantTensor E p) :
      CovariantSobolev.weightedJet F g D.val B (fun _ => 1) Y 0 q = R (Y q) := by
    calc
      _ = (1 : ℝ) • R (Y q) :=
        LiteralJetReadout.weightedJet_eq_smul_originalTensorReadout
          F g D.val B (fun _ => 1) Y 0 q (Y q) (by
            funext v
            change Y q (fun i => FiberBundle.extend (Model 4) (v i) q) = Y q v
            apply congrArg (fun w : Fin p → TangentSpace (𝓡 4) q => Y q w)
            funext i
            exact FiberBundle.extend_apply_self (Model 4) (v i))
      _ = R (Y q) := one_smul ℝ _
  rw [hRead T, hRead Z]
  exact map_smul R (χ q) (Z q)

/-- A physical realization of the cutoff fixes the first row of any
weak witness with that zeroth tensor. No derivative of a representative
of an L² class is taken. -/
private theorem weak_zeroth_product
    {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
    {ν : ℕ} {omega : ℝ}
    (E : FramedSU2Bundle.{u} d G) (J : ASDAdjoint.Geometry E)
    (atlas : ASDAdjoint.OrbifoldAtlas E ν omega)
    (g : ASDGeometry.Metric G) (μ : ASDGeometry.VolumeMeasure G)
    (A : E.NativeConnection) (D : ASDAdjoint.NativeAdjointConnection E J A)
    (p h : ℕ) (χ : ASDGeometry.Complement G → ℝ)
    (z : ASDDomains.Sobolev E J atlas g μ A D p h)
    (Y : ASDAdjoint.CovariantTensor E p) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    letI : MeasurableSpace (ASDGeometry.Complement G) := borel (ASDGeometry.Complement G)
    let F := ASDAdjoint.AdjointModel
    let W := ASDAdjoint.Fiber E
    let B := ASDDomains.coefficientBasis
    ∀ T : CovariantWeakSobolev.WeakJetWitness (n := 4) (V := W)
        F g D.val B μ (fun _ => 1) p h,
      (∀ q, T.val 0 q = χ q • Y q) →
      ASDDomains.PhysicalRealization E J atlas g μ A D p h χ z
        (fun q => χ q • Y q) →
      let jet := CovariantWeakSobolev.weakJetLpMap F g D.val B μ (fun _ => 1) p h T
      ⇑(jet 0) =ᵐ[μ] fun q => χ q • (z.val 0) q := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement G) := borel (ASDGeometry.Complement G)
  intro F _W B T hZero hRealization jet
  have hRead : ⇑(jet 0) =ᵐ[μ]
      CovariantWeakSobolev.weightedTensor F g B (fun _ => 1) (T.val 0) :=
    (T.property.2.2 0).coeFn_toLp
  refine hRead.trans ?_
  have hTensor : T.val 0 = fun q => χ q • Y q := funext hZero
  rw [hTensor]
  exact hRealization

/-- Compare the two L² classes by their actual representatives. The
null sets for the two finite orders do not have to be uniform in k. -/
private theorem same_row_of_ae_products
    {P H : Type*} [MeasurableSpace P] [NormedAddCommGroup H] [NormedSpace ℝ H]
    {μ : Measure P} (x y z : Lp H 2 μ) (χ : P → ℝ) (u v : P → H)
    (hx : ⇑x =ᵐ[μ] u)
    (hy : ⇑y =ᵐ[μ] v)
    (hz : ⇑z =ᵐ[μ] fun q => χ q • x q)
    (hProduct : ∀ q, v q = χ q • u q) :
    y = z := by
  apply Lp.ext
  filter_upwards [hx, hy, hz] with q hxq hyq hzq
  exact hyq.trans ((hProduct q).trans
    ((congrArg (fun a : H => χ q • a) hxq.symm).trans hzq.symm))

/-- The sequence is chosen in the prescribed order h before quantifying
over any of the comparison orders. Each of its zeroth slots therefore
has simultaneous witnesses throughout the full Sobolev scale. -/
theorem one_cutoff_of_each_core_has_the_same_zeroth_row_at_all_orders :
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
  ∀ p h : ℕ,
    let V := fun k => ASDDomains.Sobolev E J S.atlas g μ A.val.val D p k
    let C := fun k => ASDDomains.OrbifoldCore E J S.atlas g μ A.val.val D p k
    ∀ u : C h, ∃ x : ℕ → V h,
      Tendsto x atTop (𝓝 (ASDDomains.ofCore E J S.atlas g μ A.val.val D p h u)) ∧
      ∀ n k : ℕ, ∃ b : C k,
        (ASDDomains.ofCore E J S.atlas g μ A.val.val D p k b).val 0 = (x n).val 0 := by
  intro K d ν omega S G P E J g A D μ
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.ambientT2
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  letI : MeasurableSpace P := borel P
  intro hν hGeom F W _Z _Tan _FiberMap _TangentMap hFrames p h V C u
  let B := ASDDomains.coefficientBasis
  let z : V h := ASDDomains.ofCore E J S.atlas g μ A.val.val D p h u
  let Weak := CovariantWeakSobolev.WeakJetWitness (n := 4) (V := W)
    F g D.val B μ (fun _ => 1) p h
  let jet : Weak → ASDDomains.JetSpace μ p h :=
    CovariantWeakSobolev.weakJetLpMap (n := 4) (V := W)
      F g D.val B μ (fun _ => 1) p h
  obtain ⟨T, _, hJet, hPhysical⟩ :=
    OriginalASDClosedAdjointJetsHaveTheirActualWeakWitness.the_same_original_closed_adjoint_jets_are_actual_weak_jets
      S hGeom p h z
  obtain ⟨_, _, χ, _, _, _, _, hχ, _, hTruncate⟩ :=
    OriginalASDAdjointWeakJetsCutToTheirActualCompactSupports.the_same_original_adjoint_weak_jets_cut_to_actual_compact_supports
      S hGeom hFrames
  obtain ⟨_, _, hT⟩ := hTruncate p h
  obtain ⟨Tn, hZero, _, _, _, hLimit⟩ := hT T
  -- Re-enter the original core closure using the maximal-domain theorem.
  have hAdmission : S.SobolevAdmissionOutput p h (fun _ => 1) :=
    OriginalASDFiniteCompactAdjointPartitionGivesSameSobolevAdmission.the_same_original_adjoint_core_equals_the_actual_maximal_weak_domain
      S hν hGeom hFrames p h (fun _ => 1)
  have hMaximal : ASDDomains.SobolevJetSet E J S.atlas g μ A.val.val D p h =
      CovariantWeakSobolev.MaximalWeakJetSet (V := W) F g D.val B μ (fun _ => 1) p h :=
    hAdmission.maximal
  have hMem (U : Weak) :
      jet U ∈ ASDDomains.SobolevJetSet E J S.atlas g μ A.val.val D p h := by
    rw [hMaximal]
    exact ⟨U, rfl⟩
  let x : ℕ → V h := fun n => ⟨jet (Tn n), hMem (Tn n)⟩
  refine ⟨x, ?_, ?_⟩
  · apply tendsto_subtype_rng.mpr
    change Tendsto (fun n => jet (Tn n)) atTop (𝓝 z.val)
    have hJet' : jet T = z.val := hJet
    rw [← hJet']
    exact hLimit
  intro n
  let ρ : P → ℝ := fun q => χ n q.val
  have hWeak : ⇑((x n).val 0) =ᵐ[μ] fun q => ρ q • (z.val 0) q :=
    weak_zeroth_product E J S.atlas g μ A.val.val D p h ρ z (T.val 0)
      (Tn n) (hZero n) (hPhysical ρ)
  -- First restrict the ambient cutoff to the open complement, keeping
  -- its support in the ambient space. This compact set may meet the axis.
  let Y : ASDAdjoint.CovariantTensor E p := u.val.val
  let U : ASDAdjoint.CovariantTensor E p := fun q => ρ q • Y q
  have hVal : ContMDiff (𝓡 4) (𝓡 4) ∞ (Subtype.val : P → Completion.Ambient d) :=
    contMDiff_subtype_val (I := 𝓡 4) (U := G.complementOpen)
  have hρ : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ ρ := (hχ n).1.comp hVal
  have hSmooth : CovariantSobolev.SmoothTensor F U :=
    smooth_cutoff_product E J p ρ Y hρ u.val.property.1
  have hOrbifold : ASDDomains.OrbifoldScalar E S.atlas ρ := (hχ n).2.2.1
  have hLift := cutoff_product_lift E S.atlas p ρ Y hOrbifold u.property
  have hCompact : IsCompact (tsupport (χ n)) := (hχ n).2.1
  have hSupp (q : P) (hq : q.val ∉ tsupport (χ n)) : U q = 0 := by
    have hz : χ n q.val = 0 := image_eq_zero_of_notMem_tsupport hq
    change χ n q.val • Y q = 0
    exact (congrArg (fun c : ℝ => c • Y q) hz).trans (zero_smul ℝ (Y q))
  have hAll :=
    (one_compact_lift_with_every_finite_actual_jet_enters_the_original_core
      S hν hGeom hFrames p U hSmooth hLift).2 (tsupport (χ n)) hCompact hSupp
  have hOriginal : ⇑(z.val 0) =ᵐ[μ]
      CovariantSobolev.weightedJet F g D.val B (fun _ => 1) Y 0 :=
    (u.val.property.2 0).coeFn_toLp
  have hPoint (q : P) :
      CovariantSobolev.weightedJet F g D.val B (fun _ => 1) U 0 q =
        ρ q • CovariantSobolev.weightedJet F g D.val B (fun _ => 1) Y 0 q :=
    smooth_zeroth_product E J g A.val.val D p ρ Y q
  -- Only now choose a jet order. Neither the support nor the input to
  -- the smooth zeroth readout depends on this choice.
  intro k
  obtain ⟨b, _, _, hRows⟩ := hAll k
  let y := ASDDomains.ofCore E J S.atlas g μ A.val.val D p k b
  have hCut : ⇑(y.val 0) =ᵐ[μ]
      CovariantSobolev.weightedJet F g D.val B (fun _ => 1) U 0 :=
    hRows 0
  exact ⟨b, same_row_of_ae_products (z.val 0) (y.val 0) ((x n).val 0) ρ
    (CovariantSobolev.weightedJet F g D.val B (fun _ => 1) Y 0)
    (CovariantSobolev.weightedJet F g D.val B (fun _ => 1) U 0)
    hOriginal hCut hWeak hPoint⟩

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
  ∀ p h : ℕ,
    let V := fun k => ASDDomains.Sobolev E J S.atlas g μ A.val.val D p k
    let C := fun k => ASDDomains.OrbifoldCore E J S.atlas g μ A.val.val D p k
    ∀ u : C h, ∃ x : ℕ → V h,
      Tendsto x atTop (𝓝 (ASDDomains.ofCore E J S.atlas g μ A.val.val D p h u)) ∧
      ∀ n k : ℕ, ∃ b : C k,
        (ASDDomains.ofCore E J S.atlas g μ A.val.val D p k b).val 0 = (x n).val 0 := one_cutoff_of_each_core_has_the_same_zeroth_row_at_all_orders.{u}

end KnotHolonomy.ProofExecution20261113.OriginalOneCutoffOfEachCoreHasTheSameZerothRowAtAllOrders
