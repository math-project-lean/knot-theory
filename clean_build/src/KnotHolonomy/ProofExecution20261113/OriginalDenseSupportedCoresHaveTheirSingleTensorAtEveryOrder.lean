import KnotHolonomy.ProofExecution20261113.OriginalOneCutoffOfEachCoreHasTheSameZerothRowAtAllOrders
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

open private smooth_cutoff_product cutoff_product_lift smooth_zeroth_product
  weak_zeroth_product same_row_of_ae_products from
  KnotHolonomy.ProofExecution20261113.OriginalOneCutoffOfEachCoreHasTheSameZerothRowAtAllOrders

namespace KnotHolonomy.ProofExecution20261113.OriginalDenseSupportedCoresHaveTheirSingleTensorAtEveryOrder

universe u

/-- The order-h jet of a single compactly supported tensor equals the
whole truncated weak jet. The tensor itself works in all orders. -/
private theorem supported_approximants :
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
      ∀ n : ℕ, ∃ (a : C h) (Q : Set (Completion.Ambient d)),
        x n = ASDDomains.ofCore E J S.atlas g μ A.val.val D p h a ∧
        IsCompact Q ∧ (∀ q : P, q.val ∉ Q → a.val.val q = 0) ∧
        ∀ k : ℕ, ∃ b : C k, b.val.val = a.val.val := by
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
  obtain ⟨a, ha, _, hRows⟩ := hAll h
  let y : V h := ASDDomains.ofCore E J S.atlas g μ A.val.val D p h a
  have hCut : ⇑(y.val 0) =ᵐ[μ]
      CovariantSobolev.weightedJet F g D.val B (fun _ => 1) U 0 :=
    hRows 0
  have hRow : y.val 0 = (x n).val 0 :=
    same_row_of_ae_products (z.val 0) (y.val 0) ((x n).val 0) ρ
      (CovariantSobolev.weightedJet F g D.val B (fun _ => 1) Y 0)
      (CovariantSobolev.weightedJet F g D.val B (fun _ => 1) U 0)
      hOriginal hCut hWeak hPoint
  have hFaithful : Function.Injective (ASDDomains.zeroJet E J S.atlas g μ A.val.val D p h) :=
    hAdmission.faithful
  have hFull : y = x n := @hFaithful y (x n) hRow
  refine ⟨a, tsupport (χ n), hFull.symm, hCompact, ?_, ?_⟩
  · rw [ha]
    exact hSupp
  intro k
  obtain ⟨b, hb, _⟩ := hAll k
  exact ⟨b, hb.trans ha.symm⟩

theorem dense_supported_cores_have_their_single_tensor_at_every_order :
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
  ∀ p h : ℕ, ∀ X : ∀ k : ℕ, Submodule ℝ (ASDDomains.JetSpace μ p k),
    (∀ k : ℕ, (X k : Set (ASDDomains.JetSpace μ p k)) =
      ASDDomains.SobolevJetSet E J S.atlas g μ A.val.val D p k) →
    let C := fun k => ASDDomains.OrbifoldCore E J S.atlas g μ A.val.val D p k
    let jet := fun k => ASDDomains.jetMap E J S.atlas g μ A.val.val D p k
    Dense {x : X h | ∃ (a : C h) (Q : Set (Completion.Ambient d)),
      x.val = jet h a ∧ IsCompact Q ∧ (∀ q : P, q.val ∉ Q → a.val.val q = 0) ∧
      ∀ k : ℕ, ∃ b : C k, b.val.val = a.val.val} := by
  intro K d ν omega S G P E J g A D μ
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.ambientT2
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  letI : MeasurableSpace P := borel P
  intro hν hGeom _F _W _Z _Tan _FiberMap _TangentMap hFrames p h X hX C jet
  let V := fun k => ASDDomains.Sobolev E J S.atlas g μ A.val.val D p k
  let supported : Set (X h) := {x | ∃ (a : C h) (Q : Set (Completion.Ambient d)),
      x.val = jet h a ∧ IsCompact Q ∧ (∀ q : P, q.val ∉ Q → a.val.val q = 0) ∧
      ∀ k : ℕ, ∃ b : C k, b.val.val = a.val.val}
  let incl : X h → ASDDomains.JetSpace μ p h := fun x => x.val
  -- Only the carrier proof changes when passing to X. In particular
  -- both the ambient jet and its zeroth coordinate are preserved.
  let pack (k : ℕ) (v : V k) : X k := ⟨v.val, by
    change v.val ∈ (X k : Set (ASDDomains.JetSpace μ p k))
    rw [hX k]
    exact v.property⟩
  have hCore : Set.range (jet h) ⊆ closure (incl '' supported) := by
    rintro _ ⟨u, rfl⟩
    obtain ⟨x, hLimit, hSupport⟩ :=
      supported_approximants S hν hGeom hFrames p h u
    have hAmbient : Tendsto (fun n => (x n).val) atTop (𝓝 (jet h u)) :=
      tendsto_subtype_rng.mp hLimit
    apply mem_closure_of_tendsto hAmbient
    apply Eventually.of_forall
    intro n
    refine ⟨pack h (x n), ?_, rfl⟩
    obtain ⟨a, Q, ha, hQ, hZero, hAll⟩ := hSupport n
    exact ⟨a, Q, congrArg (fun v : V h => v.val) ha, hQ, hZero, hAll⟩
  have hAll : closure (Set.range (jet h)) ⊆ closure (incl '' supported) :=
    closure_minimal hCore isClosed_closure
  intro x
  change x ∈ closure supported
  apply closure_subtype.mpr
  have hx : x.val ∈ ASDDomains.SobolevJetSet E J S.atlas g μ A.val.val D p h := by
    rw [← hX h]
    exact x.property
  exact hAll hx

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
  ∀ p h : ℕ, ∀ X : ∀ k : ℕ, Submodule ℝ (ASDDomains.JetSpace μ p k),
    (∀ k : ℕ, (X k : Set (ASDDomains.JetSpace μ p k)) =
      ASDDomains.SobolevJetSet E J S.atlas g μ A.val.val D p k) →
    let C := fun k => ASDDomains.OrbifoldCore E J S.atlas g μ A.val.val D p k
    let jet := fun k => ASDDomains.jetMap E J S.atlas g μ A.val.val D p k
    Dense {x : X h | ∃ (a : C h) (Q : Set (Completion.Ambient d)),
      x.val = jet h a ∧ IsCompact Q ∧ (∀ q : P, q.val ∉ Q → a.val.val q = 0) ∧
      ∀ k : ℕ, ∃ b : C k, b.val.val = a.val.val} := dense_supported_cores_have_their_single_tensor_at_every_order.{u}

end KnotHolonomy.ProofExecution20261113.OriginalDenseSupportedCoresHaveTheirSingleTensorAtEveryOrder
