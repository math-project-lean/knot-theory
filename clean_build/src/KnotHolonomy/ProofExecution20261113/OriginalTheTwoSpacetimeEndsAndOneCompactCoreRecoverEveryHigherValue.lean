import KnotHolonomy.ProofExecution20261113.OriginalOneCompactLiftWithEveryFiniteActualJetEntersTheOriginalCore
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherWeightOperators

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

open OriginalASDRegularSourcePRO002RealizationNativeSubmodules
set_option backward.isDefEq.respectTransparency.types false

namespace KnotHolonomy.ProofExecution20261113.OriginalTheTwoSpacetimeEndsAndOneCompactCoreRecoverEveryHigherValue

universe u

/-- Identify the residual coefficient using the finite partition. This also
works for an empty family of interior patches. -/
private theorem residual_is_body_sum
    {P : Type*} {n : ℕ} (χ : (Fin n ⊕ Bool) → P → ℝ)
    (h : ∀ p : P, (∑ i : Fin n ⊕ Bool, (χ i p) ^ 2) = 1) (p : P) :
    1 - (χ (.inr false) p) ^ 2 - (χ (.inr true) p) ^ 2 =
      ∑ i : Fin n, (χ (.inl i) p) ^ 2 := by
  have hp := h p
  rw [Fintype.sum_sum_type, Fintype.sum_bool] at hp
  linarith only [hp]

/-- Take the closures after mapping into the ambient space. Neither the
complement nor the individual patches need to be closed there. -/
private theorem ambient_support_of_residual
    {P Q : Type*} [TopologicalSpace P] [TopologicalSpace Q]
    (ι : P → Q) {n : ℕ} (V : Fin n → Set P) (χ : (Fin n ⊕ Bool) → P → ℝ)
    (hCompact : ∀ i, IsCompact (closure (ι '' V i)))
    (hSupp : ∀ i, tsupport (χ (.inl i)) ⊆ V i)
    (hSum : ∀ p : P, (∑ i : Fin n ⊕ Bool, (χ i p) ^ 2) = 1) :
    ∃ C : Set Q, IsCompact C ∧ ∀ p : P, ι p ∉ C →
      1 - (χ (.inr false) p) ^ 2 - (χ (.inr true) p) ^ 2 = 0 := by
  let C := ⋃ i, closure (ι '' V i)
  have hC : IsCompact C := isCompact_iUnion hCompact
  refine ⟨C, hC, ?_⟩
  intro p hp
  rw [residual_is_body_sum χ hSum p]
  apply Finset.sum_eq_zero
  intro i _
  have hOut : p ∉ tsupport (χ (.inl i)) := by
    intro h
    have hImage : ι p ∈ ι '' V i := ⟨p, hSupp i h, rfl⟩
    exact hp (mem_iUnion.mpr ⟨i, subset_closure hImage⟩)
  have hz : χ (.inl i) p = 0 := image_eq_zero_of_notMem_tsupport hOut
  rw [hz, sq, zero_mul]

private theorem smooth_residual_product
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

/-- The two end lifts and the tensor lift live on the same full chart.
Only the off-axis evaluations are used to identify their product. -/
private theorem residual_product_lift
    {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
    {ν : ℕ} {omega : ℝ}
    (E : FramedSU2Bundle.{u} d G) (atlas : ASDAdjoint.OrbifoldAtlas E ν omega)
    (c : Bool → ASDGeometry.Complement G → ℝ) (Z : ASDAdjoint.CovariantTensor E 1)
    (hc : ∀ e, ASDDomains.OrbifoldScalar E atlas (c e))
    (hZ : ASDAdjoint.OrbifoldSmoothTensor E atlas 1 Z) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    let ρ := fun p => 1 - (c false p) ^ 2 - (c true p) ^ 2
    let T : ASDAdjoint.CovariantTensor E 1 := fun p => ρ p • Z p
    ∀ s : Completion.Surface d,
      let C := atlas.charts s
      ∃ f : Model 4 → (Model 4 [×1]→L[ℝ] ASDAdjoint.AdjointModel),
        ContDiffOn ℝ ∞ f (ASDGeometry.uniformizingSource G ν C.chart) ∧
        ∀ (z : ASDAdjoint.OffAxisSource ν C.chart) (v : Fin 1 → Model 4),
          f z.val v = C.fiberIsometry z (T (ASDAdjoint.coverPoint ν C.chart z)
            (fun i => ASDAdjoint.coverTangent ν C.chart z (v i))) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro ρ T s
  let C := atlas.charts s
  obtain ⟨a, ha, haRead, _⟩ := hc false s
  obtain ⟨b, hb, hbRead, _⟩ := hc true s
  obtain ⟨f, hf, hfRead, _⟩ := hZ s
  let r := fun y => 1 - (a y) ^ 2 - (b y) ^ 2
  have hr : ContDiffOn ℝ ∞ r (ASDGeometry.uniformizingSource G ν C.chart) := by
    simp only [r, sq]
    exact (contDiffOn_const.sub (ha.mul ha)).sub (hb.mul hb)
  have hrRead (z : ASDAdjoint.OffAxisSource ν C.chart) :
      r z.val = ρ (ASDAdjoint.coverPoint ν C.chart z) := by
    unfold r ρ
    rw [haRead z, hbRead z]
  refine ⟨fun y => r y • f y, hr.smul hf, ?_⟩
  intro z v
  change r z.val • f z.val v = C.fiberIsometry z
    (ρ (ASDAdjoint.coverPoint ν C.chart z) • Z (ASDAdjoint.coverPoint ν C.chart z)
      (fun i => ASDAdjoint.coverTangent ν C.chart z (v i)))
  rw [hrRead z, hfRead z v, map_smul]

/-- Add actual representatives only on the intersection of their full
measure sets and the two sets witnessing addition in L². -/
private theorem three_values
    {P H : Type*} [MeasurableSpace P] [NormedAddCommGroup H] [NormedSpace ℝ H]
    {μ : Measure P} (a b c : Lp H 2 μ) (s t : P → ℝ) (v : P → H)
    (ha : ⇑a =ᵐ[μ] fun p => (1 - s p - t p) • v p)
    (hb : ⇑b =ᵐ[μ] fun p => s p • v p)
    (hc : ⇑c =ᵐ[μ] fun p => t p • v p) :
    ⇑(a + b + c) =ᵐ[μ] v := by
  filter_upwards [Lp.coeFn_add (a + b) c, Lp.coeFn_add a b, ha, hb, hc]
    with p hp hab ha' hb' hc'
  change (a + b + c) p = (a + b) p + c p at hp
  change (a + b) p = a p + b p at hab
  change a p = (1 - s p - t p) • v p at ha'
  change b p = s p • v p at hb'
  change c p = t p • v p at hc'
  have hOne : (1 - s p - t p) + s p + t p = 1 := by ring
  rw [hp, hab, ha', hb', hc', ← add_smul, ← add_smul, hOne, one_smul]

/-- Membership is taken in the literal closure of the original core
image. Use the submodule identity at the requested order only. -/
private theorem add_in_native_carrier
    {K : Representative} {d : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} d ν omega) (l : ℕ)
    (a b c : ASDDomains.JetSpace S.measure 1 l) :
    let Y := ASDDomains.SobolevJetSet S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference.val.val S.nativeAdjoint 1 l
    a ∈ Y → b ∈ Y → c ∈ Y → a + b + c ∈ Y := by
  intro Y ha hb hc
  let L := originalNativeSobolevSubmodule S 1 l
  have hL : (L : Set _) = Y :=
    originalNativeSobolevSubmodule_has_exactly_the_original_carrier S 1 l
  rw [← hL] at ha hb hc ⊢
  exact L.add_mem (L.add_mem ha hb) hc

/-- A single compact core supplies the body at every order, independently
of how the two completed end vectors were obtained. -/
theorem the_two_spacetime_ends_and_one_compact_core_recover_every_higher_value :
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
  let U := Model 4
  let Tan := TangentSpace (𝓡 4) (M := P)
  let FiberMap := F →L[ℝ] F
  let TangentMap := U →L[ℝ] U
  (∀ a : P,
    @Measurable P FiberMap (borel P) (borel FiberMap)
      (fun q => ((trivializationAt F W q).continuousLinearMapAt ℝ q).comp
        ((trivializationAt F W a).symmL ℝ q)) ∧
    @Measurable P FiberMap (borel P) (borel FiberMap)
      (fun q => ((trivializationAt F W a).continuousLinearMapAt ℝ q).comp
        ((trivializationAt F W q).symmL ℝ q)) ∧
    @Measurable P TangentMap (borel P) (borel TangentMap)
      (fun q => ((trivializationAt U Tan q).continuousLinearMapAt ℝ q).comp
        ((trivializationAt U Tan a).symmL ℝ q)) ∧
    @Measurable P TangentMap (borel P) (borel TangentMap)
      (fun q => ((trivializationAt U Tan a).continuousLinearMapAt ℝ q).comp
        ((trivializationAt U Tan q).symmL ℝ q))) →
  ∀ Z : ASDAdjoint.CovariantTensor E 1,
    CovariantSobolev.SmoothTensor F Z →
    ASDAdjoint.OrbifoldSmoothTensor E S.atlas 1 Z →
  ∀ (n : ℕ) (V : Fin n → Set P) (χ : (Fin n ⊕ Bool) → P → ℝ),
    (∀ i, IsCompact (closure ((fun p : P => p.val) '' V i))) →
    (∀ i, tsupport (χ (.inl i)) ⊆ V i) →
    (∀ p : P, (∑ i : Fin n ⊕ Bool, (χ i p) ^ 2) = 1) →
    (∀ e : Bool, ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ (χ (.inr e))) →
    (∀ e : Bool, ASDDomains.OrbifoldScalar E S.atlas (χ (.inr e))) →
    let ρ := fun p : P => 1 - (χ (.inr false) p) ^ 2 - (χ (.inr true) p) ^ 2
    let T : ASDAdjoint.CovariantTensor E 1 := fun p => ρ p • Z p
    let val := fun p : P =>
      CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber E) (p := 1)
        F g p ASDDomains.coefficientBasis (Z p)
    let X := fun l : ℕ => ASDDomains.Sobolev E J S.atlas g μ A.val.val D 1 l
    ∀ l : ℕ, ∃ b : ASDDomains.OrbifoldCore E J S.atlas g μ A.val.val D 1 l,
      b.val.val = T ∧
      let body := ASDDomains.jetMap E J S.atlas g μ A.val.val D 1 l b
      (⇑(body 0) =ᵐ[μ] fun p => ρ p • val p) ∧
      ∀ highEnd : Bool → X l,
        (∀ e, ⇑((highEnd e).val 0) =ᵐ[μ] fun p => (χ (.inr e) p) ^ 2 • val p) →
        ∃ z : X l, z.val = body + (highEnd false).val + (highEnd true).val ∧
          ⇑(z.val 0) =ᵐ[μ] val := by
  intro K d ν omega S G P E J g A D μ
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.ambientT2
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  letI : MeasurableSpace P := borel P
  intro hν hGeom F _W _U _Tan _FiberMap _TangentMap hBorel Z hZ hOrb
    n V χ hCompact hSupp hSum hSmooth hScalar ρ T val X
  obtain ⟨C, hC, hOut⟩ :=
    ambient_support_of_residual (fun p : P => p.val) V χ hCompact hSupp hSum
  have hVanishing : ∀ p : P, p.val ∉ C → T p = 0 := by
    intro p hp
    have hz : ρ p = 0 := hOut p hp
    change ρ p • Z p = 0
    exact (congrArg (fun c : ℝ => c • Z p) hz).trans (zero_smul ℝ (Z p))
  have hρ : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ ρ := by
    simp only [ρ, sq]
    exact (contMDiff_const.sub ((hSmooth false).mul (hSmooth false))).sub
      ((hSmooth true).mul (hSmooth true))
  have hT : CovariantSobolev.SmoothTensor F T :=
    smooth_residual_product E J ρ Z hρ hZ
  have hLift := residual_product_lift E S.atlas (fun e => χ (.inr e)) Z hScalar hOrb
  have hCore :=
    (one_compact_lift_with_every_finite_actual_jet_enters_the_original_core
      S hν hGeom hBorel 1 T hT hLift).2 C hC hVanishing
  have hPoint (p : P) :
      CovariantSobolev.weightedJet F g D.val ASDDomains.coefficientBasis
        (fun _ => 1) T 0 p = ρ p • val p := by
    calc
      _ = (1 : ℝ) •
          CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber E) (p := 1)
            F g p ASDDomains.coefficientBasis (T p) :=
        LiteralJetReadout.weightedJet_eq_smul_originalTensorReadout
          F g D.val ASDDomains.coefficientBasis (fun _ => 1) T 0 p (T p) (by
            funext v
            change T p (fun i => FiberBundle.extend (Model 4) (v i) p) = T p v
            exact congrArg (T p) (funext fun i => FiberBundle.extend_apply_self _ _))
      _ = ρ p • val p := by
        unfold T val
        rw [one_smul, map_smul]
  intro l
  obtain ⟨b, hb, hBody, hRows⟩ := hCore l
  let body := ASDDomains.jetMap E J S.atlas g μ A.val.val D 1 l b
  have hRead : ⇑(body 0) =ᵐ[μ] fun p => ρ p • val p :=
    (hRows 0).trans (Eventually.of_forall hPoint)
  refine ⟨b, hb, hRead, ?_⟩
  intro highEnd hEnd
  let a := (highEnd false).val
  let c := (highEnd true).val
  have hMem := add_in_native_carrier S l body a c hBody
    (highEnd false).property (highEnd true).property
  refine ⟨⟨body + a + c, hMem⟩, rfl, ?_⟩
  change ⇑(body 0 + a 0 + c 0) =ᵐ[μ] val
  exact three_values (body 0) (a 0) (c 0)
    (fun p => (χ (.inr false) p) ^ 2) (fun p => (χ (.inr true) p) ^ 2)
    val hRead (hEnd false) (hEnd true)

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
  let U := Model 4
  let Tan := TangentSpace (𝓡 4) (M := P)
  let FiberMap := F →L[ℝ] F
  let TangentMap := U →L[ℝ] U
  (∀ a : P,
    @Measurable P FiberMap (borel P) (borel FiberMap)
      (fun q => ((trivializationAt F W q).continuousLinearMapAt ℝ q).comp
        ((trivializationAt F W a).symmL ℝ q)) ∧
    @Measurable P FiberMap (borel P) (borel FiberMap)
      (fun q => ((trivializationAt F W a).continuousLinearMapAt ℝ q).comp
        ((trivializationAt F W q).symmL ℝ q)) ∧
    @Measurable P TangentMap (borel P) (borel TangentMap)
      (fun q => ((trivializationAt U Tan q).continuousLinearMapAt ℝ q).comp
        ((trivializationAt U Tan a).symmL ℝ q)) ∧
    @Measurable P TangentMap (borel P) (borel TangentMap)
      (fun q => ((trivializationAt U Tan a).continuousLinearMapAt ℝ q).comp
        ((trivializationAt U Tan q).symmL ℝ q))) →
  ∀ Z : ASDAdjoint.CovariantTensor E 1,
    CovariantSobolev.SmoothTensor F Z →
    ASDAdjoint.OrbifoldSmoothTensor E S.atlas 1 Z →
  ∀ (n : ℕ) (V : Fin n → Set P) (χ : (Fin n ⊕ Bool) → P → ℝ),
    (∀ i, IsCompact (closure ((fun p : P => p.val) '' V i))) →
    (∀ i, tsupport (χ (.inl i)) ⊆ V i) →
    (∀ p : P, (∑ i : Fin n ⊕ Bool, (χ i p) ^ 2) = 1) →
    (∀ e : Bool, ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ (χ (.inr e))) →
    (∀ e : Bool, ASDDomains.OrbifoldScalar E S.atlas (χ (.inr e))) →
    let ρ := fun p : P => 1 - (χ (.inr false) p) ^ 2 - (χ (.inr true) p) ^ 2
    let T : ASDAdjoint.CovariantTensor E 1 := fun p => ρ p • Z p
    let val := fun p : P =>
      CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber E) (p := 1)
        F g p ASDDomains.coefficientBasis (Z p)
    let X := fun l : ℕ => ASDDomains.Sobolev E J S.atlas g μ A.val.val D 1 l
    ∀ l : ℕ, ∃ b : ASDDomains.OrbifoldCore E J S.atlas g μ A.val.val D 1 l,
      b.val.val = T ∧
      let body := ASDDomains.jetMap E J S.atlas g μ A.val.val D 1 l b
      (⇑(body 0) =ᵐ[μ] fun p => ρ p • val p) ∧
      ∀ highEnd : Bool → X l,
        (∀ e, ⇑((highEnd e).val 0) =ᵐ[μ] fun p => (χ (.inr e) p) ^ 2 • val p) →
        ∃ z : X l, z.val = body + (highEnd false).val + (highEnd true).val ∧
          ⇑(z.val 0) =ᵐ[μ] val := the_two_spacetime_ends_and_one_compact_core_recover_every_higher_value.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTheTwoSpacetimeEndsAndOneCompactCoreRecoverEveryHigherValue
