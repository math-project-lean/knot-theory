import KnotHolonomy.ProofExecution20261113.OriginalTheExponentialGaugeReachesAnyFixedDenseScalarSubspace
import KnotHolonomy.ProofExecution20261113.OriginalTheSingleSharedZerothSlotIsDenseInTheActualScalarDomain

noncomputable section

open Set Filter Function MeasureTheory Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.FullContracts20261013.ASDSectors
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.ProofExecution20261113.OriginalTheExponentialGaugeReachesAnyFixedDenseScalarSubspace
open KnotHolonomy.ProofExecution20261113.OriginalTheSingleSharedZerothSlotIsDenseInTheActualScalarDomain
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal InnerProductSpace

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 1000000
set_option synthInstance.maxSize 8100
set_option maxHeartbeats 64000000
set_option linter.style.haveILetI false

namespace KnotHolonomy.ProofExecution20261113.OriginalAnEquivalentActualRepresentativeHasTheSameScalarRowAtEveryOrder

universe u

/-- Project along a single vector in the dense subspace. The
projection preserves membership in the subspace, including when
that subspace is incomplete. -/
private theorem dense_on_scalar_kernel
    {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (C : Submodule ℝ V) (hC : Dense (C : Set V))
    (Λ : V →L[ℝ] ℝ) (hΛ : ∃ f : V, 0 < Λ f) :
    Dense (C.comap Λ.ker.subtype : Set ↥Λ.ker) := by
  obtain ⟨f, hf⟩ := hΛ
  have hopen : IsOpen {v : V | 0 < Λ v} :=
    isOpen_lt continuous_const Λ.continuous
  obtain ⟨d, hd, hdpos⟩ := hC.exists_mem_open hopen ⟨f, hf⟩
  have hne : Λ d ≠ 0 := ne_of_gt hdpos
  let project : V → ↥Λ.ker := fun v => ⟨v - (Λ v / Λ d) • d, by
    change Λ (v - (Λ v / Λ d) • d) = 0
    rw [map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ hne, sub_self]⟩
  have hcont : Continuous project := by
    unfold project
    apply Continuous.subtype_mk
    exact continuous_id.sub ((Λ.continuous.div_const (Λ d)).smul continuous_const)
  have hsurj : Surjective project := by
    intro v
    refine ⟨v.val, Subtype.ext ?_⟩
    have hz : Λ v.val = 0 := v.property
    change v.val - (Λ v.val / Λ d) • d = v.val
    rw [hz, zero_div, zero_smul, sub_zero]
  apply hsurj.denseRange.dense_of_mapsTo hcont hC
  intro v hv
  exact C.sub_mem hv (C.smul_mem (Λ v / Λ d) hd)

/-- One orbit parameter is chosen before the target order. Each
witness is an element of the actual Sobolev submodule at that order
and its zeroth component agrees as an L² class. -/
theorem an_equivalent_actual_representative_has_the_same_scalar_row_at_every_order :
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
  ∀ Xall : (p k : ℕ) → Submodule ℝ (ASDDomains.JetSpace μ p k),
    (∀ p k, (Xall p k : Set _) =
      ASDDomains.SobolevJetSet E J S.atlas g μ A.val.val D p k) →
    let U := Xall 0 (S.order + 1)
    let h := S.order - 1
    let V := Xall 0 h
    let Ah := Xall 1 S.order
    ∀ Λ : V →L[ℝ] ℝ, (∃ fJ : V, 0 < Λ fJ) →
    ∀ (incl : Ah → S.Configuration)
      (Ehigh : (U × ℝ) ≃L[ℝ] ↥Λ.ker)
      (dA : (U × ℝ) →L[ℝ] Ah) (gauge : Ah →L[ℝ] ↥Λ.ker),
      gauge.comp dA = Ehigh.toContinuousLinearMap →
    ∀ (bracket : (U × ℝ) →L[ℝ] Ah →L[ℝ] Ah)
      (H : (U × ℝ) →L[ℝ] ((Ah × ℝ) →L[ℝ] (Ah × ℝ))),
      (∀ ξ p, H ξ p = (bracket ξ p.1 - p.2 • dA ξ, 0)) →
      let act := fun p : Ah × (U × ℝ) => (@NormedSpace.exp ((Ah × ℝ) →L[ℝ] (Ah × ℝ)) _ _
          (@NonUnitalSeminormedRing.toIsTopologicalRing ((Ah × ℝ) →L[ℝ] (Ah × ℝ))
            (@SeminormedRing.toNonUnitalSeminormedRing ((Ah × ℝ) →L[ℝ] (Ah × ℝ))
              (ContinuousLinearMap.toSeminormedRing (𝕜 := ℝ) (E := (Ah × ℝ))))) (H p.2) (p.1, 1)).1
      (∀ x ξ, S.Equivalent (incl x) (incl (act (x, ξ)))) →
      ∀ x : Ah, IsCompactOperator (fun ξ => bracket ξ x) →
      ∀ O : Set (U × ℝ), O ∈ 𝓝 0 →
        ∃ ξ ∈ O, S.Equivalent (incl x) (incl (act (x, ξ))) ∧
          ∀ k : ℕ, ∃ w : Xall 0 k, w.val 0 = (gauge (act (x, ξ))).val.val 0 := by
  intro K d ν omega S G P E J g A D μ
    hν hGeom _F _W _Z _Tan _FiberMap _TangentMap hFrames Xall hXall U h V Ah
    Λ hΛ incl Ehigh dA gauge hcomp bracket H hH act hequiv x hcompact O hO
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.ambientT2
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  letI : MeasurableSpace P := borel P
  have hclosed (p k : ℕ) :
      IsClosed (Xall p k : Set (ASDDomains.JetSpace μ p k)) := by
    rw [hXall p k]
    exact isClosed_closure
  letI : CompleteSpace ↥U := (hclosed 0 (S.order + 1)).completeSpace_coe
  letI : CompleteSpace ↥Ah := (hclosed 1 S.order).completeSpace_coe
  letI : CompleteSpace ↥V := (hclosed 0 h).completeSpace_coe
  letI : CompleteSpace ↥Λ.ker := Λ.isClosed_ker.completeSpace_coe
  let C : Submodule ℝ V := {
    carrier := {v | ∀ k : ℕ, ∃ w : Xall 0 k, w.val 0 = v.val 0}
    zero_mem' := by
      intro k
      exact ⟨0, rfl⟩
    add_mem' := by
      intro v z hv hz k
      obtain ⟨w, hw⟩ := hv k
      obtain ⟨u, hu⟩ := hz k
      refine ⟨w + u, ?_⟩
      change w.val 0 + u.val 0 = v.val 0 + z.val 0
      rw [hw, hu]
    smul_mem' := by
      intro c v hv k
      obtain ⟨w, hw⟩ := hv k
      refine ⟨c • w, ?_⟩
      change c • w.val 0 = c • v.val 0
      rw [hw] }
  have hC : Dense (C : Set V) :=
    the_single_shared_zeroth_slot_is_dense_in_the_actual_scalar_domain
      S hν hGeom hFrames 0 h (Xall 0) (hXall 0)
  let target := C.comap Λ.ker.subtype
  have hdense : Dense (target : Set ↥Λ.ker) :=
    dense_on_scalar_kernel C hC Λ hΛ
  have hreach :=
    the_exponential_gauge_reaches_any_fixed_dense_scalar_subspace
      Ah U ↥Λ.ker target hdense Ehigh dA gauge hcomp bracket H hH x hcompact
  obtain ⟨ξ, hξ, hrow⟩ := hreach.2.2.2 O hO
  exact ⟨ξ, hξ, hequiv x ξ, hrow⟩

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
  ∀ Xall : (p k : ℕ) → Submodule ℝ (ASDDomains.JetSpace μ p k),
    (∀ p k, (Xall p k : Set _) =
      ASDDomains.SobolevJetSet E J S.atlas g μ A.val.val D p k) →
    let U := Xall 0 (S.order + 1)
    let h := S.order - 1
    let V := Xall 0 h
    let Ah := Xall 1 S.order
    ∀ Λ : V →L[ℝ] ℝ, (∃ fJ : V, 0 < Λ fJ) →
    ∀ (incl : Ah → S.Configuration)
      (Ehigh : (U × ℝ) ≃L[ℝ] ↥Λ.ker)
      (dA : (U × ℝ) →L[ℝ] Ah) (gauge : Ah →L[ℝ] ↥Λ.ker),
      gauge.comp dA = Ehigh.toContinuousLinearMap →
    ∀ (bracket : (U × ℝ) →L[ℝ] Ah →L[ℝ] Ah)
      (H : (U × ℝ) →L[ℝ] ((Ah × ℝ) →L[ℝ] (Ah × ℝ))),
      (∀ ξ p, H ξ p = (bracket ξ p.1 - p.2 • dA ξ, 0)) →
      let act := fun p : Ah × (U × ℝ) => (@NormedSpace.exp ((Ah × ℝ) →L[ℝ] (Ah × ℝ)) _ _
          (@NonUnitalSeminormedRing.toIsTopologicalRing ((Ah × ℝ) →L[ℝ] (Ah × ℝ))
            (@SeminormedRing.toNonUnitalSeminormedRing ((Ah × ℝ) →L[ℝ] (Ah × ℝ))
              (ContinuousLinearMap.toSeminormedRing (𝕜 := ℝ) (E := (Ah × ℝ))))) (H p.2) (p.1, 1)).1
      (∀ x ξ, S.Equivalent (incl x) (incl (act (x, ξ)))) →
      ∀ x : Ah, IsCompactOperator (fun ξ => bracket ξ x) →
      ∀ O : Set (U × ℝ), O ∈ 𝓝 0 →
        ∃ ξ ∈ O, S.Equivalent (incl x) (incl (act (x, ξ))) ∧
          ∀ k : ℕ, ∃ w : Xall 0 k, w.val 0 = (gauge (act (x, ξ))).val.val 0 := an_equivalent_actual_representative_has_the_same_scalar_row_at_every_order.{u}

end KnotHolonomy.ProofExecution20261113.OriginalAnEquivalentActualRepresentativeHasTheSameScalarRowAtEveryOrder
