import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002RealizationNativeTargetDimension
import KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002TargetFrameReturn

noncomputable section
open Set Filter MeasureTheory Bundle Manifold
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherNativeTarget
open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002RealizationNativeTargetDimension
open scoped _root_.Topology Manifold ContDiff InnerProductSpace ENNReal
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option debug.skipKernelTC false
set_option maxRecDepth 4096
set_option maxHeartbeats 12000000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDSelfDualTargetFrameLiftsToItsActualL2
universe u

def ExpectedOriginalASDSelfDualTargetFrameLiftsToItsActualL2 : Prop :=
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion
    let P := ASDGeometry.Complement G
    let J := S.adjoint
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    letI : MeasurableSpace P := borel P
    let μ := S.measure
    let H := EuclideanSpace ℝ (Fin 12)
    let b := EuclideanSpace.basisFun (Fin 12) ℝ
    let Y := Lp H 2 μ
    let N := Lp NativeTargetValue 2 μ
    ∀ frame : P → H →ₗᵢ[ℝ] NativeTargetValue,
    let adj := fun q (w : NativeTargetValue) =>
      (WithLp.toLp 2 (fun i : Fin 12 => inner ℝ (frame q (b i)) w) : H)
    (∀ q, Set.range (frame q) = (nativeTargetValues S q : Set NativeTargetValue)) →
    (∀ v : H, Measurable (fun q => frame q v)) →
    (∀ w : NativeTargetValue, Measurable (fun q => adj q w)) →
    (∀ q (v : H), adj q (frame q v) = v) →
    (∀ q (w : NativeTargetValue), w ∈ nativeTargetValues S q → frame q (adj q w) = w) →
    ∃ Y₀ : Submodule ℝ N,
      (∀ z : N, z ∈ Y₀ ↔ ∀ᵐ q ∂μ, z q ∈ nativeTargetValues S q) ∧
      IsClosed (Y₀ : Set N) ∧ CompleteSpace Y₀ ∧
      ∃ IY₀ : Y ≃ₗᵢ[ℝ] Y₀,
        (∀ v : Y, (fun q => (IY₀ v : N) q) =ᵐ[μ] (fun q => frame q (v q))) ∧
        (∀ z : Y₀, (fun q => IY₀.symm z q) =ᵐ[μ] (fun q => adj q ((z : N) q))) ∧
        ∀ TY : Submodule ℝ (ASDLinearization.TargetSpace μ 1),
          (TY : Set (ASDLinearization.TargetSpace μ 1)) =
            ASDLinearization.TargetSet S.bundle J S.atlas S.metricData.metric μ S.reference S.nativeAdjoint 1 →
          ∃ read : TY →L[ℝ] Y₀,
            ∀ y : TY, (fun q => (read y : N) q) =ᵐ[μ]
                fun q => WithLp.toLp 2
                  ((WithLp.ofLp (y : ASDLinearization.TargetSpace μ 1)).1 0 q,
                   (WithLp.ofLp (y : ASDLinearization.TargetSpace μ 1)).2 0 q)

/-- The same pointwise frame is an exact isometry onto the closed L² native target. -/
theorem the_same_selfdual_target_frame_lifts_to_its_actual_l2 :
    ExpectedOriginalASDSelfDualTargetFrameLiftsToItsActualL2.{u} := by
  intro K disk ν omega S G P J μ H b Y N frame adj hRange hFrameMeas _ hLeft _
  let _ : MeasurableSpace P := borel P
  let Y₀ : Submodule ℝ N :=
    { carrier := {z | ∀ᵐ q ∂μ, z q ∈ nativeTargetValues S q}
      zero_mem' := by
        filter_upwards [Lp.coeFn_zero NativeTargetValue 2 μ] with q hq
        have hZero : (0 : N) q = 0 := hq
        rw [hZero]
        exact (nativeTargetValues S q).zero_mem
      add_mem' := by
        intro z w hz hw
        filter_upwards [hz, hw, Lp.coeFn_add z w] with q hzq hwq hqw
        have hAdd : (z + w) q = z q + w q := hqw
        rw [hAdd]
        exact (nativeTargetValues S q).add_mem hzq hwq
      smul_mem' := by
        intro c z hz
        filter_upwards [hz, Lp.coeFn_smul c z] with q hzq hq
        have hSmul : (c • z) q = c • z q := hq
        rw [hSmul]
        exact (nativeTargetValues S q).smul_mem c hzq }
  have hFiber (z : N) : z ∈ Y₀ ↔ ∀ᵐ q ∂μ, z q ∈ nativeTargetValues S q := Iff.rfl
  have hClosed : IsClosed (Y₀ : Set N) :=
    OriginalASDRegularSourcePRO002HigherClosedFibers.isClosed_L2_sections_of_closed_fibers
      μ (fun q => (nativeTargetValues S q : Set NativeTargetValue))
      (fun q => (nativeTargetValues S q).closed_of_finiteDimensional)
  have hComplete : CompleteSpace Y₀ := hClosed.completeSpace_coe
  have hColumns (i : Fin 12) : AEStronglyMeasurable (fun q => frame q (b i)) μ :=
    (hFrameMeas (b i)).aestronglyMeasurable
  let row (v : Y) (q : P) : NativeTargetValue := frame q (v q)
  have hRowMeas (v : Y) : AEStronglyMeasurable (row v) μ := by
    have hExpansion : row v = fun q => ∑ i : Fin 12, inner ℝ (b i) (v q) • frame q (b i) := by
      funext q
      change frame q (v q) = _
      calc
        frame q (v q) = frame q (∑ i : Fin 12, inner ℝ (b i) (v q) • b i) :=
          congrArg (frame q) (b.sum_repr' (v q)).symm
        _ = _ := by simp only [map_sum, map_smul]
    rw [hExpansion]
    apply Finset.univ.aestronglyMeasurable_fun_sum
    intro i _
    have hScalar : AEStronglyMeasurable (fun q => inner ℝ (b i) (v q)) μ :=
      (Lp.memLp v).aestronglyMeasurable.const_inner (𝕜 := ℝ) (c := b i)
    exact hScalar.smul (hColumns i)
  have hRowMem (v : Y) : MemLp (row v) 2 μ :=
    (Lp.memLp v).congr_norm (hRowMeas v)
      (Eventually.of_forall (fun q => ((frame q).norm_map (v q)).symm))
  let mapped (v : Y) : N := (hRowMem v).toLp (row v)
  have hMappedRead (v : Y) : (fun q => mapped v q) =ᵐ[μ] row v :=
    (hRowMem v).coeFn_toLp
  have hMappedFiber (v : Y) : mapped v ∈ Y₀ := by
    apply (hFiber (mapped v)).2
    filter_upwards [hMappedRead v] with q hq
    rw [hq]
    change frame q (v q) ∈ (nativeTargetValues S q : Set NativeTargetValue)
    rw [← hRange q]
    exact ⟨v q, rfl⟩
  have hMappedAdd (v w : Y) : mapped (v + w) = mapped v + mapped w := by
    apply Lp.ext
    filter_upwards [hMappedRead (v + w), hMappedRead v, hMappedRead w,
      Lp.coeFn_add v w, Lp.coeFn_add (mapped v) (mapped w)] with q hvw hv hw hInner hOuter
    rw [hvw, hOuter]
    change frame q ((v + w) q) = mapped v q + mapped w q
    rw [hInner, hv, hw]
    exact (frame q).map_add (v q) (w q)
  have hMappedSmul (c : ℝ) (v : Y) : mapped (c • v) = c • mapped v := by
    apply Lp.ext
    filter_upwards [hMappedRead (c • v), hMappedRead v, Lp.coeFn_smul c v,
      Lp.coeFn_smul c (mapped v)] with q hcv hv hInner hOuter
    rw [hcv, hOuter]
    change frame q ((c • v) q) = c • mapped v q
    rw [hInner, hv]
    exact (frame q).map_smul c (v q)
  have hMappedNorm (v : Y) : ‖mapped v‖ = ‖v‖ := by
    have hPointNorm : ∀ᵐ q ∂μ, ‖mapped v q‖ = ‖v q‖ := by
      filter_upwards [hMappedRead v] with q hq
      exact (congrArg norm hq).trans ((frame q).norm_map (v q))
    exact le_antisymm (Lp.norm_le_norm_of_ae_le (hPointNorm.mono (fun _ hq => hq.le)))
      (Lp.norm_le_norm_of_ae_le (hPointNorm.mono (fun _ hq => hq.ge)))
  let lift : Y →ₗᵢ[ℝ] Y₀ :=
    { toFun := fun v => ⟨mapped v, hMappedFiber v⟩
      map_add' := fun v w => Subtype.ext (hMappedAdd v w)
      map_smul' := fun c v => Subtype.ext (hMappedSmul c v)
      norm_map' := hMappedNorm }
  have hSurj : Function.Surjective lift := by
    intro z
    have hzRange : ∀ᵐ q ∂μ, (z : N) q ∈ Set.range (frame q) := by
      filter_upwards [(hFiber (z : N)).1 z.property] with q hq
      rw [hRange q]
      exact hq
    obtain ⟨v, hv, _⟩ :=
      OriginalASDRegularSourcePRO002RealizationTargetReturn.same_frame_has_an_exact_L2_preimage
        μ b frame (z : N) hColumns (Lp.memLp (z : N)) hzRange
    refine ⟨v, Subtype.ext ?_⟩
    exact Lp.ext ((hMappedRead v).trans hv)
  let IY₀ : Y ≃ₗᵢ[ℝ] Y₀ := LinearIsometryEquiv.ofSurjective lift hSurj
  have hForward (v : Y) :
      (fun q => (IY₀ v : N) q) =ᵐ[μ] (fun q => frame q (v q)) := hMappedRead v
  refine ⟨Y₀, hFiber, hClosed, hComplete, IY₀, hForward, ?_, ?_⟩
  · intro z
    have hRead := hForward (IY₀.symm z)
    rw [IY₀.apply_symm_apply] at hRead
    filter_upwards [hRead] with q hq
    rw [hq, hLeft q]
  · intro TY hTY
    let slots : ASDLinearization.TargetSpace μ 1 →L[ℝ]
        (ASDDomains.JetSpace μ 0 0 × ASDDomains.JetSpace μ 2 0) :=
      (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).toContinuousLinearMap
    let atZero (p : ℕ) : ASDDomains.JetSpace μ p 0 →L[ℝ]
        Lp (CovariantSobolev.JetValue (n := 4) (r := ASDDomains.coefficientDimension) p 0) 2 μ :=
      PiLp.proj (p := 2) (𝕜 := ℝ)
        (β := fun j : Fin 1 => Lp (CovariantSobolev.JetValue
          (n := 4) (r := ASDDomains.coefficientDimension) p j.val) 2 μ) 0
    let R0 : TY →L[ℝ] Lp NativeZeroValue 2 μ :=
      (atZero 0).comp ((ContinuousLinearMap.fst ℝ _ _).comp (slots.comp TY.subtypeL))
    let R2 : TY →L[ℝ] Lp NativeTwoValue 2 μ :=
      (atZero 2).comp ((ContinuousLinearMap.snd ℝ _ _).comp (slots.comp TY.subtypeL))
    obtain ⟨combined, hCombined⟩ :=
      OriginalASDMeasuredPRO002TargetFrameReturn.same_two_L2_returns_have_the_literal_product_row μ R0 R2
    have hCombinedFiber (y : TY) : combined y ∈ Y₀ := by
      have hy : (y : ASDLinearization.TargetSpace μ 1) ∈
          ASDLinearization.TargetSet S.bundle J S.atlas S.metricData.metric μ S.reference S.nativeAdjoint 1 :=
        hTY ▸ y.property
      have hSelf := original_low_target_has_same_selfdual_zero_row S (y : ASDLinearization.TargetSpace μ 1) hy
      apply (hFiber (combined y)).2
      filter_upwards [hCombined y, hSelf] with q hq hSelfq
      rw [hq]
      exact hSelfq
    exact ⟨combined.codRestrict Y₀ hCombinedFiber, hCombined⟩

end KnotHolonomy.ProofExecution20261113.OriginalASDSelfDualTargetFrameLiftsToItsActualL2
