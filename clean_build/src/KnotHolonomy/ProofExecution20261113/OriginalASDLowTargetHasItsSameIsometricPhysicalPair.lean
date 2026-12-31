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

namespace KnotHolonomy.ProofExecution20261113.OriginalASDLowTargetHasItsSameIsometricPhysicalPair
universe u

def ExpectedOriginalASDLowTargetHasItsSameIsometricPhysicalPair : Prop :=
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
    let Y := ASDLinearization.TargetSpace μ 1
    let N := Lp NativeTargetValue 2 μ
    let exactTarget := ASDLinearization.TargetSet S.bundle J S.atlas S.metricData.metric μ S.reference S.nativeAdjoint 1
    ∃ pack : Y ≃ₗᵢ[ℝ] N,
      (∀ y : Y, (fun q => pack y q) =ᵐ[μ]
        fun q => WithLp.toLp 2 ((WithLp.ofLp y).1 0 q, (WithLp.ofLp y).2 0 q)) ∧
      (∀ z : N,
        ((fun q => (WithLp.ofLp (pack.symm z)).1 0 q) =ᵐ[μ] fun q => (WithLp.ofLp (z q)).1) ∧
        ((fun q => (WithLp.ofLp (pack.symm z)).2 0 q) =ᵐ[μ] fun q => (WithLp.ofLp (z q)).2)) ∧
      IsClosed (pack '' exactTarget) ∧
      (∀ z ∈ pack '' exactTarget, ∀ᵐ q ∂μ, z q ∈ nativeTargetValues S q) ∧
      ∀ (TY : Submodule ℝ Y) (Y₀ : Submodule ℝ N),
        (TY : Set Y) = exactTarget →
        (∀ z : N, z ∈ Y₀ ↔ ∀ᵐ q ∂μ, z q ∈ nativeTargetValues S q) →
        ∃ read : TY →ₗᵢ[ℝ] Y₀,
          (∀ y : TY, (read y : N) = pack y.val) ∧
          IsClosed (Set.range read) ∧
          (Function.Surjective read ↔ (Y₀ : Set N) ⊆ pack '' exactTarget)

/-- The two actual low jet slots give the original physical (L^2) pair. -/
theorem the_original_asd_low_target_has_its_same_isometric_physical_pair :
    ExpectedOriginalASDLowTargetHasItsSameIsometricPhysicalPair.{u} := by
  intro K disk ν omega S G P J μ Y N exactTarget
  let _ : MeasurableSpace P := borel P
  let slots : Y →L[ℝ] (ASDDomains.JetSpace μ 0 0 × ASDDomains.JetSpace μ 2 0) :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).toContinuousLinearMap
  let atZero (p : ℕ) : ASDDomains.JetSpace μ p 0 →L[ℝ]
      Lp (CovariantSobolev.JetValue (n := 4) (r := ASDDomains.coefficientDimension) p 0) 2 μ :=
    PiLp.proj (p := 2) (𝕜 := ℝ)
      (β := fun j : Fin 1 => Lp (CovariantSobolev.JetValue
        (n := 4) (r := ASDDomains.coefficientDimension) p j.val) 2 μ) 0
  let R0 : Y →L[ℝ] Lp NativeZeroValue 2 μ :=
    (atZero 0).comp ((ContinuousLinearMap.fst ℝ _ _).comp slots)
  let R2 : Y →L[ℝ] Lp NativeTwoValue 2 μ :=
    (atZero 2).comp ((ContinuousLinearMap.snd ℝ _ _).comp slots)
  obtain ⟨combined, hCombined⟩ :=
    OriginalASDMeasuredPRO002TargetFrameReturn.same_two_L2_returns_have_the_literal_product_row μ R0 R2
  have hZeroNorm (p : ℕ) (w : ASDDomains.JetSpace μ p 0) : ‖w‖ ^ 2 = ‖w 0‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    exact Fin.sum_univ_one (fun i : Fin 1 => ‖w i‖ ^ 2)
  have hNorm (y : Y) : ‖combined y‖ = ‖y‖ := by
    have hPairSq : ‖combined y‖ ^ 2 = ‖R0 y‖ ^ 2 + ‖R2 y‖ ^ 2 := by
      calc
        ‖combined y‖ ^ 2 = inner ℝ (combined y) (combined y) :=
          (real_inner_self_eq_norm_sq _).symm
        _ = ∫ q : P, (inner ℝ (R0 y q) (R0 y q) + inner ℝ (R2 y q) (R2 y q)) ∂μ := by
          rw [L2.inner_def]
          apply integral_congr_ae
          filter_upwards [hCombined y] with q hq
          rw [hq]
          exact WithLp.prod_inner_apply _ _
        _ = inner ℝ (R0 y) (R0 y) + inner ℝ (R2 y) (R2 y) := by
          rw [integral_add (L2.integrable_inner (𝕜 := ℝ) (R0 y) (R0 y))
            (L2.integrable_inner (𝕜 := ℝ) (R2 y) (R2 y)),
            L2.inner_def (𝕜 := ℝ) (R0 y) (R0 y), L2.inner_def (𝕜 := ℝ) (R2 y) (R2 y)]
        _ = ‖R0 y‖ ^ 2 + ‖R2 y‖ ^ 2 := by simp only [real_inner_self_eq_norm_sq]
    have hOriginalSq : ‖y‖ ^ 2 = ‖R0 y‖ ^ 2 + ‖R2 y‖ ^ 2 :=
      (WithLp.prod_norm_sq_eq_of_L2 y).trans
        (congrArg₂ (· + ·) (hZeroNorm 0 (WithLp.ofLp y).1) (hZeroNorm 2 (WithLp.ofLp y).2))
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (hPairSq.trans hOriginalSq.symm)
  let lift : Y →ₗᵢ[ℝ] N :=
    { combined.toLinearMap with norm_map' := hNorm }
  have hSurjective : Function.Surjective lift := by
    intro z
    let unpack := (WithLp.prodContinuousLinearEquiv 2 ℝ NativeZeroValue NativeTwoValue).toContinuousLinearMap
    let first := (ContinuousLinearMap.fst ℝ NativeZeroValue NativeTwoValue).comp unpack
    let second := (ContinuousLinearMap.snd ℝ NativeZeroValue NativeTwoValue).comp unpack
    let z0 := first.compLpL 2 μ z
    let z2 := second.compLpL 2 μ z
    let singleJet (p : ℕ) (a : Lp
        (CovariantSobolev.JetValue (n := 4) (r := ASDDomains.coefficientDimension) p 0) 2 μ) :
        ASDDomains.JetSpace μ p 0 :=
      WithLp.toLp 2 (fun j : Fin 1 =>
        Fin.cases (motive := fun i : Fin 1 => Lp
          (CovariantSobolev.JetValue (n := 4) (r := ASDDomains.coefficientDimension) p i.val) 2 μ)
          a (fun i => Fin.elim0 i) j)
    let y : Y := WithLp.toLp 2 (singleJet 0 z0, singleJet 2 z2)
    refine ⟨y, Lp.ext ?_⟩
    filter_upwards [hCombined y, first.coeFn_compLpL z, second.coeFn_compLpL z] with q hq h0 h2
    change combined y q = z q
    rw [hq]
    change WithLp.toLp 2 (z0 q, z2 q) = z q
    rw [h0, h2]
    exact WithLp.toLp_ofLp 2 (z q)
  let pack : Y ≃ₗᵢ[ℝ] N := LinearIsometryEquiv.ofSurjective lift hSurjective
  have hForward (y : Y) : (fun q => pack y q) =ᵐ[μ]
      fun q => WithLp.toLp 2 ((WithLp.ofLp y).1 0 q, (WithLp.ofLp y).2 0 q) :=
    hCombined y
  have hBackward (z : N) :
      ((fun q => (WithLp.ofLp (pack.symm z)).1 0 q) =ᵐ[μ] fun q => (WithLp.ofLp (z q)).1) ∧
      ((fun q => (WithLp.ofLp (pack.symm z)).2 0 q) =ᵐ[μ] fun q => (WithLp.ofLp (z q)).2) := by
    have hRead := hForward (pack.symm z)
    rw [pack.apply_symm_apply] at hRead
    constructor
    · filter_upwards [hRead] with q hq
      exact (congrArg (fun w : NativeTargetValue => (WithLp.ofLp w).1) hq).symm
    · filter_upwards [hRead] with q hq
      exact (congrArg (fun w : NativeTargetValue => (WithLp.ofLp w).2) hq).symm
  have hImageClosed : IsClosed (pack '' exactTarget) :=
    pack.toHomeomorph.isClosedMap exactTarget isClosed_closure
  have hImageFiber (z : N) (hz : z ∈ pack '' exactTarget) :
      ∀ᵐ q ∂μ, z q ∈ nativeTargetValues S q := by
    obtain ⟨y, hy, rfl⟩ := hz
    have hSelf := original_low_target_has_same_selfdual_zero_row S y hy
    filter_upwards [hForward y, hSelf] with q hq hSelfq
    rw [hq]
    exact hSelfq
  refine ⟨pack, hForward, hBackward, hImageClosed, hImageFiber, ?_⟩
  intro TY Y₀ hTY hY₀
  have hTYTarget (y : TY) : (y : Y) ∈ exactTarget := hTY ▸ y.property
  let read : TY →ₗᵢ[ℝ] Y₀ :=
    { toFun := fun y => ⟨pack y.val, (hY₀ _).2 (hImageFiber _ ⟨y.val, hTYTarget y, rfl⟩)⟩
      map_add' := fun y z => Subtype.ext (pack.map_add y.val z.val)
      map_smul' := fun c y => Subtype.ext (pack.map_smul c y.val)
      norm_map' := fun y => pack.norm_map y.val }
  have hReadRange : Set.range read = (fun z : Y₀ => (z : N)) ⁻¹' (pack '' exactTarget) := by
    ext z
    constructor
    · rintro ⟨y, rfl⟩
      exact ⟨y.val, hTYTarget y, rfl⟩
    · rintro ⟨y, hy, hyz⟩
      have hyTY : y ∈ TY := by
        change y ∈ (TY : Set Y)
        rw [hTY]
        exact hy
      exact ⟨⟨y, hyTY⟩, Subtype.ext hyz⟩
  have hReadClosed : IsClosed (Set.range read) := by
    rw [hReadRange]
    exact hImageClosed.preimage continuous_subtype_val
  refine ⟨read, fun _ => rfl, hReadClosed, ?_⟩
  constructor
  · intro h z hz
    have hRead : (⟨z, hz⟩ : Y₀) ∈ Set.range read := h _
    rw [hReadRange] at hRead
    exact hRead
  · intro h z
    have hRead : z ∈ Set.range read := by
      rw [hReadRange]
      exact h z.property
    exact hRead

end KnotHolonomy.ProofExecution20261113.OriginalASDLowTargetHasItsSameIsometricPhysicalPair
