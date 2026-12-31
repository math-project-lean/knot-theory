import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002RealizationNativeTargetDimension
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open OriginalASDRegularSourcePRO002HigherNativeTarget
open OriginalASDRegularSourcePRO002RealizationNativeTargetDimension
open scoped _root_.Topology Manifold ENNReal InnerProductSpace
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096
set_option maxHeartbeats 14000000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDLocalCoreTestsGiveItsExactNativeL2Target
universe u

def ExpectedOriginalASDLocalCoreTestsGiveItsExactNativeL2Target : Prop :=
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion
    let P := ASDGeometry.Complement G
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    letI : MeasurableSpace P := borel P
    let μ := S.measure
    let N := Lp NativeTargetValue 2 μ
    let B := ASDLinearization.TargetSpace μ 1
    let core := ASDLinearization.TargetCoreSet S.bundle S.adjoint S.atlas S.metricData.metric
      μ S.reference S.nativeAdjoint 1
    let target := ASDLinearization.TargetSet S.bundle S.adjoint S.atlas S.metricData.metric
      μ S.reference S.nativeAdjoint 1
    ∀ (Y₀ : Submodule ℝ N) (TY : Submodule ℝ B)
      (pack : B ≃ₗᵢ[ℝ] N) (read : TY →ₗᵢ[ℝ] Y₀),
      IsClosed (Y₀ : Set N) → IsClosed (Set.range read) →
      (TY : Set B) = target →
      (∀ y : TY, (read y : N) = pack y.val) →
      ∀ (U : ℕ → Set P), (∀ q : P, ∃ n, q ∈ U n) →
      (∀ (n : ℕ) (z : Y₀),
        (∀ y ∈ core, (∀ᵐ q ∂μ, q ∉ U n → pack y q = 0) →
          (∫ q, inner ℝ ((z : N) q) (pack y q) ∂μ) = 0) →
        ∀ᵐ q ∂μ, q ∈ U n → (z : N) q = 0) →
      (Y₀ : Set N) = pack '' target ∧ Function.Surjective read ∧
      ∃ IY : Y₀ ≃ₗᵢ[ℝ] TY,
        (∀ z : Y₀, pack ((IY z : TY) : B) = (z : N)) ∧
        (∀ y : TY, IY.symm y = read y)


/-- The actual read has full range when the given probes detect the restriction in every window. -/
private theorem read_surjective_of_local_tests
    {X E F : Type*} [MeasurableSpace X] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] {μ : Measure X}
    {Y : Submodule ℝ (Lp E 2 μ)} {TY : Submodule ℝ F}
    (pack : F ≃ₗᵢ[ℝ] Lp E 2 μ) (read : TY →ₗᵢ[ℝ] Y)
    (hY : IsClosed (Y : Set (Lp E 2 μ))) (hRange : IsClosed (Set.range read))
    (hRead : ∀ y : TY, (read y : Lp E 2 μ) = pack y.val)
    {core : Set F} (hCore : core ⊆ (TY : Set F))
    (U : ℕ → Set X) (hCover : ∀ q : X, ∃ n, q ∈ U n)
    (hTests : ∀ (n : ℕ) (z : Y),
      (∀ y ∈ core, (∀ᵐ q ∂μ, q ∉ U n → pack y q = 0) →
        (∫ q, inner ℝ ((z : Lp E 2 μ) q) (pack y q) ∂μ) = 0) →
      ∀ᵐ q ∂μ, q ∈ U n → (z : Lp E 2 μ) q = 0) :
    Function.Surjective read := by
  let R : Submodule ℝ Y := LinearMap.range read.toLinearMap
  have hR : IsClosed (R : Set Y) := hRange
  let _ : CompleteSpace Y := hY.completeSpace_coe
  let _ : CompleteSpace R := hR.completeSpace_coe
  have hOrthogonal : Rᗮ = ⊥ := by
    apply le_antisymm ?_ bot_le
    intro z hz
    have hProbe (y : F) (hy : y ∈ core) :
        (∫ q, inner ℝ ((z : Lp E 2 μ) q) (pack y q) ∂μ) = 0 := by
      let yCore : TY := ⟨y, hCore hy⟩
      have hInner : inner ℝ z (read yCore) = 0 :=
        (Submodule.mem_orthogonal' R z).mp hz _
          (LinearMap.mem_range_self read.toLinearMap yCore)
      change inner ℝ (z : Lp E 2 μ) (read yCore : Lp E 2 μ) = 0 at hInner
      have hPack : (read yCore : Lp E 2 μ) = pack y := hRead yCore
      rw [hPack, L2.inner_def] at hInner
      exact hInner
    have hLocal (n : ℕ) : ∀ᵐ q ∂μ, q ∈ U n → (z : Lp E 2 μ) q = 0 :=
      hTests n z (fun y hy _ => hProbe y hy)
    have hAE : ∀ᵐ q ∂μ, (z : Lp E 2 μ) q = 0 := by
      filter_upwards [ae_all_iff.mpr hLocal] with q hq
      obtain ⟨n, hn⟩ := hCover q
      exact hq n hn
    have hZero : (z : Lp E 2 μ) = 0 := Lp.eq_zero_iff_ae_eq_zero.mpr hAE
    have hzZero : z = 0 := Subtype.ext hZero
    exact (Submodule.mem_bot ℝ).mpr hzZero
  have hTop : R = ⊤ := Submodule.orthogonal_eq_bot_iff.mp hOrthogonal
  exact LinearMap.range_eq_top.mp hTop

/-- Local compact-probe separation gives the inverse of the original physical read. -/
theorem the_original_asd_local_core_tests_give_its_exact_native_l2_target :
    ExpectedOriginalASDLocalCoreTestsGiveItsExactNativeL2Target.{u} := by
  intro K disk ν omega S G P μ N B core target
  let _ : MeasurableSpace P := borel P
  intro Y₀ TY pack read hY hRange hTarget hRead U hCover hTests
  have hCore : core ⊆ (TY : Set B) := by
    rw [hTarget]
    change core ⊆ closure core
    exact subset_closure
  have hSurjective : Function.Surjective read :=
    read_surjective_of_local_tests pack read hY hRange hRead hCore U hCover hTests
  have hImage : (Y₀ : Set N) = pack '' target := by
    ext z
    constructor
    · intro hz
      obtain ⟨y, hy⟩ := hSurjective ⟨z, hz⟩
      have hMembership : y.val ∈ target := hTarget ▸ y.property
      have hValue : (read y : N) = z := congrArg (fun w : Y₀ => (w : N)) hy
      exact ⟨y.val, hMembership, (hRead y).symm.trans hValue⟩
    · rintro ⟨y, hy, rfl⟩
      have hyTarget : y ∈ (TY : Set B) := hTarget.symm ▸ hy
      let yTarget : TY := ⟨y, hyTarget⟩
      have hPack : (read yTarget : N) = pack y := hRead yTarget
      exact hPack ▸ (read yTarget).property
  let forward : TY ≃ₗᵢ[ℝ] Y₀ := LinearIsometryEquiv.ofSurjective read hSurjective
  refine ⟨hImage, hSurjective, forward.symm, ?_, ?_⟩
  · intro z
    have hValue : (read (forward.symm z) : N) = (z : N) :=
      congrArg (fun w : Y₀ => (w : N)) (forward.apply_symm_apply z)
    exact (hRead (forward.symm z)).symm.trans hValue
  · intro y
    rfl

end KnotHolonomy.ProofExecution20261113.OriginalASDLocalCoreTestsGiveItsExactNativeL2Target
