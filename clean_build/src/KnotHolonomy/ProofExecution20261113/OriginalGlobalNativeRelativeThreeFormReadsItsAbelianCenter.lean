import KnotHolonomy.ProofExecution20261113.OriginalCommutingNativeRelativeTraceReadsItsCurvature
import KnotHolonomy.ProofExecution20261113.OriginalSameNativeRelativeThreeFormGluesOnTheRawComplement

noncomputable section
open Set Filter Function Module
open scoped Topology ContDiff Matrix.Norms.Elementwise BigOperators
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open OriginalMetricVolumeRankTwoBoxesSupplyTheirActualPhysicalBulk.NativeWitnessAuxiliary
open OriginalNativeTwoFrameOverlapHasItsActualRelativeFaceTransfer
open scoped Manifold Bundle
open Bundle Manifold
open KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.ASDSectors
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open OriginalNativeCurvaturePairHasItsActualSignedPhysicalBoxTransgression
open OriginalSameNativeRelativeThreeFormGluesOnTheRawComplement
open OriginalCommutingNativeRelativeTraceReadsItsCurvature

namespace KnotHolonomy.ProofExecution20261113.OriginalGlobalNativeRelativeThreeFormReadsItsAbelianCenter

universe u

open private originalNativeFrameOpen_open originalNativeMatrixColumn_smooth from
  KnotHolonomy.ProofExecution20261113.OriginalNativeCurvaturePairHasItsActualSignedPhysicalBoxTransgression

private theorem normFactor (c : ℝ) :
    -2 * c / (8 * Real.pi ^ 2) = -(1 / (4 * Real.pi ^ 2)) * c := by
  rw [show (8 : ℝ) * Real.pi ^ 2 = 2 * (4 * Real.pi ^ 2) by ring, ← div_div]
  ring

theorem the_global_native_relative_three_form_reads_its_abelian_center :
∀ {K : Representative} {d : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} d ν omega)
    (A B : ASDConfiguration.SmoothSU2Connection S.bundle)
    (p : ASDGeometry.Complement S.completion),
    let x := originalRelativeNativeChartCenter p
    let J := originalRelativeActualCenterTangentEquiv S.bundle p
    let A₀ := originalNativeMatrixColumn S.bundle A p
    let B₀ := originalNativeMatrixColumn S.bundle B p
    let P := fun u : TangentSpace (𝓡 4) p =>
      ∑ l : Fin 4, (J.symm u) l • (A₀ l x - B₀ l x)
    let F := fun (C : RankForm) (u v : TangentSpace (𝓡 4) p) =>
      ∑ l : Fin 4, ∑ m : Fin 4, ((J.symm u) l * (J.symm v) m) • rank_curv C l m x
    let T := originalGlobalNativeRelativeThreeForm S.bundle A B p
    (∀ (v : Fin 3 → TangentSpace (𝓡 4) p) (H : RankMatrix) (a : Fin 3 → ℝ)
      (f : Fin 3 → Fin 3 → ℝ), (Matrix.trace (H * H)).re = -2 →
      (∀ i, P (v i) = a i • H) →
      (∀ i j, i < j → F A₀ (v i) (v j) = f i j • H) →
      (∀ i j, i < j → F B₀ (v i) (v j) = 0) →
      T v = -(1 / (4 * Real.pi ^ 2)) * (a 0 * f 1 2 - a 1 * f 0 2 + a 2 * f 0 1)) ∧
    (∀ H : RankMatrix, (∀ u, ∃ c : ℝ, P u = c • H) →
      (∀ u v, F A₀ u v = 0) → (∀ u v, F B₀ u v = 0) → T = 0) := by
  intro K d ν omega S A B p x J A₀ B₀ P F T
  have hx : originalNativeFrameOpen S.bundle p ∈ 𝓝 x :=
    (originalNativeFrameOpen_open S.bundle p).mem_nhds
      (original_relative_native_actual_center_lies_in_its_own_frame S.bundle p)
  have hA (i) : DifferentiableAt ℝ (A₀ i) x :=
    ((originalNativeMatrixColumn_smooth S.bundle A p i).contDiffAt hx).differentiableAt (by simp)
  have hB (i) : DifferentiableAt ℝ (B₀ i) x :=
    ((originalNativeMatrixColumn_smooth S.bundle B p i).contDiffAt hx).differentiableAt (by simp)
  have read (v : Fin 3 → TangentSpace (𝓡 4) p) (H : RankMatrix)
      (a : Fin 3 → ℝ) (f : Fin 3 → Fin 3 → ℝ)
      (hp : ∀ i, P (v i) = a i • H)
      (hf : ∀ i j, i < j → F A₀ (v i) (v j) = f i j • H)
      (hg : ∀ i j, i < j → F B₀ (v i) (v j) = 0) :
      T v = nativeRelativeRealNormalization
        ((a 0 * f 1 2 - a 1 * f 0 2 + a 2 * f 0 1) • Matrix.trace (H * H)) := by
    change nativeRelativeRealNormalization
      (nativeTwoFrameRelativeForm A₀ B₀ x (fun i => J.symm (v i))) = _
    exact congrArg nativeRelativeRealNormalization
      (the_commuting_native_relative_trace_reads_its_curvature A₀ B₀ x hA hB
        (fun i => J.symm (v i)) H a f hp hf hg).1
  constructor
  · intro v H a f htr hp hf hg
    rw [read v H a f hp hf hg, native_relative_real_normalization_value,
      Complex.smul_re, smul_eq_mul, htr, mul_comm _ (-2 : ℝ)]
    exact normFactor _
  · intro H hp hf hg
    apply ContinuousAlternatingMap.ext
    intro v
    let a := fun i => Classical.choose (hp (v i))
    have ha (i) : P (v i) = a i • H := Classical.choose_spec (hp (v i))
    have h0 : ∀ i j : Fin 3, i < j → F A₀ (v i) (v j) = (0 : ℝ) • H :=
      fun i j _ => (hf _ _).trans (zero_smul ℝ H).symm
    rw [read v H a (fun _ _ => 0) ha h0 (fun _ _ _ => hg _ _)]
    simp

private theorem checkedExpected :
  ∀ {K : Representative} {d : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} d ν omega)
    (A B : ASDConfiguration.SmoothSU2Connection S.bundle)
    (p : ASDGeometry.Complement S.completion),
    let x := originalRelativeNativeChartCenter p
    let J := originalRelativeActualCenterTangentEquiv S.bundle p
    let A₀ := originalNativeMatrixColumn S.bundle A p
    let B₀ := originalNativeMatrixColumn S.bundle B p
    let P := fun u : TangentSpace (𝓡 4) p =>
      ∑ l : Fin 4, (J.symm u) l • (A₀ l x - B₀ l x)
    let F := fun (C : RankForm) (u v : TangentSpace (𝓡 4) p) =>
      ∑ l : Fin 4, ∑ m : Fin 4, ((J.symm u) l * (J.symm v) m) • rank_curv C l m x
    let T := originalGlobalNativeRelativeThreeForm S.bundle A B p
    (∀ (v : Fin 3 → TangentSpace (𝓡 4) p) (H : RankMatrix) (a : Fin 3 → ℝ)
      (f : Fin 3 → Fin 3 → ℝ), (Matrix.trace (H * H)).re = -2 →
      (∀ i, P (v i) = a i • H) →
      (∀ i j, i < j → F A₀ (v i) (v j) = f i j • H) →
      (∀ i j, i < j → F B₀ (v i) (v j) = 0) →
      T v = -(1 / (4 * Real.pi ^ 2)) * (a 0 * f 1 2 - a 1 * f 0 2 + a 2 * f 0 1)) ∧
    (∀ H : RankMatrix, (∀ u, ∃ c : ℝ, P u = c • H) →
      (∀ u v, F A₀ u v = 0) → (∀ u v, F B₀ u v = 0) → T = 0) := the_global_native_relative_three_form_reads_its_abelian_center.{u}

end KnotHolonomy.ProofExecution20261113.OriginalGlobalNativeRelativeThreeFormReadsItsAbelianCenter
