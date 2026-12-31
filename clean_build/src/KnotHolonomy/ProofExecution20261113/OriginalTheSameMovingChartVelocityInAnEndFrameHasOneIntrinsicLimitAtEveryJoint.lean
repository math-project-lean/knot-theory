import KnotHolonomy.ProofExecution20261113.OriginalTheActualGaugeVelocityOnACompactParameterSetIsReadByTheIdenticalCutColumnLimitInEveryLift

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Set Filter Function MeasureTheory Manifold Bundle Module Matrix
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors
open KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development.HolonomyPerturbation
open OriginalASDDataToCoulombQuotient OriginalASDLinearizationToNativeFredholm
open OriginalUnweightedCoreCurvaturesConvergeOnTheirActualSignedEndPieces
open OriginalNativeCompactInteriorHolonomyEnergy B2853PhysicalInteriorBudget
open B2853NativeDeterminantFrame B2853ActualPhysicalSelfDualAtom
open scoped _root_.Topology ContDiff Manifold Bundle BigOperators NNReal ENNReal Pointwise InnerProductSpace Matrix Matrix.Norms.Elementwise
set_option maxRecDepth 8192
set_option maxHeartbeats 4500000
set_option synthInstance.maxHeartbeats 350000
set_option backward.isDefEq.respectTransparency false
open scoped Classical
set_option synthInstance.maxHeartbeats 1400000
set_option maxRecDepth 45000
set_option maxHeartbeats 30000000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency.types false
open KnotHolonomy.Dots.Development.ManifoldConnections
open KnotHolonomy.Dots.Development.BoundaryTransport
open B2853ActualLoopImageCutoffs
set_option maxHeartbeats 261000000
set_option maxRecDepth 77000
set_option synthInstance.maxHeartbeats 3100000
open KnotHolonomy.Dots.Development.GaugeGeometry
open OriginalTheActualGaugeVelocityOnACompactParameterSetIsReadByTheIdenticalCutColumnLimitInEveryLift
set_option maxHeartbeats 331000000
set_option maxRecDepth 97000
set_option maxHeartbeats 530000000
set_option maxRecDepth 108000
set_option synthInstance.maxHeartbeats 3900000

namespace KnotHolonomy.ProofExecution20261113.OriginalTheSameMovingChartVelocityInAnEndFrameHasOneIntrinsicLimitAtEveryJoint

universe u

private theorem mul_bound (U V : Matrix2) : ‖U * V‖ ≤ 2 * ‖U‖ * ‖V‖ := by
  apply (Matrix.norm_le_iff (by positivity : 0 ≤ 2 * ‖U‖ * ‖V‖)).2
  intro i j
  rw [Matrix.mul_apply, Fin.sum_univ_two]
  have hb (k : Fin 2) : ‖U i k * V k j‖ ≤ ‖U‖ * ‖V‖ := by
    rw [norm_mul]
    exact mul_le_mul (Matrix.norm_entry_le_entrywise_sup_norm U)
      (Matrix.norm_entry_le_entrywise_sup_norm V) (norm_nonneg _) (norm_nonneg _)
  exact (norm_add_le _ _).trans ((add_le_add (hb 0) (hb 1)).trans (by ring_nf; exact le_rfl))

private theorem conjugate_bound (U V : Matrix2) :
    ‖U * V * star U‖ ≤ (4 * ‖U‖ * ‖star U‖) * ‖V‖ := by
  calc
    _ ≤ 2 * ‖U * V‖ * ‖star U‖ := mul_bound _ _
    _ ≤ 2 * (2 * ‖U‖ * ‖V‖) * ‖star U‖ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (mul_bound U V)
        (by norm_num)) (norm_nonneg _)
    _ = _ := by ring

private theorem transfer_velocity {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (F₀ F U : Y → Matrix2) (y : Y)
    (hg : F =ᶠ[𝓝 y] fun x => F₀ x * star (U x))
    (hu : ∀ᶠ x in 𝓝 y, U x ∈ SU2)
    (hd : DifferentiableAt ℝ F₀ y) (du : DifferentiableAt ℝ U y) :
    DifferentiableAt ℝ F y ∧
    ∀ (h : Y) (B J : Matrix2),
    fderiv ℝ F₀ y h = F₀ y * B - J * F₀ y →
    fderiv ℝ F y h = F y * ((U y * B - fderiv ℝ U y h) * star (U y)) - J * F y := by
  have df := (matrix_differentiableAt_mul hd du.star).congr_of_eventuallyEq hg
  have he : F₀ =ᶠ[𝓝 y] fun x => F x * U x := by
    filter_upwards [hg, hu] with x hx hxU
    have hs : star (U x) * U x = 1 := hxU.1.1
    rw [hx, Matrix.mul_assoc, hs, mul_one]
  refine ⟨df, ?_⟩
  intro h B J hb
  have hval : F₀ y = F y * U y := he.eq_of_nhds
  have hs : U y * star (U y) = 1 := hu.self_of_nhds.1.2
  rw [he.fderiv_eq, matrix_fderiv_mul_apply df du, hval] at hb
  have hp := congrArg (fun Z : Matrix2 => (Z - F y * fderiv ℝ U y h) * star (U y)) hb
  rw [add_sub_cancel_right, Matrix.mul_assoc, hs, mul_one] at hp
  rw [hp]
  simp only [sub_mul, mul_sub, Matrix.mul_assoc, hs, mul_one]
  abel

theorem the_same_physical_gauge_relative_to_the_end_frame_has_the_exact_intrinsic_limit_on_any_parameter :
  ∀ {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega)
    (X : Atom S) (θ : P S → ℝ),
    letI := S.completion.ambientT2
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    let E := S.bundle
    ∀ (T : P S → Matrix2)
      (C₀ : ASDConfiguration.SmoothSU2Connection E → ∀ p : P S, TangentSpace (𝓡 4) p → Matrix2),
    ∀ (a : P S) (D : Set (Model 4)) (D₀ : ℝ),
    let χ := extChartAt (𝓡 4) a
    let ψ := χ.symm
    let O := χ.source ∩ χ ⁻¹' D
    IsOpen D → D ⊆ χ.target → 0 ≤ D₀ →
    (∀ p ∈ O, T p ∈ SU2 ∧ ContMDiffAt (𝓡 4) 𝓘(ℝ, Matrix2) ∞ T p ∧
      ∀ A v, C₀ A p v = (T p * cutColumnMatrix E X.frameChart θ A p v -
        mvfderiv (𝓡 4) T p v) * star (T p)) →
    ∀ {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y],
    ∀ (W K : Set Y) (γ : Y → P S),
    let φ := χ ∘ γ
    IsOpen W → IsCompact K → K ⊆ W →
    ContMDiffOn 𝓘(ℝ, Y) (𝓡 4) ∞ γ W → MapsTo γ W O →
    ContDiffOn ℝ ∞ φ W ∧ MapsTo φ W D ∧
    ∀ h₀ : Y, ∃ C : ℝ, 0 ≤ C ∧
    ∀ (g g₁ : P S → SU2) (A : ℕ → ASDConfiguration.SmoothSU2Connection E)
      (δ : ℕ → ℝ) (L : Model 4 → Model 4 →L[ℝ] Matrix2),
    let G := fun z => (g (ψ z) : Matrix2)
    let R := fun (p : P S) (u : TangentSpace (𝓡 4) p) m => cutColumnMatrix E X.frameChart θ (A m) p u
    (∀ m, 0 ≤ δ m) →
    (∀ p ∈ O, (g₁ p : Matrix2) = (g p : Matrix2) * star (T p)) →
    (∀ z ∈ D, DifferentiableAt ℝ G z ∧
      ∀ v : Model 4,
        let u := mfderiv 𝓘(ℝ, Model 4) (𝓡 4) ψ z
          ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm v)
        ∃ M : Matrix2,
          fderiv ℝ G z v = G z * M - L z v * G z ∧
          (∀ m, ‖R (ψ z) u m - M‖ ≤ D₀ * (∑ j : Fin 4, ‖v j‖) * δ m) ∧
          Tendsto (R (ψ z) u) atTop (𝓝 M) ∧ limUnder atTop (R (ψ z) u) = M) →
    let F := fun y => (g₁ (γ y) : Matrix2)
    ∀ y ∈ K, DifferentiableAt ℝ F y ∧ ∀ h : Y,
      let u := mfderiv 𝓘(ℝ, Y) (𝓡 4) γ y
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) y).symm h)
      let r := fun m => C₀ (A m) (γ y) u
      let M := limUnder atTop r
      fderiv ℝ F y h = F y * M - L (φ y) (fderiv ℝ φ y h) * F y ∧
      Tendsto r atTop (𝓝 M) ∧
      (h = h₀ → ∀ m, ‖r m - M‖ ≤ C * δ m) := by
  intro Knot disk ν omega S X θ E T C₀ a D D₀ χ ψ O hD htarget hD₀ hT
    Y instY instSpace W K γ φ hW hK hKW hγ hmaps
  let _ := S.completion.ambientT2
  let _ := S.completion.ambientCharts
  let _ := S.completion.ambientManifold
  obtain ⟨hφ, hφD, hp⟩ :=
    the_common_physical_gauge_equation_pulls_back_to_any_smooth_parameter_with_its_actual_velocity_limit
      S X θ a D D₀ hD htarget hD₀ W K γ hW hK hKW hγ hmaps
  refine ⟨hφ, hφD, ?_⟩
  intro h₀
  obtain ⟨C, hC, hbase⟩ := hp h₀
  let U := T ∘ γ
  have du (y : Y) (hy : y ∈ W) : DifferentiableAt ℝ U y :=
    mdifferentiableAt_iff_differentiableAt.mp
      (((hT _ (hmaps hy)).2.1.mdifferentiableAt (by simp)).comp y
        ((hγ.contMDiffAt (hW.mem_nhds hy)).mdifferentiableAt (by simp)))
  have hc : ContinuousOn U K :=
    fun y hy => (du y (hKW hy)).continuousAt.continuousWithinAt
  let cost := fun y => 4 * ‖U y‖ * ‖star (U y)‖
  have hcost : ContinuousOn cost K := (continuousOn_const.mul hc.norm).mul hc.star.norm
  obtain ⟨B, hB⟩ := hK.bddAbove_image hcost
  refine ⟨max 0 B * C, mul_nonneg (le_max_left _ _) hC, ?_⟩
  intro g g₁ A δ L G R hδ hg hread F y hy
  let F₀ := fun x => (g (γ x) : Matrix2)
  obtain ⟨hd, hdir⟩ := hbase g A δ L hδ hread y hy
  have hw := hW.mem_nhds (hKW hy)
  have he : F =ᶠ[𝓝 y] fun x => F₀ x * star (U x) := by
    filter_upwards [hw] with x hx
    exact hg _ (hmaps hx)
  have hu : ∀ᶠ x in 𝓝 y, U x ∈ SU2 := by
    filter_upwards [hw] with x hx
    exact (hT _ (hmaps hx)).1
  obtain ⟨df, hv⟩ := transfer_velocity F₀ F U y he hu hd (du y (hKW hy))
  refine ⟨df, ?_⟩
  intro h u r M
  let Q := R (γ y) u
  let N := limUnder atTop Q
  let d := fderiv ℝ U y h
  have hdU : d = mvfderiv (𝓡 4) T (γ y) u := by
    have hx := mvfderiv_comp_apply y ((hT _ (hmaps (hKW hy))).2.1.mdifferentiableAt (by simp))
      ((hγ.contMDiffAt hw).mdifferentiableAt (by simp))
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) y).symm h)
    rw [mvfderiv_eq_fderiv] at hx
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.apply_symm_apply] at hx
    exact hx
  have hr (m : ℕ) : r m = (U y * Q m - d) * star (U y) := by
    rw [hdU]
    exact (hT _ (hmaps (hKW hy))).2.2 (A m) u
  obtain ⟨heq, ht, herr⟩ := hdir h
  have hQ : Tendsto Q atTop (𝓝 N) := ht
  have hl : Tendsto r atTop (𝓝 ((U y * N - d) * star (U y))) := by
    rw [show r = fun m => (U y * Q m - d) * star (U y) from funext hr]
    exact ((tendsto_const_nhds.mul hQ).sub tendsto_const_nhds).mul tendsto_const_nhds
  have hm : M = (U y * N - d) * star (U y) := hl.limUnder_eq
  rw [hm]
  refine ⟨hv h N _ heq, hl, ?_⟩
  intro hh m
  have hb : cost y ≤ max 0 B := (show cost y ≤ B from hB ⟨y, hy, rfl⟩).trans (le_max_right _ _)
  rw [hr, ← sub_mul, sub_sub_sub_cancel_right, ← mul_sub, _root_.mul_assoc (max 0 B)]
  exact (conjugate_bound _ _).trans (mul_le_mul hb (herr hh m) (norm_nonneg _) (le_max_left _ _))

end KnotHolonomy.ProofExecution20261113.OriginalTheSameMovingChartVelocityInAnEndFrameHasOneIntrinsicLimitAtEveryJoint
