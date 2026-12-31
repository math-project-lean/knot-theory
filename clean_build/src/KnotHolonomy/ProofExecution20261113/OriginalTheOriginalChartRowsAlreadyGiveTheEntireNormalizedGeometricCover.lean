import KnotHolonomy.ProofExecution20261113.OriginalOneActualPhysicalLiftAlreadyFixesAllOrdinaryRowsOnTheEnds
import KnotHolonomy.ProofExecution20261113.OriginalInteriorWindowsCaptureEveryLiftInsideTheStrongConvergenceBalls

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 195000
set_option maxHeartbeats 1950000000
set_option synthInstance.maxHeartbeats 5000000
set_option synthInstance.maxSize 8100
set_option linter.style.haveILetI false

open Set Filter MeasureTheory Function Bundle Manifold
open scoped _root_.Topology EuclideanSpace Manifold BigOperators ContDiff InnerProductSpace Classical Matrix Matrix.Norms.Elementwise
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development KnotHolonomy.Dots.Development.ImmersedCobordism
open SphereIntegration SingularAnalysis ManifoldConnections GaugeGeometry
open KnotHolonomy.Analysis.SU2AngularConnection
open KnotHolonomy.FullContracts20261013 ASDSectors
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open OriginalASDDataToCoulombQuotient OriginalASDLinearizationToNativeFredholm
open OriginalRegularAndBranchedGermsTransportTheSamePhysicalRowsAndAllSectionValues (SameOriginalChartRows)

namespace KnotHolonomy.ProofExecution20261113.OriginalTheOriginalChartRowsAlreadyGiveTheEntireNormalizedGeometricCover

universe u

private theorem centered_coordinates (c : Model 4) (R : ℝ) (hR : 0 < R) :
    ∃ α : Model 4 ≃ₜ Model 4,
      (∀ z, α z = c + (R / 2) • z) ∧ α 0 = c ∧
      α '' Metric.closedBall (0 : Model 4) 1 ⊆ Metric.ball c R := by
  let t := R / 2
  have ht : 0 < t := half_pos hR
  let α : Model 4 ≃ₜ Model 4 :=
    { toFun := fun z => c + t • z
      invFun := fun y => t⁻¹ • (y - c)
      left_inv := by
        intro z
        change t⁻¹ • (c + t • z - c) = z
        rw [add_sub_cancel_left, inv_smul_smul₀ ht.ne']
      right_inv := by
        intro y
        change c + t • (t⁻¹ • (y - c)) = y
        rw [smul_inv_smul₀ ht.ne', add_comm c, sub_add_cancel]
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  refine ⟨α, fun _ => rfl, ?_, ?_⟩
  · change c + t • (0 : Model 4) = c
    rw [smul_zero, add_zero]
  · rintro _ ⟨z, hz, rfl⟩
    have hz' : ‖z‖ ≤ 1 := by
      simpa only [dist_zero_right] using Metric.mem_closedBall.mp hz
    apply Metric.mem_ball.mpr
    change dist (c + t • z) c < R
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.le]
    exact (mul_le_of_le_one_right ht.le hz').trans_lt (half_lt_self hR)

theorem the_original_chart_rows_already_give_the_entire_normalized_geometric_cover :
  ∀ {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion
    letI := G.ambientT2
    letI := G.ambientCharts
    letI := G.ambientManifold
    let P := ASDGeometry.Complement G
    let X := Model 4
    let V := ASDAdjoint.AdjointModel
    let I := P ⊕ Completion.Surface disk
    let C := fun s => S.atlas.charts s
    let χ := fun a : P => extChartAt (𝓡 4) a
    let ctr := fun i : I => Sum.elim (fun a : P => χ a a)
      (fun s => (C s).chart.chart.symm (Completion.surfaceMap disk s)) i
    let M := Completion.Ambient disk
    let proj := fun i : I => Sum.elim (fun a : P => fun y : X => ((χ a).symm y).val)
      (fun s => ASDGeometry.uniformizingMap G ν (C s).chart) i
    let valid₀ := fun i : I => Sum.elim (fun a : P => (χ a).target)
      (fun s => ASDGeometry.uniformizingSource G ν (C s).chart) i
    S.GeometryConditions → 0 < ν → ∀ x : ℕ → S.Configuration,
    (∀ i : I, ∃ R Aloc, SameOriginalChartRows S x i R Aloc) →
    ∀ p₀ : M,
      ∃ (i : I) (R : ℝ) (Aloc : ℕ → Fin 4 → X → V) (L₀ : X ≃L[ℝ] X) (t : ℝ) (α : X ≃ₜ X)
        (D : Set M) (O : Set X),
        let b₀ := ctr i
        let Wloc := Metric.ball b₀ R
        p₀ ∈ D ∧ IsOpen D ∧ SameOriginalChartRows S x i R Aloc ∧
        (∀ Z : Set M, IsCompact Z → Z ⊆ D →
          let Y₀ := (α ⁻¹' valid₀ i) ∩ (proj i ∘ α) ⁻¹' Z
          IsCompact Y₀ ∧ (proj i ∘ α) '' Y₀ = Z ∧ Y₀ ⊆ O) ∧
        IsOpen O ∧ O ⊆ Metric.ball (0 : X) (1/8) ∧
        0 < t ∧ (∀ z, α z = L₀ (L₀.symm b₀ + t • z)) ∧
        α '' Metric.closedBall (0 : X) 1 ⊆ Wloc := by
  classical
  intro Knot disk ν omega S G
  let _ := G.ambientT2
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  intro P X V I C χ ctr M proj valid₀ hg hν x hrows
  choose R Aloc hrow using hrows
  have hR (i : I) : 0 < R i := (hrow i).1
  have haxis (s : Completion.Surface disk) :
      ASDGeometry.normalProjection (ctr (.inr s)) = 0 :=
    (hrow (.inr s)).2.1
  have hclosed (i : I) : Metric.closedBall (ctr i) (R i) ⊆ valid₀ i := by
    cases i with
    | inl a => exact fun _ hz => ((hrow (.inl a)).2.1 hz).1
    | inr s => exact (hrow (.inr s)).2.2.1
  choose α hcoord hcenter hball using fun i : I => centered_coordinates (ctr i) (R i) (hR i)
  have hvalid (i : I) : α i '' Metric.ball (0 : X) (1 / 8) ⊆ valid₀ i := by
    rintro _ ⟨z, hz, rfl⟩
    have hz' : z ∈ Metric.closedBall (0 : X) 1 :=
      Metric.mem_closedBall.mpr ((Metric.mem_ball.mp hz).le.trans (by norm_num))
    exact hclosed i (Metric.ball_subset_closedBall (hball i ⟨z, hz', rfl⟩))
  let base := fun i : I => Sum.elim (fun a : P => a.val) (Completion.surfaceMap disk) i
  let J := {i : I // base i ∈ (Set.univ : Set M)}
  let r := fun _ : J => (1 / 16 : ℝ)
  have hr (i : J) : 0 < r i ∧ r i < 1 / 8 := by
    dsimp [r]
    norm_num
  obtain ⟨_, D, _, _, hD, _, hcover, _, hcomp, _⟩ :=
    OriginalInteriorWindowsCaptureEveryLiftInsideTheStrongConvergenceBalls.interior_windows_capture_every_lift_inside_the_strong_convergence_balls
      S hg hν Set.univ isOpen_univ (fun i : J => α i.val) r
      (fun s _ => haxis s) (fun i => hcenter i.val) (fun i => hvalid i.val) hr
  intro p₀
  obtain ⟨i, _, hp⟩ := hcover p₀ (Set.mem_univ _)
  refine ⟨i.val, R i.val, Aloc i.val, ContinuousLinearEquiv.refl ℝ X, R i.val / 2,
    α i.val, D i, Metric.ball (0 : X) (r i / 4), hp, (hD i).1, hrow i.val,
    ?_, Metric.isOpen_ball, ?_, half_pos (hR i.val), hcoord i.val, hball i.val⟩
  · intro Z hZ hZD
    have hsub : Z ⊆ closure (D i) := hZD.trans subset_closure
    obtain ⟨hcompact, hsmall, honto, _⟩ := hcomp i Z hZ hsub
    exact ⟨hcompact, honto, hsmall⟩
  · apply Metric.ball_subset_ball
    norm_num [r]

private theorem checkedExpected :
  ∀ {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion
    letI := G.ambientT2
    letI := G.ambientCharts
    letI := G.ambientManifold
    let P := ASDGeometry.Complement G
    let X := Model 4
    let V := ASDAdjoint.AdjointModel
    let I := P ⊕ Completion.Surface disk
    let C := fun s => S.atlas.charts s
    let χ := fun a : P => extChartAt (𝓡 4) a
    let ctr := fun i : I => Sum.elim (fun a : P => χ a a)
      (fun s => (C s).chart.chart.symm (Completion.surfaceMap disk s)) i
    let M := Completion.Ambient disk
    let proj := fun i : I => Sum.elim (fun a : P => fun y : X => ((χ a).symm y).val)
      (fun s => ASDGeometry.uniformizingMap G ν (C s).chart) i
    let valid₀ := fun i : I => Sum.elim (fun a : P => (χ a).target)
      (fun s => ASDGeometry.uniformizingSource G ν (C s).chart) i
    S.GeometryConditions → 0 < ν → ∀ x : ℕ → S.Configuration,
    (∀ i : I, ∃ R Aloc, SameOriginalChartRows S x i R Aloc) →
    ∀ p₀ : M,
      ∃ (i : I) (R : ℝ) (Aloc : ℕ → Fin 4 → X → V) (L₀ : X ≃L[ℝ] X) (t : ℝ) (α : X ≃ₜ X)
        (D : Set M) (O : Set X),
        let b₀ := ctr i
        let Wloc := Metric.ball b₀ R
        p₀ ∈ D ∧ IsOpen D ∧ SameOriginalChartRows S x i R Aloc ∧
        (∀ Z : Set M, IsCompact Z → Z ⊆ D →
          let Y₀ := (α ⁻¹' valid₀ i) ∩ (proj i ∘ α) ⁻¹' Z
          IsCompact Y₀ ∧ (proj i ∘ α) '' Y₀ = Z ∧ Y₀ ⊆ O) ∧
        IsOpen O ∧ O ⊆ Metric.ball (0 : X) (1/8) ∧
        0 < t ∧ (∀ z, α z = L₀ (L₀.symm b₀ + t • z)) ∧
        α '' Metric.closedBall (0 : X) 1 ⊆ Wloc := the_original_chart_rows_already_give_the_entire_normalized_geometric_cover.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTheOriginalChartRowsAlreadyGiveTheEntireNormalizedGeometricCover
