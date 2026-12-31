import KnotHolonomy.ProofExecution20261113.OriginalEveryActualAtomHasFinitelyManyBufferedLocalLiftsAndUniformlyBoundedVelocities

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
open OriginalEveryActualAtomHasFinitelyManyBufferedLocalLiftsAndUniformlyBoundedVelocities
open KnotHolonomy.Dots.Development.BoundaryTransport
attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology
set_option maxHeartbeats 35000000
set_option maxRecDepth 44000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency.types false

namespace KnotHolonomy.ProofExecution20261113.OriginalTheDenseCoreDeterminesTheUniformReadingAlongEveryMovingLoopVelocity

universe u

private theorem finite_velocity_bound
    {Y : Type u} (I : Finset Y) (σ : Y → ↥I)
    (c : ↥I → ℝ) (hc : ∀ i, 0 ≤ c i)
    (v : Y → Model 4) (D : ℝ) (hD : 0 ≤ D)
    (hv : ∀ y j, ‖v y j‖ ≤ D) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ y, c (σ y) * (∑ j : Fin 4, ‖v y j‖) ≤ C := by
  classical
  let A := ∑ i : ↥I, c i
  have hA : 0 ≤ A :=
    Finset.sum_nonneg (fun i _ => hc i)
  have hpiece : ∀ i, c i ≤ A := by
    intro i
    exact Finset.single_le_sum
      (f := c) (fun j _ => hc j) (Finset.mem_univ i)
  have hfour : (∑ _j : Fin 4, D) = 4 * D := by
    simp
  refine ⟨A * (4 * D), mul_nonneg hA (mul_nonneg (by norm_num) hD), ?_⟩
  intro y
  have hnorm : 0 ≤ ∑ j : Fin 4, ‖v y j‖ :=
    Finset.sum_nonneg (fun _ _ => norm_nonneg _)
  have hsum : (∑ j : Fin 4, ‖v y j‖) ≤ 4 * D := by
    calc
      _ ≤ ∑ _j : Fin 4, D := Finset.sum_le_sum (fun j _ => hv y j)
      _ = _ := hfour
  exact mul_le_mul (hpiece (σ y)) hsum hnorm hA

variable {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}

private theorem jet_core_is_dense
    (S : ASDSetup.Raw.{u} disk ν omega) :
    DenseRange (actualCoreOf S) := by
  intro x
  apply closure_subtype.mpr
  have hImg : Subtype.val '' Set.range (actualCoreOf S) =
      Set.range (ASDDomains.jetMap S.bundle S.adjoint S.atlas S.metricData.metric
        S.measure S.reference.val.val S.nativeAdjoint 1 (S.order-1)) := by
    rw [← Set.range_comp]
    rfl
  rw [hImg]
  exact x.property

private theorem identify_continuous_reading
    (S : ASDSetup.Raw.{u} disk ν omega)
    (f g : S.Configuration → ASDAdjoint.AdjointModel)
    (C : ℝ) (hC : 0 ≤ C)
    (hf : ∀ x x', ‖f x - f x'‖ ≤ C * dist x x')
    (hg : Continuous g)
    (ha : ∀ a, g (actualCoreOf S a) = f (actualCoreOf S a)) :
    g = f := by
  have hlip : LipschitzWith ⟨C, hC⟩ f := by
    apply LipschitzWith.of_dist_le_mul
    intro x x'
    rw [dist_eq_norm]
    exact hf x x'
  have hcomp : g ∘ actualCoreOf S = f ∘ actualCoreOf S := by
    funext a
    exact ha a
  exact (jet_core_is_dense S).equalizer hg hlip.continuous hcomp

private theorem actual_matrix_linear :
    ∃ L : ASDAdjoint.AdjointModel →L[ℝ] Matrix2,
      ∀ z, L z = ASDAdjoint.modelMatrix z := by
  let R := ASDAdjoint.AdjointFiber.endInclusion SU2Model
  let entry := fun (i j : Fin 2) (A : ASDAdjoint.EndModel) =>
    A (EuclideanSpace.basisFun (Fin 2) ℂ j) i
  let L : ASDAdjoint.AdjointModel →ₗ[ℝ] Matrix2 :=
    { toFun := ASDAdjoint.modelMatrix
      map_add' := by
        intro x y
        funext i j
        exact congrArg (entry i j) (map_add R x y)
      map_smul' := by
        intro r x
        funext i j
        exact congrArg (entry i j) (map_smul R r x) }
  exact ⟨L.toContinuousLinearMap, fun _ => rfl⟩

private theorem transfer_along_same_reference
    (S : ASDSetup.Raw.{u} disk ν omega) {Y : Type*}
    (read : ActualCore S → Y → ASDAdjoint.AdjointModel)
    (F : Y → S.Configuration → ASDAdjoint.AdjointModel)
    (C : ℝ)
    (hF : ∀ y x x', ‖F y x - F y x'‖ ≤ C * dist x x')
    (hread : ∀ y a, F y (actualCoreOf S a) = read a y)
    (x : ℕ → S.Configuration) (a : ℕ → ActualCore S)
    (hx : Tendsto (fun n => dist (actualCoreOf S (a n)) (x n)) atTop (𝓝 0))
    (r : Y → ASDAdjoint.AdjointModel) (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ y,
      ‖ASDAdjoint.modelMatrix (r y + read (a n) y) -
        ASDAdjoint.modelMatrix (r y + F y (x n))‖ < ε := by
  obtain ⟨L, hL⟩ := actual_matrix_linear
  let d := fun n => dist (actualCoreOf S (a n)) (x n)
  have hd : Tendsto d atTop (𝓝 0) := hx
  have hscale : Tendsto (fun n => C * d n) atTop (𝓝 0) := by
    simpa only [mul_zero] using hd.const_mul C
  have hbound : Tendsto (fun n => ‖L‖ * (C * d n)) atTop (𝓝 0) := by
    simpa only [mul_zero] using hscale.const_mul ‖L‖
  have hsmall : ∀ᶠ n in atTop, ‖L‖ * (C * d n) < ε :=
    hbound.eventually (gt_mem_nhds hε)
  obtain ⟨N, hN⟩ := eventually_atTop.1 hsmall
  refine ⟨N, ?_⟩
  intro n hn y
  have hcancel :
      ASDAdjoint.modelMatrix (r y + read (a n) y) -
        ASDAdjoint.modelMatrix (r y + F y (x n)) =
      L (read (a n) y - F y (x n)) := by
    rw [← hL, ← hL, ← map_sub, add_sub_add_left_eq_sub]
  have he : ‖read (a n) y - F y (x n)‖ ≤ C * d n := by
    rw [← hread y (a n)]
    exact hF y (actualCoreOf S (a n)) (x n)
  rw [hcancel]
  calc
    _ ≤ ‖L‖ * ‖read (a n) y - F y (x n)‖ := L.le_opNorm _
    _ ≤ ‖L‖ * (C * d n) := mul_le_mul_of_nonneg_left he L.opNorm_nonneg
    _ < ε := hN n hn

theorem compatible_local_core_estimates_have_one_uniform_extension_along_all_velocities_of_the_actual_atom :
  ∀ {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega)
    (X : Atom S),
    letI := S.completion.ambientT2
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    let I₀ := Icc (0 : ℝ) 1
    let Y := ↥(tsupport X.ζ) × Fin X.arity × ↥I₀
    let τ := fun y : Y => y.2.2.val
    let c := extChartAt (𝓡 4) X.baseChart
    let γ := fun (y : Y) s => X.Q y.2.1 (c y.1.val, s)
    let q := fun y => γ y (τ y)
    ∀ read : ActualCore S → Y → ASDAdjoint.AdjointModel,
    (∀ p ∈ originalWholeLoopImage S X,
      ∃ (U : Set (P S)) (H : P S → Model 4) (C : ℝ), IsOpen U ∧ p ∈ U ∧
        ContMDiffOn (𝓡 4) 𝓘(ℝ, Model 4) ∞ H U ∧ 0 ≤ C ∧
        ∀ y : Y, q y ∈ U → ∀ v : Model 4,
          HasDerivAt (fun s => H (γ y s)) v (τ y) →
          ∃ g : S.Configuration → ASDAdjoint.AdjointModel,
            (∀ a, g (actualCoreOf S a) = read a y) ∧
            ∀ x x', ‖g x - g x'‖ ≤ (C * ∑ j : Fin 4, ‖v j‖) * dist x x') →
    ∃ (C : ℝ) (F : Y → S.Configuration → ASDAdjoint.AdjointModel), 0 ≤ C ∧
      (∀ y x x', ‖F y x - F y x'‖ ≤ C * dist x x') ∧
      (∀ y a, F y (actualCoreOf S a) = read a y) ∧
      (∀ y (g : S.Configuration → ASDAdjoint.AdjointModel), Continuous g →
        (∀ a, g (actualCoreOf S a) = read a y) → g = F y) ∧
      ∀ (x : ℕ → S.Configuration) (a : ℕ → ActualCore S),
        Tendsto (fun n => dist (actualCoreOf S (a n)) (x n)) atTop (𝓝 0) →
        ∀ r : Y → ASDAdjoint.AdjointModel, ∀ ε : ℝ, 0 < ε →
          ∃ N : ℕ, ∀ n ≥ N, ∀ y,
            ‖ASDAdjoint.modelMatrix (r y + read (a n) y) -
              ASDAdjoint.modelMatrix (r y + F y (x n))‖ < ε := by
  classical
  intro Knot disk ν omega S X
  let := S.completion.ambientT2
  let := S.completion.ambientCharts
  let := S.completion.ambientManifold
  intro I₀ Y τ c γ q read hlocal
  let J := ULift.{u} ↥(originalWholeLoopImage S X)
  have hpatch : ∀ j : J,
      ∃ (U : Set (P S)) (H : P S → Model 4) (C : ℝ),
        IsOpen U ∧ j.down.val ∈ U ∧
        ContMDiffOn (𝓡 4) 𝓘(ℝ, Model 4) ∞ H U ∧ 0 ≤ C ∧
        ∀ y : Y, q y ∈ U → ∀ v : Model 4,
          HasDerivAt (fun s => H (γ y s)) v (τ y) →
          ∃ g : S.Configuration → ASDAdjoint.AdjointModel,
            (∀ a, g (actualCoreOf S a) = read a y) ∧
            ∀ x x', ‖g x - g x'‖ ≤ (C * ∑ k : Fin 4, ‖v k‖) * dist x x' := by
    intro j
    exact hlocal j.down.val j.down.property
  choose U H A hpatches using hpatch
  have hopen : ∀ j, IsOpen (U j) :=
    fun j => (hpatches j).1
  have hsmooth : ∀ j, ContMDiffOn (𝓡 4) 𝓘(ℝ, Model 4) ∞ (H j) (U j) :=
    fun j => (hpatches j).2.2.1
  have hcover : ∀ p ∈ originalWholeLoopImage S X, ∃ j, p ∈ U j := by
    intro p hp
    let j : J := ULift.up ⟨p, hp⟩
    exact ⟨j, (hpatches j).2.1⟩
  obtain ⟨_, I, e, K, σ, v, hK, hσ, _, hder, D, hD, hv⟩ :=
    one_finite_choice_of_compact_loop_patches_controls_the_same_velocity_in_every_selected_local_reading
      S X J U H hopen hsmooth hcover
  have hmem : ∀ y, q y ∈ U (e (σ y)) := by
    intro y
    exact (hK (σ y)).2 (hσ y)
  have hA : ∀ i : ↥I, 0 ≤ A (e i) := by
    intro i
    exact (hpatches (e i)).2.2.2.1
  obtain ⟨C, hC, hdom⟩ :=
    finite_velocity_bound I σ (fun i => A (e i)) hA v D hD hv
  have hchoice : ∀ y : Y,
      ∃ g : S.Configuration → ASDAdjoint.AdjointModel,
        (∀ a, g (actualCoreOf S a) = read a y) ∧
        ∀ x x', ‖g x - g x'‖ ≤ C * dist x x' := by
    intro y
    obtain ⟨g, hg, hbound⟩ :=
      (hpatches (e (σ y))).2.2.2.2 y (hmem y) (v y) (hder y)
    refine ⟨g, hg, ?_⟩
    intro x x'
    exact (hbound x x').trans (mul_le_mul_of_nonneg_right (hdom y) dist_nonneg)
  choose F hchosen using hchoice
  have hF : ∀ y x x', ‖F y x - F y x'‖ ≤ C * dist x x' :=
    fun y => (hchosen y).2
  have hread : ∀ y a, F y (actualCoreOf S a) = read a y :=
    fun y => (hchosen y).1
  refine ⟨C, F, hC, hF, hread, ?_, ?_⟩
  · intro y g hg hga
    apply identify_continuous_reading S (F y) g C hC (hF y) hg
    intro a
    exact (hga a).trans (hread y a).symm
  · exact transfer_along_same_reference S (Y := Y) read F C hF hread

end KnotHolonomy.ProofExecution20261113.OriginalTheDenseCoreDeterminesTheUniformReadingAlongEveryMovingLoopVelocity
