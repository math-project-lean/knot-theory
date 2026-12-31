import KnotHolonomy.ProofExecution20261113.OriginalASDReferenceHasItsActualPerturbedEndRestrictions
import KnotHolonomy.ProofExecution20261113.NativeBoundaryNormalFormDescentAndHessian
import KnotHolonomy.ProofExecution20261113.OriginalASDDiagonalBoundaryHasItsActualMeridionalCartanInvariants
import KnotHolonomy.ProofExecution20261113.OriginalCompactInteriorHolonomyNativeSupport

noncomputable section
open Set Function Filter Topology Manifold MeasureTheory Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement KnotHolonomy.Dots.Development KnotHolonomy.Dots.Development.GaugeGeometry KnotHolonomy.Dots.Development.ManifoldConnections KnotHolonomy.Dots.Development.ReferenceConnection KnotHolonomy.Dots.Development.SingularAnalysis KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone KnotHolonomy.Dots.Development.FixedConeBridge KnotHolonomy.Dots.Development.FixedConeFamilyBridge KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Family.KnotTubeMap KnotHolonomy.Family.KnotTubularNeighborhood KnotHolonomy.Dots.Development.SphereIntegration KnotHolonomy.Dots.Development.SingularAnalysis.NormalCone KnotHolonomy.Unknotting.DiagramEquivalence KnotHolonomy.FullContracts20261013
open scoped Manifold ContDiff InnerProductSpace Matrix Matrix.Norms.Elementwise BigOperators Topology
open KnotHolonomy.Dots.Development.FlatCorrespondence
open KnotHolonomy.Dots.Development.RepresentationDeformation
open KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Family.KnotBoundaryTorus
open KnotHolonomy.Family
open KnotHolonomy.Dots.Development.SmoothTorusDescent
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 16500000
set_option maxRecDepth 14000
open KnotHolonomy.Dots.Development.BoundaryTransport (planeToTorus)
open KnotHolonomy.Analysis.SU2BoundaryAngular (transportPhase boundaryTransportMatrix)
open KnotHolonomy.Dots.Development.SingularAnalysis.CompatibleCover

open KnotHolonomy.Dots.Development.BoundaryTransport
attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology
open KnotHolonomy.FullContracts20261013.BoundaryFloerGauge
open KnotHolonomy.ProofExecution20261113.B2853CompactTupleTransport
open scoped Classical
open KnotHolonomy.Dots.Development.HolonomyPerturbation
open scoped unitInterval
open KnotHolonomy.FullContracts20261013.FloerPerturbations
open KnotHolonomy.FullContracts20261013.CobordismPerturbations
open KnotHolonomy.Dots.Development.GaugeGeometry
open scoped ENNReal NNReal ComplexConjugate
open KnotHolonomy.ProofContracts20261013.ModuliSmoothComplement (act)
open KnotHolonomy.Dots.Development.SingularAnalysis.SU2HilbertTrace
open KnotHolonomy.Geometry

namespace KnotHolonomy.ProofExecution20261113.TheUniformHalfHolderPrimitiveOnASubspaceGivesAnActualCompactLinearOperator

universe u

section CompactReading

variable {H X : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [MetricSpace X] [CompactSpace X]

/-- The uniform estimates make the pointwise reading a bounded linear map. -/
private theorem pointwise_reading (W : Submodule ℝ H) (U : W → X → ℝ)
    (M : ℝ) (hM : 0 < M)
    (hlin : ∀ z w : W, ∀ t : ℝ, ∀ x, U (z + t • w) x = U z x + t * U w x)
    (hbound : ∀ z : W, ∀ x, ‖U z x‖ ≤ 2 * M * ‖z‖)
    (hosc : ∀ z : W, ∀ x y, ‖U z x - U z y‖ ≤ M * Real.sqrt (dist x y) * ‖z‖) :
    ∃ F : W →L[ℝ] C(X, ℝ), ‖F‖ ≤ 2 * M ∧ ∀ z x, F z x = U z x := by
  have hM₂ : 0 ≤ 2 * M := mul_nonneg (by norm_num) hM.le
  have hzero (x : X) : U 0 x = 0 := by
    have h := hbound 0 x
    rw [norm_zero, mul_zero] at h
    exact norm_eq_zero.mp (le_antisymm h (norm_nonneg _))
  have hcont (z : W) : Continuous (U z) := by
    refine Metric.continuous_iff.mpr ?_
    intro x ε hε
    have hmod : Continuous (fun r : ℝ => M * Real.sqrt r * ‖z‖) := by fun_prop
    obtain ⟨δ, hδ, hcontrol⟩ := Metric.continuous_iff.mp hmod 0 ε hε
    refine ⟨δ, hδ, fun y hy => ?_⟩
    have hδy : dist (dist y x) (0 : ℝ) < δ := by
      simpa only [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg] using hy
    have hy' : M * Real.sqrt (dist y x) * ‖z‖ < ε := by
      simpa only [Real.sqrt_zero, mul_zero, zero_mul, dist_zero_right,
        Real.norm_of_nonneg (mul_nonneg (mul_nonneg hM.le (Real.sqrt_nonneg _))
          (norm_nonneg z))] using hcontrol (dist y x) hδy
    rw [dist_eq_norm]
    exact (hosc z y x).trans_lt hy'
  let F : W →ₗ[ℝ] C(X, ℝ) :=
    { toFun := fun z => ⟨U z, hcont z⟩
      map_add' := by
        intro z w
        ext x
        change U (z + w) x = U z x + U w x
        simpa only [one_smul, one_mul] using hlin z w 1 x
      map_smul' := by
        intro t z
        ext x
        change U (t • z) x = t * U z x
        simpa only [zero_add, hzero x] using hlin 0 z t x }
  have hF (z : W) : ‖F z‖ ≤ (2 * M) * ‖z‖ :=
    (ContinuousMap.norm_le (F z) (mul_nonneg hM₂ (norm_nonneg z))).mpr (hbound z)
  exact ⟨F.mkContinuous (2 * M) hF, F.mkContinuous_norm_le hM₂ hF, fun _ _ => rfl⟩

/-- The original subspace is dense in its closure with the subtype topology. -/
private theorem closure_inclusion_dense (W : Submodule ℝ H) :
    DenseRange (W.inclusion W.le_topologicalClosure) := by
  intro x
  rw [closure_subtype]
  apply closure_mono _ x.property
  intro y hy
  let w : W := ⟨y, hy⟩
  exact ⟨W.inclusion W.le_topologicalClosure w, ⟨w, rfl⟩, rfl⟩

/-- The two evaluations of the closure extension preserve the original oscillation bound. -/
private theorem extend_reading (W : Submodule ℝ H) (F : W →L[ℝ] C(X, ℝ))
    (M : ℝ) (hM : 0 < M) (hF : ‖F‖ ≤ 2 * M)
    (hosc : ∀ z : W, ∀ x y, ‖F z x - F z y‖ ≤ M * Real.sqrt (dist x y) * ‖z‖) :
    ∃ A : W.topologicalClosure →L[ℝ] C(X, ℝ), ‖A‖ ≤ 2 * M ∧
      (∀ z : W, A (W.inclusion W.le_topologicalClosure z) = F z) ∧
      ∀ z : W.topologicalClosure, ∀ x y, ‖A z x - A z y‖ ≤ M * Real.sqrt (dist x y) * ‖z‖ := by
  let S := W.topologicalClosure
  let inc : W →ₗ[ℝ] S := W.inclusion W.le_topologicalClosure
  have hd : DenseRange inc := closure_inclusion_dense W
  have hbound (z : W) : ‖F z‖ ≤ 2 * M * ‖inc z‖ := by
    change ‖F z‖ ≤ 2 * M * ‖z‖
    exact (F.le_opNorm z).trans (mul_le_mul_of_nonneg_right hF (norm_nonneg _))
  let A : S →L[ℝ] C(X, ℝ) := F.toLinearMap.extendOfNorm inc
  have hA (z : S) : ‖A z‖ ≤ 2 * M * ‖z‖ :=
    LinearMap.norm_extendOfNorm_apply_le hd _ hbound z
  have hAgree (z : W) : A (inc z) = F z :=
    LinearMap.extendOfNorm_eq hd ⟨2 * M, hbound⟩ z
  refine ⟨A, A.opNorm_le_bound (mul_nonneg (by norm_num) hM.le) hA, hAgree, ?_⟩
  intro z x y
  let s : Set S := {w | ‖A w x - A w y‖ ≤ M * Real.sqrt (dist x y) * ‖w‖}
  have hEval (p : X) : Continuous (fun w : S => A w p) :=
    (continuous_eval_const p).comp A.continuous
  have hClosed : IsClosed s :=
    isClosed_le ((hEval x).sub (hEval y)).norm (continuous_const.mul continuous_norm)
  have hSub : Set.range inc ⊆ s := by
    rintro _ ⟨w, rfl⟩
    change ‖A (inc w) x - A (inc w) y‖ ≤ M * Real.sqrt (dist x y) * ‖w‖
    rw [hAgree]
    exact hosc w x y
  exact closure_minimal hSub hClosed (hd z)

/-- A common half-Hölder modulus and bounded point evaluations give compact image closure. -/
private theorem compact_image_closure (L : H →L[ℝ] C(X, ℝ)) (M : ℝ)
    (hM : 0 < M) (hL : ‖L‖ ≤ 2 * M)
    (hosc : ∀ z : H, ∀ x y, ‖L z x - L z y‖ ≤ M * Real.sqrt (dist x y) * ‖z‖) :
    IsCompact (closure (L '' Metric.closedBall (0 : H) 1)) := by
  let e := ContinuousMap.isometryEquivBoundedOfCompact X ℝ
  let A := L '' Metric.closedBall (0 : H) 1
  let S := e '' A
  have hNorm (z : H) (hz : z ∈ Metric.closedBall (0 : H) 1) : ‖z‖ ≤ 1 := by
    simpa only [Metric.mem_closedBall, dist_zero_right] using hz
  have hVal (f : BoundedContinuousFunction X ℝ) (x : X) (hf : f ∈ S) :
      f x ∈ Metric.closedBall (0 : ℝ) (2 * M) := by
    rcases hf with ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    change ‖L z x‖ ≤ 2 * M
    calc
      ‖L z x‖ ≤ ‖L z‖ := ContinuousMap.norm_coe_le_norm (L z) x
      _ ≤ ‖L‖ * ‖z‖ := L.le_opNorm z
      _ ≤ (2 * M) * 1 := mul_le_mul hL (hNorm z hz) (norm_nonneg z) (by positivity)
      _ = 2 * M := mul_one _
  have hEqui : Equicontinuous (fun f : S => ((f : BoundedContinuousFunction X ℝ) : X → ℝ)) := by
    apply Metric.equicontinuous_of_continuity_modulus (fun r => M * Real.sqrt r)
    · have hcont : Continuous (fun r : ℝ => M * Real.sqrt r) := by fun_prop
      simpa only [Real.sqrt_zero, mul_zero] using hcont.tendsto 0
    · rintro x y ⟨f, hf⟩
      rcases hf with ⟨_, ⟨z, hz, rfl⟩, rfl⟩
      change dist (L z x) (L z y) ≤ M * Real.sqrt (dist x y)
      rw [dist_eq_norm]
      exact (hosc z x y).trans
        ((mul_le_mul_of_nonneg_left (hNorm z hz)
          (mul_nonneg hM.le (Real.sqrt_nonneg _))).trans_eq (mul_one _))
  have hCompact : IsCompact (closure S) :=
    BoundedContinuousFunction.arzela_ascoli _ (isCompact_closedBall _ _) S hVal hEqui
  have hInverse : e.symm '' S = A := by
    dsimp only [S]
    rw [Set.image_image]
    simp
  have hImage : e.symm '' closure S = closure A := by
    calc
      _ = closure (e.symm '' S) := e.symm.toHomeomorph.image_closure S
      _ = _ := congrArg closure hInverse
  rw [← hImage]
  exact hCompact.image e.symm.isometry.continuous

end CompactReading

theorem the_uniform_half_holder_reading_has_a_canonical_compact_linear_extension_with_the_same_modulus :
  ∀ (H X : Type u) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [MetricSpace X] [CompactSpace X],
    ∀ (W : Submodule ℝ H) (U : ↥W → X → ℝ) (M : ℝ), 0 < M →
      (∀ z w : ↥W, ∀ t : ℝ, ∀ x, U (z + t • w) x = U z x + t * U w x) →
      (∀ z : ↥W, ∀ x, ‖U z x‖ ≤ 2 * M * ‖z‖) →
      (∀ z : ↥W, ∀ x y, ‖U z x - U z y‖ ≤ M * Real.sqrt (dist x y) * ‖z‖) →
      ∃ L : H →L[ℝ] C(X, ℝ), ‖L‖ ≤ 2 * M ∧ (∀ z : ↥W, ∀ x, L z.val x = U z x) ∧
      (∀ z ∈ Wᗮ, L z = 0) ∧
      (∀ z : H, ∀ x y, ‖L z x - L z y‖ ≤ M * Real.sqrt (dist x y) * ‖z‖) ∧
      IsCompact (closure (L '' Metric.closedBall (0 : H) 1)) := by
  intro H X _ _ _ _ _ W U M hM hlin hbound hosc
  obtain ⟨F, hF, hFU⟩ := pointwise_reading W U M hM hlin hbound hosc
  have hFosc (z : W) (x y : X) :
      ‖F z x - F z y‖ ≤ M * Real.sqrt (dist x y) * ‖z‖ := by
    rw [hFU, hFU]
    exact hosc z x y
  obtain ⟨A, hA, hAgree, hAosc⟩ := extend_reading W F M hM hF hFosc
  let S := W.topologicalClosure
  let : CompleteSpace S := W.isClosed_topologicalClosure.isComplete.completeSpace_coe
  let Q : H →L[ℝ] S := S.orthogonalProjectionOnto
  let L : H →L[ℝ] C(X, ℝ) := A.comp Q
  have hL : ‖L‖ ≤ 2 * M := by
    calc
      ‖L‖ ≤ ‖A‖ * ‖Q‖ := ContinuousLinearMap.opNorm_comp_le A Q
      _ ≤ (2 * M) * 1 :=
        mul_le_mul hA S.orthogonalProjectionOnto_norm_le Q.opNorm_nonneg (by positivity)
      _ = 2 * M := mul_one _
  have hLread (z : W) (x : X) : L z.val x = U z x := by
    let w : S := W.inclusion W.le_topologicalClosure z
    have hQz : Q z.val = w := S.orthogonalProjectionOnto_mem_subspace_eq_self w
    change A (Q z.val) x = U z x
    rw [hQz, hAgree, hFU]
  have hLorth (z : H) (hz : z ∈ Wᗮ) : L z = 0 := by
    have hzS : z ∈ Sᗮ := (Submodule.orthogonal_closure W).symm ▸ hz
    have hQz : Q z = 0 := S.orthogonalProjectionOnto_apply_of_mem_orthogonal hzS
    change A (Q z) = 0
    rw [hQz, map_zero]
  have hLosc (z : H) (x y : X) :
      ‖L z x - L z y‖ ≤ M * Real.sqrt (dist x y) * ‖z‖ := by
    change ‖A (Q z) x - A (Q z) y‖ ≤ M * Real.sqrt (dist x y) * ‖z‖
    exact (hAosc (Q z) x y).trans
      (mul_le_mul_of_nonneg_left (S.norm_orthogonalProjectionOnto_apply_le z)
        (mul_nonneg hM.le (Real.sqrt_nonneg _)))
  exact ⟨L, hL, hLread, hLorth, hLosc, compact_image_closure L M hM hL hLosc⟩

end KnotHolonomy.ProofExecution20261113.TheUniformHalfHolderPrimitiveOnASubspaceGivesAnActualCompactLinearOperator
