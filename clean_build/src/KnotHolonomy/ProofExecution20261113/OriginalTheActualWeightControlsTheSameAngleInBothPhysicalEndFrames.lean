import KnotHolonomy.ProofExecution20261113.OriginalTheTwoPhysicalDifferentialBoundsGiveTheActualAngleCutoff
import KnotHolonomy.ProofExecution20261113.OriginalTheOneActualAngularFormSuppliesEveryWeightedScalarTestOnTheTwoAxes
import KnotHolonomy.ProofExecution20261113.OriginalTheAngleBetweenTheActualParallelDirectionsHasItsOwnPhysicalDifferential
import KnotHolonomy.ProofExecution20261113.OriginalBothActualEndsAndTheAxisGiveOneCompactTestForAllBadAngles

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise Matrix MatrixOrder InnerProductSpace
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 16384
set_option synthInstance.maxHeartbeats 900000
set_option maxHeartbeats 45000000
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm
open scoped Bundle
open KnotHolonomy.Dots.Development.GaugeGeometry
open PhysicalTangentMetric.PhysicalTangent
open KnotHolonomy.Dots.Development
open OriginalASDRegularSourcePRO002NativeEndMetricFrame
open OriginalThreeNativeWeakCurvaturesReadOneActualFiniteEndStrip
open OriginalThreeNativeWeakCurvaturesSplitOverTheirActualUncutEnds
open Pro002Resume.OriginalEndSmoothMap Pro002Resume.OriginalEndMapDerivative
open Pro002Resume.OriginalEndJointNativeDirections
open OriginalTheTwoPhysicalDifferentialBoundsGiveTheActualAngleCutoff
open OriginalTheOneActualAngularFormSuppliesEveryWeightedScalarTestOnTheTwoAxes
open OriginalTheAngleBetweenTheActualParallelDirectionsHasItsOwnPhysicalDifferential
open private regularized_inverse from KnotHolonomy.ProofExecution20261113.OriginalBothActualEndsAndTheAxisGiveOneCompactTestForAllBadAngles

namespace KnotHolonomy.ProofExecution20261113.OriginalTheActualWeightControlsTheSameAngleInBothPhysicalEndFrames

universe u

private theorem unit_direction_bound {X : Type u} [TopologicalSpace X]
    [ChartedSpace (Model 4) X] [IsManifold (𝓡 4) ∞ X] (g : SmoothMetric (n := 4) X) (q : X)
    (L : TangentSpace (𝓡 4) q →L[ℝ] ℝ) (D : ℝ)
    (hL : ∀ i : Fin 4, ‖L (CovariantSobolev.metricFrame g q i)‖ ≤ D)
    (v : TangentSpace (𝓡 4) q) (hv : g.tensor q v v = 1) :
    ‖L v‖ ≤ 4 * D := by
  let b := CFCMetricReadout.originalMetricONB g q
  let t := toNative g q
  let x := t.symm v
  have hx : ‖x‖ = 1 := by
    have hs : ‖x‖ ^ 2 = 1 := (norm_sq_eq_g g q x).trans hv
    nlinarith [norm_nonneg x]
  have hcoord (i : Fin 4) : ‖b.repr x i‖ ≤ 1 := by
    rw [b.repr_apply_apply]
    calc
      _ ≤ ‖b i‖ * ‖x‖ := norm_inner_le_norm _ _
      _ = 1 := by rw [b.norm_eq_one, hx, one_mul]
  have hframe (i : Fin 4) : t (b i) = CovariantSobolev.metricFrame g q i := by
    rw [congrFun (CFCMetricReadout.originalMetricONB_full_value g q) i]
    exact t.apply_symm_apply _
  have hexp : v = ∑ i, b.repr x i • CovariantSobolev.metricFrame g q i := by
    have h := congrArg t (b.sum_repr x)
    rw [map_sum] at h
    simp only [map_smul, hframe] at h
    exact (t.apply_symm_apply v).symm.trans h.symm
  rw [hexp, map_sum]
  calc
    _ ≤ ∑ i, ‖L (b.repr x i • CovariantSobolev.metricFrame g q i)‖ :=
      norm_sum_le _ _
    _ ≤ ∑ _i : Fin 4, D := by
      apply Finset.sum_le_sum
      intro i _
      rw [map_smul, norm_smul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hcoord i)).trans (hL i)
    _ = 4 * D := by norm_num

theorem the_actual_weight_controls_the_same_angle_in_both_physical_end_frames :
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega), 0 < ν → S.GeometryConditions →
    (∀ e : Bool, ∃ c : NativeEndCylinder K e ≃ₜ ↥(nativeEndRegion S.completion e),
      ActualUncutEndRead S e c ∧
      ∃ θ : NativeP S → ℝ × EndBase K e,
        ∀ x, θ (c x).val = endTimeProduct K e x) →
    S.EndWeightConditions (fun _ => True) →
    let W := S.completion
    let P := ASDGeometry.Complement W
    letI := W.ambientCharts
    letI := W.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    letI : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q
    letI : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q
    letI : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q
    letI : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q
    letI : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
      fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q
    letI : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
      fun q => ASDAdjoint.fiberCompleteSpace S.bundle q
    letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
      fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
    letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
      fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
    letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
      fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
    let E := S.bundle
    let g := S.metricData.metric
    let ad := ASDAdjoint.AdjointModel
    let Tan := TangentSpace (𝓡 4) (M := P)
    let Two := ASDClosedGraph.TwoForm E
    let par := fun (r : ASDAdjoint.CovariantTensor E 0)
        (B : ASDConfiguration.SmoothSU2Connection E) =>
      let R := fun (s : ASDAdjoint.OriginalSection E) (p : P) =>
        ASDAdjoint.AdjointFiber.toEnd _ (r p 0) (s p)
      ∀ s : ASDAdjoint.OriginalSection E, ASDAdjoint.SmoothOriginalSection E s →
        ASDAdjoint.SmoothOriginalSection E (R s) ∧
        ∀ (q : P) (d : Tan q),
          B.val.val (R s) q d =
            ASDAdjoint.AdjointFiber.toEnd _ (r q 0) (B.val.val s q d)
    ∀ (A B : ASDConfiguration.SmoothSU2Connection E)
      (n j : ASDAdjoint.CovariantTensor E 0) (F Z : Two) (a : ASDAdjoint.CovariantTensor E 1),
      A.val.val = ASDAdjoint.addToConnection E B.val.val a →
      CovariantSobolev.SmoothTensor ad a → CovariantSobolev.SmoothTensor ad n →
      CovariantSobolev.SmoothTensor ad j → par n A → par j B →
      (∀ q, ‖n q 0‖ = 1 ∧ ‖j q 0‖ = 1) →
      ASDClosedGraph.CurvatureRepresents E A.val.val F →
      ASDClosedGraph.CurvatureRepresents E B.val.val Z →
    (∃ C : ℝ, 0 ≤ C ∧ ∀ (q : P) (i : Fin 4),
      ‖a q ![CovariantSobolev.metricFrame g q i]‖ ≤ C * S.weight q) →
    ∀ c₀ : Completion.Ambient disk → ℝ, Continuous c₀ →
    (∀ s, c₀ (Completion.surfaceMap disk s) = 1) →
    (∀ q : P, c₀ q.val = ⟪n q 0, j q 0⟫_ℝ) →
    let c := fun q : P => ⟪n q 0, j q 0⟫_ℝ
    ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ c ∧
    (∀ e : Bool, ∃ R δ C : ℝ, 1 < R ∧ 0 < δ ∧ 0 ≤ C ∧
      ∀ p : EndBase K e × ↥Completion.PositiveTime, R ≤ p.2.val →
        ∀ i, ‖mvfderiv (𝓡 4) c (actualEndMap W e p)
          (actualEndMetricFrame S e (p.1.val, p.2)
            (actual_boundary_cylinder_is_off_surface W e p) 1 i)‖ ≤
              C * Real.exp (-δ * p.2.val)) ∧
    (∃ T : ℝ, 1 ≤ T ∧ ∀ p, T ≤ actualCompletedHeight disk p → 1 / 2 < c₀ p) ∧
    IsCompact {q : P | c q ≤ 0} := by
  intro K disk ν omega S hν hG hcut hW W P E g ad Tan Two par
    A B n j F Z a hAB ha hn hj hAn hBj hunit hF hZ hrow c₀ hc₀ haxis hval c
  let _ := W.ambientCharts
  let _ := W.ambientManifold
  let _ := S.adjoint.fiberBundle
  let _ := S.adjoint.vectorBundle
  let _ := S.adjoint.smoothBundle
  let _ : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q
  let _ : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q
  let _ : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q
  let _ : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q
  let _ : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q
  let _ : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace S.bundle q
  let _ : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  let _ : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  let _ : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  obtain ⟨_, _, _, _, _, _, _, hc, _⟩ :=
    @the_angle_between_the_actual_parallel_directions_has_its_own_physical_differential
      K disk ν omega S A B n j F Z a hAB ha hn hj hAn hBj hunit hF hZ
  obtain ⟨h, hh, _, hinv, hbound⟩ := regularized_inverse
  obtain ⟨_, _, _, hdc, _⟩ :=
    @the_one_actual_angular_form_supplies_every_weighted_scalar_test_on_the_two_axes
      K disk ν omega S A B n j F Z a hAB ha hn hj hAn hBj hunit hF hZ h hh hinv hbound
  have hν' : 0 < (ν : ℝ) := by exact_mod_cast hν
  obtain ⟨C, hC, haC⟩ := hrow
  have hframe (q : P) (i : Fin 4) :
      ‖mvfderiv (𝓡 4) c q (CovariantSobolev.metricFrame g q i)‖ ≤
        2 * (C * S.weight q) := by
    rw [Real.norm_eq_abs]
    exact (hdc q _).trans (mul_le_mul_of_nonneg_left (haC q i) (by norm_num))
  have hdecay : ∀ e : Bool, ∃ R δ C : ℝ, 1 < R ∧ 0 < δ ∧ 0 ≤ C ∧
      ∀ p : EndBase K e × ↥Completion.PositiveTime, R ≤ p.2.val →
        ∀ i, ‖mvfderiv (𝓡 4) c (actualEndMap W e p)
          (actualEndMetricFrame S e (p.1.val, p.2)
            (actual_boundary_cylinder_is_off_surface W e p) 1 i)‖ ≤
              C * Real.exp (-δ * p.2.val) := by
    intro e
    refine ⟨2, S.delta e, 8 * C, by norm_num, hW.1.2.2.1 e trivial,
      mul_nonneg (by norm_num) hC, ?_⟩
    intro p hp i
    have ht : 1 < p.2.val := lt_of_lt_of_le (by norm_num : (1 : ℝ) < 2) hp
    let q := actualEndMap W e p
    have hoff := actual_boundary_cylinder_is_off_surface W e p
    let v := actualEndMetricFrame S e (p.1.val, p.2) hoff 1 i
    have hv : g.tensor q v v = 1 := by
      exact (same_original_full_end_frame_is_orthonormal S hG hν' e
          (p.1.val, p.2) ht hoff 1 i i).trans (by simp)
    have hw : S.weight q = Real.exp (-S.delta e * p.2.val) := by
      exact (hW.1.2.2.2 e (p.1.val, p.2) ht hoff).trans (by simp)
    calc
      ‖mvfderiv (𝓡 4) c q v‖ ≤ 4 * (2 * (C * S.weight q)) :=
        unit_direction_bound g q (mvfderiv (𝓡 4) c q) _ (hframe q) v hv
      _ = 8 * C * Real.exp (-S.delta e * p.2.val) := by
        rw [hw]
        ring
  refine ⟨hc, hdecay, ?_⟩
  have heq : (fun q : P => c₀ q.val) = c := funext hval
  have hcutoff :=
    @the_two_physical_differential_bounds_give_the_actual_angle_cutoff
      K disk ν omega S hν' hG hcut c₀ hc₀ haxis
  change ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ (fun q : P => c₀ q.val) → _ at hcutoff
  rw [heq] at hcutoff
  exact hcutoff hc hdecay

private theorem checkedExpected :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega), 0 < ν → S.GeometryConditions →
    (∀ e : Bool, ∃ c : NativeEndCylinder K e ≃ₜ ↥(nativeEndRegion S.completion e),
      ActualUncutEndRead S e c ∧
      ∃ θ : NativeP S → ℝ × EndBase K e,
        ∀ x, θ (c x).val = endTimeProduct K e x) →
    S.EndWeightConditions (fun _ => True) →
    let W := S.completion
    let P := ASDGeometry.Complement W
    letI := W.ambientCharts
    letI := W.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    letI : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q
    letI : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q
    letI : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q
    letI : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q
    letI : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
      fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q
    letI : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
      fun q => ASDAdjoint.fiberCompleteSpace S.bundle q
    letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
      fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
    letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
      fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
    letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
      fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
    let E := S.bundle
    let g := S.metricData.metric
    let ad := ASDAdjoint.AdjointModel
    let Tan := TangentSpace (𝓡 4) (M := P)
    let Two := ASDClosedGraph.TwoForm E
    let par := fun (r : ASDAdjoint.CovariantTensor E 0)
        (B : ASDConfiguration.SmoothSU2Connection E) =>
      let R := fun (s : ASDAdjoint.OriginalSection E) (p : P) =>
        ASDAdjoint.AdjointFiber.toEnd _ (r p 0) (s p)
      ∀ s : ASDAdjoint.OriginalSection E, ASDAdjoint.SmoothOriginalSection E s →
        ASDAdjoint.SmoothOriginalSection E (R s) ∧
        ∀ (q : P) (d : Tan q),
          B.val.val (R s) q d =
            ASDAdjoint.AdjointFiber.toEnd _ (r q 0) (B.val.val s q d)
    ∀ (A B : ASDConfiguration.SmoothSU2Connection E)
      (n j : ASDAdjoint.CovariantTensor E 0) (F Z : Two) (a : ASDAdjoint.CovariantTensor E 1),
      A.val.val = ASDAdjoint.addToConnection E B.val.val a →
      CovariantSobolev.SmoothTensor ad a → CovariantSobolev.SmoothTensor ad n →
      CovariantSobolev.SmoothTensor ad j → par n A → par j B →
      (∀ q, ‖n q 0‖ = 1 ∧ ‖j q 0‖ = 1) →
      ASDClosedGraph.CurvatureRepresents E A.val.val F →
      ASDClosedGraph.CurvatureRepresents E B.val.val Z →
    (∃ C : ℝ, 0 ≤ C ∧ ∀ (q : P) (i : Fin 4),
      ‖a q ![CovariantSobolev.metricFrame g q i]‖ ≤ C * S.weight q) →
    ∀ c₀ : Completion.Ambient disk → ℝ, Continuous c₀ →
    (∀ s, c₀ (Completion.surfaceMap disk s) = 1) →
    (∀ q : P, c₀ q.val = ⟪n q 0, j q 0⟫_ℝ) →
    let c := fun q : P => ⟪n q 0, j q 0⟫_ℝ
    ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ c ∧
    (∀ e : Bool, ∃ R δ C : ℝ, 1 < R ∧ 0 < δ ∧ 0 ≤ C ∧
      ∀ p : EndBase K e × ↥Completion.PositiveTime, R ≤ p.2.val →
        ∀ i, ‖mvfderiv (𝓡 4) c (actualEndMap W e p)
          (actualEndMetricFrame S e (p.1.val, p.2)
            (actual_boundary_cylinder_is_off_surface W e p) 1 i)‖ ≤
              C * Real.exp (-δ * p.2.val)) ∧
    (∃ T : ℝ, 1 ≤ T ∧ ∀ p, T ≤ actualCompletedHeight disk p → 1 / 2 < c₀ p) ∧
    IsCompact {q : P | c q ≤ 0} := the_actual_weight_controls_the_same_angle_in_both_physical_end_frames.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTheActualWeightControlsTheSameAngleInBothPhysicalEndFrames
