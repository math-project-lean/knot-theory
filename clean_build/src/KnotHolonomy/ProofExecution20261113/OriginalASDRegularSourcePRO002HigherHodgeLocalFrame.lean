import KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalHodgePreservesItsNativeSmoothTwoForms
import KnotHolonomy.ProofExecution20261113.LocalMetricFrame
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherHodgeAlgebra
import KnotHolonomy.ProofExecution20261113.OriginalASDActualMetricTraceCommutesWithHigherCovariantJets

noncomputable section
open Set Filter Function Manifold
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open scoped Topology ContDiff Manifold BigOperators Matrix
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

namespace KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherHodgeFrame

open OriginalASDRegularSourcePRO002HigherHodgeAlgebra
open private hodge_in_physical_axes physical_volume_coefficient_in_actual_axes
  native_ambient_inclusion_orientation_ne_zero axis from
  KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalHodgePreservesItsNativeSmoothTwoForms
open private coefficient_at_one alternating_pair_expansion pairSign from
  KnotHolonomy.ProofExecution20261113.FourCoordinatePhysicalHodgeCoefficients
open private wedgeCoeff unitVec from
  KnotHolonomy.ProofExecution20261113.OriginalASDFrozenConnectionHasTheSameCompactNativeGraphDifference

/-- The original anchored metric frame is a basis of the same tangent fiber. -/
def anchoredFrameLinearEquiv
    {M : Type*} [TopologicalSpace M] [ChartedSpace (Model 4) M]
    [IsManifold (𝓡 4) ∞ M]
    (g : SmoothMetric (n := 4) M) (a q : M)
    (hq : q ∈ (extChartAt (𝓡 4) a).source) :
    Model 4 ≃ₗ[ℝ] TangentSpace (𝓡 4) q where
  toFun x := ∑ i : Fin 4, x i • LocalMetricFrame.frameField g a i q
  invFun v := WithLp.toLp 2 (fun i =>
    g.tensor q v (LocalMetricFrame.frameField g a i q))
  left_inv := by
    intro x
    ext j
    change g.tensor q (∑ i : Fin 4, x i • LocalMetricFrame.frameField g a i q)
      (LocalMetricFrame.frameField g a j q) = x j
    simp only [map_sum, map_smul, ContinuousLinearMap.sum_apply,
      ContinuousLinearMap.smul_apply, smul_eq_mul]
    simp [LocalMetricFrame.frameField_pair g a q hq, mul_ite]
  right_inv := by
    intro v
    exact (LocalMetricFrame.frameField_expansion g a q hq v).symm
  map_add' := by
    intro x y
    change (∑ i : Fin 4, (x i + y i) • LocalMetricFrame.frameField g a i q) = _
    simp only [add_smul, Finset.sum_add_distrib]
  map_smul' := by
    intro s x
    change (∑ i : Fin 4, (s * x i) • LocalMetricFrame.frameField g a i q) = _
    simp only [mul_smul, Finset.smul_sum, RingHom.id_apply]

def anchoredFrameEquiv
    {M : Type*} [TopologicalSpace M] [ChartedSpace (Model 4) M]
    [IsManifold (𝓡 4) ∞ M]
    (g : SmoothMetric (n := 4) M) (a q : M)
    (hq : q ∈ (extChartAt (𝓡 4) a).source) :
    Model 4 ≃L[ℝ] TangentSpace (𝓡 4) q :=
  (anchoredFrameLinearEquiv g a q hq).toContinuousLinearEquiv

theorem anchoredFrameEquiv_axis
    {M : Type*} [TopologicalSpace M] [ChartedSpace (Model 4) M]
    [IsManifold (𝓡 4) ∞ M]
    (g : SmoothMetric (n := 4) M) (a q : M)
    (hq : q ∈ (extChartAt (𝓡 4) a).source) (i : Fin 4) :
    anchoredFrameEquiv g a q hq (EuclideanSpace.single i 1) =
      LocalMetricFrame.frameField g a i q := by
  change (∑ j : Fin 4, (EuclideanSpace.single i (1 : ℝ)) j •
    LocalMetricFrame.frameField g a j q) = _
  simp [EuclideanSpace.single_apply]

/-- The actual physical Hodge coefficient has its original orientation sign
in any orthonormal frame, including a fixed smooth anchored frame. -/
theorem same_physical_hodge_in_any_orthonormal_axes
    {K : Representative} {disk : ImmersedDisk K}
    (G : Completion.Geometry disk) (g : ASDGeometry.Metric G)
    (q : ASDGeometry.Complement G) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    ∀ {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
      (e : Model 4 ≃L[ℝ] TangentSpace (𝓡 4) q)
      (T : TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] F),
      (∀ i j : Fin 4, g.tensor q (e (EuclideanSpace.single i 1))
          (e (EuclideanSpace.single j 1)) = if i = j then 1 else 0) →
      ∀ l : Fin 6,
      ASDGeometry.hodgeAt G g q T
          ![e (EuclideanSpace.single (ASDGeometry.pairFirst l) 1),
            e (EuclideanSpace.single (ASDGeometry.pairSecond l) 1)] =
        (if 0 < ASDGeometry.orientationForm G q
          (fun i => e (EuclideanSpace.single i 1)) then (1 : ℝ) else -1) •
        T ![e (EuclideanSpace.single
            (ASDGeometry.pairFirst (ASDGeometry.complementaryPair l)) 1),
          e (EuclideanSpace.single
            (ASDGeometry.pairSecond (ASDGeometry.complementaryPair l)) 1)] := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro F _ _ e T hON l
  let v := fun i : Fin 4 => e (axis i)
  let A : Matrix (Fin 4) (Fin 4) ℝ := fun i j => g.tensor q (v i) (v j)
  have hA : A = 1 := by
    ext i j
    exact hON i j
  have hpos : A.PosDef := by rw [hA]; exact Matrix.PosDef.one
  have hv := physical_volume_coefficient_in_actual_axes G g q e hpos
    (native_ambient_inclusion_orientation_ne_zero G q)
  have hh := hodge_in_physical_axes G g q e T hpos _ hv l
  change _ = _ • ∑ k : Fin 6,
    FourCoordinatePhysicalHodgeCoefficients.physicalHodgeCoefficient A l k •
      T ![v (ASDGeometry.pairFirst k), v (ASDGeometry.pairSecond k)] at hh
  rw [hA] at hh
  simpa only [coefficient_at_one, ite_smul, one_smul, zero_smul,
    Finset.sum_ite_eq', Finset.mem_univ, if_true, v, axis] using hh

theorem same_physical_hodge_on_anchored_frame
    {K : Representative} {disk : ImmersedDisk K}
    (G : Completion.Geometry disk) (g : ASDGeometry.Metric G)
    (a q : ASDGeometry.Complement G) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    ∀ (hq : q ∈ (extChartAt (𝓡 4) a).source)
      {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
      (T : TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] F) (l : Fin 6),
    let e := fun i => LocalMetricFrame.frameField g a i q
    ASDGeometry.hodgeAt G g q T
        ![e (ASDGeometry.pairFirst l), e (ASDGeometry.pairSecond l)] =
      (if 0 < ASDGeometry.orientationForm G q e then (1 : ℝ) else -1) •
        T ![e (ASDGeometry.pairFirst (ASDGeometry.complementaryPair l)),
          e (ASDGeometry.pairSecond (ASDGeometry.complementaryPair l))] := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro hq F _ _ T l e
  have hON (i j : Fin 4) :
      g.tensor q (anchoredFrameEquiv g a q hq (EuclideanSpace.single i 1))
        (anchoredFrameEquiv g a q hq (EuclideanSpace.single j 1)) =
          if i = j then 1 else 0 := by
    simpa only [anchoredFrameEquiv_axis] using LocalMetricFrame.frameField_pair g a q hq i j
  simpa only [anchoredFrameEquiv_axis] using
    same_physical_hodge_in_any_orthonormal_axes G g q (anchoredFrameEquiv g a q hq) T hON l


open private evaluated_top_form_basis_det actual_orientation_evaluation_smoothAt from
  KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalHodgePreservesItsNativeSmoothTwoForms

/-- The actual ambient orientation cannot vanish on any basis of the same
physical tangent fiber. This does not assume a measurable preferred frame. -/
theorem same_physical_orientation_nonzero_in_any_axes
    {K : Representative} {disk : ImmersedDisk K}
    (G : Completion.Geometry disk) (q : ASDGeometry.Complement G) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    ∀ e : Model 4 ≃L[ℝ] TangentSpace (𝓡 4) q,
      ASDGeometry.orientationForm G q
        (fun i => e (EuclideanSpace.single i 1)) ≠ 0 := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro e hz
  let b := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.map e.toLinearEquiv
  have hb : (b : Fin 4 → TangentSpace (𝓡 4) q) =
      fun i => e (EuclideanSpace.single i 1) := by
    funext i
    simp [b]
  have h := evaluated_top_form_basis_det b (ASDGeometry.orientationForm G q)
    (ASDGeometry.tangentFrame G q)
  rw [hb, hz, zero_mul] at h
  exact native_ambient_inclusion_orientation_ne_zero G q h

/-- With the chart anchor fixed, the sign of the original physical orientation
is locally constant. Only the actual smooth ambient inclusion and frame are
differentiated; the pointwise chart selector is never differentiated. -/
theorem same_anchored_orientation_sign_locally_constant
    {K : Representative} {disk : ImmersedDisk K}
    (G : Completion.Geometry disk) (g : ASDGeometry.Metric G)
    (a q : ASDGeometry.Complement G) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    ∀ hq : q ∈ (extChartAt (𝓡 4) a).source,
    let ρ := fun x => ASDGeometry.orientationForm G x
      (fun i => LocalMetricFrame.frameField g a i x)
    (fun x => if 0 < ρ x then (1 : ℝ) else -1) =ᶠ[𝓝 q]
      fun _ => if 0 < ρ q then (1 : ℝ) else -1 := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro hq ρ
  let P := ASDGeometry.Complement G
  let A := Completion.Ambient disk
  let incl : P → A := Subtype.val
  let e := LocalMetricFrame.frameField g a
  have hi : ContMDiff (𝓡 4) (𝓡 4) ∞ incl := contMDiff_subtype_val
  have he (i : Fin 4) : ContMDiffAt (𝓡 4) (𝓡 4).tangent ∞
      (fun x => (⟨x, e i x⟩ : TangentBundle (𝓡 4) P)) q :=
    (LocalMetricFrame.frameField_contMDiffOn g a i).contMDiffAt
      ((isOpen_extChartAt_source a).mem_nhds hq)
  have hu (i : Fin 4) : ContMDiffAt (𝓡 4) (𝓡 4).tangent ∞
      (fun x => (⟨incl x, mfderiv (𝓡 4) (𝓡 4) incl x (e i x)⟩ :
        TangentBundle (𝓡 4) A)) q := by
    exact ((hi.contMDiff_tangentMap (m := ∞) (by simp)).contMDiffAt).comp q (he i)
  have hρ := actual_orientation_evaluation_smoothAt G.ambientOrientation incl q
    (fun x i => mfderiv (𝓡 4) (𝓡 4) incl x (e i x)) hi.contMDiffAt hu
  change ContMDiffAt (𝓡 4) 𝓘(ℝ, ℝ) ∞ ρ q at hρ
  have hne : ρ q ≠ 0 := by
    simpa only [anchoredFrameEquiv_axis] using
      same_physical_orientation_nonzero_in_any_axes G q (anchoredFrameEquiv g a q hq)
  by_cases hp : 0 < ρ q
  · filter_upwards [hρ.continuousAt.eventually (Ioi_mem_nhds hp)] with x hx
    simp only [if_pos hx, if_pos hp]
  · have hn : ρ q < 0 := lt_of_le_of_ne (le_of_not_gt hp) hne
    filter_upwards [hρ.continuousAt.eventually (Iio_mem_nhds hn)] with x hx
    simp only [if_neg (not_lt.mpr hx.le), if_neg hp]

private theorem same_pair_sign_is_the_original_wedge (i j : Fin 4) (k : Fin 6) :
    pairSign i j k = wedgeCoeff (unitVec i) (unitVec j) k := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    norm_num [pairSign, wedgeCoeff, unitVec, ASDGeometry.pairFirst, ASDGeometry.pairSecond]

theorem same_physical_hodge_on_anchored_frame_all_slots
    {K : Representative} {disk : ImmersedDisk K}
    (G : Completion.Geometry disk) (g : ASDGeometry.Metric G)
    (a q : ASDGeometry.Complement G) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    ∀ (hq : q ∈ (extChartAt (𝓡 4) a).source)
      {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
      (T : TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] F) (i j : Fin 4),
    let e := fun k => LocalMetricFrame.frameField g a k q
    ASDGeometry.hodgeAt G g q T ![e i, e j] =
      (if 0 < ASDGeometry.orientationForm G q e then (1 : ℝ) else -1) •
        hodgeRow (fun k l => T ![e k, e l]) i j := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro hq F _ _ T i j e
  rw [alternating_pair_expansion (ASDGeometry.hodgeAt G g q T) e i j]
  have hpair (k : Fin 6) :
      ASDGeometry.hodgeAt G g q T ![e (ASDGeometry.pairFirst k), e (ASDGeometry.pairSecond k)] =
        (if 0 < ASDGeometry.orientationForm G q e then (1 : ℝ) else -1) •
          T ![e (ASDGeometry.pairFirst (ASDGeometry.complementaryPair k)),
            e (ASDGeometry.pairSecond (ASDGeometry.complementaryPair k))] := by
    simpa only using same_physical_hodge_on_anchored_frame G g a q hq T k
  simp_rw [hpair]
  simp only [hodgeRow, Finset.smul_sum, same_pair_sign_is_the_original_wedge]
  apply Finset.sum_congr rfl
  intro k _
  exact smul_comm _ _ _


end KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherHodgeFrame

noncomputable section
open Set Filter Function Manifold
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open scoped Topology ContDiff Manifold BigOperators
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

namespace KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherFirstTensorFrame

universe u
variable {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
variable (S : ASDSetup.Raw.{u} disk ν omega)

/-- The unchanged original arbitrary-rank first covariant tensor, evaluated
in a fixed actual smooth frame, has exactly the original adjoint derivative
and one Levi-Civita correction in every covariant slot. -/
theorem same_original_first_tensor_in_anchored_frame :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    ∀ (p : ℕ) (T : ASDAdjoint.CovariantTensor S.bundle p)
      (hT : CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T)
      (a q : ASDGeometry.Complement S.completion)
      (hq : q ∈ (extChartAt (𝓡 4) a).source)
      (i : Fin 4) (β : Fin p → Fin 4),
    let g := S.metricData.metric
    let e := LocalMetricFrame.frameField g a
    AdjointFirstCovariantTensor.firstTensor S.bundle S.adjoint g S.nativeAdjoint.val T hT q
        (fun k => e ((Fin.cons i β : Fin (p + 1) → Fin 4) k) q) =
      S.nativeAdjoint.val (fun x => T x (fun j => e (β j) x)) q (e i q) -
        ∑ j : Fin p, ∑ l : Fin 4,
          LocalMetricFrame.correctionCoefficient g a i (β j) l q •
            T q (Function.update (fun k => e (β k) q) j (e l q)) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  intro p T hT a q hq i β g e
  classical
  let X : Fin (p + 1) → CovariantSobolev.VectorField := fun k => e ((Fin.cons i β : Fin (p + 1) → Fin 4) k)
  have hDiff (k : Fin 4) : MDifferentiableAt (𝓡 4) (𝓡 4).tangent
      (fun x => (⟨x, e k x⟩ : TangentBundle (𝓡 4) (ASDGeometry.Complement S.completion))) q :=
    ((LocalMetricFrame.frameField_contMDiffOn g a k).contMDiffAt
      ((isOpen_extChartAt_source a).mem_nhds hq)).mdifferentiableAt (by simp)
  have hc := AdjointFirstCovariantTensor.covariantStep_eq_firstTensor
    S.bundle S.adjoint g S.nativeAdjoint.val T hT q X (fun k => hDiff ((Fin.cons i β : Fin (p + 1) → Fin 4) k))
  have hupdate (j : Fin p) :
      (fun k => (Function.update (fun k => e (β k)) j
        (CovariantSobolev.leviCivitaFormula g (e (β j)) (e i))) k q) =
      Function.update (fun k => e (β k) q) j
        (CovariantSobolev.leviCivitaFormula g (e (β j)) (e i) q) := by
    funext k
    by_cases hk : k = j
    · subst k
      simp
    · simp [Function.update_of_ne hk]
  have hraw :
      AdjointFirstCovariantTensor.firstTensor S.bundle S.adjoint g S.nativeAdjoint.val T hT q
          (fun k => e ((Fin.cons i β : Fin (p + 1) → Fin 4) k) q) =
        S.nativeAdjoint.val (fun x => T x (fun j => e (β j) x)) q (e i q) -
          ∑ j : Fin p, T q (Function.update (fun k => e (β k) q) j
            (CovariantSobolev.leviCivitaFormula g (e (β j)) (e i) q)) := by
    simpa only [CovariantSobolev.covariantStep, X, Fin.cons_zero, Fin.cons_succ, hupdate] using hc.symm
  rw [hraw]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  have heq : CovariantSobolev.leviCivitaFormula g (e (β j)) (e i) q =
      ∑ l : Fin 4, LocalMetricFrame.correctionCoefficient g a i (β j) l q • e l q := by
    simpa only [LocalMetricFrame.correctionCoefficient_full_value] using
      LocalMetricFrame.frameField_expansion g a q hq
        (CovariantSobolev.leviCivitaFormula g (e (β j)) (e i) q)
  rw [heq]
  change (T q).toMultilinearMap
    (Function.update (fun k => e (β k) q) j
      (∑ l : Fin 4, LocalMetricFrame.correctionCoefficient g a i (β j) l q • e l q)) = _
  rw [MultilinearMap.map_update_sum]
  simpa only [MultilinearMap.map_update_smul, ContinuousMultilinearMap.coe_coe]

end KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherFirstTensorFrame
