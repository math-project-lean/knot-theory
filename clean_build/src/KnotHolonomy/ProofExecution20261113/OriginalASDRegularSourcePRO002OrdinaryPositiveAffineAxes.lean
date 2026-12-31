import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherHodgeLocalFrame
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002OrdinaryAffineTangentReturn

noncomputable section
open Set Function Filter Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherHodgeFrame
open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002OrdinaryAffineTangentReturn
open scoped Topology ContDiff Manifold BigOperators
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 150000
set_option linter.style.haveILetI false

namespace KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002OrdinaryPositiveAffineAxes

/-- The single first-axis reflection; the other three directions are fixed. -/
def firstAxisReflection : Model 4 ≃ₗᵢ[ℝ] Model 4 :=
  LinearIsometryEquiv.piLpCongrRight 2 (fun i : Fin 4 =>
    if i = 0 then (LinearIsometryEquiv.neg ℝ : ℝ ≃ₗᵢ[ℝ] ℝ)
    else LinearIsometryEquiv.refl ℝ ℝ)

theorem firstAxisReflection_axis (i : Fin 4) :
    firstAxisReflection (EuclideanSpace.single i (1 : ℝ)) =
      if i = 0 then -EuclideanSpace.single i (1 : ℝ)
      else EuclideanSpace.single i (1 : ℝ) := by
  change LinearIsometryEquiv.piLpCongrRight 2
    (fun j : Fin 4 => if j = 0 then (LinearIsometryEquiv.neg ℝ : ℝ ≃ₗᵢ[ℝ] ℝ)
      else LinearIsometryEquiv.refl ℝ ℝ) (PiLp.single 2 i (1 : ℝ) : Model 4) = _
  rw [LinearIsometryEquiv.piLpCongrRight_single]
  by_cases hi : i = 0
  · simp only [hi, ite_true, LinearIsometryEquiv.coe_neg]
    ext j
    by_cases hj : j = 0 <;> simp [hj]
  · simp only [ite_eq_right hi]
    rfl

/-- One actual axis reflection reverses the original orientation evaluation.
It does not replace the native orientation or the Hodge self-dual subspace. -/
theorem original_orientation_evaluation_reverses_on_the_first_axis
    {K : Representative} {disk : ImmersedDisk K}
    (G : Completion.Geometry disk) (q : ASDGeometry.Complement G) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    ∀ e : Model 4 ≃L[ℝ] TangentSpace (𝓡 4) q,
      ASDGeometry.orientationForm G q
        (fun i => e (firstAxisReflection (EuclideanSpace.single i 1))) =
      -ASDGeometry.orientationForm G q (fun i => e (EuclideanSpace.single i 1)) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro e
  let v := fun i : Fin 4 => e (EuclideanSpace.single i (1 : ℝ))
  have hvec : (fun i : Fin 4 => e (firstAxisReflection (EuclideanSpace.single i 1))) =
      Function.update v 0 ((-1 : ℝ) • v 0) := by
    funext i
    rw [firstAxisReflection_axis]
    by_cases hi : i = 0
    · subst i
      simp [v]
    · simp [hi, v]
  rw [hvec, ContinuousAlternatingMap.map_update_smul, Function.update_eq_self,
    neg_one_smul]

/-- At every original physical point there are positively oriented metric
orthonormal axes. A fixed one-axis reflection is used only when required. -/
theorem same_actual_tangent_has_positive_orthonormal_axes
    {K : Representative} {disk : ImmersedDisk K}
    (G : Completion.Geometry disk) (g : ASDGeometry.Metric G)
    (a : ASDGeometry.Complement G) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    ∃ e : Model 4 ≃L[ℝ] TangentSpace (𝓡 4) a,
      (∀ i j : Fin 4, g.tensor a (e (EuclideanSpace.single i 1))
        (e (EuclideanSpace.single j 1)) = if i = j then 1 else 0) ∧
      0 < ASDGeometry.orientationForm G a (fun i => e (EuclideanSpace.single i 1)) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  let e := anchoredFrameEquiv g a a (mem_extChartAt_source a)
  have he (i j : Fin 4) : g.tensor a (e (EuclideanSpace.single i 1))
      (e (EuclideanSpace.single j 1)) = if i = j then 1 else 0 := by
    simpa only [e, anchoredFrameEquiv_axis] using
      LocalMetricFrame.frameField_pair g a a (mem_extChartAt_source a) i j
  have hn := same_physical_orientation_nonzero_in_any_axes G a e
  by_cases hp : 0 < ASDGeometry.orientationForm G a (fun i => e (EuclideanSpace.single i 1))
  · exact ⟨e,he,hp⟩
  · let e' := firstAxisReflection.toContinuousLinearEquiv.trans e
    refine ⟨e', ?_, ?_⟩
    · intro i j
      change g.tensor a (e (firstAxisReflection (EuclideanSpace.single i 1)))
        (e (firstAxisReflection (EuclideanSpace.single j 1))) = _
      rw [firstAxisReflection_axis,firstAxisReflection_axis]
      by_cases hi : i = 0 <;> by_cases hj : j = 0
      · subst i
        subst j
        simp [he]
      · subst i
        simp [hj, Ne.symm hj, he]
      · subst j
        simp [hi, he]
      · simp [hi, hj, he]
    · change 0 < ASDGeometry.orientationForm G a
        (fun i => e (firstAxisReflection (EuclideanSpace.single i 1)))
      rw [original_orientation_evaluation_reverses_on_the_first_axis]
      exact neg_pos.mpr (lt_of_le_of_ne (le_of_not_gt hp) hn)

/-- Every chosen actual positive orthonormal tangent basis is realized at the
center of the same inverse affine chart, with the exact native derivative. -/
theorem same_actual_axes_are_realized_by_the_original_affine_chart
    {K : Representative} {disk : ImmersedDisk K}
    (G : Completion.Geometry disk) (a : ASDGeometry.Complement G) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    ∀ e : Model 4 ≃L[ℝ] TangentSpace (𝓡 4) a,
      ∃ L : Model 4 ≃L[ℝ] Model 4,
      let c := extChartAt (𝓡 4) a
      let qMap := fun x : Model 4 => c.symm (c a + L x)
      qMap 0 = a ∧
        ∀ v : Model 4, mfderiv (𝓡 4) (𝓡 4) qMap 0 v = e v := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro e
  let c := extChartAt (𝓡 4) a
  let t := trivializationAt (Model 4) (TangentSpace (𝓡 4)) a
  have ha : a ∈ t.baseSet :=
    mem_baseSet_trivializationAt (Model 4) (TangentSpace (𝓡 4)) a
  let L : Model 4 ≃L[ℝ] Model 4 := e.trans (t.continuousLinearEquivAt ℝ a ha)
  let qMap := fun x : Model 4 => c.symm (c a + L x)
  have hq : qMap 0 = a := by
    simp only [qMap,map_zero,add_zero]
    exact c.left_inv (mem_extChartAt_source a)
  refine ⟨L,hq,?_⟩
  intro v
  have ht : c a + L 0 ∈ c.target := by
    simpa only [map_zero,add_zero] using c.map_source (mem_extChartAt_source a)
  have hread := actual_affine_chart_tangent_has_its_same_anchored_read a L 0 ht v
  change t.continuousLinearMapAt ℝ (qMap 0)
    (mfderiv (𝓡 4) (𝓡 4) qMap 0 v) = L v at hread
  have heq : L v = t.continuousLinearMapAt ℝ a (e v) := by
    exact congrFun (t.coe_continuousLinearEquivAt_eq (R := ℝ) ha) (e v)
  rw [heq,hq] at hread
  have hback := congrArg (t.symmL ℝ a) hread
  rw [t.symmL_continuousLinearMapAt (R := ℝ) ha,
    t.symmL_continuousLinearMapAt (R := ℝ) ha] at hback
  exact hback

end KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002OrdinaryPositiveAffineAxes
