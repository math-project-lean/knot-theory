import KnotHolonomy.ProofExecution20261113.OriginalAllUnweightedConfigurationsHaveCommonContinuousOrdinaryReadingsWithOneUniformDifferenceEstimate

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Set Filter Function MeasureTheory Manifold Bundle
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.SharedGeometry hiding E4
open KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SingularAnalysis
open scoped _root_.Topology ContDiff Manifold BigOperators Bundle ENNReal NNReal InnerProductSpace
open KnotHolonomy.ProofExecution20261113
open OriginalUnitBallDilationPreservesItsActualFormFiberNorms (V E4)
set_option maxRecDepth 48000
set_option maxHeartbeats 30000000
set_option synthInstance.maxHeartbeats 1200000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open OriginalAllUnweightedConfigurationsHaveCommonContinuousOrdinaryReadingsWithOneUniformDifferenceEstimate
set_option maxHeartbeats 44000000

namespace KnotHolonomy.ProofExecution20261113.OriginalTheOrdinaryCoordinatesOfEveryPhysicalOneFormAreUniformlyControlledAroundTheActualCenter

universe u

/-- The affine window is open in the physical coordinates. Its inverse
takes values in the closed quarter on which the common readings live. -/
private theorem physical_window
    (c : E4) (R : ℝ) (hR : 0 < R)
    (L : E4 ≃L[ℝ] E4) (hL : ∀ z, L z = R • z) :
    let θ := fun z : E4 => c + L z
    let ψ := fun w : E4 => L.symm (w - c)
    let A := Metric.ball (0 : E4) (1/4)
    let Q := Metric.closedBall (0 : E4) (1/4)
    let W := Metric.ball (0 : E4) (1/2)
    let D := θ '' A
    MapsTo θ W (Metric.ball c R) ∧
      IsOpen D ∧ c ∈ D ∧ D ⊆ Metric.ball c R ∧
      Continuous ψ ∧ LeftInverse ψ θ ∧ MapsTo ψ D Q ∧
      Differentiable ℝ θ := by
  intro θ ψ A Q W D
  have hW : MapsTo θ W (Metric.ball c R) := by
    intro z hz
    have hz' : ‖z‖ < (1 : ℝ)/2 := by
      simpa only [W, Metric.mem_ball, dist_zero_right] using hz
    have hz₁ : ‖z‖ < 1 := hz'.trans (by norm_num)
    have hdist : dist (θ z) c = R * ‖z‖ := by
      change dist (c + L z) c = _
      rw [dist_eq_norm, add_sub_cancel_left, hL, norm_smul,
        Real.norm_eq_abs, abs_of_pos hR]
    exact Metric.mem_ball.mpr
      (hdist.trans_lt (mul_lt_of_lt_one_right hR hz₁))
  have hopen : IsOpen D := by
    let e : E4 ≃ₜ E4 := L.toHomeomorph.trans (Homeomorph.addLeft c)
    exact e.isOpenMap A Metric.isOpen_ball
  have hcenter : c ∈ D := by
    refine ⟨0, Metric.mem_ball_self (by norm_num : (0 : ℝ) < 1/4), ?_⟩
    change c + L 0 = c
    rw [map_zero, add_zero]
  have hAW : A ⊆ W :=
    Metric.ball_subset_ball (by norm_num : (1 : ℝ)/4 ≤ 1/2)
  have hsub : D ⊆ Metric.ball c R := by
    rintro _ ⟨z, hz, rfl⟩
    exact hW (hAW hz)
  have hc : Continuous ψ :=
    L.symm.continuous.comp (continuous_id.sub continuous_const)
  have hinv : LeftInverse ψ θ := by
    intro z
    change L.symm (c + L z - c) = z
    rw [add_sub_cancel_left, L.symm_apply_apply]
  have hmap : MapsTo ψ D Q := by
    rintro _ ⟨z, hz, rfl⟩
    rw [hinv z]
    exact Metric.ball_subset_closedBall hz
  exact ⟨hW, hopen, hcenter, hsub, hc, hinv, hmap,
    (differentiable_const c).add L.differentiable⟩

/-- The affine coefficient matrix is exactly the scalar diagonal in
the prescribed stereographic basis, so every row has one factor R. -/
private theorem diagonal_row
    (R : ℝ) (L : E4 ≃L[ℝ] E4) (hL : ∀ z, L z = R • z)
    (v : Fin 4 → V) :
    (fun j : Fin 4 =>
      ∑ i : Fin 4, (L (S4StereographicMetric.basis j)).ofLp i • v i) =
      R • v := by
  have hentry (j i : Fin 4) :
      (L (S4StereographicMetric.basis j)).ofLp i =
        R * (S4StereographicMetric.basis j).ofLp i := by
    rw [hL]
    rfl
  have hdiag (j : Fin 4) :
      (L (S4StereographicMetric.basis j)).ofLp j = R := by
    rw [hentry]
    simp [S4StereographicMetric.basis, EuclideanSpace.single]
  have hoff (j i : Fin 4) (hne : i ≠ j) :
      (L (S4StereographicMetric.basis j)).ofLp i = 0 := by
    rw [hentry]
    simp [S4StereographicMetric.basis, EuclideanSpace.single,
      hne]
  funext j
  change (∑ i : Fin 4, (L (S4StereographicMetric.basis j)).ofLp i • v i) =
    R • v j
  rw [Finset.sum_eq_single j]
  · rw [hdiag]
  · intro i _ hne
    rw [hoff j i hne, zero_smul]
  · intro h
    exact False.elim (h (Finset.mem_univ j))

/-- Only the forward image of a null set in the normalized quarter
is needed. The predicate need not be measurable. -/
private theorem forward_exception
    (θ : E4 → E4) (hd : Differentiable ℝ θ)
    (A Q : Set E4) (hAQ : A ⊆ Q) (hQ : MeasurableSet Q)
    (ho : IsOpen (θ '' A)) (p : E4 → Prop)
    (hp : ∀ᵐ z ∂(volume : Measure E4).restrict Q, p (θ z)) :
    ∀ᵐ w ∂(volume : Measure E4).restrict (θ '' A), p w := by
  let N := {z | z ∈ A ∧ ¬ p (θ z)}
  have hbad : (volume : Measure E4) {z | ¬ (z ∈ Q → p (θ z))} = 0 :=
    ae_iff.mp ((ae_restrict_iff' hQ).mp hp)
  have hN : (volume : Measure E4) N = 0 := by
    refine measure_mono_null ?_ hbad
    intro z hz
    exact fun h => hz.2 (h (hAQ hz.1))
  have hθN : (volume : Measure E4) (θ '' N) = 0 :=
    addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero
      volume hd.differentiableOn hN
  apply (ae_restrict_iff' ho.measurableSet).mpr
  apply ae_iff.mpr
  refine measure_mono_null ?_ hθN
  intro w hw
  change ¬ (w ∈ θ '' A → p w) at hw
  have hmem : w ∈ θ '' A := by
    by_contra hn
    exact hw (fun h => False.elim (hn h))
  have hfail : ¬ p w := fun h => hw (fun _ => h)
  obtain ⟨z, hz, rfl⟩ := hmem
  exact ⟨z, ⟨hz, hfail⟩, rfl⟩

/-- Undoing the single covariant factor recovers the original reading
for each physical realization. Continuity then identifies all its values
throughout the open image, including the center. -/
private theorem recover_original_reading
    (R : ℝ) (hR : 0 < R)
    (θ ψ : E4 → E4) (hd : Differentiable ℝ θ) (hi : LeftInverse ψ θ)
    (g r : E4 → Fin 4 → V)
    (he : g =ᵐ[(volume : Measure E4).restrict (Metric.closedBall 0 (1/4))]
      (fun z => R • r (θ z))) :
    let D := θ '' Metric.ball (0 : E4) (1/4)
    let f := fun w => R⁻¹ • g (ψ w)
    IsOpen D → ContinuousOn f D →
      (f =ᵐ[(volume : Measure E4).restrict D] r) ∧
      (ContinuousOn r D → EqOn f r D) := by
  intro D f ho hf
  have heq : f =ᵐ[(volume : Measure E4).restrict D] r := by
    apply forward_exception θ hd (Metric.ball 0 (1/4)) (Metric.closedBall 0 (1/4))
      Metric.ball_subset_closedBall Metric.isClosed_closedBall.measurableSet
      ho (fun w => f w = r w)
    filter_upwards [he] with z hz
    change g z = R • r (θ z) at hz
    change R⁻¹ • g (ψ (θ z)) = r (θ z)
    rw [hi z, hz, inv_smul_smul₀ hR.ne']
  have hreg : D ⊆ closure (interior D) := by
    rw [ho.interior_eq]
    exact subset_closure
  exact ⟨heq, fun hr => Measure.eqOn_of_ae_eq heq hf hr hreg⟩

/-- One inverse dilation and one constant serve the entire family.
The only dependence on the configuration space is its given distance. -/
private theorem unscale_family
    {X : Type u} [Dist X]
    (R B : ℝ) (hR : 0 < R) (hB : 0 ≤ B)
    (Q D : Set E4) (ψ : E4 → E4)
    (hc : Continuous ψ) (hm : MapsTo ψ D Q)
    (g : X → E4 → Fin 4 → V)
    (hgcont : ∀ x, ContinuousOn (g x) Q)
    (hbound : ∀ x y z, z ∈ Q → ‖g x z - g y z‖ ≤ B * dist x y) :
    let f := fun (x : X) (w : E4) => R⁻¹ • g x (ψ w)
    0 ≤ R⁻¹ * B ∧
      (∀ x, ContinuousOn (f x) D) ∧
      ∀ x y w, w ∈ D → ‖f x w - f y w‖ ≤ R⁻¹ * B * dist x y := by
  intro f
  have hpos : 0 ≤ R⁻¹ := inv_nonneg.mpr hR.le
  have hf (x : X) : ContinuousOn (f x) D := by
    have hcomp : ContinuousOn (fun w => g x (ψ w)) D :=
      (hgcont x).comp hc.continuousOn hm
    have hscale : ContinuousOn (fun _ : E4 => R⁻¹) D := continuousOn_const
    exact hscale.smul hcomp
  refine ⟨mul_nonneg hpos hB, hf, ?_⟩
  intro x y w hw
  have hwQ : ψ w ∈ Q := hm hw
  have hxy : ‖g x (ψ w) - g y (ψ w)‖ ≤ B * dist x y :=
    hbound x y (ψ w) hwQ
  calc
    ‖f x w - f y w‖ = ‖R⁻¹ • (g x (ψ w) - g y (ψ w))‖ := by
      exact (congrArg (fun v : Fin 4 → V => ‖v‖) (smul_sub R⁻¹ (g x (ψ w)) (g y (ψ w)))).symm
    _ = R⁻¹ * ‖g x (ψ w) - g y (ψ w)‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hpos]
    _ ≤ R⁻¹ * (B * dist x y) := mul_le_mul_of_nonneg_left hxy hpos
    _ = R⁻¹ * B * dist x y := (mul_assoc _ _ _).symm

theorem one_open_neighborhood_of_each_ordinary_center_controls_all_original_configuration_readings_and_their_smooth_values :
  ∀ {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion
    letI := G.ambientT2
    letI := G.ambientCharts
    letI := G.ambientManifold
    let E := S.bundle
    let J := S.adjoint
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    let P := ASDGeometry.Complement G
    letI : MeasurableSpace P := borel _
    let b₀ := ASDDomains.coefficientBasis
    let phys := fun (x : S.Configuration) H => ASDDomains.PhysicalRealization E J S.atlas
      S.metricData.metric S.measure S.reference.val.val S.nativeAdjoint 1 (S.order - 1)
      (fun _ => 1) x H
    S.GeometryConditions → ∀ (a : P) (R : ℝ),
    let χ := extChartAt (𝓡 4) a
    let T := trivializationAt V (ASDAdjoint.Fiber E) a
    let U := χ.target ∩ (χ.symm ⁻¹' T.baseSet)
    let c := χ a
    let read := fun (H : ASDAdjoint.CovariantTensor E 1) z (j : Fin 4) =>
      ∑ l, CovariantWeakSobolev.tensorCoefficient V b₀ H a ![j] l z • b₀ l
    0 < R → Metric.closedBall c R ⊆ U →
    ∃ (D : Set E4) (C : ℝ) (f : S.Configuration → E4 → Fin 4 → V),
      IsOpen D ∧ c ∈ D ∧ D ⊆ Metric.ball c R ∧ 0 ≤ C ∧
      (∀ x, ContinuousOn (f x) D) ∧
      (∀ (x : S.Configuration) (H : ASDAdjoint.CovariantTensor E 1),
        phys x H → (f x =ᵐ[(volume : Measure E4).restrict D] read H) ∧
        (ContinuousOn (read H) D → EqOn (f x) (read H) D)) ∧
      ∀ x y z, z ∈ D → ‖f x z - f y z‖ ≤ C * dist x y := by
  intro Knot disk ν omega S G E J P b₀ phys hg a R χ T U c read hR hU
  let := G.ambientT2
  let := G.ambientCharts
  let := G.ambientManifold
  let := J.fiberBundle
  let := J.vectorBundle
  let := J.smoothBundle
  let ms : MeasurableSpace P := borel _
  let L : E4 ≃L[ℝ] E4 :=
    (LinearEquiv.smulOfNeZero ℝ E4 R hR.ne').toContinuousLinearEquiv
  have hL (z : E4) : L z = R • z := rfl
  let θ := fun z : E4 => c + L z
  let ψ := fun w : E4 => L.symm (w - c)
  let A := Metric.ball (0 : E4) (1/4)
  let Q := Metric.closedBall (0 : E4) (1/4)
  let D := θ '' A
  obtain ⟨hW, ho, hcenter, hsub, hc, hi, hm, hd⟩ :=
    physical_window c R hR L hL
  obtain ⟨B, g, hB, hgcont, hge, hbound⟩ :=
    the_same_affine_quarter_reads_all_physical_one_forms_continuously_with_a_uniform_configuration_error_bound
      S hg a R hR hU L hW
  let f := fun (x : S.Configuration) (w : E4) => R⁻¹ • g x (ψ w)
  obtain ⟨hC, hf, hdiff⟩ :=
    unscale_family R B hR hB Q D ψ hc hm g hgcont hbound
  have he (x : S.Configuration) (H : ASDAdjoint.CovariantTensor E 1)
      (hx : phys x H) :
      g x =ᵐ[(volume : Measure E4).restrict Q] (fun z => R • read H (θ z)) := by
    filter_upwards [hge x H hx] with z hz
    exact hz.trans (diagonal_row R L hL (read H (θ z)))
  refine ⟨D, R⁻¹ * B, f, ho, hcenter, hsub, hC, hf, ?_, hdiff⟩
  intro x H hx
  exact recover_original_reading R hR θ ψ hd hi (g x) (read H)
    (he x H hx) ho (hf x)

end KnotHolonomy.ProofExecution20261113.OriginalTheOrdinaryCoordinatesOfEveryPhysicalOneFormAreUniformlyControlledAroundTheActualCenter
