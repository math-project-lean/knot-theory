import KnotHolonomy.ContractRevision20261020.NativeNormalCoverRegularizedNorm
import KnotHolonomy.ContractRevision20261020.NativeParameterScalarGradient

/-! The derivative of an actual full-cover scalar extension is the
physical scalar covector evaluated on the SAME original coverTangent.
The actual covering metric supplies one finite compact bound, independent
of the scalar, its tensor source, and its regularization parameter. -/
noncomputable section
open Set Function Bundle Manifold Filter
open scoped Topology ContDiff Manifold BigOperators Matrix
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace KnotHolonomy.ContractRevision20261020.NativeNormalCoverScalarGradient
open KnotHolonomy.FullContracts20261013 CovariantSobolev
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open NativeCovariantCalculus NativeOrbifoldBaseDifferential NativeRiemannianParameterGram
open NativeNormalCoverMetricGram NativeReferenceCoverEnergy

universe u
variable {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
  (E : ASDSectors.FramedSU2Bundle.{u} d G) {nu : ℕ} {omega : ℝ}
  (C : ASDAdjoint.OrbifoldChart E nu omega)

theorem actualCover_scalar_fderiv (q₀ : ASDGeometry.Complement G)
    (phi : ASDGeometry.Complement G → ℝ)
    (z : ASDAdjoint.OffAxisSource (G := G) nu C.chart) (v : Model 4) :
    letI := G.ambientCharts; letI := G.ambientManifold
    MDifferentiableAt (𝓡 4) 𝓘(ℝ,ℝ) phi (ASDAdjoint.coverPoint nu C.chart z) →
    fderiv ℝ (phi ∘ coverBaseExtension E C q₀) z.val v =
      mvfderiv (𝓡 4) phi (ASDAdjoint.coverPoint nu C.chart z)
        (ASDAdjoint.coverTangent nu C.chart z v) := by
  letI := G.ambientCharts; letI := G.ambientManifold
  intro hphi
  have hf := (coverBaseExtension_contMDiffAt E C q₀ z).mdifferentiableAt (by simp)
  have hphi' : MDifferentiableAt (𝓡 4) 𝓘(ℝ,ℝ) phi (coverBaseExtension E C q₀ z.val) := by
    rw [coverBaseExtension_apply E C q₀ z]
    exact hphi
  have h := nativeScalarParameterDerivative G (coverBaseExtension E C q₀) z.val hf phi hphi' v
  simp only [actualParameterTangent,ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe,coverBaseExtension_mfderiv_apply E C q₀ z v] at h
  exact h.trans (congrArg (fun q : ASDGeometry.Complement G =>
    mvfderiv (𝓡 4) phi q (ASDAdjoint.coverTangent nu C.chart z v))
      (coverBaseExtension_apply E C q₀ z))

/-- Full-cover extensions have the same germ off the axis. No assertion
about the arbitrary totalization of the physical cover at the axis is used. -/
theorem actualCover_scalarExtension_fderiv (phi : ASDGeometry.Complement G → ℝ)
    (F : Model 4 → ℝ)
    (hF : ∀ z : ASDAdjoint.OffAxisSource (G := G) nu C.chart,
      F z.val = phi (ASDAdjoint.coverPoint nu C.chart z))
    (z : ASDAdjoint.OffAxisSource (G := G) nu C.chart) (v : Model 4) :
    letI := G.ambientCharts; letI := G.ambientManifold
    MDifferentiableAt (𝓡 4) 𝓘(ℝ,ℝ) phi (ASDAdjoint.coverPoint nu C.chart z) →
    fderiv ℝ F z.val v =
      mvfderiv (𝓡 4) phi (ASDAdjoint.coverPoint nu C.chart z)
        (ASDAdjoint.coverTangent nu C.chart z v) := by
  letI := G.ambientCharts; letI := G.ambientManifold
  intro hphi
  let q₀ := ASDAdjoint.coverPoint nu C.chart z
  have he : F =ᶠ[𝓝 z.val] phi ∘ coverBaseExtension E C q₀ := by
    filter_upwards [C.offAxis_open.mem_nhds z.property] with w hw
    simpa only [Function.comp_apply,coverBaseExtension_apply E C q₀ ⟨w,hw⟩]
      using hF ⟨w,hw⟩
  rw [he.fderiv_eq]
  exact actualCover_scalar_fderiv E C q₀ phi z v hphi

variable (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)

include hS in
theorem actualCover_scalarExtension_gradient_sq_bound (s : Completion.Surface d)
    (phi : ASDGeometry.Complement S.completion → ℝ) (F : Model 4 → ℝ)
    (hF : ∀ z : ASDAdjoint.OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart,
      F z.val = phi (ASDAdjoint.coverPoint nu (S.atlas.charts s).chart z))
    (z : ASDAdjoint.OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart)
    (hphi : MDifferentiableAt (𝓡 4) 𝓘(ℝ,ℝ) phi
      (ASDAdjoint.coverPoint nu (S.atlas.charts s).chart z)) :
    ‖fderiv ℝ F z.val‖^2 ≤
      4 * (∑ j : Fin 4, actualCoverMetricGram nu (S.metricData.surfaceMetrics s)
        (S.metricData.normalConnections s) z.val j j) *
      (∑ i : Fin 4, (mvfderiv (𝓡 4) phi (ASDAdjoint.coverPoint nu (S.atlas.charts s).chart z)
        (metricFrame S.metricData.metric (ASDAdjoint.coverPoint nu (S.atlas.charts s).chart z) i))^2) := by
  let q := ASDAdjoint.coverPoint nu (S.atlas.charts s).chart z
  let energy := ∑ i : Fin 4, (mvfderiv (𝓡 4) phi q (metricFrame S.metricData.metric q i))^2
  have hcoord (j : Fin 4) :
      (fderiv ℝ F z.val (EuclideanSpace.basisFun (Fin 4) ℝ j))^2 ≤
        actualCoverMetricGram nu (S.metricData.surfaceMetrics s)
          (S.metricData.normalConnections s) z.val j j * energy := by
    rw [actualCover_scalarExtension_fderiv S.bundle (S.atlas.charts s) phi F hF z _ hphi]
    have h := nativeCovector_metric_cauchy S.metricData.metric q (mvfderiv (𝓡 4) phi q)
      (ASDAdjoint.coverTangent nu (S.atlas.charts s).chart z (EuclideanSpace.basisFun (Fin 4) ℝ j))
    change _ ≤ S.metricData.metric.tensor
      (ASDAdjoint.coverPoint nu (S.atlas.charts s).chart z)
      (ASDAdjoint.coverTangent nu (S.atlas.charts s).chart z (EuclideanSpace.basisFun (Fin 4) ℝ j))
      (ASDAdjoint.coverTangent nu (S.atlas.charts s).chart z (EuclideanSpace.basisFun (Fin 4) ℝ j)) * energy at h
    rw [actualAtlasCover_metric S hS] at h
    exact h
  calc
    _ ≤ 4 * ∑ j : Fin 4, (fderiv ℝ F z.val (EuclideanSpace.basisFun (Fin 4) ℝ j))^2 := by
      simpa only [Nat.cast_ofNat] using nativeScalarLinearMap_norm_sq_le_basis_sum (fderiv ℝ F z.val)
    _ ≤ 4 * ∑ j : Fin 4, actualCoverMetricGram nu (S.metricData.surfaceMetrics s)
        (S.metricData.normalConnections s) z.val j j * energy :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun j _ => hcoord j)) (by norm_num)
    _ = _ := by rw [← Finset.sum_mul]; dsimp only [energy]; ring

include hS in
/-- This one geometric constant works simultaneously for all smooth
physical scalars and their genuine full-cover extensions. -/
theorem actualCover_scalarExtension_compact_gradient_bound (s : Completion.Surface d)
    (P : Set (Model 4)) (hP : IsCompact P) :
    ∃ B : ℝ, 0 < B ∧ ∀ (phi : ASDGeometry.Complement S.completion → ℝ) (F : Model 4 → ℝ),
      (∀ z : ASDAdjoint.OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart,
        F z.val = phi (ASDAdjoint.coverPoint nu (S.atlas.charts s).chart z)) →
      ∀ (z : ASDAdjoint.OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart),
      z.val ∈ P → MDifferentiableAt (𝓡 4) 𝓘(ℝ,ℝ) phi
        (ASDAdjoint.coverPoint nu (S.atlas.charts s).chart z) →
      ‖fderiv ℝ F z.val‖^2 ≤ B *
        (∑ i : Fin 4, (mvfderiv (𝓡 4) phi (ASDAdjoint.coverPoint nu (S.atlas.charts s).chart z)
          (metricFrame S.metricData.metric (ASDAdjoint.coverPoint nu (S.atlas.charts s).chart z) i))^2) := by
  let trace : Model 4 → ℝ := fun z => ∑ j : Fin 4,
    actualCoverMetricGram nu (S.metricData.surfaceMetrics s) (S.metricData.normalConnections s) z j j
  have htrace : Continuous trace := by
    apply continuous_finset_sum
    intro j _
    exact (actualCoverMetricGram_coefficient_contDiff nu (S.metricData.surfaceMetrics s)
      (S.metricData.normalConnections s) (hS.metric.2.1.2.1 s) j j).continuous
  obtain ⟨M,hM⟩ := hP.exists_bound_of_continuousOn (f := trace) htrace.continuousOn
  refine ⟨4 * max 1 M,mul_pos (by norm_num) (lt_of_lt_of_le zero_lt_one (le_max_left _ _)),?_⟩
  intro phi F hF z hz hphi
  have htr : trace z.val ≤ max 1 M := by
    calc
      _ ≤ ‖trace z.val‖ := by simpa only [Real.norm_eq_abs] using le_abs_self (trace z.val)
      _ ≤ M := hM z.val hz
      _ ≤ _ := le_max_right _ _
  exact (actualCover_scalarExtension_gradient_sq_bound S hS s phi F hF z hphi).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left htr (by norm_num))
      (Finset.sum_nonneg (fun _ _ => sq_nonneg _)))

#print axioms actualCover_scalarExtension_fderiv
#print axioms actualCover_scalarExtension_gradient_sq_bound
#print axioms actualCover_scalarExtension_compact_gradient_bound

end KnotHolonomy.ContractRevision20261020.NativeNormalCoverScalarGradient
