import KnotHolonomy.ContractRevision20261029.ActualTranslatedNormalMetricJets
import KnotHolonomy.ContractRevision20261020.NativeNormalCoverLeviCivita

/-!
The Levi-Civita coefficients of the literal translated physical metric
have the SAME germs as the original full normal-cover Levi-Civita
coefficients. Every finite collection of their derivatives is bounded on
a fixed compact normal patch before any outward shift is chosen.

The original metric, original normal connection and original end map are
retained. In particular the translated coefficient is calculated from
the differential of the actual physical translation, rather than assigned
an independently chosen smooth connection. These are geometry bounds;
they do not assert an invariant physical curvature, a bound for its local
Bessel norm, or an infinite-end trace estimate.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold Filter
open scoped Topology ContDiff Manifold BigOperators Matrix

namespace KnotHolonomy.ContractRevision20261029.ActualTranslatedNormalConnectionJets
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint CovariantSobolev
open KnotHolonomy.ContractRevision20261020
open PositiveWeightSupply NativeEndReferenceCalculus NativeEndParameterGeometry
open NativeRiemannianParameterGram NativeNormalCoverMetricGram
open NativeNormalCoverLeviCivita NativeSmoothNormalCoverMetric
open NativeNormalCoverMetricRegularity NativeMetricPullbackTensorNorm NativeLeviCivitaPullback
open NativeCovariantCalculus NativeTranslatedCoverGradient
open KnotHolonomy.ContractRevision20261029.ActualTranslatedNormalMetricJets

/-- The literal coordinate formula used by the original Levi-Civita
construction, applied to a metric Gram field. -/
def gramChristoffel (g : Model 4 → Matrix (Fin 4) (Fin 4) ℝ)
    (out i j : Fin 4) (z : Model 4) : ℝ :=
  (1 / 2 : ℝ) * ∑ l : Fin 4, (g z)⁻¹ out l *
    (fderiv ℝ (fun y => g y l j) z (EuclideanSpace.basisFun (Fin 4) ℝ i) +
     fderiv ℝ (fun y => g y i l) z (EuclideanSpace.basisFun (Fin 4) ℝ j) -
     fderiv ℝ (fun y => g y i j) z (EuclideanSpace.basisFun (Fin 4) ℝ l))

private theorem gramChristoffel_germ
    {g h : Model 4 → Matrix (Fin 4) (Fin 4) ℝ} {z : Model 4}
    (heq : g =ᶠ[𝓝 z] h) (out i j : Fin 4) :
    gramChristoffel g out i j =ᶠ[𝓝 z] gramChristoffel h out i j := by
  have hd (a b : Fin 4) :
      fderiv ℝ (fun y => g y a b) =ᶠ[𝓝 z] fderiv ℝ (fun y => h y a b) := by
    have hc : (fun y => g y a b) =ᶠ[𝓝 z] (fun y => h y a b) :=
      heq.mono (fun y hy => congrArg (fun M : Matrix (Fin 4) (Fin 4) ℝ => M a b) hy)
    exact hc.fderiv
  have hall : ∀ᶠ y in 𝓝 z, ∀ a b : Fin 4,
      fderiv ℝ (fun w => g w a b) y = fderiv ℝ (fun w => h w a b) y :=
    eventually_all.mpr (fun a => eventually_all.mpr (fun b => hd a b))
  filter_upwards [heq, hall] with y hy hdy
  simp only [gramChristoffel, hy, hdy]

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)

/-- Original full-cover Levi-Civita coefficient; its value is independent
of the irrelevant chart anchor on the Euclidean model. -/
def actualFullNormalChristoffel (s : Completion.Surface d) (out i j : Fin 4)
    (z : Model 4) : ℝ :=
  christoffel (actualAtlasCoverSmoothMetric S hS s) (0 : Model 4) z out i j

/-- The Gram field is defined by the genuine differential of the
translated physical map with the SAME original physical metric. -/
def actualTranslatedNormalChristoffel
    (side : Bool) (anchor : endSource (G := S.completion) side)
    (c : ℝ) (hc : 0 ≤ c) (q₀ : ASDGeometry.Complement S.completion)
    (s : Completion.Surface d) (out i j : Fin 4) : Model 4 → ℝ :=
  gramChristoffel (actualParameterGram S.completion S.metricData.metric
    (nativeTranslatedCoverBase S side anchor c hc q₀ s)) out i j

theorem actualFullNormalChristoffel_eq (s : Completion.Surface d) (out i j : Fin 4) :
    actualFullNormalChristoffel S hS s out i j =
      gramChristoffel (actualCoverMetricGram nu (S.metricData.surfaceMetrics s)
        (S.metricData.normalConnections s)) out i j := by
  funext z
  exact actualSmoothNormalCoverMetric_christoffel nu (S.metricData.surfaceMetrics s)
    (S.metricData.normalConnections s) (hS.metric.2.1.2.1 s) 0 z out i j

theorem actualFullNormalChristoffel_contDiff (s : Completion.Surface d) (out i j : Fin 4) :
    ContDiff ℝ ∞ (actualFullNormalChristoffel S hS s out i j) := by
  have h := nativeChristoffel_contDiffOn (actualAtlasCoverSmoothMetric S hS s)
    (0 : Model 4) out i j
  rw [extChartAt_model_space_eq_id] at h
  exact contDiffOn_univ.mp h

theorem actualTranslatedNormalChristoffel_germ
    (side : Bool) (anchor : endSource (G := S.completion) side)
    (c : ℝ) (hc : 0 ≤ c) (q₀ : ASDGeometry.Complement S.completion)
    (s : Completion.Surface d)
    (z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart)
    (hend : (coverPoint nu (S.atlas.charts s).chart z).val ∈
      actualEndOpen S.completion side)
    (ht : 1 < actualAttachedTime d (coverPoint nu (S.atlas.charts s).chart z).val)
    (out i j : Fin 4) :
    actualTranslatedNormalChristoffel S side anchor c hc q₀ s out i j =ᶠ[𝓝 z.val]
      actualFullNormalChristoffel S hS s out i j := by
  rw [actualFullNormalChristoffel_eq]
  exact gramChristoffel_germ
    (actualTranslatedNormalMetric_germ S hS side anchor c hc q₀ s z hend ht) out i j

theorem actualTranslatedNormalChristoffel_iteratedFDeriv
    (side : Bool) (anchor : endSource (G := S.completion) side)
    (c : ℝ) (hc : 0 ≤ c) (q₀ : ASDGeometry.Complement S.completion)
    (s : Completion.Surface d)
    (z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart)
    (hend : (coverPoint nu (S.atlas.charts s).chart z).val ∈
      actualEndOpen S.completion side)
    (ht : 1 < actualAttachedTime d (coverPoint nu (S.atlas.charts s).chart z).val)
    (out i j : Fin 4) (k : ℕ) :
    iteratedFDeriv ℝ k
        (actualTranslatedNormalChristoffel S side anchor c hc q₀ s out i j) z.val =
      iteratedFDeriv ℝ k (actualFullNormalChristoffel S hS s out i j) z.val := by
  have h := actualTranslatedNormalChristoffel_germ S hS side anchor c hc q₀ s z hend ht out i j
  exact (h.iteratedFDeriv ℝ k).eq_of_nhds

/-- The full-cover bound includes the axis and comes directly from the
smooth original Levi-Civita coefficients, not from a boundedness premise. -/
theorem actualFullNormalChristoffel_compact_jet_bound
    (s : Completion.Surface d) (Q : Set (Model 4)) (hQ : IsCompact Q) (N : ℕ) :
    ∃ B : ℝ, 0 < B ∧ ∀ k : ℕ, k ≤ N → ∀ out i j : Fin 4,
      ∀ z ∈ Q, ‖iteratedFDeriv ℝ k (actualFullNormalChristoffel S hS s out i j) z‖ ≤ B := by
  let I := Fin (N+1) × Fin 4 × Fin 4 × Fin 4
  have hbound : ∀ p : I, ∃ M : ℝ, ∀ z ∈ Q,
      ‖iteratedFDeriv ℝ p.1.val
        (actualFullNormalChristoffel S hS s p.2.1 p.2.2.1 p.2.2.2) z‖ ≤ M := by
    intro p
    have hcont := actualFullNormalChristoffel_contDiff S hS s p.2.1 p.2.2.1 p.2.2.2
    exact hQ.exists_bound_of_continuousOn
      (hcont.continuous_iteratedFDeriv (by simp)).continuousOn
  choose M hM using hbound
  obtain ⟨B, hB⟩ := Finite.bddAbove_range M
  refine ⟨max 1 B, lt_of_lt_of_le zero_lt_one (le_max_left _ _), ?_⟩
  intro k hk out i j z hz
  let p : I := (⟨k, Nat.lt_succ_of_le hk⟩, out, i, j)
  exact (hM p z hz).trans ((hB (Set.mem_range_self p)).trans (le_max_right _ _))

include hS in
/-- The SAME constant precedes every outward shift, end side, harmless
anchor and actual source point. No uniform family is supplied as input. -/
theorem actualTranslatedNormalChristoffel_uniform_jet_bound
    (s : Completion.Surface d) (Q : Set (Model 4)) (hQ : IsCompact Q) (N : ℕ) :
    ∃ B : ℝ, 0 < B ∧ ∀ (side : Bool) (anchor : endSource (G := S.completion) side)
      (c : ℝ) (hc : 0 ≤ c) (q₀ : ASDGeometry.Complement S.completion)
      (z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart),
      z.val ∈ Q →
      (coverPoint nu (S.atlas.charts s).chart z).val ∈ actualEndOpen S.completion side →
      1 < actualAttachedTime d (coverPoint nu (S.atlas.charts s).chart z).val →
      ∀ k : ℕ, k ≤ N → ∀ out i j : Fin 4,
        ‖iteratedFDeriv ℝ k
          (actualTranslatedNormalChristoffel S side anchor c hc q₀ s out i j) z.val‖ ≤ B := by
  obtain ⟨B, hB, hbound⟩ := actualFullNormalChristoffel_compact_jet_bound S hS s Q hQ N
  refine ⟨B, hB, ?_⟩
  intro side anchor c hc q₀ z hz hend ht k hk out i j
  rw [actualTranslatedNormalChristoffel_iteratedFDeriv S hS side anchor c hc q₀ s z hend ht]
  exact hbound k hk out i j z.val hz

/-- The exact metric identity holds on all actual tangent vectors in a
neighborhood, supplying the real local-isometry input to LC naturality. -/
theorem actualTranslatedNormal_metric_tensor_germ
    (side : Bool) (anchor : endSource (G := S.completion) side)
    (c : ℝ) (hc : 0 ≤ c) (q₀ : ASDGeometry.Complement S.completion)
    (s : Completion.Surface d)
    (z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart)
    (hend : (coverPoint nu (S.atlas.charts s).chart z).val ∈
      actualEndOpen S.completion side)
    (ht : 1 < actualAttachedTime d (coverPoint nu (S.atlas.charts s).chart z).val) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
    let f := nativeTranslatedCoverBase S side anchor c hc q₀ s
    ∀ᶠ y in 𝓝 z.val, ∀ v w : TangentSpace (𝓡 4) y,
      (actualAtlasCoverSmoothMetric S hS s).tensor y v w =
        S.metricData.metric.tensor (f y)
          (mfderiv (𝓡 4) (𝓡 4) f y v) (mfderiv (𝓡 4) (𝓡 4) f y w) := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  intro f
  filter_upwards [actualTranslatedNormalMetric_germ S hS side anchor c hc q₀ s z hend ht]
    with y hy v w
  let L := actualParameterTangent S.completion f y
  have hmetric (a b : Model 4) :
      actualCoverMetricTensor nu (S.metricData.surfaceMetrics s)
        (S.metricData.normalConnections s) y a b =
        S.metricData.metric.tensor (f y) (L a) (L b) := by
    have hij (i j : Fin 4) :
        actualCoverMetricTensor nu (S.metricData.surfaceMetrics s)
          (S.metricData.normalConnections s) y (EuclideanSpace.basisFun (Fin 4) ℝ i)
          (EuclideanSpace.basisFun (Fin 4) ℝ j) =
        S.metricData.metric.tensor (f y) (L (EuclideanSpace.basisFun (Fin 4) ℝ i))
          (L (EuclideanSpace.basisFun (Fin 4) ℝ j)) :=
      (congrArg (fun M : Matrix (Fin 4) (Fin 4) ℝ => M i j) hy).symm
    rw [← (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.sum_repr a,
      ← (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.sum_repr b]
    simp only [map_sum, map_smul, sum_apply, smul_apply, OrthonormalBasis.coe_toBasis, hij]
  change actualCoverMetricTensor nu (S.metricData.surfaceMetrics s)
      (S.metricData.normalConnections s) y
        (NormedSpace.fromTangentSpace (𝕜 := ℝ) y v)
        (NormedSpace.fromTangentSpace (𝕜 := ℝ) y w) = _
  rw [hmetric]
  simp only [L, actualParameterTangent,
    ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.symm_apply_apply]

include hS in
/-- Invertibility follows from positive definiteness of the SAME metric
and the preceding identity, rather than a supplied differential inverse. -/
theorem actualTranslatedNormal_mfderiv_isInvertible_germ
    (side : Bool) (anchor : endSource (G := S.completion) side)
    (c : ℝ) (hc : 0 ≤ c) (q₀ : ASDGeometry.Complement S.completion)
    (s : Completion.Surface d)
    (z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart)
    (hend : (coverPoint nu (S.atlas.charts s).chart z).val ∈
      actualEndOpen S.completion side)
    (ht : 1 < actualAttachedTime d (coverPoint nu (S.atlas.charts s).chart z).val) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
    ∀ᶠ y in 𝓝 z.val,
      (mfderiv (𝓡 4) (𝓡 4) (nativeTranslatedCoverBase S side anchor c hc q₀ s) y).IsInvertible := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  let f := nativeTranslatedCoverBase S side anchor c hc q₀ s
  filter_upwards [actualTranslatedNormal_metric_tensor_germ S hS side anchor c hc q₀ s z hend ht]
    with y hy
  let e := NormedSpace.fromTangentSpace (𝕜 := ℝ) y
  let L : Model 4 →L[ℝ] TangentSpace (𝓡 4) (f y) :=
    (mfderiv (𝓡 4) (𝓡 4) f y).comp e.symm.toContinuousLinearMap
  have hL : Bijective L := actualMetricPullback_bijective_of_positive
    S.metricData.metric (f y) L.toLinearMap (by
      intro v hv
      have hne : e.symm v ≠ 0 := by
        intro hz
        apply hv
        exact e.symm.injective (hz.trans (map_zero e.symm).symm)
      have hp := (actualAtlasCoverSmoothMetric S hS s).positive y (e.symm v) hne
      rw [hy] at hp
      exact hp)
  let A : Model 4 ≃L[ℝ] TangentSpace (𝓡 4) (f y) :=
    (LinearEquiv.ofBijective L.toLinearMap hL).toContinuousLinearEquiv
  refine ⟨e.trans A, ?_⟩
  ext v
  change L (e v) = mfderiv (𝓡 4) (𝓡 4) f y v
  simp only [L, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.symm_apply_apply]

/-- The literal original physical Levi-Civita derivative pulls back to
the SAME full normal-cover derivative for every outward shift. -/
theorem actualTranslatedNormal_leviCivita_mpullback
    (side : Bool) (anchor : endSource (G := S.completion) side)
    (c : ℝ) (hc : 0 ≤ c) (q₀ : ASDGeometry.Complement S.completion)
    (s : Completion.Surface d)
    (z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart)
    (hend : (coverPoint nu (S.atlas.charts s).chart z).val ∈
      actualEndOpen S.completion side)
    (ht : 1 < actualAttachedTime d (coverPoint nu (S.atlas.charts s).chart z).val) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
    let f := nativeTranslatedCoverBase S side anchor c hc q₀ s
    ∀ X Y : VectorField (n := 4) (M := ASDGeometry.Complement S.completion),
      ContMDiffAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, Model 4)) ∞
        (fun y => (⟨y, X y⟩ : TotalSpace (Model 4) (TangentSpace (𝓡 4)))) (f z.val) →
      ContMDiffAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, Model 4)) ∞
        (fun y => (⟨y, Y y⟩ : TotalSpace (Model 4) (TangentSpace (𝓡 4)))) (f z.val) →
      mfderiv (𝓡 4) (𝓡 4) f z.val
        (leviCivitaFormula (actualAtlasCoverSmoothMetric S hS s)
          (_root_.VectorField.mpullback (𝓡 4) (𝓡 4) f Y)
          (_root_.VectorField.mpullback (𝓡 4) (𝓡 4) f X) z.val) =
        leviCivitaFormula S.metricData.metric Y X (f z.val) := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  intro f X Y hX hY
  exact nativeLeviCivita_mpullback (actualAtlasCoverSmoothMetric S hS s)
    S.metricData.metric f z.val
    (nativeTranslatedCoverBase_contMDiffAt S side anchor c hc q₀ s z hend)
    (actualTranslatedNormal_mfderiv_isInvertible_germ S hS side anchor c hc q₀ s z hend ht)
    (actualTranslatedNormal_metric_tensor_germ S hS side anchor c hc q₀ s z hend ht) X Y hX hY

#print axioms actualTranslatedNormalChristoffel_germ
#print axioms actualTranslatedNormalChristoffel_iteratedFDeriv
#print axioms actualFullNormalChristoffel_compact_jet_bound
#print axioms actualTranslatedNormalChristoffel_uniform_jet_bound
#print axioms actualTranslatedNormal_leviCivita_mpullback

end KnotHolonomy.ContractRevision20261029.ActualTranslatedNormalConnectionJets
end
