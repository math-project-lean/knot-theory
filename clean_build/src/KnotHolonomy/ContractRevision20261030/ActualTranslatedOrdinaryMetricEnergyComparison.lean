import KnotHolonomy.ContractRevision20261030.ActualTranslatedOrdinaryRestrictedEnergy
import KnotHolonomy.ContractRevision20261030.ActualTranslatedCovariantEnergyComparison

/-!
SOURCE_ONLY. The SAME original ordered physical tensor norm is bounded
by its actual shifted ordinary scalar coefficients, uniformly in the
outward shift. Positivity comes from the genuine end parameter chart and
its inverse; the fixed compact unit-sphere minimum is taken only on that
actual chart source. The exact native Gram identity transports it.

The reverse scalar integral is the already available actual end-chart
measure theorem. No translation-invariant Raw atlas, replacement metric,
preferred-frame measurability, or extra physical hypothesis is assumed.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory Filter
open scoped Topology ContDiff Manifold BigOperators ENNReal Matrix

namespace KnotHolonomy.ContractRevision20261030.ActualTranslatedOrdinaryMetricEnergyComparison
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint CovariantSobolev
open KnotHolonomy.FullContracts20261013.CovariantWeakSobolev (chartDomain)
open KnotHolonomy.ContractRevision20261020
open PositiveWeightSupply NativeEndReferenceCalculus NativeEndPhysicalInverse
open NativeMetricCoordinates NativeMetricPullbackEnergyBound NativeRiemannianParameterGram
open NativeParameterMetricBounds NativeOrdinaryEndParameterChart NativeEndTranslationMeasure
open NativeEndChartNondegenerate NativeEndScalarIntegralBounds
open KnotHolonomy.ContractRevision20261021.ASDDomains
open KnotHolonomy.ContractRevision20261029.ActualCanonicalCoverTensorRellich
open KnotHolonomy.ContractRevision20261030
open ActualOrdinaryEndGeometry ActualTranslatedOrdinaryTensorReadout
open ActualTranslatedOrdinaryRestrictedEnergy ActualTranslatedCovariantEnergyComparison

private theorem bilinear_basis_sum (B : LinearMap.BilinForm ℝ (Model 4)) (v w : Model 4) :
    B v w = ∑ i : Fin 4, ∑ j : Fin 4,
      B (EuclideanSpace.basisFun (Fin 4) ℝ i) (EuclideanSpace.basisFun (Fin 4) ℝ j)*v i*w j := by
  have hv : (∑ i : Fin 4, v i • EuclideanSpace.basisFun (Fin 4) ℝ i) = v := by
    simpa only [EuclideanSpace.basisFun_repr] using
      (EuclideanSpace.basisFun (Fin 4) ℝ).sum_repr v
  have hw : (∑ j : Fin 4, w j • EuclideanSpace.basisFun (Fin 4) ℝ j) = w := by
    simpa only [EuclideanSpace.basisFun_repr] using
      (EuclideanSpace.basisFun (Fin 4) ℝ).sum_repr w
  calc
    _ = B (∑ i : Fin 4, v i • EuclideanSpace.basisFun (Fin 4) ℝ i) w :=
      congrArg (fun u : Model 4 => B u w) hv.symm
    _ = ∑ i : Fin 4, v i * B (EuclideanSpace.basisFun (Fin 4) ℝ i) w := by
      rw [map_sum,LinearMap.sum_apply]
      simp only [map_smul,LinearMap.smul_apply,smul_eq_mul]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      have hrow : B (EuclideanSpace.basisFun (Fin 4) ℝ i) w =
          ∑ j : Fin 4, w j * B (EuclideanSpace.basisFun (Fin 4) ℝ i)
            (EuclideanSpace.basisFun (Fin 4) ℝ j) := by
        calc
          _ = B (EuclideanSpace.basisFun (Fin 4) ℝ i)
              (∑ j : Fin 4, w j • EuclideanSpace.basisFun (Fin 4) ℝ j) :=
            congrArg (B (EuclideanSpace.basisFun (Fin 4) ℝ i)) hw.symm
          _ = _ := by simp only [map_sum,map_smul,smul_eq_mul]
      rw [hrow,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      ring

/-- Private compact minimum version of the existing positive pairing
argument. Its continuity and positivity are needed only on E. -/
private theorem compact_bilinear_lower
    (B : Model 4 → LinearMap.BilinForm ℝ (Model 4))
    (E : Set (Model 4)) (hE : IsCompact E)
    (hcont : ContinuousOn (fun z : Model 4 × Model 4 => B z.1 z.2 z.2)
      (E ×ˢ Metric.sphere 0 1))
    (hpos : ∀ z ∈ E, ∀ v : Model 4, v ≠ 0 → 0 < B z v v) :
    ∃ a : ℝ, 0 < a ∧ ∀ z ∈ E, ∀ v : Model 4, a*‖v‖^2 ≤ B z v v := by
  by_cases hne : E.Nonempty
  · have hs : IsCompact (Metric.sphere (0 : Model 4) 1) := isCompact_sphere _ _
    have hprod : (E ×ˢ Metric.sphere (0 : Model 4) 1).Nonempty := by
      obtain ⟨z,hz⟩ := hne
      refine ⟨(z,EuclideanSpace.basisFun (Fin 4) ℝ 0),hz,?_⟩
      simp [Metric.mem_sphere,dist_zero_right]
    obtain ⟨p,hp,hmin⟩ := (hE.prod hs).exists_isMinOn hprod hcont
    have hpNorm : ‖p.2‖ = 1 := by simpa only [Metric.mem_sphere,dist_zero_right] using hp.2
    have hpNe : p.2 ≠ 0 := by intro hp0; simp [hp0] at hpNorm
    refine ⟨B p.1 p.2 p.2,hpos p.1 hp.1 p.2 hpNe,?_⟩
    intro z hz v
    by_cases hv : v = 0
    · subst v
      simp only [norm_zero,zero_pow (by decide : 2 ≠ 0),mul_zero,map_zero,le_refl]
    · have hn : 0 < ‖v‖ := norm_pos_iff.mpr hv
      let w : Model 4 := ‖v‖⁻¹ • v
      have hw : w ∈ Metric.sphere (0 : Model 4) 1 := by
        simp [Metric.mem_sphere,dist_zero_right,w,norm_smul,hv]
      have hmin' : B p.1 p.2 p.2 ≤ B z w w :=
        (isMinOn_iff.mp hmin) (z,w) ⟨hz,hw⟩
      calc
        _ ≤ B z w w*‖v‖^2 := mul_le_mul_of_nonneg_right hmin' (sq_nonneg _)
        _ = B z v v := by
          simp only [w,map_smul,LinearMap.smul_apply,smul_eq_mul]
          field_simp [hn.ne']
  · refine ⟨1,by norm_num,?_⟩
    intro z hz
    exact (hne ⟨z,hz⟩).elim

universe u
variable {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} disk nu omega) (hS : S.GeometryConditions)
local instance : MeasurableSpace (ASDGeometry.Complement S.completion) :=
  borel (ASDGeometry.Complement S.completion)
local instance : BorelSpace (ASDGeometry.Complement S.completion) := ⟨rfl⟩
local instance : FiberBundle AdjointModel (Fiber S.bundle) := S.adjoint.fiberBundle
local instance : VectorBundle ℝ AdjointModel (Fiber S.bundle) := S.adjoint.vectorBundle
local instance : ContMDiffVectorBundle ∞ AdjointModel (Fiber S.bundle) (𝓡 4) := S.adjoint.smoothBundle

variable (side : Bool) (anchor : endSource (G := S.completion) side)
  (q : ASDGeometry.Complement S.completion) (E : Set (Model 4)) (hE : IsCompact E)
  (hsub : E ⊆ chartDomain AdjointModel (V := Fiber S.bundle) q)
  (hend : ∀ z ∈ E, ((extChartAt (𝓡 4) q).symm z).val ∈ actualEndOpen S.completion side)
  (ht : ∀ z ∈ E, 1 < actualAttachedTime disk ((extChartAt (𝓡 4) q).symm z).val)

include hE hsub hend ht hS in
private theorem actual_translated_ordinary_metric_lower :
    ∃ a : ℝ, 0 < a ∧ ∀ (c : ℝ) (hc : 0 ≤ c) z, z ∈ E → ∀ v : Model 4,
      a*‖v‖^2 ≤ S.metricData.metric.tensor (actualTranslatedOrdinaryBase S side anchor c hc q z)
        (actualParameterTangent S.completion (actualTranslatedOrdinaryBase S side anchor c hc q) z v)
        (actualParameterTangent S.completion (actualTranslatedOrdinaryBase S side anchor c hc q) z v) := by
  let e := nativeOrdinaryEndParameterChart S.completion side anchor q
  let e0 := nativeTranslatedEndChart S.completion side 0 (by rfl) anchor e
  have he := nativeOrdinaryEndParameterChart_contMDiffOn S.completion side anchor q
  have hi := nativeOrdinaryEndParameterChart_symm_contMDiffOn S.completion side anchor q
  have hEe : E ⊆ e.source := by
    intro z hz
    apply (nativeOrdinaryEndParameterChart_source_iff S.completion side anchor q z).mpr
    refine ⟨?_,hend z hz⟩
    simpa [extChartAt_target] using (hsub hz).1
  have hEe0 : E ⊆ e0.source := by simpa only [e0,nativeTranslatedEndChart_source] using hEe
  let B := actualParameterBilinear S.completion S.metricData.metric e0
  have hcont : ContinuousOn (fun z : Model 4 × Model 4 => B z.1 z.2 z.2)
      (E ×ˢ Metric.sphere 0 1) := by
    have hG (i j : Fin 4) : ContinuousOn
        (fun z => actualParameterGram S.completion S.metricData.metric e0 z i j) E :=
      (actualParameterGram_coefficient_continuousOn S.completion S.metricData.metric e0
        e0.source e0.open_source
        (nativeTranslatedEndChart_contMDiffOn S.completion side 0 (by rfl) anchor e he) i j).mono hEe0
    have hv (i : Fin 4) : Continuous (fun z : Model 4 × Model 4 => z.2 i) := by
      simpa only [Function.comp_def,innerSL_apply_apply,EuclideanSpace.basisFun_inner] using
        ((innerSL ℝ (EuclideanSpace.basisFun (Fin 4) ℝ i)).continuous.comp
          (show Continuous (fun z : Model 4 × Model 4 => z.2) from continuous_snd))
    have hformula : (fun z : Model 4 × Model 4 => B z.1 z.2 z.2) =
        (fun z => ∑ i : Fin 4, ∑ j : Fin 4,
          B z.1 (EuclideanSpace.basisFun (Fin 4) ℝ i)
            (EuclideanSpace.basisFun (Fin 4) ℝ j)*z.2 i*z.2 j) := by
      funext z
      exact bilinear_basis_sum (B z.1) z.2 z.2
    rw [hformula]
    apply continuousOn_finsetSum
    intro i _
    apply continuousOn_finsetSum
    intro j _
    exact (((hG i j).comp continuousOn_fst (fun z hz => hz.1)).mul
      (hv i).continuousOn).mul (hv j).continuousOn
  have hpos : ∀ z ∈ E, ∀ v : Model 4, v ≠ 0 → 0 < B z v v := by
    intro z hz v hv
    have hinj := nativeTranslatedEndChart_zero_parameter_injective S.completion side anchor e
      ⟨he.mdifferentiableOn (by simp),hi.mdifferentiableOn (by simp)⟩ z (hEe hz)
    exact S.metricData.metric.positive (e0 z) _
      (fun h => hv (hinj (h.trans (map_zero _).symm)))
  obtain ⟨a,ha,hlower⟩ := compact_bilinear_lower B E hE hcont hpos
  refine ⟨a,ha,?_⟩
  intro c hc z hz v
  have htime : 1 < (e z).val.2.val := by
    rw [nativeOrdinaryEndParameterChart_time S.completion side anchor q z (hEe hz)]
    exact ht z hz
  have hG := nativeTranslatedEndChart_gram_eq S.completion nu S.metricData hS.metric side
    c 0 hc (by rfl) anchor e he z (hEe hz) htime
  have heq : actualParameterBilinear S.completion S.metricData.metric
      (actualTranslatedOrdinaryBase S side anchor c hc q) z v v = B z v v := by
    conv_lhs => rw [bilinear_basis_sum]
    conv_rhs => rw [bilinear_basis_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    have hgij := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℝ => M i j) hG
    change actualParameterGram S.completion S.metricData.metric
      (actualTranslatedOrdinaryBase S side anchor c hc q) z i j =
        actualParameterGram S.completion S.metricData.metric e0 z i j at hgij
    exact congrArg (fun r : ℝ => r*v i*v j) hgij
  change a*‖v‖^2 ≤ actualParameterBilinear S.completion S.metricData.metric
    (actualTranslatedOrdinaryBase S side anchor c hc q) z v v
  rw [heq]
  exact hlower z hz v

include hE hsub hend ht hS in
/-- Fixed baseline geometry controls the SAME original ordered rank-p
physical norm by the actual translated tensor operator norm. -/
theorem actualTranslatedOrdinaryTensor_compact_physical_energy_bound (p : ℕ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (c : ℝ) (hc : 0 ≤ c)
      (T : CovariantTensor S.bundle p) z, z ∈ E →
      ‖CovariantWeakSobolev.weightedTensor AdjointModel S.metricData.metric coefficientBasis
        (fun _ => 1) T (actualTranslatedOrdinaryBase S side anchor c hc q z)‖^2 ≤
        D*‖actualTranslatedOrdinaryTensor S side anchor c hc q T z‖^2 := by
  obtain ⟨a,ha,hmetric⟩ := actual_translated_ordinary_metric_lower S hS side anchor q E hE hsub hend ht
  let b : ℝ := 1+a⁻¹
  have hb : 0 ≤ b := by dsimp [b]; positivity
  let D : ℝ := (Fintype.card (Fin p → Fin 4) : ℝ)*(b^p)^2
  refine ⟨D,mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _),?_⟩
  intro c hc T z hz
  let f := actualTranslatedOrdinaryBase S side anchor c hc q
  let L : Model 4 →ₗ[ℝ] TangentSpace (𝓡 4) (f z) :=
    (actualParameterTangent S.completion f z).toLinearMap
  let A := actualTranslatedOrdinaryTensor S side anchor c hc q T z
  obtain ⟨v,hv,hvn⟩ := actualMetricFrame_pullback_bound S.metricData.metric (f z) L a ha
    (hmetric c hc z hz)
  have hentry (index : Fin p → Fin 4) :
      ‖T (f z) (fun l => metricFrame S.metricData.metric (f z) (index l))‖ ≤ ‖A‖*b^p := by
    have hn : ‖A (fun l => v (index l))‖ = ‖T (f z) (fun l => L (v (index l)))‖ :=
      actualTranslatedOrdinaryFiberMap_norm S side anchor c hc q z (hsub hz) (hend z hz) _
    simp_rw [hv] at hn
    rw [← hn]
    have hp := ContinuousMultilinearMap.le_mul_prod_of_opNorm_le_of_le
      (m := fun l => v (index l)) (b := fun _ : Fin p => b) (le_refl ‖A‖)
      (fun l => hvn (index l))
    simpa only [Finset.prod_const,Finset.card_univ,Fintype.card_fin] using hp
  rw [actualWeightedTensor_norm_sq]
  calc
    _ ≤ ∑ _index : Fin p → Fin 4, (‖A‖*b^p)^2 := by
      apply Finset.sum_le_sum
      intro index _
      exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg A) (pow_nonneg hb p))).mpr
        (hentry index)
    _ = D*‖A‖^2 := by
      simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,D]
      ring

include hE hsub hend ht hS in
/-- The original coefficient basis is retained; its fixed reconstruction
constant is included, rather than assumed orthonormal. -/
theorem actualTranslatedOrdinaryScalar_compact_physical_energy_bound (p : ℕ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (c : ℝ) (hc : 0 ≤ c)
      (T : CovariantTensor S.bundle p) z, z ∈ E →
      ‖CovariantWeakSobolev.weightedTensor AdjointModel S.metricData.metric coefficientBasis
        (fun _ => 1) T (actualTranslatedOrdinaryBase S side anchor c hc q z)‖^2 ≤
        D*∑ index : Fin p → Fin 4, ∑ out : Fin coefficientDimension,
          ‖actualTranslatedOrdinaryScalar S side anchor c hc q T index out z‖^2 := by
  obtain ⟨D,hD,hphysical⟩ := actualTranslatedOrdinaryTensor_compact_physical_energy_bound
    S hS side anchor q E hE hsub hend ht p
  obtain ⟨A,hA,hscalar⟩ := actualCoverTensor_coefficient_norm_sq_bound p
  refine ⟨D*A,mul_nonneg hD hA,?_⟩
  intro c hc T z hz
  have hcoeff : ‖actualTranslatedOrdinaryTensor S side anchor c hc q T z‖^2 ≤
      A*∑ index : Fin p → Fin 4, ∑ out : Fin coefficientDimension,
        ‖actualTranslatedOrdinaryScalar S side anchor c hc q T index out z‖^2 :=
    hscalar (actualTranslatedOrdinaryTensor S side anchor c hc q T z)
  exact (hphysical c hc T z hz).trans
    ((mul_le_mul_of_nonneg_left hcoeff hD).trans_eq (mul_assoc _ _ _).symm)

include hE hsub hend ht hS in
/-- Original metric measure on the literal translated image of E. -/
theorem actualTranslatedOrdinaryCompactPatch_reverse_lintegral :
    ∃ L : ℝ≥0∞, L < ⊤ ∧ ∀ (c : ℝ) (hc : 0 ≤ c)
      (F : ASDGeometry.Complement S.completion → ℝ≥0∞), Measurable F →
      (∫⁻ x in actualTranslatedOrdinaryBase S side anchor c hc q '' E, F x ∂S.measure) ≤
        L*∫⁻ z in E, F (actualTranslatedOrdinaryBase S side anchor c hc q z) := by
  let e := nativeOrdinaryEndParameterChart S.completion side anchor q
  have hEe : E ⊆ e.source := by
    intro z hz
    apply (nativeOrdinaryEndParameterChart_source_iff S.completion side anchor q z).mpr
    refine ⟨?_,hend z hz⟩
    simpa [extChartAt_target] using (hsub hz).1
  obtain ⟨L,hL,hmeasure⟩ := nativeTranslatedEndChart_compact_lintegral_upper
    S.completion nu S.metricData hS.metric S.measure hS.volume side anchor e
    (nativeOrdinaryEndParameterChart_contMDiffOn S.completion side anchor q) E hE hEe
  refine ⟨L,hL,?_⟩
  intro c hc F hF
  have htime : ∀ z ∈ E, 1 < (e z).val.2.val := by
    intro z hz
    rw [nativeOrdinaryEndParameterChart_time S.completion side anchor q z (hEe hz)]
    exact ht z hz
  exact hmeasure c hc E hE.measurableSet (Subset.refl E) htime F hF

#print axioms actualTranslatedOrdinaryTensor_compact_physical_energy_bound
#print axioms actualTranslatedOrdinaryScalar_compact_physical_energy_bound
#print axioms actualTranslatedOrdinaryCompactPatch_reverse_lintegral
end KnotHolonomy.ContractRevision20261030.ActualTranslatedOrdinaryMetricEnergyComparison
end
