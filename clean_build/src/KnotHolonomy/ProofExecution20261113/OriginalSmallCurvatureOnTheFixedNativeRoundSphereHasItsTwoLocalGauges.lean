import KnotHolonomy.ProofExecution20261113.B2811NativeScaledStereographicSlabGeometry
import KnotHolonomy.ProofExecution20261113.OriginalSmallEnergyCoulombDilationReturnsItsActualUnitGauge
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

noncomputable section
open Set Filter MeasureTheory Metric Matrix
open KnotHolonomy.Geometry KnotHolonomy.Unknotting KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Analysis.SU2BoundaryPlane (SU2)
open KnotHolonomy.Analysis.SU2AngularConnection (Matrix2)
open KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate (V)
open KnotHolonomy.ProofExecution20261113.OriginalNativeRoundSphereOneFormHasItsActualBochnerIdentity
open KnotHolonomy.ProofExecution20261113.OriginalNativeRoundSphereSuppliesItsActualCoulombEnergyEstimate
open KnotHolonomy.ProofExecution20261113.OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature
  (matrixRead bracket actualAd)
open scoped BigOperators ContDiff Manifold InnerProductSpace ENNReal NNReal _root_.Topology Matrix Matrix.Norms.Elementwise

set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace KnotHolonomy.ProofExecution20261113.OriginalSmallCurvatureOnTheFixedNativeRoundSphereHasItsTwoLocalGauges

local instance : Fact (1 ≤ (2:ℝ≥0∞)) := ⟨by norm_num⟩
local instance : Fact (1 ≤ (4:ℝ≥0∞)) := ⟨by norm_num⟩
open private actualSlabCoordinates_apply actualSlabCoordinates_measurePreserving actualSlabSpatialProjection_apply
  spatialProjection_space_axis from KnotHolonomy.ProofExecution20261113.B2811NativeScaledStereographicSlabGeometry

/-- Spatial weak rows on the actual chart's restriction, not a radial or
artificial-time row. Test support stays inside this cap. -/
def ActualCapWeakRow {T : Type} [NormedAddCommGroup T] [NormedSpace ℝ T] [CompleteSpace T]
    (u D : E₃ → T) (i : Fin 3) : Prop :=
  ∀ (φ : E₃ → ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ capBall →
    (∫ x : E₃, φ x • D x ∂capVolume) =
      -(∫ x : E₃, fderiv ℝ φ x (capBasis i) • u x ∂capVolume)

/-- Locally on the given native cap, inherited from the actual four-dimensional Coulomb theorem: the actual SU2 gauge has its weak
H² matrix rows, its transformed native 1-form has its weak H¹ rows and L⁴
representatives, and the literal signed gauge and curvature reads hold. -/
def HasActualLocalNativeFourDimensionalGaugeRead (C : ℝ) (p : S3)
    (B : IntrinsicOneFormCoefficients) : Prop :=
  ∃ (U : E₃ → SU2) (a : Fin 3 → CapL2 V)
    (D : Fin 3 → Fin 3 → CapL2 V) (a₄ : Fin 3 → CapL4 V)
    (G : Fin 3 → CapL2 Matrix2) (H : Fin 3 → Fin 3 → CapL2 Matrix2),
    Measurable U ∧ MemLp (fun x => (U x : Matrix2)) 2 capVolume ∧
    (∀ i, ActualCapWeakRow (fun x => (U x : Matrix2)) (G i) i) ∧
    (∀ i j, ActualCapWeakRow (G j) (H i j) i) ∧
    (∀ i j, ActualCapWeakRow (a j) (D i j) i) ∧
    (∀ i, (fun x => a₄ i x) =ᵐ[capVolume] fun x => a i x) ∧
    (∀ᵐ x ∂capVolume, ∀ i,
      G i x = (U x : Matrix2) * matrixRead (actualCapConnection p B i x) -
        matrixRead (a i x) * (U x : Matrix2)) ∧
    (∀ᵐ x ∂capVolume, ∀ i j,
      D i j x - D j i x + bracket (a i x) (a j x) =
        actualAd (U x) (actualCapCurvature p B i j x)) ∧
    ((∑ i : Fin 3, ‖a i‖ ^ 2) + (∑ i : Fin 3, ∑ j : Fin 3, ‖D i j‖ ^ 2) ≤
      C ^ 2 * (actualRoundCurvatureMass B).toReal) ∧
    ((∑ i : Fin 3, ‖a₄ i‖ ^ 4) ≤ C ^ 4 * (actualRoundCurvatureMass B).toReal ^ 2)
/-- Literal proposed B2811 scope: only two honest fixed caps, Γ=1 upstairs.
No claim that the artificial four-dimensional gauge is three-dimensionally
coclosed, and no global gauge, patching or final C2 assertion. -/
def ExactWholeB2811ActualFixedNativeSphereLocalGauges : Prop :=
  (actualCapChart SphereChart.northPole '' capBall ∪
    actualCapChart actualSouthPole '' capBall = (univ : Set S3)) ∧
  ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧
    ∀ B : IntrinsicOneFormCoefficients,
      (∀ i, ContMDiff (𝓡 3) 𝓘(ℝ,V) ∞ (B i)) →
      actualRoundCurvatureMass B < ENNReal.ofReal (ε ^ 2) →
      HasActualLocalNativeFourDimensionalGaugeRead C SphereChart.northPole B ∧
      HasActualLocalNativeFourDimensionalGaugeRead C actualSouthPole B


/- Main B2811 draft, not a validated result. Next use in the true Cartesian
slice lemma: taking the countable intersection occurs on the actual product
restricted measure, before selecting a time. -/

abbrev capClosed : Set E₃ := Metric.closedBall 0 (1/2 : ℝ)
local instance : CompactSpace capClosed := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)

private def capClip (x : E₃) : capClosed := by
  classical
  exact if h : x ∈ capClosed then ⟨x,h⟩ else ⟨0, by simp [capClosed]⟩

private theorem capClip_measurable : Measurable capClip := by
  classical
  have h : Measurable (fun x => (capClip x : E₃)) := by
    rw [show (fun x => (capClip x : E₃)) =
        capClosed.piecewise (fun x => x) (fun _ => 0) by
      funext x
      by_cases hx : x ∈ capClosed <;> simp [capClip,Set.piecewise,hx]]
    have hK : MeasurableSet capClosed := isClosed_closedBall.measurableSet
    exact measurable_id.piecewise hK measurable_const
  exact h.subtype_mk

private def restrictSmoothTestToCompactCap (φ : E₃ → ℝ) (hφ : Continuous φ) :
    C(capClosed,ℝ) :=
  ⟨fun x => φ (x:E₃), hφ.comp continuous_subtype_val⟩

private theorem compactCapRestriction_ae {φ : E₃ → ℝ} (hφ : Continuous φ) :
    (fun x => restrictSmoothTestToCompactCap φ hφ (capClip x)) =ᵐ[capVolume] φ := by
  classical
  filter_upwards [ae_restrict_mem (μ := (volume : Measure E₃))
    Metric.isOpen_ball.measurableSet] with x hx
  have hc : x ∈ capClosed := Metric.ball_subset_closedBall hx
  simp [restrictSmoothTestToCompactCap,capClip,hc]

private def capSmoothTestGraph (i : Fin 3) : Set (C(capClosed,ℝ) × C(capClosed,ℝ)) :=
  { v | ∃ (φ : E₃ → ℝ) (hφ : ContDiff ℝ ∞ φ), HasCompactSupport φ ∧
    tsupport φ ⊆ capBall ∧
    v = (restrictSmoothTestToCompactCap φ hφ.continuous,
      restrictSmoothTestToCompactCap (fun x => fderiv ℝ φ x (capBasis i))
        ((hφ.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const).continuous) }

private theorem capPackedTest_integrable {T : Type} [NormedAddCommGroup T]
    [NormedSpace ℝ T] {u : E₃ → T} (hu : Integrable u capVolume) (v : C(capClosed,ℝ)) :
    Integrable (fun x => v (capClip x) • u x) capVolume := by
  refine (hu.norm.const_mul ‖v‖).mono' ?_ ?_
  · exact (v.continuous.measurable.comp capClip_measurable).aestronglyMeasurable.smul
      hu.aestronglyMeasurable
  · exact Filter.Eventually.of_forall fun x => by
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_right (ContinuousMap.norm_coe_le_norm _ _) (norm_nonneg _)

private def capPackedTestCLM {T : Type} [NormedAddCommGroup T]
    [NormedSpace ℝ T] [CompleteSpace T] (u : E₃ → T) (hu : Integrable u capVolume) :
    C(capClosed,ℝ) →L[ℝ] T :=
  LinearMap.mkContinuous
    { toFun := fun v => ∫ x : E₃, v (capClip x) • u x ∂capVolume
      map_add' := by
        intro v w
        simp only [ContinuousMap.add_apply,add_smul]
        exact integral_add (capPackedTest_integrable hu v) (capPackedTest_integrable hu w)
      map_smul' := by
        intro a v
        simp only [ContinuousMap.smul_apply,smul_eq_mul,mul_smul,RingHom.id_apply]
        exact integral_smul a _ }
    (∫ x : E₃, ‖u x‖ ∂capVolume) (by
      intro v
      change ‖∫ x : E₃, v (capClip x) • u x ∂capVolume‖ ≤
        (∫ x : E₃, ‖u x‖ ∂capVolume) * ‖v‖
      calc
        _ ≤ ∫ x : E₃, ‖v (capClip x) • u x‖ ∂capVolume := norm_integral_le_integral_norm _
        _ ≤ ∫ x : E₃, ‖v‖ * ‖u x‖ ∂capVolume :=
          integral_mono_ae (capPackedTest_integrable hu v).norm (hu.norm.const_mul ‖v‖)
            (Filter.Eventually.of_forall fun x => by
              change ‖v (capClip x) • u x‖ ≤ ‖v‖ * ‖u x‖
              rw [norm_smul]
              exact mul_le_mul_of_nonneg_right (ContinuousMap.norm_coe_le_norm _ _) (norm_nonneg _))
        _ = _ := by rw [integral_const_mul,mul_comm])

private theorem capPackedTestCLM_reads_original_test {T : Type} [NormedAddCommGroup T]
    [NormedSpace ℝ T] [CompleteSpace T] {u : E₃ → T} (hu : Integrable u capVolume)
    (φ : E₃ → ℝ) (hφ : Continuous φ) :
    capPackedTestCLM u hu (restrictSmoothTestToCompactCap φ hφ) =
      ∫ x : E₃, φ x • u x ∂capVolume := by
  change (∫ x : E₃, restrictSmoothTestToCompactCap φ hφ (capClip x) • u x ∂capVolume) = _
  exact integral_congr_ae ((compactCapRestriction_ae hφ).mono fun x hx =>
    congrArg (fun a : ℝ => a • u x) hx)

/-- The true test graph is second countable as a subspace of compact continuous
pairs. One countable family works for every integrable pair of *actual* slices. -/
private theorem actualCapWeakRows_are_detected_by_a_countable_native_test_graph
    (i : Fin 3) :
    ∃ A : Set (capSmoothTestGraph i), A.Countable ∧
      ∀ {T : Type} [NormedAddCommGroup T] [NormedSpace ℝ T] [CompleteSpace T]
        (u d : E₃ → T) (hu : Integrable u capVolume) (hd : Integrable d capVolume),
        (∀ v ∈ A, capPackedTestCLM d hd v.val.1 + capPackedTestCLM u hu v.val.2 = 0) →
        ActualCapWeakRow u d i := by
  have hex : ∃ A : Set (capSmoothTestGraph i), A.Countable ∧ Dense A :=
    TopologicalSpace.SeparableSpace.exists_countable_dense
  obtain ⟨A,hA,hDense⟩ := hex
  refine ⟨A,hA,?_⟩
  intro T _ _ _ u d hu hd hZero
  let F : capSmoothTestGraph i → T := fun v =>
    capPackedTestCLM d hd v.val.1 + capPackedTestCLM u hu v.val.2
  have hF : Continuous F :=
    ((capPackedTestCLM d hd).continuous.comp (continuous_fst.comp continuous_subtype_val)).add
      ((capPackedTestCLM u hu).continuous.comp (continuous_snd.comp continuous_subtype_val))
  have hAll : ∀ v : capSmoothTestGraph i, F v = 0 := by
    intro v
    have hClosed : IsClosed {v | F v = 0} := isClosed_eq hF continuous_const
    exact (closure_minimal hZero hClosed) (hDense v)
  intro φ hφ hK hB
  let Dφ : E₃ → ℝ := fun x => fderiv ℝ φ x (capBasis i)
  have hDφ : Continuous Dφ := ((hφ.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const).continuous
  let test : capSmoothTestGraph i :=
    ⟨(restrictSmoothTestToCompactCap φ hφ.continuous,
      restrictSmoothTestToCompactCap Dφ hDφ),⟨φ,hφ,hK,hB,rfl⟩⟩
  have hz := hAll test
  change capPackedTestCLM d hd (restrictSmoothTestToCompactCap φ hφ.continuous) +
    capPackedTestCLM u hu (restrictSmoothTestToCompactCap Dφ hDφ) = 0 at hz
  rw [capPackedTestCLM_reads_original_test,capPackedTestCLM_reads_original_test] at hz
  exact eq_neg_of_add_eq_zero_left hz

/- Main B2811 draft. The product time is artificial. Neither its location
nor the conclusion below chooses another physical radius of the source sphere. -/
abbrev actualSlabCut : Set ℝ := Set.Ioo (- (1/2:ℝ)) (1/2)
abbrev actualSlabTimeVolume : Measure ℝ := volume.restrict actualSlabCut
abbrev actualSlabProductVolume : Measure (ℝ × E₃) := actualSlabTimeVolume.prod capVolume
abbrev actualRestrictedSlab : Set E4 := actualSlabCoordinates ⁻¹' (actualSlabCut ×ˢ capBall)
abbrev actualUnitBallVolume : Measure E4 := OriginalMetricNormalZeroGraphHasItsActualP2Estimate.μ

private theorem actualSlabCut_volume_one : actualSlabTimeVolume Set.univ = 1 := by
  rw [Measure.restrict_apply MeasurableSet.univ,univ_inter,Real.volume_Ioo]
  norm_num

private theorem actualRestrictedSlab_measurable : MeasurableSet actualRestrictedSlab :=
  (measurableSet_Ioo.prod Metric.isOpen_ball.measurableSet).preimage actualSlabCoordinates.measurable

private theorem actualSlab_squared_norm (z : E4) :
    ‖z‖ ^ 2 = (actualSlabCoordinates z).1 ^ 2 + ‖(actualSlabCoordinates z).2‖ ^ 2 := by
  rw [actualSlabCoordinates_apply]
  have hOuter : ‖z‖ ^ 2 = ∑ i : Fin 4, z i * z i := by
    rw [← real_inner_self_eq_norm_sq z,PiLp.inner_apply]; rfl
  have hInner := sourceEuclideanCoordinates_pairing (actualSlabSpatialProjection z) (actualSlabSpatialProjection z)
  rw [real_inner_self_eq_norm_sq] at hInner
  rw [hOuter,Fin.sum_univ_succ,pow_two,← hInner]
  rfl

private theorem actualRestrictedSlab_inside_true_ball :
    actualRestrictedSlab ⊆ Metric.ball (0:E4) 1 := by
  intro z hz
  have ht : |(actualSlabCoordinates z).1| < (1/2:ℝ) := abs_lt.mpr hz.1
  have hx : ‖(actualSlabCoordinates z).2‖ < (1/2:ℝ) := by
    simpa only [capBall,Metric.mem_ball,dist_zero_right] using hz.2
  have ht2 := (sq_lt_sq₀ (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 1/2)).2 ht
  have hx2 := (sq_lt_sq₀ (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 1/2)).2 hx
  have hz2 : ‖z‖ ^ 2 < (1:ℝ) ^ 2 := by
    rw [actualSlab_squared_norm z]
    rw [sq_abs] at ht2
    linarith only [ht2,hx2]
  simpa only [Metric.mem_ball,dist_zero_right] using
    (sq_lt_sq₀ (norm_nonneg z) (by norm_num : (0:ℝ) ≤ 1)).1 hz2

private theorem actualRestrictedSlab_coordinates_measurePreserving :
    MeasurePreserving actualSlabCoordinates
      (volume.restrict actualRestrictedSlab) actualSlabProductVolume := by
  have hS : MeasurableSet (actualSlabCut ×ˢ capBall) :=
    measurableSet_Ioo.prod Metric.isOpen_ball.measurableSet
  have h := actualSlabCoordinates_measurePreserving.restrict_preimage hS
  rw [← Measure.prod_restrict] at h
  exact h

private theorem actualRestrictedSlab_measure_le :
    (volume : Measure E4).restrict actualRestrictedSlab ≤ actualUnitBallVolume :=
  Measure.restrict_mono actualRestrictedSlab_inside_true_ball le_rfl

private def readActualCapSlice {T : Type} (f : E4 → T) (τ : ℝ) (x : E₃) : T :=
  f (actualSlabCoordinates.symm (τ,x))

private theorem actualSlab_inverse_measurePreserving :
    MeasurePreserving actualSlabCoordinates.symm actualSlabProductVolume
      (volume.restrict actualRestrictedSlab) :=
  actualRestrictedSlab_coordinates_measurePreserving.symm actualSlabCoordinates

private def actualSlabTimeProjection : E4 →L[ℝ] ℝ := EuclideanSpace.proj 0

private theorem actualSlabTimeProjection_succ (i : Fin 3) :
    actualSlabTimeProjection (S4StereographicMetric.basis i.succ) = 0 := by
  simp [actualSlabTimeProjection,S4StereographicMetric.basis]

private theorem actualSlabCoordinates_continuous : Continuous actualSlabCoordinates := by
  change Continuous (fun z : E4 => (actualSlabTimeProjection z,actualSlabSpatialProjection z))
  exact actualSlabTimeProjection.continuous.prodMk actualSlabSpatialProjection.continuous

private def actualSlabTensorTest (η : ℝ → ℝ) (φ : E₃ → ℝ) (z : E4) : ℝ :=
  η (actualSlabTimeProjection z) * φ (actualSlabSpatialProjection z)

private theorem actualSlabTensorTest_smooth {η : ℝ → ℝ} {φ : E₃ → ℝ}
    (hη : ContDiff ℝ ∞ η) (hφ : ContDiff ℝ ∞ φ) :
    ContDiff ℝ ∞ (actualSlabTensorTest η φ) :=
  (hη.comp actualSlabTimeProjection.contDiff).mul (hφ.comp actualSlabSpatialProjection.contDiff)

private theorem actualSlabTensorTest_support {η : ℝ → ℝ} {φ : E₃ → ℝ}
    (hη : tsupport η ⊆ actualSlabCut) (hφ : tsupport φ ⊆ capBall) :
    tsupport (actualSlabTensorTest η φ) ⊆ actualRestrictedSlab := by
  have hc : IsClosed (actualSlabCoordinates ⁻¹' (tsupport η ×ˢ tsupport φ)) :=
    (isClosed_closure.prod isClosed_closure).preimage actualSlabCoordinates_continuous
  refine (closure_minimal ?_ hc).trans ?_
  · intro z hz
    have hm : η (actualSlabTimeProjection z) * φ (actualSlabSpatialProjection z) ≠ 0 := hz
    exact ⟨subset_closure (left_ne_zero_of_mul hm),subset_closure (right_ne_zero_of_mul hm)⟩
  · intro z hz
    exact ⟨hη hz.1,hφ hz.2⟩

private theorem actualSlabTensorTest_hasCompactSupport {η : ℝ → ℝ} {φ : E₃ → ℝ}
    (hη : tsupport η ⊆ actualSlabCut) (hφ : tsupport φ ⊆ capBall) :
    HasCompactSupport (actualSlabTensorTest η φ) :=
  (isCompact_closedBall (0:E4) 1).of_isClosed_subset isClosed_closure
    ((actualSlabTensorTest_support hη hφ).trans
      (actualRestrictedSlab_inside_true_ball.trans Metric.ball_subset_closedBall))

private theorem actualSlabTensorTest_succ_direction {η : ℝ → ℝ} {φ : E₃ → ℝ}
    (hη : ContDiff ℝ ∞ η) (hφ : ContDiff ℝ ∞ φ) (z : E4) (i : Fin 3) :
    fderiv ℝ (actualSlabTensorTest η φ) z (S4StereographicMetric.basis i.succ) =
      η (actualSlabTimeProjection z) * fderiv ℝ φ (actualSlabSpatialProjection z) (capBasis i) := by
  have hDη := HasFDerivAt.comp (f := ⇑actualSlabTimeProjection) (g := η) z
    ((hη.differentiable (by simp) _).hasFDerivAt) actualSlabTimeProjection.hasFDerivAt
  have hDφ := HasFDerivAt.comp (f := ⇑actualSlabSpatialProjection) (g := φ) z
    ((hφ.differentiable (by simp) _).hasFDerivAt) actualSlabSpatialProjection.hasFDerivAt
  have hD := (hDη.mul hDφ).fderiv
  change fderiv ℝ ((η ∘ actualSlabTimeProjection) * (φ ∘ actualSlabSpatialProjection)) z _ = _
  rw [hD]
  simp [actualSlabTimeProjection_succ,spatialProjection_space_axis]

private theorem actual_integral_trim_to_slab {T : Type} [NormedAddCommGroup T]
    [NormedSpace ℝ T] (f : E4 → T) (hf : Function.support f ⊆ actualRestrictedSlab) :
    (∫ z : E4, f z ∂actualUnitBallVolume) =
      ∫ z : E4, f z ∂(volume.restrict actualRestrictedSlab) := by
  have hshape : actualUnitBallVolume.restrict actualRestrictedSlab =
      (volume : Measure E4).restrict actualRestrictedSlab := by
    change ((volume : Measure E4).restrict (Metric.ball 0 1)).restrict actualRestrictedSlab =
      (volume : Measure E4).restrict actualRestrictedSlab
    rw [Measure.restrict_restrict actualRestrictedSlab_measurable,
      inter_eq_left.2 actualRestrictedSlab_inside_true_ball]
  rw [← hshape, ← integral_indicator actualRestrictedSlab_measurable]
  congr 1
  funext z
  by_cases hz : z ∈ actualRestrictedSlab
  · rw [Set.indicator_of_mem hz]
  · have hfz : f z = 0 := by
      by_contra h
      exact hz (hf h)
    rw [Set.indicator_of_notMem hz,hfz]

private def ActualBallRawSpatialWeakRow {T : Type} [NormedAddCommGroup T]
    [NormedSpace ℝ T] (u d : E4 → T) (i : Fin 3) : Prop :=
  ∀ (ψ : E4 → ℝ), ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
    tsupport ψ ⊆ Metric.ball 0 1 →
    (∫ z : E4, ψ z • d z ∂actualUnitBallVolume) =
      -(∫ z : E4, fderiv ℝ ψ z (S4StereographicMetric.basis i.succ) • u z ∂actualUnitBallVolume)

private theorem actualSlab_capProduct_aemeasurable_mem :
    ∀ᵐ z ∂actualSlabProductVolume, z.2 ∈ capBall := by
  unfold actualSlabProductVolume
  rw [Measure.prod_restrict]
  filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ).prod (volume : Measure E₃))
    (measurableSet_Ioo.prod Metric.isOpen_ball.measurableSet)] with z hz
  exact hz.2

private theorem integrable_product_test_on_actualCap {T : Type} [NormedAddCommGroup T]
    [NormedSpace ℝ T] {w : ℝ × E₃ → T} (hw : Integrable w actualSlabProductVolume)
    {φ : E₃ → ℝ} (hφ : Continuous φ) :
    Integrable (fun z => φ z.2 • w z) actualSlabProductVolume := by
  obtain ⟨M,hM⟩ := (isCompact_closedBall (0:E₃) (1/2:ℝ)).exists_bound_of_continuousOn hφ.continuousOn
  refine (hw.norm.const_mul M).mono' ?_ ?_
  · exact (hφ.measurable.comp measurable_snd).aestronglyMeasurable.smul hw.aestronglyMeasurable
  · filter_upwards [actualSlab_capProduct_aemeasurable_mem] with z hz
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_right (hM _ (Metric.ball_subset_closedBall hz)) (norm_nonneg _)

private theorem actualSlab_test_integral_transport {T : Type} [NormedAddCommGroup T]
    [NormedSpace ℝ T] [CompleteSpace T] {u : E4 → T} (hu : Integrable u actualUnitBallVolume)
    {η : ℝ → ℝ} {φ : E₃ → ℝ} (hη : ContDiff ℝ ∞ η) (hφ : ContDiff ℝ ∞ φ)
    (hηS : tsupport η ⊆ actualSlabCut) (hφS : tsupport φ ⊆ capBall) :
    (∫ z : E4, actualSlabTensorTest η φ z • u z ∂actualUnitBallVolume) =
      ∫ τ : ℝ, η τ • (∫ x : E₃, φ x • readActualCapSlice u τ x ∂capVolume) ∂actualSlabTimeVolume := by
  let psi := actualSlabTensorTest η φ
  have htrim : Function.support (fun z => psi z • u z) ⊆ actualRestrictedSlab := by
    intro z hz
    have hp : z ∈ Function.support psi := by
      intro hc
      exact hz (by change psi z • u z = 0; rw [hc,zero_smul])
    exact actualSlabTensorTest_support hηS hφS (subset_closure hp)
  rw [actual_integral_trim_to_slab _ htrim]
  let w : ℝ × E₃ → T := fun z => φ z.2 • readActualCapSlice u z.1 z.2
  have hread : Integrable (fun z : ℝ×E₃ => readActualCapSlice u z.1 z.2) actualSlabProductVolume :=
    actualSlab_inverse_measurePreserving.integrable_comp_of_integrable (hu.mono_measure actualRestrictedSlab_measure_le)
  have hw : Integrable w actualSlabProductVolume := integrable_product_test_on_actualCap hread hφ.continuous
  have hInt : Integrable (fun z : ℝ × E₃ => η z.1 • w z) actualSlabProductVolume := by
    obtain ⟨M,hM⟩ := (isCompact_Icc (a := -(1/2:ℝ)) (b := 1/2)).exists_bound_of_continuousOn
      hη.continuous.continuousOn
    refine (hw.norm.const_mul M).mono' ?_ ?_
    · exact (hη.continuous.measurable.comp measurable_fst).aestronglyMeasurable.smul hw.aestronglyMeasurable
    · unfold actualSlabProductVolume
      rw [Measure.prod_restrict]
      filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ).prod (volume : Measure E₃))
        (measurableSet_Ioo.prod Metric.isOpen_ball.measurableSet)] with z hz
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_right (hM _ (Ioo_subset_Icc_self hz.1)) (norm_nonneg _)
  calc
    _ = ∫ q : ℝ×E₃, η q.1 • w q ∂actualSlabProductVolume := by
      have hMP := actualRestrictedSlab_coordinates_measurePreserving.integral_comp
        actualSlabCoordinates.measurableEmbedding (fun q => η q.1 • w q)
      rw [← hMP]
      apply integral_congr_ae
      exact Filter.Eventually.of_forall (fun z => by
        change psi z • u z = η (actualSlabCoordinates z).1 •
          (φ (actualSlabCoordinates z).2 • u (actualSlabCoordinates.symm (actualSlabCoordinates z)))
        rw [actualSlabCoordinates.symm_apply_apply]
        exact mul_smul _ _ _)
    _ = _ := by rw [integral_prod _ hInt]; simp only [w,integral_smul]

/-- The tested spatial derivative is fixed before excluding its single exceptional
time set. It is upgraded to all spatial tests in the subsequent countable graph step. -/
private theorem actualSlab_one_spatial_test_descends_for_ae_time {T : Type}
    [NormedAddCommGroup T] [NormedSpace ℝ T] [CompleteSpace T]
    {u d : E4 → T} (hu : Integrable u actualUnitBallVolume)
    (hd : Integrable d actualUnitBallVolume) (i : Fin 3)
    (hWeak : ActualBallRawSpatialWeakRow u d i)
    (φ : E₃ → ℝ) (hφ : ContDiff ℝ ∞ φ) (hφS : tsupport φ ⊆ capBall) :
    ∀ᵐ τ ∂actualSlabTimeVolume,
      (∫ x : E₃, φ x • readActualCapSlice d τ x ∂capVolume) =
        -(∫ x : E₃, fderiv ℝ φ x (capBasis i) • readActualCapSlice u τ x ∂capVolume) := by
  let Dφ : E₃ → ℝ := fun x => fderiv ℝ φ x (capBasis i)
  let F : ℝ → T := fun τ =>
    (∫ x : E₃, φ x • readActualCapSlice d τ x ∂capVolume) +
      (∫ x : E₃, Dφ x • readActualCapSlice u τ x ∂capVolume)
  have hDφ : ContDiff ℝ ∞ Dφ := (hφ.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  have hDφS : tsupport Dφ ⊆ capBall := by
    have hbase : Function.support (fderiv ℝ φ) ⊆ tsupport φ := support_fderiv_subset ℝ
    have hsub : Function.support Dφ ⊆ tsupport φ := by
      intro x hx
      apply hbase
      intro hd0
      exact hx (by change fderiv ℝ φ x (capBasis i) = 0; simp [hd0])
    exact (closure_minimal hsub isClosed_closure).trans hφS
  have hintRead {f : E4 → T} (hf : Integrable f actualUnitBallVolume)
      {w : E₃ → ℝ} (hw : Continuous w) :
      Integrable (fun τ => ∫ x : E₃, w x • readActualCapSlice f τ x ∂capVolume)
        actualSlabTimeVolume := by
    have hip : Integrable (fun z : ℝ × E₃ => readActualCapSlice f z.1 z.2) actualSlabProductVolume :=
      actualSlab_inverse_measurePreserving.integrable_comp_of_integrable (hf.mono_measure actualRestrictedSlab_measure_le)
    exact (integrable_product_test_on_actualCap hip hw).integral_prod_left
  have hFa : Integrable F actualSlabTimeVolume :=
    (hintRead hd hφ.continuous).add (hintRead hu hDφ.continuous)
  have hFL : LocallyIntegrableOn F actualSlabCut (volume : Measure ℝ) :=
    (show IntegrableOn F actualSlabCut volume from hFa).locallyIntegrableOn
  have hTestZero : ∀ η : ℝ → ℝ, ContDiff ℝ ∞ η → HasCompactSupport η →
      tsupport η ⊆ actualSlabCut → (∫ τ : ℝ, η τ • F τ ∂volume) = 0 := by
    intro η hη _ hηS
    have hh := hWeak (actualSlabTensorTest η φ) (actualSlabTensorTest_smooth hη hφ)
      (actualSlabTensorTest_hasCompactSupport hηS hφS)
      ((actualSlabTensorTest_support hηS hφS).trans actualRestrictedSlab_inside_true_ball)
    have hDInt : (∫ z : E4, fderiv ℝ (actualSlabTensorTest η φ) z
        (S4StereographicMetric.basis i.succ) • u z ∂actualUnitBallVolume) =
        ∫ z : E4, actualSlabTensorTest η Dφ z • u z ∂actualUnitBallVolume :=
      integral_congr_ae (Filter.Eventually.of_forall fun z =>
        congrArg (fun c : ℝ => c • u z) (actualSlabTensorTest_succ_direction hη hφ z i))
    rw [hDInt,actualSlab_test_integral_transport hd hη hφ hηS hφS,
      actualSlab_test_integral_transport hu hη hDφ hηS hDφS] at hh
    have hηBounds (f : ℝ → T) (hf : Integrable f actualSlabTimeVolume) :
        Integrable (fun τ => η τ • f τ) actualSlabTimeVolume := by
      obtain ⟨M,hM⟩ := (isCompact_Icc (a:= -(1/2:ℝ)) (b:=1/2)).exists_bound_of_continuousOn
        hη.continuous.continuousOn
      refine (hf.norm.const_mul M).mono' (hη.continuous.measurable.aestronglyMeasurable.smul
        hf.aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioo] with τ hτ
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_right (hM _ (Ioo_subset_Icc_self hτ)) (norm_nonneg _)
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s:=actualSlabCut) (f:=fun τ => η τ • F τ)
      (fun τ hτ => by rw [image_eq_zero_of_notMem_tsupport (fun h => hτ (hηS h)),zero_smul])]
    change (∫ τ : ℝ, η τ • F τ ∂actualSlabTimeVolume) = 0
    simp only [F,smul_add]
    rw [integral_add (hηBounds _ (hintRead hd hφ.continuous))
      (hηBounds _ (hintRead hu hDφ.continuous)),hh,neg_add_cancel]
  have hSep := isOpen_Ioo.ae_eq_zero_of_integral_contDiff_smul_eq_zero hFL hTestZero
  rw [ae_restrict_iff' measurableSet_Ioo]
  filter_upwards [hSep] with τ hτ hτin
  exact eq_neg_of_add_eq_zero_left (hτ hτin)

private theorem actualSlab_spatialWeakRow_descends_for_ae_time {T : Type}
    [NormedAddCommGroup T] [NormedSpace ℝ T] [CompleteSpace T]
    {u d : E4 → T} (hu : Integrable u actualUnitBallVolume)
    (hd : Integrable d actualUnitBallVolume) (i : Fin 3)
    (hWeak : ActualBallRawSpatialWeakRow u d i) :
    ∀ᵐ τ ∂actualSlabTimeVolume,
      ActualCapWeakRow (readActualCapSlice u τ) (readActualCapSlice d τ) i := by
  obtain ⟨A,hAc,hA⟩ := actualCapWeakRows_are_detected_by_a_countable_native_test_graph i
  have hintRead (f : E4 → T) (hf : Integrable f actualUnitBallVolume) :
      ∀ᵐ τ ∂actualSlabTimeVolume, Integrable (readActualCapSlice f τ) capVolume := by
    have hip : Integrable (fun z : ℝ × E₃ => readActualCapSlice f z.1 z.2) actualSlabProductVolume :=
      actualSlab_inverse_measurePreserving.integrable_comp_of_integrable (hf.mono_measure actualRestrictedSlab_measure_le)
    exact hip.prod_right_ae
  choose φ hφ hK hS hp using fun v : capSmoothTestGraph i => v.property
  have han : ∀ v : capSmoothTestGraph i, ∀ᵐ τ ∂actualSlabTimeVolume,
      (∫ x : E₃, φ v x • readActualCapSlice d τ x ∂capVolume) =
        -(∫ x : E₃, fderiv ℝ (φ v) x (capBasis i) • readActualCapSlice u τ x ∂capVolume) :=
    fun v => actualSlab_one_spatial_test_descends_for_ae_time hu hd i hWeak (φ v) (hφ v) (hS v)
  have hSim := (ae_ball_iff hAc).2 (fun v _ => han v)
  filter_upwards [hintRead u hu,hintRead d hd,hSim] with τ huτ hdτ hτ
  apply hA _ _ huτ hdτ
  intro v hv
  rw [hp v]
  simp only [capPackedTestCLM_reads_original_test]
  rw [hτ v hv,neg_add_cancel]

/- An exact time selection on the one artificial unit-length interval, after the
original gauge, its weak rows and their native measure have all been transported.
The positive-energy branch uses a single dimensionless combined moment. -/
private theorem actualSlab_one_time_of_two_moments
    (E K₂ K₄ : ℝ≥0∞) (hE : E ≠ ⊤) (hK₂ : K₂ ≠ ⊤) (hK₄ : K₄ ≠ ⊤)
    (hK : 0 < K₂ + K₄) (H₂ H₄ : ℝ → ℝ≥0∞)
    (hm₂ : Measurable H₂) (hm₄ : Measurable H₄)
    (h2 : (∫⁻ τ : ℝ, H₂ τ ∂actualSlabTimeVolume) ≤ K₂ * E)
    (h4 : (∫⁻ τ : ℝ, H₄ τ ∂actualSlabTimeVolume) ≤ K₄ * E^2)
    (good : ℝ → Prop) (hg : ∀ᵐ τ ∂actualSlabTimeVolume, good τ) :
    ∃ τ ∈ actualSlabCut, good τ ∧
      H₂ τ ≤ (2 * (K₂ + K₄)) * E ∧ H₄ τ ≤ (2 * (K₂ + K₄)) * E^2 := by
  have : NeZero actualSlabTimeVolume := ⟨fun h => by
    have hh := actualSlabCut_volume_one
    simp [h] at hh⟩
  have hin : ∀ᵐ τ ∂actualSlabTimeVolume, τ ∈ actualSlabCut :=
    ae_restrict_mem measurableSet_Ioo
  by_cases hE₀ : E = 0
  · have hz2 : (∫⁻ τ : ℝ, H₂ τ ∂actualSlabTimeVolume) = 0 := by
      apply le_antisymm _ bot_le
      simpa [hE₀] using h2
    have hz4 : (∫⁻ τ : ℝ, H₄ τ ∂actualSlabTimeVolume) = 0 := by
      apply le_antisymm _ bot_le
      simpa [hE₀] using h4
    have he₂ := (lintegral_eq_zero_iff hm₂).1 hz2
    have he₄ := (lintegral_eq_zero_iff hm₄).1 hz4
    have hChoice : ∀ᵐ τ ∂actualSlabTimeVolume, τ ∈ actualSlabCut ∧ good τ ∧
        H₂ τ ≤ (2 * (K₂ + K₄)) * E ∧ H₄ τ ≤ (2 * (K₂ + K₄)) * E^2 := by
      filter_upwards [hin,hg,he₂,he₄] with τ hτ hGood hτ₂ hτ₄
      exact ⟨hτ,hGood,hτ₂ ▸ bot_le,hτ₄ ▸ bot_le⟩
    exact hChoice.exists
  · let inv2 : ℝ≥0∞ := E⁻¹
    let inv4 : ℝ≥0∞ := (E^2)⁻¹
    let K := K₂ + K₄
    let S : ℝ → ℝ≥0∞ := fun τ => inv2 * H₂ τ + inv4 * H₄ τ
    have hE2 : E^2 ≠ 0 := pow_ne_zero _ hE₀
    have hE2top : E^2 ≠ ⊤ := ENNReal.pow_ne_top hE
    have hCan₂ : inv2 * E = 1 := by
      dsimp [inv2]
      rw [mul_comm,ENNReal.mul_inv_cancel hE₀ hE]
    have hCan₄ : inv4 * E^2 = 1 := by
      dsimp [inv4]
      rw [mul_comm,ENNReal.mul_inv_cancel hE2 hE2top]
    have hb₂ : (∫⁻ τ, inv2 * H₂ τ ∂actualSlabTimeVolume) ≤ K₂ := by
      rw [lintegral_const_mul inv2 hm₂]
      calc
        _ ≤ inv2 * (K₂ * E) := by gcongr
        _ = K₂ := by rw [mul_left_comm,hCan₂,mul_one]
    have hb₄ : (∫⁻ τ, inv4 * H₄ τ ∂actualSlabTimeVolume) ≤ K₄ := by
      rw [lintegral_const_mul inv4 hm₄]
      calc
        _ ≤ inv4 * (K₄ * E^2) := by gcongr
        _ = K₄ := by rw [mul_left_comm,hCan₄,mul_one]
    have hBound : (∫⁻ τ, S τ ∂actualSlabTimeVolume) ≤ K := by
      have hMeas₂ : Measurable (fun τ => inv2 * H₂ τ) := measurable_const.mul hm₂
      have hSum : (∫⁻ τ, S τ ∂actualSlabTimeVolume) =
          (∫⁻ τ, inv2 * H₂ τ ∂actualSlabTimeVolume) +
            (∫⁻ τ, inv4 * H₄ τ ∂actualSlabTimeVolume) :=
        lintegral_add_left (g := fun τ => inv4 * H₄ τ) hMeas₂
      exact hSum.le.trans (add_le_add hb₂ hb₄)
    have hPick : ∃ τ ∈ actualSlabCut, good τ ∧ S τ ≤ 2*K := by
      by_contra he
      have hLow : ∀ᵐ τ ∂actualSlabTimeVolume, 2*K ≤ S τ := by
        filter_upwards [hin,hg] with τ hτ hgood
        exact (lt_of_not_ge (fun hh => he ⟨τ,hτ,hgood,hh⟩)).le
      have intLow := lintegral_mono_ae hLow
      rw [lintegral_const,actualSlabCut_volume_one,mul_one] at intLow
      have hKfinite : K ≠ ⊤ := ENNReal.add_ne_top.2 ⟨hK₂,hK₄⟩
      have hStrict : K < 2*K := by
        rw [two_mul]
        exact ENNReal.lt_add_right hKfinite hK.ne'
      exact hStrict.not_ge (intLow.trans hBound)
    obtain ⟨τ,hτ,hgood,hS⟩ := hPick
    have h₂ : inv2 * H₂ τ ≤ 2*K := (le_add_right le_rfl).trans hS
    have h₄ : inv4 * H₄ τ ≤ 2*K := (le_add_left le_rfl).trans hS
    refine ⟨τ,hτ,hgood,?_,?_⟩
    · have h : (inv2 * H₂ τ) * E ≤ (2*K)*E := by gcongr
      rw [mul_right_comm inv2 (H₂ τ) E,hCan₂,one_mul] at h
      exact h
    · have h : (inv4 * H₄ τ) * E^2 ≤ (2*K)*E^2 := by gcongr
      rw [mul_right_comm inv4 (H₄ τ) (E^2),hCan₄,one_mul] at h
      exact h

private def actualSlabMoment {T : Type} [NormedAddCommGroup T]
    (p : ℕ) (f : E4 → T) (τ : ℝ) : ℝ≥0∞ :=
  ∫⁻ x : E₃, ‖readActualCapSlice f τ x‖ₑ ^ p ∂capVolume

private theorem actualSlabMoment_measurable {T : Type} [NormedAddCommGroup T]
    [MeasurableSpace T] [BorelSpace T] {f : E4 → T} (hf : Measurable f) (p : ℕ) :
    Measurable (actualSlabMoment p f) :=
  (((hf.comp actualSlabCoordinates.symm.measurable).enorm).pow_const p).lintegral_prod_right'

private theorem actualSlabMoment_integral_le {T : Type} [NormedAddCommGroup T]
    [MeasurableSpace T] [BorelSpace T] {f : E4 → T} (hf : Measurable f) (p : ℕ) :
    (∫⁻ τ : ℝ, actualSlabMoment p f τ ∂actualSlabTimeVolume) ≤
      ∫⁻ z : E4, ‖f z‖ₑ ^ p ∂actualUnitBallVolume := by
  let M : E4 → ℝ≥0∞ := fun z => ‖f z‖ₑ ^ p
  have hM : Measurable M := (hf.enorm.pow_const p)
  calc
    _ = ∫⁻ q : ℝ × E₃, M (actualSlabCoordinates.symm q) ∂actualSlabProductVolume :=
      (lintegral_prod _ (hM.comp actualSlabCoordinates.symm.measurable).aemeasurable).symm
    _ = ∫⁻ z : E4, M z ∂(volume.restrict actualRestrictedSlab) :=
      actualSlab_inverse_measurePreserving.lintegral_comp hM
    _ ≤ _ := lintegral_mono' actualRestrictedSlab_measure_le le_rfl

private theorem memLp_natural_power_as_actual_lintegral {α T : Type}
    [MeasurableSpace α] [NormedAddCommGroup T] {ν : Measure α} {f : α → T}
    (p : ℕ) (hp : p ≠ 0) (hf : MemLp f p ν) :
    ENNReal.ofReal (‖hf.toLp f‖ ^ p) = ∫⁻ x : α, ‖f x‖ₑ ^ p ∂ν := by
  rw [Lp.norm_toLp,ENNReal.ofReal_pow (ENNReal.toReal_nonneg),
    ENNReal.ofReal_toReal hf.eLpNorm_ne_top,
    eLpNorm_eq_lintegral_rpow_enorm_toReal (by exact_mod_cast hp) (by simp) hf.aestronglyMeasurable,
    ENNReal.toReal_natCast]
  simp_rw [ENNReal.rpow_natCast]
  rw [← ENNReal.rpow_natCast,← ENNReal.rpow_mul]
  have he : (1 / (p:ℝ)) * p = 1 := by field_simp [show (p:ℝ) ≠ 0 from Nat.cast_ne_zero.mpr hp]
  rw [he,ENNReal.rpow_one]

private theorem lpSlot_moment_as_actual_lintegral {α T : Type}
    [MeasurableSpace α] [NormedAddCommGroup T] {ν : Measure α}
    (p : ℕ) (hp : p ≠ 0) [Fact (1 ≤ (p:ℝ≥0∞))] (f : Lp T p ν) :
    (∫⁻ x : α, ‖f x‖ₑ ^ p ∂ν) = ENNReal.ofReal (‖f‖ ^ p) := by
  rw [← memLp_natural_power_as_actual_lintegral p hp (Lp.memLp f),Lp.toLp_coeFn]

private theorem actualSlab_ae_spatial_lp_slice {T : Type}
    [NormedAddCommGroup T] [MeasurableSpace T] [BorelSpace T] [SecondCountableTopology T]
    {f : E4 → T} (hf : Measurable f) (p : ℕ) (hp : p ≠ 0)
    (hfp : MemLp f p actualUnitBallVolume) :
    ∀ᵐ τ ∂actualSlabTimeVolume, MemLp (readActualCapSlice f τ) p capVolume := by
  have hfMom := actualSlabMoment_measurable hf p
  have hFinite : (∫⁻ τ, actualSlabMoment p f τ ∂actualSlabTimeVolume) < ⊤ := by
    exact (actualSlabMoment_integral_le hf p).trans_lt (by
      rw [← memLp_natural_power_as_actual_lintegral p hp hfp]
      exact ENNReal.ofReal_lt_top)
  refine (ae_lt_top hfMom hFinite.ne).mono ?_
  intro τ hτ
  have hMeas : Measurable (readActualCapSlice f τ) :=
    hf.comp (actualSlabCoordinates.symm.measurable.comp (measurable_const.prodMk measurable_id))
  have hp0 : (↑p : ℝ≥0∞) ≠ 0 := by exact_mod_cast hp
  have hpT : (↑p : ℝ≥0∞) ≠ ⊤ := by simp
  have hSM : AEStronglyMeasurable (readActualCapSlice f τ) capVolume := hMeas.aestronglyMeasurable
  have hFin : eLpNorm (readActualCapSlice f τ) p capVolume < ⊤ := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hpT hSM, ENNReal.toReal_natCast]
    simp_rw [ENNReal.rpow_natCast]
    exact ENNReal.rpow_lt_top_of_nonneg (by positivity) hτ.ne
  exact hFin

private theorem actualSlab_ae_product_to_same_cap {P : E4 → Prop}
    (hP : ∀ᵐ z ∂actualUnitBallVolume, P z) :
    ∀ᵐ τ ∂actualSlabTimeVolume, ∀ᵐ x ∂capVolume, P (actualSlabCoordinates.symm (τ,x)) := by
  have hf := ae_mono actualRestrictedSlab_measure_le hP
  have hp := actualSlab_inverse_measurePreserving.quasiMeasurePreserving.ae hf
  exact Measure.ae_ae_of_ae_prod hp

private theorem actualGaugeValues_have_their_true_signed_first_row
    (U : SU2) (a A : V) (P : Matrix2)
    (h : matrixRead a =
      OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature.transformedValue U A P) :
    P = (U:Matrix2) * matrixRead A - matrixRead a * (U:Matrix2) := by
  have hinv : ((U⁻¹ : SU2) : Matrix2) * (U:Matrix2) = 1 :=
    congrArg (fun W : SU2 => (W:Matrix2)) (inv_mul_cancel U)
  have hRight := congrArg (fun M : Matrix2 => M * (U:Matrix2)) h
  unfold OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature.transformedValue at hRight
  simp only [sub_mul,mul_assoc,hinv,mul_one] at hRight
  apply eq_sub_of_add_eq
  rw [add_comm,hRight]
  abel

open OriginalMetricNormalZeroGraphHasItsActualP2Estimate
  (ClosedBall Sphere MetricField)
open OriginalUnitBallP3FirstJetsDescendToTheirActualP2Trace (Jet actualTraceGraph)
open OriginalBallMetricsShareTheSameNormalGraphsAndCriticalValues
  (BoundaryTrace sameTraceRead)
open OriginalBallMetricChoicesShareTheirActualFirstRows (physicalCoefficientRows normalFromGram)
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature
  (the_original_adjoint_rows_read_the_same_unitary_matrix actualGaugeRows curvatureRow)
open OriginalSmallEnergyCoulombDilationBranchIsActuallyClosed (GaugeJet)
open OriginalSmoothDilationGaugeHasItsActualUniformMatrixJets (direction)
open OriginalOrthogonalPullbackKeepsItsActualWeakJets (rotationEntry)
open OriginalUnitBallConnectionDilationKeepsItsActualCurvatureAndEnergy
  (originalCurvature originalBallCurvatureEnergy)

local instance : MeasurableSpace V := borel V
local instance : BorelSpace V := ⟨rfl⟩
local instance : Fact (1 ≤ (3:ℝ≥0∞)) := ⟨by norm_num⟩
local instance : Fact (1 ≤ (12:ℝ≥0∞)) := ⟨by norm_num⟩
local instance : IsFiniteMeasure actualUnitBallVolume := ⟨by
  change ((volume : Measure E4).restrict (Metric.ball 0 1)) Set.univ < ⊤
  rw [Measure.restrict_apply MeasurableSet.univ,univ_inter]
  exact (measure_mono Metric.ball_subset_closedBall).trans_lt ((isCompact_closedBall (0:E4) 1).measure_lt_top)⟩
local instance : IsFiniteMeasure capVolume := ⟨by
  rw [Measure.restrict_apply MeasurableSet.univ,univ_inter]
  exact (measure_mono Metric.ball_subset_closedBall).trans_lt
    ((isCompact_closedBall (0:E₃) (1/2:ℝ)).measure_lt_top)⟩

private def B2811_flat : MetricField := fun _ => 1
private def B2811_weight : E4 → ℝ := fun _ => 1

private theorem B2811_flat_actual_coefficients :
    physicalCoefficientRows B2811_flat B2811_weight B2811_flat (normalFromGram B2811_flat) := by
  refine ⟨contDiff_const, fun _ _ => contDiff_const, fun _ _ => ?_, fun _ => rfl⟩
  change (0 : ℝ) < 1 ∧ 1 = Real.sqrt (1 : Matrix (Fin 4) (Fin 4) ℝ).det ∧
    (1 : Matrix (Fin 4) (Fin 4) ℝ) = (1 : ℝ) • (1 : Matrix (Fin 4) (Fin 4) ℝ)⁻¹
  simp

private theorem B2811_identity_rotation_entry :
    rotationEntry (LinearIsometryEquiv.refl ℝ E4) = (1 : Matrix (Fin 4) (Fin 4) ℝ) := by
  ext i j
  simp [rotationEntry, S4StereographicMetric.basis, EuclideanSpace.inner_single_left,
    Matrix.one_apply, PiLp.single_apply]

private theorem B2811_identity_adjoint (v : V) : actualAd (1 : SU2) v = v := by
  have h := the_original_adjoint_rows_read_the_same_unitary_matrix
  apply h.1
  simpa using h.2.2.2.2 (1 : SU2) v

private theorem B2811_trivial_rotation_flat_invariance (x : E4) (i j : Fin 4) :
    B2811_flat (LinearIsometryEquiv.refl ℝ E4 x) i j =
      ∑ a : Fin 4, ∑ b : Fin 4,
        rotationEntry (LinearIsometryEquiv.refl ℝ E4) i a *
          B2811_flat x a b * rotationEntry (LinearIsometryEquiv.refl ℝ E4) j b := by
  classical
  rw [B2811_identity_rotation_entry]
  simp only [B2811_flat, Matrix.one_apply]
  by_cases hij : i = j
  · subst j
    simp [Finset.sum_ite_eq, Finset.sum_ite_eq']
  · simp [Finset.sum_ite_eq, Finset.sum_ite_eq',hij]

private theorem B2811_trivial_rotation_original_connection
    (A : Fin 4 → E4 → V) (x : E4) (i : Fin 4) :
    A i x = ∑ j : Fin 4, rotationEntry (LinearIsometryEquiv.refl ℝ E4) j i •
      actualAd (1 : SU2)⁻¹ (A j (LinearIsometryEquiv.refl ℝ E4 x)) := by
  simp [B2811_identity_rotation_entry, Matrix.one_apply, B2811_identity_adjoint]

private theorem B2811_slab_energy_below_same_threshold
    (p : S3) (B : IntrinsicOneFormCoefficients)
    {R : ℝ} (hR : 0 < R)
    (hE : actualRoundCurvatureMass B < ENNReal.ofReal ((R/4)^2))
    (hSlab : originalBallCurvatureEnergy B2811_flat B2811_weight (actualSlabConnection p B) 1 ≤
      (10:ℝ≥0∞) * actualRoundCurvatureMass B) :
    originalBallCurvatureEnergy B2811_flat B2811_weight (actualSlabConnection p B) 1 <
      ENNReal.ofReal (R^2) := by
  have hLt' : actualRoundCurvatureMass B * (10:ℝ≥0∞) <
      ENNReal.ofReal ((R/4)^2) * 10 :=
    ENNReal.mul_lt_mul_left (show (10:ℝ≥0∞) ≠ 0 by norm_num)
      (show (10:ℝ≥0∞) ≠ ⊤ by simp) hE
  have hLt : (10:ℝ≥0∞) * actualRoundCurvatureMass B <
      (10:ℝ≥0∞) * ENNReal.ofReal ((R/4)^2) := by simpa only [mul_comm] using hLt'
  have hc : (10:ℝ≥0∞) = ENNReal.ofReal 10 := by norm_num
  refine lt_of_le_of_lt hSlab (hLt.trans ?_)
  rw [hc,← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 10)]
  exact (ENNReal.ofReal_lt_ofReal_iff (sq_pos_of_pos hR)).2
    (by nlinarith only [sq_pos_of_pos hR])

private theorem B2811_same_u_measurable_l2_spatial_rows
    (v : GaugeJet) (U : E4 → SU2) (i : Fin 3)
    (hw : OriginalUnitBallSecondWeakJetsHaveTheirActualSymmetry.weakJet v)
    (hU : Measurable U)
    (hSame : (fun x => v.1 x) =ᵐ[actualUnitBallVolume] fun x => (U x : Matrix2)) :
    (∀ᵐ τ ∂actualSlabTimeVolume,
      MemLp (fun x => ((readActualCapSlice (T := SU2) U τ x : SU2) : Matrix2)) 2 capVolume) ∧
    (∀ᵐ τ ∂actualSlabTimeVolume,
      ActualCapWeakRow (fun x => ((readActualCapSlice (T := SU2) U τ x : SU2) : Matrix2))
        (readActualCapSlice (v.2.1 i.succ) τ) i) := by
  have h3 : MemLp (fun x => (U x : Matrix2)) 3 actualUnitBallVolume := (Lp.memLp v.1).ae_eq hSame
  have h₂ := h3.mono_exponent (by norm_num : (2:ℝ≥0∞) ≤ 3)
  have hUmat : Measurable (fun x => (U x : Matrix2)) := measurable_subtype_coe.comp hU
  constructor
  · exact actualSlab_ae_spatial_lp_slice hUmat 2 (by decide) h₂
  · apply actualSlab_spatialWeakRow_descends_for_ae_time (h₂.integrable (by norm_num))
      ((Lp.memLp (v.2.1 i.succ)).integrable (by norm_num)) i
    intro φ hφ hK hB
    have hh := hw.1 i.succ φ hφ hK hB
    refine hh.trans ?_
    congr 1
    apply integral_congr_ae
    exact hSame.mono fun z hz => congrArg ((fderiv ℝ φ z (S4StereographicMetric.basis i.succ)) • ·) hz

private theorem B2811_same_cap_H2_mixed_spatial_rows
    (v : GaugeJet)
    (hw : OriginalUnitBallSecondWeakJetsHaveTheirActualSymmetry.weakJet v) (i j : Fin 3) :
    ∀ᵐ τ ∂actualSlabTimeVolume,
      ActualCapWeakRow (readActualCapSlice (v.2.1 j.succ) τ)
        (readActualCapSlice (v.2.2 j.succ i.succ) τ) i :=
  actualSlab_spatialWeakRow_descends_for_ae_time
    ((Lp.memLp (v.2.1 j.succ)).integrable (by norm_num))
    ((Lp.memLp (v.2.2 j.succ i.succ)).integrable (by norm_num)) i (hw.2 j.succ i.succ)

private theorem B2811_same_cap_H1_spatial_rows
    (a : Fin 4 → Jet 2) (hA : ∀ i, OriginalUnitBallP3FirstJetsDescendToTheirActualP2Trace.weakJet (a i))
    (i j : Fin 3) :
    ∀ᵐ τ ∂actualSlabTimeVolume,
      ActualCapWeakRow (readActualCapSlice (a j.succ).1 τ)
        (readActualCapSlice ((a j.succ).2 i.succ) τ) i := by
  apply actualSlab_spatialWeakRow_descends_for_ae_time
    ((Lp.memLp (a j.succ).1).integrable (by norm_num))
    ((Lp.memLp ((a j.succ).2 i.succ)).integrable (by norm_num)) i
  intro φ hφ hK hB
  exact hA j.succ φ hφ hK hB i.succ

private abbrev B2811_QuadraticSlot := Fin 3 ⊕ (Fin 3 × Fin 3)
/-- Only the original three spatial components and their nine spatial derivatives. -/
private def B2811_actual_quadratic_slot (a : Fin 4 → Jet 2) :
    B2811_QuadraticSlot → Lp V 2 actualUnitBallVolume :=
  Sum.elim (fun i => (a i.succ).1) (fun ij => (a ij.2.succ).2 ij.1.succ)

private theorem B2811_actual_quadratic_slot_norm (a : Fin 4 → Jet 2)
    (s : B2811_QuadraticSlot) : ‖B2811_actual_quadratic_slot a s‖ ≤ ‖a‖ := by
  rcases s with i | ⟨i,j⟩
  · exact (norm_fst_le (a i.succ)).trans (norm_le_pi_norm a i.succ)
  · exact ((norm_le_pi_norm (a j.succ).2 i.succ).trans (norm_snd_le (a j.succ))).trans
      (norm_le_pi_norm a j.succ)

private def B2811_K₂ (C : ℝ) : ℝ := 120*C ^ 2
private def B2811_K₄ (C : ℝ) : ℝ := 300*C ^ 4
private def B2811_good_C (C : ℝ) : ℝ := 1 + 2*(B2811_K₂ C + B2811_K₄ C)

private theorem B2811_uniform_C_estimate (C : ℝ) :
    0 < B2811_good_C C ∧
      2*(B2811_K₂ C + B2811_K₄ C) ≤ B2811_good_C C ^ 2 ∧
      2*(B2811_K₂ C + B2811_K₄ C) ≤ B2811_good_C C ^ 4 := by
  have h : 0 ≤ 2*(B2811_K₂ C + B2811_K₄ C) := by unfold B2811_K₂ B2811_K₄; positivity
  unfold B2811_good_C
  have h₁ : 1 ≤ 1 + 2*(B2811_K₂ C + B2811_K₄ C) := by linarith only [h]
  have h₂ : 1 ≤ (1 + 2*(B2811_K₂ C + B2811_K₄ C)) ^ 2 := by nlinarith only [h,sq_nonneg (2*(B2811_K₂ C+B2811_K₄ C))]
  have hsq : 1 + 2*(B2811_K₂ C + B2811_K₄ C) ≤ (1 + 2*(B2811_K₂ C + B2811_K₄ C)) ^ 2 := by
    nlinarith only [h, sq_nonneg (2*(B2811_K₂ C + B2811_K₄ C))]
  have hfour : (1 + 2*(B2811_K₂ C + B2811_K₄ C)) ^ 2 ≤
      (1 + 2*(B2811_K₂ C + B2811_K₄ C)) ^ 4 := by
    rw [show (4:ℕ) = 2*2 by decide, pow_mul]
    nlinarith only [h₂, sq_nonneg ((1 + 2*(B2811_K₂ C + B2811_K₄ C)) ^ 2 - 1)]
  exact ⟨by linarith only [h],by linarith only [hsq],by linarith only [hsq,hfour]⟩

private theorem B2811_exact_joint_quadratic_quartic_masses
    (a : Fin 4 → Jet 2) (b : Fin 4 → Lp V 4 actualUnitBallVolume)
    {C : ℝ} (hC : 0 < C) {E : ℝ≥0∞} (hE : E ≠ ⊤)
    (hBound : ‖a‖ + ‖b‖ ≤ C * Real.sqrt (10*E.toReal))
    (good : ℝ → Prop) (hg : ∀ᵐ τ ∂actualSlabTimeVolume, good τ) :
    ∃ τ ∈ actualSlabCut, good τ ∧
      (∑ s : B2811_QuadraticSlot, actualSlabMoment 2 (B2811_actual_quadratic_slot a s) τ) ≤
        ENNReal.ofReal ((B2811_good_C C)^2) * E ∧
      (∑ i : Fin 3, actualSlabMoment 4 (b i.succ) τ) ≤
        ENNReal.ofReal ((B2811_good_C C)^4) * E^2 := by
  let H₂ : ℝ → ℝ≥0∞ := fun τ => ∑ s : B2811_QuadraticSlot,
    actualSlabMoment 2 (B2811_actual_quadratic_slot a s) τ
  let H₄ : ℝ → ℝ≥0∞ := fun τ => ∑ i : Fin 3, actualSlabMoment 4 (b i.succ) τ
  have hm₂ (s : B2811_QuadraticSlot) :
      Measurable (actualSlabMoment 2 (B2811_actual_quadratic_slot a s)) :=
    actualSlabMoment_measurable (Lp.stronglyMeasurable _).measurable 2
  have hm₄ (i : Fin 3) : Measurable (actualSlabMoment 4 (b i.succ)) :=
    actualSlabMoment_measurable (Lp.stronglyMeasurable _).measurable 4
  have hH₂ : Measurable H₂ := Finset.measurable_sum _ fun s _ => hm₂ s
  have hH₄ : Measurable H₄ := Finset.measurable_sum _ fun i _ => hm₄ i
  let M : ℝ := C * Real.sqrt (10*E.toReal)
  have hM : 0 ≤ M := mul_nonneg hC.le (Real.sqrt_nonneg _)
  have hM₂ : M^2 = 10*C ^ 2*E.toReal := by
    unfold M
    rw [mul_pow,Real.sq_sqrt (by positivity)]
    ring
  have hM₄ : M^4 = 100*C ^ 4*E.toReal^2 := by
    rw [show (4:ℕ) = 2*2 by decide, pow_mul,hM₂]
    ring
  have hA : ‖a‖ ≤ M := le_trans (le_add_of_nonneg_right (norm_nonneg b)) hBound
  have hB : ‖b‖ ≤ M := le_trans (le_add_of_nonneg_left (norm_nonneg a)) hBound
  have hMoment₂ (s : B2811_QuadraticSlot) :
      (∫⁻ τ, actualSlabMoment 2 (B2811_actual_quadratic_slot a s) τ ∂actualSlabTimeVolume) ≤
        ENNReal.ofReal (M^2) := by
    refine (actualSlabMoment_integral_le (Lp.stronglyMeasurable _).measurable 2).trans ?_
    have : Fact (1 ≤ ((2:ℕ):ℝ≥0∞)) := ⟨by norm_num⟩
    rw [lpSlot_moment_as_actual_lintegral 2 (by decide)]
    exact ENNReal.ofReal_le_ofReal
      (pow_le_pow_left₀ (norm_nonneg _) ((B2811_actual_quadratic_slot_norm a s).trans hA) 2)
  have hMoment₄ (i : Fin 3) :
      (∫⁻ τ, actualSlabMoment 4 (b i.succ) τ ∂actualSlabTimeVolume) ≤
        ENNReal.ofReal (M^4) := by
    refine (actualSlabMoment_integral_le (Lp.stronglyMeasurable _).measurable 4).trans ?_
    have : Fact (1 ≤ ((4:ℕ):ℝ≥0∞)) := ⟨by norm_num⟩
    rw [lpSlot_moment_as_actual_lintegral 4 (by decide)]
    exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) ((norm_le_pi_norm b _).trans hB) 4)
  have h2 : (∫⁻ τ, H₂ τ ∂actualSlabTimeVolume) ≤ ENNReal.ofReal (B2811_K₂ C) * E := by
    unfold H₂
    rw [lintegral_finsetSum _ (fun s _ => hm₂ s)]
    refine (Finset.sum_le_sum (fun s _ => hMoment₂ s)).trans ?_
    rw [Finset.sum_const]
    have hc : Finset.univ.card (α := B2811_QuadraticSlot) = 12 := by decide
    rw [hc,nsmul_eq_mul]
    have hMul : ENNReal.ofReal (M^2) * (12:ℝ≥0∞) = ENNReal.ofReal (M^2*12) := by
      rw [show (12:ℝ≥0∞) = ENNReal.ofReal 12 by norm_num,← ENNReal.ofReal_mul (sq_nonneg M)]
    have hRhs : ENNReal.ofReal (B2811_K₂ C) * E = ENNReal.ofReal (B2811_K₂ C * E.toReal) := by
      rw [ENNReal.ofReal_mul (by unfold B2811_K₂; positivity),ENNReal.ofReal_toReal hE]
    rw [show ((12:ℕ):ℝ≥0∞) = (12:ℝ≥0∞) by norm_num,
      mul_comm (12:ℝ≥0∞),hMul,hRhs,hM₂]
    exact ENNReal.ofReal_le_ofReal (by unfold B2811_K₂; ring_nf; exact le_rfl)
  have h4 : (∫⁻ τ, H₄ τ ∂actualSlabTimeVolume) ≤ ENNReal.ofReal (B2811_K₄ C) * E^2 := by
    unfold H₄
    rw [lintegral_finsetSum _ (fun i _ => hm₄ i)]
    refine (Finset.sum_le_sum (fun i _ => hMoment₄ i)).trans ?_
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    have hMul : ENNReal.ofReal (M^4) * (3:ℝ≥0∞) = ENNReal.ofReal (M^4*3) := by
      rw [show (3:ℝ≥0∞) = ENNReal.ofReal 3 by norm_num,← ENNReal.ofReal_mul (by positivity)]
    have hRhs : ENNReal.ofReal (B2811_K₄ C) * E^2 = ENNReal.ofReal (B2811_K₄ C * E.toReal^2) := by
      rw [ENNReal.ofReal_mul (by unfold B2811_K₄; positivity),ENNReal.ofReal_pow ENNReal.toReal_nonneg,
        ENNReal.ofReal_toReal hE]
    rw [show ((3:ℕ):ℝ≥0∞) = (3:ℝ≥0∞) by norm_num,
      mul_comm (3:ℝ≥0∞),hMul,hRhs,hM₄]
    exact ENNReal.ofReal_le_ofReal (by unfold B2811_K₄; ring_nf; exact le_rfl)
  obtain ⟨τ,hτ,hGood,hτ₂,hτ₄⟩ := actualSlab_one_time_of_two_moments E
    (ENNReal.ofReal (B2811_K₂ C)) (ENNReal.ofReal (B2811_K₄ C)) hE
    ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top (by unfold B2811_K₂ B2811_K₄; positivity)
    H₂ H₄ hH₂ hH₄ h2 h4 good hg
  have hConst (p : ℕ) (hp : 2*(B2811_K₂ C+B2811_K₄ C) ≤ B2811_good_C C ^ p) :
      2 * (ENNReal.ofReal (B2811_K₂ C) + ENNReal.ofReal (B2811_K₄ C)) ≤
        ENNReal.ofReal (B2811_good_C C ^ p) := by
    rw [← ENNReal.ofReal_add (by unfold B2811_K₂; positivity) (by unfold B2811_K₄; positivity),
      show (2:ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
      ← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2)]
    exact ENNReal.ofReal_le_ofReal hp
  have hc := B2811_uniform_C_estimate C
  have hC2 := hConst 2 hc.2.1
  have hC4 := hConst 4 hc.2.2
  exact ⟨τ,hτ,hGood,hτ₂.trans (by gcongr),hτ₄.trans (by gcongr)⟩

private abbrev CapSlot4 := Fin 3
private abbrev MatrixSpatialSlot := Fin 3 ⊕ (Fin 3 × Fin 3)

private def B2811_matrix_spatial_slot (v : GaugeJet) : MatrixSpatialSlot → Lp Matrix2 3 actualUnitBallVolume :=
  Sum.elim (fun i => v.2.1 i.succ) (fun ij => v.2.2 ij.2.succ ij.1.succ)

private theorem B2811_actualLp1st_congr {T : Type} [NormedAddCommGroup T]
    [NormedSpace ℝ T] [CompleteSpace T] {u v d e : E₃ → T} {i : Fin 3}
    (h : ActualCapWeakRow u d i) (hv : u =ᵐ[capVolume] v) (he : d =ᵐ[capVolume] e) :
    ActualCapWeakRow v e i := by
  intro φ hφ hK hB
  have hl := integral_congr_ae (he.mono fun x hx => congrArg (fun z => φ x • z) hx)
  have hr := integral_congr_ae (hv.mono fun x hx => congrArg (fun z => fderiv ℝ φ x (capBasis i) • z) hx)
  rw [← hl,← hr]
  exact h φ hφ hK hB

private theorem B2811_actualLp_phys_curvature_and_gauge_cap
    {p : S3} {B : IntrinsicOneFormCoefficients} {C : ℝ}
    (hC : 0 < C) (hE : actualRoundCurvatureMass B ≠ ⊤)
    (v : GaugeJet) (U : E4 → SU2)
    (a : Fin 4 → Jet 2) (a4 : Fin 4 → Lp V 4 actualUnitBallVolume)
    (hw : OriginalUnitBallSecondWeakJetsHaveTheirActualSymmetry.weakJet v)
    (hU : Measurable U)
    (hUV : (fun z => v.1 z) =ᵐ[actualUnitBallVolume] fun z => (U z : Matrix2))
    (hA : ∀ i, OriginalUnitBallP3FirstJetsDescendToTheirActualP2Trace.weakJet (a i))
    (hA4 : ∀ i, (fun z => a4 i z) =ᵐ[actualUnitBallVolume] fun z => (a i).1 z)
    (hGauge : ∀ᵐ z ∂actualUnitBallVolume, ∀ i : Fin 3,
      v.2.1 i.succ z = (U z : Matrix2) *
        matrixRead (actualSlabConnection p B i.succ z) - matrixRead ((a i.succ).1 z) * (U z : Matrix2))
    (hCurv : ∀ᵐ z ∂actualUnitBallVolume, ∀ i j : Fin 3,
      curvatureRow (fun k => (a k).1 z) (fun i j => (a j).2 i z) i.succ j.succ =
        actualAd (U z) (actualCapCurvature p B i j (actualSlabSpatialProjection z)))
    (hNorm : ‖a‖ + ‖a4‖ ≤ C * Real.sqrt (10 * (actualRoundCurvatureMass B).toReal)) :
    HasActualLocalNativeFourDimensionalGaugeRead (B2811_good_C C) p B := by
  have hMem2 : ∀ᵐ τ ∂actualSlabTimeVolume, ∀ s : B2811_QuadraticSlot,
      MemLp (readActualCapSlice (B2811_actual_quadratic_slot a s) τ) 2 capVolume :=
    (ae_all_iff).2 fun s => actualSlab_ae_spatial_lp_slice
      (Lp.stronglyMeasurable _).measurable 2 (by decide) (Lp.memLp (B2811_actual_quadratic_slot a s))
  have hMem4 : ∀ᵐ τ ∂actualSlabTimeVolume, ∀ i : Fin 3,
      MemLp (readActualCapSlice (a4 i.succ) τ) 4 capVolume :=
    (ae_all_iff).2 fun i => actualSlab_ae_spatial_lp_slice
      (Lp.stronglyMeasurable _).measurable 4 (by decide) (Lp.memLp (a4 i.succ))
  have hMemM : ∀ᵐ τ ∂actualSlabTimeVolume, ∀ s : MatrixSpatialSlot,
      MemLp (readActualCapSlice (B2811_matrix_spatial_slot v s) τ) 2 capVolume := by
    apply (ae_all_iff).2
    intro s
    exact (actualSlab_ae_spatial_lp_slice (Lp.stronglyMeasurable _).measurable 3 (by decide)
      (Lp.memLp (B2811_matrix_spatial_slot v s))).mono fun τ h => h.mono_exponent (by norm_num)
  have hMemU := (B2811_same_u_measurable_l2_spatial_rows v U (0:Fin 3) hw hU hUV).1
  have hUweak : ∀ᵐ τ ∂actualSlabTimeVolume, ∀ i : Fin 3,
      ActualCapWeakRow (fun x => ((readActualCapSlice (T := SU2) U τ x : SU2) : Matrix2))
        (readActualCapSlice (v.2.1 i.succ) τ) i :=
    (ae_all_iff).2 fun i => (B2811_same_u_measurable_l2_spatial_rows v U i hw hU hUV).2
  have hGweak : ∀ᵐ τ ∂actualSlabTimeVolume, ∀ i j : Fin 3,
      ActualCapWeakRow (readActualCapSlice (v.2.1 j.succ) τ)
        (readActualCapSlice (v.2.2 j.succ i.succ) τ) i :=
    (ae_all_iff).2 fun i => (ae_all_iff).2 fun j => B2811_same_cap_H2_mixed_spatial_rows v hw i j
  have hAweak : ∀ᵐ τ ∂actualSlabTimeVolume, ∀ i j : Fin 3,
      ActualCapWeakRow (readActualCapSlice (a j.succ).1 τ)
        (readActualCapSlice ((a j.succ).2 i.succ) τ) i :=
    (ae_all_iff).2 fun i => (ae_all_iff).2 fun j => B2811_same_cap_H1_spatial_rows a hA i j
  have hA4same : ∀ᵐ τ ∂actualSlabTimeVolume, ∀ i : Fin 3,
      readActualCapSlice (a4 i.succ) τ =ᵐ[capVolume] readActualCapSlice (a i.succ).1 τ :=
    (ae_all_iff).2 fun i => actualSlab_ae_product_to_same_cap (hA4 i.succ)
  have hGaugeCap := actualSlab_ae_product_to_same_cap hGauge
  have hCurvCap := actualSlab_ae_product_to_same_cap hCurv
  let Good := fun τ =>
    (∀ s, MemLp (readActualCapSlice (B2811_actual_quadratic_slot a s) τ) 2 capVolume) ∧
    (∀ i : Fin 3, MemLp (readActualCapSlice (a4 i.succ) τ) 4 capVolume) ∧
    (∀ s, MemLp (readActualCapSlice (B2811_matrix_spatial_slot v s) τ) 2 capVolume) ∧
    MemLp (fun x => ((readActualCapSlice (T := SU2) U τ x : SU2) : Matrix2)) 2 capVolume ∧
    (∀ i : Fin 3, ActualCapWeakRow (fun x => ((readActualCapSlice (T := SU2) U τ x : SU2) : Matrix2))
        (readActualCapSlice (v.2.1 i.succ) τ) i) ∧
    (∀ i j : Fin 3, ActualCapWeakRow (readActualCapSlice (v.2.1 j.succ) τ)
        (readActualCapSlice (v.2.2 j.succ i.succ) τ) i) ∧
    (∀ i j : Fin 3, ActualCapWeakRow (readActualCapSlice (a j.succ).1 τ)
        (readActualCapSlice ((a j.succ).2 i.succ) τ) i) ∧
    (∀ i : Fin 3, readActualCapSlice (a4 i.succ) τ =ᵐ[capVolume] readActualCapSlice (a i.succ).1 τ) ∧
    (∀ᵐ x ∂capVolume, let z := actualSlabCoordinates.symm (τ,x); ∀ i : Fin 3,
      v.2.1 i.succ z = (U z : Matrix2) *
        matrixRead (actualSlabConnection p B i.succ z) - matrixRead ((a i.succ).1 z) * (U z : Matrix2)) ∧
    (∀ᵐ x ∂capVolume, let z := actualSlabCoordinates.symm (τ,x); ∀ i j : Fin 3,
      curvatureRow (fun k => (a k).1 z) (fun i j => (a j).2 i z) i.succ j.succ =
        actualAd (U z) (actualCapCurvature p B i j (actualSlabSpatialProjection z)))
  have hGood : ∀ᵐ τ ∂actualSlabTimeVolume, Good τ := by
    filter_upwards [hMem2,hMem4,hMemM,hMemU,hUweak,hGweak,hAweak,hA4same,hGaugeCap,hCurvCap]
      with τ hq hh hm hu h1 h2 h3 h4 hg hc
    exact ⟨hq,hh,hm,hu,h1,h2,h3,h4,hg,hc⟩
  obtain ⟨τ,_,hc,hMass₂,hMass₄⟩ :=
    B2811_exact_joint_quadratic_quartic_masses a a4 hC hE hNorm Good hGood
  rcases hc with ⟨hq,hh,hm,hu,h1,h2,h3,h4,hg,hc⟩
  let aC := fun i : Fin 3 => (hq (.inl i)).toLp (readActualCapSlice (a i.succ).1 τ)
  let dC := fun i j : Fin 3 => (hq (.inr (i,j))).toLp (readActualCapSlice ((a j.succ).2 i.succ) τ)
  let bC := fun i : Fin 3 => (hh i).toLp (readActualCapSlice (a4 i.succ) τ)
  let gC := fun i : Fin 3 => (hm (.inl i)).toLp (readActualCapSlice (v.2.1 i.succ) τ)
  let hC2 := fun i j : Fin 3 => (hm (.inr (i,j))).toLp (readActualCapSlice (v.2.2 j.succ i.succ) τ)
  have hAeq (i : Fin 3) : (fun x => aC i x) =ᵐ[capVolume] readActualCapSlice (a i.succ).1 τ :=
    (hq (.inl i)).coeFn_toLp
  have hDeq (i j : Fin 3) : (fun x => dC i j x) =ᵐ[capVolume] readActualCapSlice ((a j.succ).2 i.succ) τ :=
    (hq (.inr (i,j))).coeFn_toLp
  have hBeq (i : Fin 3) : (fun x => bC i x) =ᵐ[capVolume] readActualCapSlice (a4 i.succ) τ := (hh i).coeFn_toLp
  have hGeq (i : Fin 3) : (fun x => gC i x) =ᵐ[capVolume] readActualCapSlice (v.2.1 i.succ) τ :=
    (hm (.inl i)).coeFn_toLp
  have hHeq (i j : Fin 3) : (fun x => hC2 i j x) =ᵐ[capVolume] readActualCapSlice (v.2.2 j.succ i.succ) τ :=
    (hm (.inr (i,j))).coeFn_toLp
  have hs (x : E₃) : actualSlabSpatialProjection (actualSlabCoordinates.symm (τ,x)) = x := by
    simpa only [actualSlabCoordinates_apply] using congrArg Prod.snd
      (actualSlabCoordinates.apply_symm_apply (τ,x))
  refine ⟨readActualCapSlice U τ,aC,dC,bC,gC,hC2,?_,hu,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · exact hU.comp (actualSlabCoordinates.symm.measurable.comp (measurable_const.prodMk measurable_id))
  · exact fun i => B2811_actualLp1st_congr (h1 i) Filter.EventuallyEq.rfl (hGeq i).symm
  · exact fun i j => B2811_actualLp1st_congr (h2 i j) (hGeq j).symm (hHeq i j).symm
  · exact fun i j => B2811_actualLp1st_congr (h3 i j) (hAeq j).symm (hDeq i j).symm
  · exact fun i => (hBeq i).trans ((h4 i).trans (hAeq i).symm)
  · filter_upwards [hg,(ae_all_iff).2 hGeq,(ae_all_iff).2 hAeq] with x hx hgg haa i
    rw [hgg i,haa i]
    simpa only [readActualCapSlice,actualSlabConnection,Fin.cases_succ,hs x] using hx i
  · filter_upwards [hc,(ae_all_iff).2 hAeq,(ae_all_iff).2 (fun i => (ae_all_iff).2 (hDeq i))]
      with x hx haa hdd i j
    rw [haa i,haa j,hdd i j,hdd j i]
    simpa only [readActualCapSlice,curvatureRow,hs x] using hx i j
  · apply ENNReal.ofReal_le_ofReal_iff (by positivity : 0 ≤ (B2811_good_C C)^2*(actualRoundCurvatureMass B).toReal) |>.1
    rw [ENNReal.ofReal_mul (sq_nonneg _),ENNReal.ofReal_toReal hE]
    have haM (i : Fin 3) : actualSlabMoment 2 (B2811_actual_quadratic_slot a (.inl i)) τ =
        ENNReal.ofReal (‖aC i‖^2) :=
      (memLp_natural_power_as_actual_lintegral 2 (by decide) (hq (.inl i))).symm
    have hdM (i j : Fin 3) : actualSlabMoment 2 (B2811_actual_quadratic_slot a (.inr (i,j))) τ =
        ENNReal.ofReal (‖dC i j‖^2) :=
      (memLp_natural_power_as_actual_lintegral 2 (by decide) (hq (.inr (i,j)))).symm
    rw [Fintype.sum_sum_type,Fintype.sum_prod_type] at hMass₂
    simp only [haM,hdM] at hMass₂
    rw [ENNReal.ofReal_add (by positivity) (by positivity)]
    rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _),
      ENNReal.ofReal_sum_of_nonneg (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    simp_rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _)]
    exact hMass₂
  · apply ENNReal.ofReal_le_ofReal_iff (by positivity : 0 ≤ (B2811_good_C C)^4*(actualRoundCurvatureMass B).toReal^2) |>.1
    rw [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_pow ENNReal.toReal_nonneg,ENNReal.ofReal_toReal hE]
    have hbM (i : Fin 3) : actualSlabMoment 4 (a4 i.succ) τ =
        ENNReal.ofReal (‖bC i‖^4) :=
      (memLp_natural_power_as_actual_lintegral 4 (by decide) (hh i)).symm
    rw [ENNReal.ofReal_sum_of_nonneg (by intro i _; positivity)]
    simpa only [hbM] using hMass₄

/-- Both gauges below use the same original fixed sphere and original one-form,
with two independent artificial cylinder cuts and no assertion of 3D divergence. -/
theorem the_same_small_physical_curvature_on_the_fixed_native_sphere_has_its_two_inherited_local_gauges :
    ExactWholeB2811ActualFixedNativeSphereLocalGauges := by
  obtain ⟨hCover,_,_,hGeometry⟩ := the_same_native_round_form_has_its_actual_scaled_cap_slab_geometry
  refine ⟨hCover,?_⟩
  obtain ⟨X2,tr2,X,tr,I,η,δ,hGraph2,hGraph,_,_,hComplete2,hCompleteX,hTrace,hη,hδ,hDilation⟩ :=
    OriginalSmallEnergyCoulombDilationReturnsItsActualUnitGauge.the_same_small_energy_coulomb_dilation_returns_its_actual_unit_gauge.{0}
  let : CompleteSpace X2 := hComplete2
  let : CompleteSpace X := hCompleteX
  have hMetricSmooth : ∀ i j, ContDiff ℝ ∞ (fun z => B2811_flat z i j) := fun _ _ => contDiff_const
  have hMetricPos : ∀ z ∈ ClosedBall, (B2811_flat z).PosDef := fun _ _ => Matrix.PosDef.one
  have hNearInv : ∀ z ∈ ClosedBall, ∀ i j : Fin 4, |((B2811_flat z)⁻¹ - 1) i j| ≤ (1/128:ℝ) := by
    intro z hz i j
    change |((1 : Matrix (Fin 4) (Fin 4) ℝ)⁻¹ - 1) i j| ≤ (1/128:ℝ)
    norm_num
  have hNear : ∀ z ∈ ClosedBall, ∀ i j : Fin 4, |(B2811_flat z - 1) i j| ≤ η := by
    intro z hz i j
    simpa only [B2811_flat,sub_self,Matrix.zero_apply,abs_zero] using hη.le
  have hNearDeriv : ∀ z ∈ ClosedBall, ∀ i j k : Fin 4,
      |fderiv ℝ (fun x => B2811_flat x i j) z (S4StereographicMetric.basis k)| ≤ η := by
    intro z hz i j k
    change |fderiv ℝ (fun _ : E4 => (1 : Matrix (Fin 4) (Fin 4) ℝ) i j)
      z (S4StereographicMetric.basis k)| ≤ η
    simpa using hη.le
  obtain ⟨ε,C,hε,hC,hGaugeProducer⟩ := hDilation B2811_flat B2811_flat B2811_weight
    (normalFromGram B2811_flat) hMetricSmooth hMetricPos B2811_flat_actual_coefficients
    hNearInv hNear hNearDeriv
  refine ⟨ε/4,B2811_good_C C,by positivity,(B2811_uniform_C_estimate C).1,?_⟩
  intro B hB hEnergy
  have hEtop : actualRoundCurvatureMass B ≠ ⊤ := hEnergy.ne_top
  have hBoth (p : S3) : HasActualLocalNativeFourDimensionalGaugeRead (B2811_good_C C) p B := by
    let A := actualSlabConnection p B
    obtain ⟨hAsmooth,_,hNativeCurv,_,hEnergyIneq⟩ := hGeometry p B hB
    have hAsmall := B2811_slab_energy_below_same_threshold p B hε hEnergy hEnergyIneq
    let rot : PUnit → E4 ≃ₗᵢ[ℝ] E4 := fun _ => .refl ℝ E4
    let τ : PUnit → SU2 := fun _ => 1
    obtain ⟨v,U,a,a4,_,hv,hU,hVsame,_,hOldGauge,_,_,_,hOldA4,_,hOldNorm,hOldCurv⟩ :=
      hGaugeProducer PUnit rot τ
        (fun _ z _ i j => B2811_trivial_rotation_flat_invariance z i j)
        A hAsmooth (fun _ z _ i => B2811_trivial_rotation_original_connection A z i) hAsmall
    let a2 : Fin 4 → Jet 2 := fun j => (I (a j)).val
    have ha2 (i : Fin 4) : OriginalUnitBallP3FirstJetsDescendToTheirActualP2Trace.weakJet (a2 i) := by
      have hi := (I (a i)).property
      change a2 i ∈ (X2 : Set (Jet 2)) at hi
      rw [hGraph2.1] at hi
      exact hi
    have hSameV (j : Fin 4) : ((a2 j).1 : E4 → V) =ᵐ[actualUnitBallVolume] (a j).val.1 :=
      hTrace.1 (a j)
    have hSameD (i j : Fin 4) : ((a2 j).2 i : E4 → V) =ᵐ[actualUnitBallVolume] (a j).val.2 i :=
      hTrace.2.1 (a j) i
    have ha4same (j : Fin 4) : (a4 j : E4 → V) =ᵐ[actualUnitBallVolume] (a2 j).1 :=
      (hOldA4 j).1.trans (hSameV j).symm
    have hAGauge : ∀ᵐ z ∂actualUnitBallVolume, ∀ i : Fin 3,
      v.2.1 i.succ z = (U z : Matrix2) * matrixRead (actualSlabConnection p B i.succ z) -
        matrixRead ((a2 i.succ).1 z) * (U z : Matrix2) := by
      filter_upwards [hOldGauge,(ae_all_iff).2 hSameV] with z hG hV i
      rw [hV i.succ]
      exact actualGaugeValues_have_their_true_signed_first_row _ _ _ _ (hG.2.1 i.succ)
    have hACurv : ∀ᵐ z ∂actualUnitBallVolume, ∀ i j : Fin 3,
      curvatureRow (fun k => (a2 k).1 z) (fun i j => (a2 j).2 i z) i.succ j.succ =
        actualAd (U z) (actualCapCurvature p B i j (actualSlabSpatialProjection z)) := by
      filter_upwards [hOldCurv,(ae_all_iff).2 hSameV,(ae_all_iff).2 (fun i => (ae_all_iff).2 (hSameD i))]
        with z hh hV hD i j
      have hCurv := hh.1 i.succ j.succ
      rw [hNativeCurv z i j] at hCurv
      simpa only [curvatureRow,hV,hD] using hCurv
    have hRealEnergy : (originalBallCurvatureEnergy B2811_flat B2811_weight A 1).toReal ≤
        10 * (actualRoundCurvatureMass B).toReal := by
      have hFinit := ENNReal.mul_ne_top (show (10:ℝ≥0∞) ≠ ⊤ by simp) hEtop
      change (originalBallCurvatureEnergy (fun _ => 1) (fun _ => 1) (actualSlabConnection p B) 1).toReal ≤ _
      simpa only [ENNReal.toReal_mul,ENNReal.toReal_ofNat] using ENNReal.toReal_mono hFinit hEnergyIneq
    have hAnorm : ‖a2‖ + ‖a4‖ ≤ C * Real.sqrt (10 * (actualRoundCurvatureMass B).toReal) :=
      hOldNorm.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hRealEnergy) hC.le)
    exact B2811_actualLp_phys_curvature_and_gauge_cap hC hEtop v U a2 a4 hv hU hVsame ha2
      ha4same hAGauge hACurv hAnorm
  exact ⟨hBoth SphereChart.northPole,hBoth actualSouthPole⟩


end KnotHolonomy.ProofExecution20261113.OriginalSmallCurvatureOnTheFixedNativeRoundSphereHasItsTwoLocalGauges
