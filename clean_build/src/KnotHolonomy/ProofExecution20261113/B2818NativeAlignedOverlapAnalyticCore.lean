import KnotHolonomy.ProofExecution20261113.B2818ActualNativeCapOverlapGeometry
import KnotHolonomy.ProofExecution20261113.OriginalSmallCurvatureOnTheFixedNativeRoundSphereHasItsTwoLocalGauges
import KnotHolonomy.ProofExecution20261113.SpatialRestrictedLpHasItsActualConvolutionDerivatives
import KnotHolonomy.ProofExecution20261113.SpatialRestrictedLpHasItsActualMollifierLimit
import KnotHolonomy.ProofExecution20261113.SpatialCubeNormalizedPrimitiveHasItsActualUniformBound
import KnotHolonomy.ProofExecution20261113.SpatialWeakScalarGradientsHaveTheirActualSmoothApproximation
import KnotHolonomy.ProofExecution20261113.OriginalCoulombOverlapHasItsActualRelativeGauge
import KnotHolonomy.ProofExecution20261113.SpatialWeakGradientsPullBackThroughTheirActualSmoothChart

noncomputable section

open Set Filter MeasureTheory Matrix Manifold
open scoped BigOperators ContDiff Manifold InnerProductSpace ENNReal NNReal _root_.Topology Matrix Matrix.Norms.Elementwise
open KnotHolonomy.Geometry KnotHolonomy.Unknotting KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Analysis.SU2BoundaryPlane (SU2)
open KnotHolonomy.Analysis.SU2AngularConnection (Matrix2)
open KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate (V)
open KnotHolonomy.ProofExecution20261113.OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature
  (matrixRead bracket actualAd)
open KnotHolonomy.ProofExecution20261113.OriginalNativeRoundSphereOneFormHasItsActualBochnerIdentity
  (IntrinsicOneFormCoefficients)
open KnotHolonomy.ProofExecution20261113.OriginalSmallCurvatureOnTheFixedNativeRoundSphereHasItsTwoLocalGauges
  (E₃ capBasis capBall capVolume CapL2 CapL4 ActualCapWeakRow
    actualCapChart actualCapChart_smooth actualCapConnection actualCapCurvature actualRoundCurvatureMass actualSouthPole
    HasActualLocalNativeFourDimensionalGaugeRead the_same_small_physical_curvature_on_the_fixed_native_sphere_has_its_two_inherited_local_gauges)
open KnotHolonomy.ProofExecution20261113.B2818ActualNativeCapOverlapGeometry

set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4500000
set_option maxRecDepth 4096

namespace KnotHolonomy.ProofExecution20261113.OriginalFixedRoundCapGaugesHaveTheirActualAlignedOverlap

local instance : Fact (Module.finrank ℝ E4 = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩

abbrev originalLebesgue : Measure E₃ := volume
abbrev overlapVolume (p : S3) : Measure E₃ := originalLebesgue.restrict (originalOverlapDomain p)

def OriginalWeakSpatialRowOn {T : Type} [NormedAddCommGroup T] [NormedSpace ℝ T] [CompleteSpace T]
    (O : Set E₃) (u D : E₃ → T) (i : Fin 3) : Prop :=
  ∀ (φ : E₃ → ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ O →
    (∫ x, φ x • D x ∂(originalLebesgue.restrict O)) =
      -(∫ x, fderiv ℝ φ x (capBasis i) • u x ∂(originalLebesgue.restrict O))

private theorem sameGlobalIntegral_of_support {T : Type} [NormedAddCommGroup T] [NormedSpace ℝ T]
    [CompleteSpace T] (O : Set E₃) (hO : MeasurableSet O) (f : E₃ → T) (h : Function.support f ⊆ O) :
    (∫ x, f x ∂(originalLebesgue.restrict O)) = ∫ x, f x ∂originalLebesgue := by
  rw [← integral_indicator hO]
  have hf : O.indicator f = f := by
    funext x
    by_cases hx : x ∈ O
    · exact Set.indicator_of_mem hx _
    · have hf : f x = 0 := by
        by_contra e
        exact hx (h e)
      rw [Set.indicator_of_notMem hx _,hf]
  rw [hf]

private theorem originalTestProduct_support {T : Type} [NormedAddCommGroup T] [NormedSpace ℝ T]
    (φ : E₃ → ℝ) (a : E₃ → T) :
    Function.support (fun x => φ x • a x) ⊆ Function.support φ := by
  intro x hx h
  exact hx (by simp [show φ x = 0 from h])

theorem actual_B2811_weak_row_restricts_to_same_physical_subchart
    {T : Type} [NormedAddCommGroup T] [NormedSpace ℝ T] [CompleteSpace T]
    {O : Set E₃} (hO : IsOpen O) (hSub : O ⊆ capBall)
    {u D : E₃ → T} {i : Fin 3} (hRow : ActualCapWeakRow u D i) :
    OriginalWeakSpatialRowOn O u D i := by
  intro φ hSmooth hComp hSupport
  have s1 : Function.support (fun x => φ x • D x) ⊆ O :=
    (originalTestProduct_support φ D).trans ((subset_tsupport φ).trans hSupport)
  have s2 : Function.support (fun x => fderiv ℝ φ x (capBasis i) • u x) ⊆ O :=
    (originalTestProduct_support (fun x => fderiv ℝ φ x (capBasis i)) u).trans
      ((subset_tsupport _).trans ((tsupport_fderiv_apply_subset ℝ (capBasis i)).trans hSupport))
  have hc := hRow φ hSmooth hComp (hSupport.trans hSub)
  change (∫ x, φ x • D x ∂(originalLebesgue.restrict capBall)) =
    -(∫ x, fderiv ℝ φ x (capBasis i) • u x ∂(originalLebesgue.restrict capBall)) at hc
  rw [sameGlobalIntegral_of_support _ Metric.isOpen_ball.measurableSet _ (s1.trans hSub),
    sameGlobalIntegral_of_support _ Metric.isOpen_ball.measurableSet _ (s2.trans hSub)] at hc
  rwa [sameGlobalIntegral_of_support _ hO.measurableSet _ s1,sameGlobalIntegral_of_support _ hO.measurableSet _ s2]

private theorem originalOverlap_subset_own_chart {p : S3} (hp : p = north ∨ p = south) :
    originalOverlapDomain p ⊆ capBall := by
  intro x hx
  have hm : actualCapChart p x ∈ actualCapChart p '' capBall := by
    rcases hp with rfl | rfl
    · exact hx.1
    · exact hx.2
  obtain ⟨y, hy, e⟩ := hm
  have ex : y = x := by simpa only [actualCapInverse_left] using congrArg (actualCapInverse p) e
  exact ex ▸ hy

/-- The common frame used below is literally north's full, still-oriented chart.
Its coefficients are not reindexed or identified with south's coordinate coefficients. -/
def actualSouthMatrixRowOnNorth
    (aS : Fin 3 → E₃ → V) (i : Fin 3) (x : E₃) : Matrix2 :=
  matrixRead (∑ j : Fin 3, (fderiv ℝ northToSouth x (capBasis i)) j • aS j (northToSouth x))

def actualRelativeCapUnitary (UN US : E₃ → SU2) (x : E₃) : SU2 :=
  UN x * (US (northToSouth x))⁻¹

def actualRelativeCapFirstRow (UN US : E₃ → SU2)
    (aN aS : Fin 3 → E₃ → V) (i : Fin 3) (x : E₃) : Matrix2 :=
  let h : Matrix2 := actualRelativeCapUnitary UN US x
  h * actualSouthMatrixRowOnNorth aS i x - matrixRead (aN i x) * h

def actualRelativeCapSecondRow (UN US : E₃ → SU2)
    (aN aS : Fin 3 → E₃ → V) (DN : Fin 3 → Fin 3 → E₃ → V)
    (dSouth : Fin 3 → Fin 3 → E₃ → Matrix2) (i j : Fin 3) (x : E₃) : Matrix2 :=
  let h : Matrix2 := actualRelativeCapUnitary UN US x
  let hi := actualRelativeCapFirstRow UN US aN aS i x
  hi * actualSouthMatrixRowOnNorth aS j x + h * dSouth i j x -
    matrixRead (DN i j x) * h - matrixRead (aN j x) * hi


open KnotHolonomy.ProofExecution20261113.OriginalSmallCurvatureOnTheFixedNativeRoundSphereHasItsTwoLocalGauges
  (nativeCapFactor actualCap_reads_the_same_native_measure_with_its_cubed_factor)
open private actualCapInverse_smoothAt from KnotHolonomy.ProofExecution20261113.B2818ActualNativeCapOverlapGeometry

private theorem actualNativeCapInverse_measurable (p : S3) :
    Measurable (actualCapInverse p) := by
  have h : ContinuousOn (actualCapInverse p) ({p}ᶜ : Set S3) := by
    intro x hx
    exact (actualCapInverse_smoothAt p x hx).continuousAt.continuousWithinAt
  classical
  have hm := h.measurable_piecewise (g := fun _ : S3 => actualCapInverse p p)
    continuousOn_const (measurableSet_singleton p).compl
  have he : ({p}ᶜ : Set S3).piecewise (actualCapInverse p)
      (fun _ : S3 => actualCapInverse p p) = actualCapInverse p := by
    funext x
    by_cases hx : x = p <;> simp [hx]
  rwa [he] at hm

private theorem actualOverlappingNativeSphere_open : IsOpen originalBothCapImage := by
  rw [originalBothCapImage_height]
  exact isOpen_lt (continuous_const.inner continuous_subtype_val).abs continuous_const

/-- One and the same physical Radon integral read by both original cap coordinates.
No change is made to the actual coefficient representative within the receiving cap. -/
theorem actualOverlap_keeps_its_native_weighted_integral
    (f : E₃ → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ x in originalOverlapDomain north,
      ENNReal.ofReal (nativeCapFactor x^3) * f (northToSouth x) ∂originalLebesgue) =
    (∫⁻ y in originalOverlapDomain south, ENNReal.ofReal (nativeCapFactor y^3) * f y ∂originalLebesgue) := by
  let g : S3 → ℝ≥0∞ := originalBothCapImage.indicator (fun q => f (actualCapInverse south q))
  have hg : Measurable g := (hf.comp (actualNativeCapInverse_measurable south)).indicator
    actualOverlappingNativeSphere_open.measurableSet
  have hNorth : (∫⁻ x in originalOverlapDomain north,
      ENNReal.ofReal (nativeCapFactor x^3) * f (northToSouth x) ∂originalLebesgue) =
        ∫⁻ q : S3, g q ∂sphereSurfaceMeasure := by
    rw [actualCap_reads_the_same_native_measure_with_its_cubed_factor north g hg,
      ←lintegral_indicator (originalOverlapDomain_open north).measurableSet]
    apply lintegral_congr
    intro x
    by_cases hx : actualCapChart north x ∈ originalBothCapImage
    · have hX : x ∈ originalOverlapDomain north := hx
      simp [hX,g,hx,northToSouth]
    · have hX : x ∉ originalOverlapDomain north := hx
      simp [hX,g,hx]
  have hSouth : (∫⁻ y in originalOverlapDomain south,
      ENNReal.ofReal (nativeCapFactor y^3) * f y ∂originalLebesgue) =
        ∫⁻ q : S3, g q ∂sphereSurfaceMeasure := by
    rw [actualCap_reads_the_same_native_measure_with_its_cubed_factor south g hg,
      ←lintegral_indicator (originalOverlapDomain_open south).measurableSet]
    apply lintegral_congr
    intro y
    by_cases hy : actualCapChart south y ∈ originalBothCapImage
    · have hY : y ∈ originalOverlapDomain south := hy
      simp [hY,g,hy,actualCapInverse_left]
    · have hY : y ∉ originalOverlapDomain south := hy
      simp [hY,g,hy]
  exact hNorth.trans hSouth.symm

private theorem nativeCapFactor_ge_one_on_own_cap {x : E₃} (hx : x ∈ capBall) :
    1 ≤ nativeCapFactor x := by
  have ht : ‖x‖ < (1/2:ℝ) := by simpa only [capBall,Metric.mem_ball,dist_zero_right] using hx
  have h : ‖x‖ ≤ (1/2:ℝ) := ht.le
  have hd : 0 < (25:ℝ) * ‖x‖^2+4 := by positivity
  unfold nativeCapFactor
  rw [le_div_iff₀ hd]
  have hh : ‖x‖^2 ≤ (1/2:ℝ)^2 := pow_le_pow_left₀ (norm_nonneg _) h 2
  linarith only [hh]

private theorem nativeCapFactor_le_five (x : E₃) : nativeCapFactor x ≤ 5 := by
  unfold nativeCapFactor
  rw [div_le_iff₀ (by positivity)]
  nlinarith only [sq_nonneg ‖x‖]

/-- A quantitative unweighted bound derived from the actual native weighted measure,
so an Lp representative can be pulled through the transition without assuming null-set compatibility. -/
theorem actualOverlap_north_read_lintegral_le_125
    (f : E₃ → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ x in originalOverlapDomain north, f (northToSouth x) ∂originalLebesgue) ≤
       (125:ℝ≥0∞) * ∫⁻ y in originalOverlapDomain south, f y ∂originalLebesgue := by
  calc
    _ ≤ ∫⁻ x in originalOverlapDomain north,
      ENNReal.ofReal (nativeCapFactor x^3) * f (northToSouth x) ∂originalLebesgue := by
      apply setLIntegral_mono' (originalOverlapDomain_open north).measurableSet
      intro x hx
      have hn := nativeCapFactor_ge_one_on_own_cap (originalOverlap_subset_own_chart (Or.inl rfl) hx)
      have h : (1:ℝ≥0∞) ≤ ENNReal.ofReal (nativeCapFactor x^3) := by
        rw [← ENNReal.ofReal_one]
        apply ENNReal.ofReal_le_ofReal
        simpa using pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1) hn 3
      simpa only [one_mul] using mul_le_mul' h (le_refl (f (northToSouth x)))
    _ = ∫⁻ y in originalOverlapDomain south, ENNReal.ofReal (nativeCapFactor y^3) * f y ∂originalLebesgue :=
      actualOverlap_keeps_its_native_weighted_integral f hf
    _ ≤ ∫⁻ y in originalOverlapDomain south, (125:ℝ≥0∞) * f y ∂originalLebesgue := by
      apply lintegral_mono
      intro y
      change ENNReal.ofReal (nativeCapFactor y^3) * f y ≤ (125:ℝ≥0∞) * f y
      have h : ENNReal.ofReal (nativeCapFactor y^3) ≤ (125:ℝ≥0∞) := by
        rw [show (125:ℝ≥0∞) = ENNReal.ofReal (5^3) by norm_num]
        exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (by unfold nativeCapFactor; positivity) (nativeCapFactor_le_five y) 3)
      exact mul_le_mul' h (le_refl (f y))
    _ = _ := lintegral_const_mul' 125 _ (by norm_num)



/-- No uniform derivatives are assumed at the omitted pole: the closure of
the actual overlap lies in the pole-free open domain with a native margin. -/
private theorem actualNorthToSouth_smooth_on_its_closure_neighborhood :
    ∃ W : Set E₃, IsOpen W ∧ closure (originalOverlapDomain north) ⊆ W ∧
      ContDiffOn ℝ ∞ northToSouth W := by
  let W := {x : E₃ | actualCapChart north x ≠ south}
  have hchart := actualCapChart_smooth north
  have ho : IsOpen W := isOpen_ne_fun hchart.continuous continuous_const
  have hheight : Continuous (fun x : E₃ => |originalNorthHeight (actualCapChart north x)|) :=
    (continuous_const.inner (continuous_subtype_val.comp hchart.continuous)).abs
  have hS : originalNorthHeight south = -1 := by
    change ⟪(north : E4), -(north : E4)⟫_ℝ = _
    rw [inner_neg_right,real_inner_self_eq_norm_sq]
    have hh : ‖(north : E4)‖ = 1 := by simpa only [Metric.mem_sphere,dist_zero_right] using north.property
    rw [hh]
    norm_num
  have hs : closure (originalOverlapDomain north) ⊆
      {x : E₃ | |originalNorthHeight (actualCapChart north x)| ≤ (9/41:ℝ)} :=
    closure_minimal (fun x hx => by
      change actualCapChart north x ∈ originalBothCapImage at hx
      rw [originalBothCapImage_height] at hx
      change |originalNorthHeight (actualCapChart north x)| < (9/41:ℝ) at hx
      exact le_of_lt hx) (isClosed_le hheight continuous_const)
  refine ⟨W,ho,fun x hx hxS => ?_,?_⟩
  · have hh := hs hx
    change |originalNorthHeight (actualCapChart north x)| ≤ (9/41:ℝ) at hh
    rw [show actualCapChart north x = south from hxS,hS] at hh
    norm_num at hh
  · intro x hx
    exact (((actualCapInverse_smoothAt south _ hx).comp x hchart.contMDiffAt).contDiffAt).contDiffWithinAt

private theorem actualNativeNorthOverlap_closure_compact :
    IsCompact (closure (originalOverlapDomain north)) := by
  have hsub : originalOverlapDomain north ⊆ Metric.closedBall (0:E₃) (1/2:ℝ) :=
    (originalOverlap_subset_own_chart (Or.inl rfl)).trans Metric.ball_subset_closedBall
  exact (isCompact_closedBall _ _).of_isClosed_subset isClosed_closure
    (closure_minimal hsub Metric.isClosed_closedBall)

def actualRechartFirst (i l : Fin 3) (x : E₃) : ℝ :=
  (fderiv ℝ northToSouth x (capBasis i)) l

def actualRechartSecond (i j l : Fin 3) (x : E₃) : ℝ :=
  fderiv ℝ (actualRechartFirst j l) x (capBasis i)

/-- The true original ψ-derivatives, including the inhomogeneous Hessian
term needed for covector rows, are uniformly bounded on this annulus. -/
theorem the_actual_cap_rechart_has_bounded_first_and_second_ordered_rows :
    ∃ M : ℝ, 1 ≤ M ∧
      (∀ x ∈ originalOverlapDomain north, ∀ i l : Fin 3, |actualRechartFirst i l x| ≤ M) ∧
      (∀ x ∈ originalOverlapDomain north, ∀ i j l : Fin 3, |actualRechartSecond i j l x| ≤ M) := by
  obtain ⟨W,ho,hW,hSm⟩ := actualNorthToSouth_smooth_on_its_closure_neighborhood
  have hF (i l : Fin 3) : ContDiffOn ℝ ∞ (actualRechartFirst i l) W := by
    have hA := hSm.fderiv_of_isOpen ho (m:=∞) (by simp)
    exact (EuclideanSpace.proj l).contDiff.comp_contDiffOn (hA.clm_apply contDiffOn_const)
  have hD (i j l : Fin 3) : ContDiffOn ℝ ∞ (actualRechartSecond i j l) W :=
    ((hF j l).fderiv_of_isOpen ho (m:=∞) (by simp)).clm_apply contDiffOn_const
  let b (x : E₃) := (∑ i : Fin 3, ∑ l : Fin 3, |actualRechartFirst i l x|) +
    ∑ i : Fin 3, ∑ j : Fin 3, ∑ l : Fin 3, |actualRechartSecond i j l x|
  have hbc : ContinuousOn b W := by
    unfold b
    exact (continuousOn_finsetSum _ fun i _ => continuousOn_finsetSum _ fun l _ =>
      (hF i l).continuousOn.abs).add
      (continuousOn_finsetSum _ fun i _ => continuousOn_finsetSum _ fun j _ =>
        continuousOn_finsetSum _ fun l _ => (hD i j l).continuousOn.abs)
  obtain ⟨m,hm⟩ := actualNativeNorthOverlap_closure_compact.exists_bound_of_continuousOn (hbc.mono hW)
  have hb0 (x : E₃) : 0 ≤ b x := by unfold b; positivity
  have hb (x : E₃) (hx : x ∈ originalOverlapDomain north) : b x ≤ max 1 m := by
    have hh := hm x (subset_closure hx)
    rw [Real.norm_eq_abs,abs_of_nonneg (hb0 x)] at hh
    exact hh.trans (le_max_right _ _)
  refine ⟨max 1 m,le_max_left _ _,?_,?_⟩
  · intro x hx i l
    apply le_trans _ (hb x hx)
    unfold b
    apply le_trans _ (le_add_of_nonneg_right (by positivity))
    exact (Finset.single_le_sum (f := fun l : Fin 3 => |actualRechartFirst i l x|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ l)).trans
      (Finset.single_le_sum (f:=fun i : Fin 3 => ∑ l : Fin 3, |actualRechartFirst i l x|)
        (fun _ _ => by positivity) (Finset.mem_univ i))
  · intro x hx i j l
    apply le_trans _ (hb x hx)
    unfold b
    apply le_trans _ (le_add_of_nonneg_left (by positivity))
    exact (Finset.single_le_sum (f := fun l : Fin 3 => |actualRechartSecond i j l x|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ l)).trans
      ((Finset.single_le_sum (f:=fun j : Fin 3 => ∑ l : Fin 3, |actualRechartSecond i j l x|)
        (fun _ _ => by positivity) (Finset.mem_univ j)).trans
      (Finset.single_le_sum (f:=fun i : Fin 3 => ∑ j : Fin 3, ∑ l : Fin 3, |actualRechartSecond i j l x|)
        (fun _ _ => by positivity) (Finset.mem_univ i)))


private def actualSouth_row_second_terms (aS : Fin 3 → E₃ → V)
    (DS : Fin 3 → Fin 3 → E₃ → V) (i j : Fin 3) (x : E₃) : V :=
  ∑ l : Fin 3,
    ((fderiv ℝ (fun z => (fderiv ℝ northToSouth z (capBasis j)) l) x (capBasis i)) •
      aS l (northToSouth x)) +
    ∑ l : Fin 3, ∑ k : Fin 3,
      ((fderiv ℝ northToSouth x (capBasis j)) l * (fderiv ℝ northToSouth x (capBasis i)) k) •
        DS k l (northToSouth x)

open OriginalCoulombOverlapHasItsActualRelativeGauge (the_actual_gauge_star_row_recovers_its_inverse_derivative)
open private su2_inv_eq_star su2_inv_mul_cancel_left su2_mul_inv_self from
  KnotHolonomy.ProofExecution20261113.OriginalCoulombOverlapHasItsActualRelativeGauge

/-- Only the true pointwise unitary algebra of the original higher-dimensional overlap
is reused here. Its L∞ transformed-connection and L⁶ spatial hypotheses are not imported. -/
theorem actual_B2811_common_cap_connection_cancels_in_relative_row
    (B : IntrinsicOneFormCoefficients) (x : E₃) (i : Fin 3)
    (UN US : E₃ → SU2) (aN aS : Fin 3 → E₃ → V) (P Q : Matrix2)
    (hN : P = (UN x : Matrix2) * matrixRead (actualCapConnection north B i x) -
      matrixRead (aN i x) * (UN x : Matrix2))
    (hS : Q = (US (northToSouth x) : Matrix2) * matrixRead (actualCapConnection north B i x) -
      actualSouthMatrixRowOnNorth aS i x * (US (northToSouth x) : Matrix2)) :
    P * star (US (northToSouth x) : Matrix2) + (UN x : Matrix2) * star Q =
      actualRelativeCapFirstRow UN US aN aS i x := by
  let U := UN x
  let W := US (northToSouth x)
  let A := actualCapConnection north B i x
  let a := aN i x
  let b := ∑ j : Fin 3, (fderiv ℝ northToSouth x (capBasis i)) j • aS j (northToSouth x)
  change P * star (W : Matrix2) + (U : Matrix2) * star Q =
    ((U : Matrix2) * (↑(W⁻¹ : SU2) : Matrix2)) * matrixRead b -
      matrixRead a * ((U : Matrix2) * (↑(W⁻¹ : SU2) : Matrix2))
  have hStar := the_actual_gauge_star_row_recovers_its_inverse_derivative W A b Q (by exact hS)
  change P = (U : Matrix2) * matrixRead A - matrixRead a * (U : Matrix2) at hN
  change Q = (W : Matrix2) * matrixRead A - matrixRead b * (W : Matrix2) at hS
  rw [←su2_inv_eq_star W,hStar,hN,hS]
  simp only [mul_sub,sub_mul,mul_assoc,su2_inv_mul_cancel_left,su2_mul_inv_self,mul_one,neg_sub]
  abel

private theorem scalarLp_pairing_is_actual_test_integral {ν : Measure E₃} (u v : Lp ℝ 2 ν) :
    (∫ x, u x * v x ∂ν) = ⟪u,v⟫_ℝ := by
  calc
     _ = ∫ x, ⟪u x,v x⟫_ℝ ∂ν := integral_congr_ae
       (Filter.Eventually.of_forall (fun x => by simp [mul_comm]))
     _ = _ := (L2.inner_def u v).symm

private theorem scalarLp_test_pairing_tendsto {ν : Measure E₃} (u : ℕ → Lp ℝ 2 ν) (u₀ v : Lp ℝ 2 ν)
    (hu : Tendsto u atTop (𝓝 u₀)) :
    Tendsto (fun n => ∫ x, u n x * v x ∂ν) atTop (𝓝 (∫ x, u₀ x * v x ∂ν)) := by
  simp only [scalarLp_pairing_is_actual_test_integral]
  exact hu.inner tendsto_const_nhds

private theorem actualCompactTest_is_memLp_two {O : Set E₃} (hOc : IsCompact (closure O))
    {φ : E₃ → ℝ} (hφ : Continuous φ) (hφc : HasCompactSupport φ) :
    MemLp φ 2 (originalLebesgue.restrict O) := by
  let : IsFiniteMeasure (originalLebesgue.restrict O) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact (measure_mono subset_closure).trans_lt hOc.measure_lt_top⟩
  obtain ⟨M,hM⟩ := hφc.isCompact.exists_bound_of_continuousOn hφ.continuousOn
  have hM' : ∀ x : E₃, ‖φ x‖ ≤ max M 0 := by
    intro x
    by_cases hx : x ∈ tsupport φ
    · exact (hM x hx).trans (le_max_left _ _)
    · rw [image_eq_zero_of_notMem_tsupport hx,norm_zero]
      exact le_max_right _ _
  exact (MemLp.of_bound hφ.aestronglyMeasurable (max M 0) (Filter.Eventually.of_forall hM')).mono_exponent le_top

private theorem actualCompactTestDerivative_has_compact_support
    {φ : E₃ → ℝ} (h : HasCompactSupport φ) (i : Fin 3) :
    HasCompactSupport (fun x => fderiv ℝ φ x (capBasis i)) := by
  exact h.fderiv_apply ℝ (capBasis i)

/-- Passing a *fixed physical weak test* from strong L² approximants needs no
pointwise convergence of row representatives and no Poincaré assertion. -/
private theorem actualWeakRow_accepts_strong_L2_fixed_tests
    {O : Set E₃} (hOc : IsCompact (closure O))
    (u d : ℕ → Lp ℝ 2 (originalLebesgue.restrict O))
    (u₀ d₀ : Lp ℝ 2 (originalLebesgue.restrict O)) (i : Fin 3)
    (hu : Tendsto u atTop (𝓝 u₀)) (hd : Tendsto d atTop (𝓝 d₀))
    (hTest : ∀ (φ : E₃ → ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ O →
      ∀ᶠ n in atTop,
        (∫ x, φ x * d n x ∂(originalLebesgue.restrict O)) =
          -(∫ x, fderiv ℝ φ x (capBasis i) * u n x ∂(originalLebesgue.restrict O))) :
    OriginalWeakSpatialRowOn O (fun x => u₀ x) (fun x => d₀ x) i := by
  intro φ hs hc hsub
  let ν : Measure E₃ := originalLebesgue.restrict O
  let τ : E₃ → ℝ := fun x => fderiv ℝ φ x (capBasis i)
  have hτ : Continuous τ := (hs.continuous_fderiv (by simp)).clm_apply continuous_const
  have hp : MemLp φ 2 ν := actualCompactTest_is_memLp_two hOc hs.continuous hc
  have ht : MemLp τ 2 ν := actualCompactTest_is_memLp_two hOc hτ
    (actualCompactTestDerivative_has_compact_support hc i)
  have eφ (v : Lp ℝ 2 ν) : (∫ x, v x * hp.toLp φ x ∂ν) = ∫ x, φ x * v x ∂ν := by
    apply integral_congr_ae
    filter_upwards [hp.coeFn_toLp] with x hx
    rw [hx,mul_comm]
  have eτ (v : Lp ℝ 2 ν) : (∫ x, v x * ht.toLp τ x ∂ν) = ∫ x, τ x * v x ∂ν := by
    apply integral_congr_ae
    filter_upwards [ht.coeFn_toLp] with x hx
    rw [hx,mul_comm]
  have hL' := scalarLp_test_pairing_tendsto (ν := ν) d d₀ (hp.toLp φ) hd
  have hR' := (scalarLp_test_pairing_tendsto (ν := ν) u u₀ (ht.toLp τ) hu).neg
  have hLeftFn : (fun n => ∫ x, d n x * hp.toLp φ x ∂ν) = fun n => ∫ x, φ x * d n x ∂ν :=
    funext (fun n => eφ (d n))
  have hRightFn : (fun n => -(∫ x, u n x * ht.toLp τ x ∂ν)) = fun n => -(∫ x, τ x * u n x ∂ν) :=
    funext (fun n => congrArg Neg.neg (eτ (u n)))
  have hL : Tendsto (fun n => ∫ x, φ x * d n x ∂ν) atTop (𝓝 (∫ x, φ x * d₀ x ∂ν)) := by
    change Tendsto (fun n => ∫ x, d n x * hp.toLp φ x ∂ν) atTop (𝓝 (∫ x, d₀ x * hp.toLp φ x ∂ν)) at hL'
    rwa [hLeftFn,eφ d₀] at hL'
  have hR : Tendsto (fun n => -(∫ x, τ x * u n x ∂ν)) atTop (𝓝 (-(∫ x, τ x * u₀ x ∂ν))) := by
    change Tendsto (fun n => -(∫ x, u n x * ht.toLp τ x ∂ν)) atTop (𝓝 (-(∫ x, u₀ x * ht.toLp τ x ∂ν))) at hR'
    rwa [hRightFn,eτ u₀] at hR' 
  have hEq := hTest φ hs hc hsub
  change (fun n : ℕ => ∫ x, φ x * d n x ∂ν) =ᶠ[atTop]
    (fun n : ℕ => -(∫ x, τ x * u n x ∂ν)) at hEq
  have ans := tendsto_nhds_unique (hL.congr' hEq) hR
  simpa only [smul_eq_mul] using ans

open SpatialRestrictedLpHasItsActualConvolutionDerivatives
  (the_spatial_restricted_lp_has_its_actual_convolution_derivatives)
open SpatialRestrictedLpHasItsActualMollifierLimit
  (the_same_spatial_restricted_lp_has_its_actual_mollifier_limit)
open private radius radius_pos radius_tendsto bump reflected_bump_support from
  KnotHolonomy.ProofExecution20261113.SpatialWeakScalarGradientsHaveTheirActualSmoothApproximation

/-- One true local regularization on an interior ball of an open E3 buffer, concluded
only from actual weak jets. No continuity or group constraint is imposed on f. -/
def HasItsActualLocalH2Regularization {a : E₃} {r : ℝ}
    (f : Lp ℝ 2 (originalLebesgue.restrict (Metric.ball a (3*r/2))))
    (D : Fin 3 → Lp ℝ 2 (originalLebesgue.restrict (Metric.ball a (3*r/2))))
    (Q : Fin 3 → Fin 3 → Lp ℝ 2 (originalLebesgue.restrict (Metric.ball a (3*r/2)))) : Prop :=
  let C := Metric.ball a r
  let ν := originalLebesgue.restrict C
  ∃ (f₀ : Lp ℝ 2 ν) (D₀ : Fin 3 → Lp ℝ 2 ν) (Q₀ : Fin 3 → Fin 3 → Lp ℝ 2 ν)
    (F : ℕ → E₃ → ℝ) (fₙ : ℕ → Lp ℝ 2 ν) (Dₙ : Fin 3 → ℕ → Lp ℝ 2 ν)
    (Qₙ : Fin 3 → Fin 3 → ℕ → Lp ℝ 2 ν),
    ((⇑f₀) =ᵐ[ν] (⇑f)) ∧
    (∀ i, (⇑(D₀ i)) =ᵐ[ν] (⇑(D i))) ∧
    (∀ i j, (⇑(Q₀ i j)) =ᵐ[ν] (⇑(Q i j))) ∧
    (∀ n, ContDiff ℝ ∞ (F n)) ∧
    (∀ n, (⇑(fₙ n)) =ᵐ[ν] F n) ∧
    (∀ i n, (⇑(Dₙ i n)) =ᵐ[ν] fun x => fderiv ℝ (F n) x (capBasis i)) ∧
    (∀ i j n, (⇑(Qₙ i j n)) =ᵐ[ν]
      fun x => fderiv ℝ (fun y => fderiv ℝ (F n) y (capBasis j)) x (capBasis i)) ∧
    Tendsto fₙ atTop (𝓝 f₀) ∧ (∀ i, Tendsto (Dₙ i) atTop (𝓝 (D₀ i))) ∧
    ∀ i j, Tendsto (Qₙ i j) atTop (𝓝 (Q₀ i j))

theorem actualWeakSecondRows_have_their_common_interior_mollification
    (a : E₃) (r : ℝ) (hr : 0 < r)
    (f : Lp ℝ 2 (originalLebesgue.restrict (Metric.ball a (3*r/2))))
    (D : Fin 3 → Lp ℝ 2 (originalLebesgue.restrict (Metric.ball a (3*r/2))))
    (Q : Fin 3 → Fin 3 → Lp ℝ 2 (originalLebesgue.restrict (Metric.ball a (3*r/2))))
    (hD : ∀ i, OriginalWeakSpatialRowOn (Metric.ball a (3*r/2)) (⇑f) (⇑(D i)) i)
    (hQ : ∀ i j, OriginalWeakSpatialRowOn (Metric.ball a (3*r/2)) (⇑(D j)) (⇑(Q i j)) i) :
    HasItsActualLocalH2Regularization (a := a) (r := r) f D Q := by
  let S := Metric.ball a (3*r/2)
  let C := Metric.ball a r
  let μS := originalLebesgue.restrict S
  let ν := originalLebesgue.restrict C
  let μ := originalLebesgue
  have hS : IsOpen S := Metric.isOpen_ball
  have hC : IsOpen C := Metric.isOpen_ball
  have hCS : C ⊆ S := Metric.ball_subset_ball (by linarith)
  have hcompact : IsCompact (closure S) :=
    (isCompact_closedBall a (3*r/2)).of_isClosed_subset isClosed_closure Metric.closure_ball_subset_closedBall
  let κ (n : ℕ) : E₃ → ℝ := (bump r hr n).normed μ
  have hκ (n : ℕ) : ContDiff ℝ ∞ (κ n) := (bump r hr n).contDiff_normed
  have hκc (n : ℕ) : HasCompactSupport (κ n) := (bump r hr n).hasCompactSupport_normed
  have hκpos (n : ℕ) (z : E₃) : 0 ≤ κ n z := (bump r hr n).nonneg_normed z
  have hκsupp (n : ℕ) : tsupport (κ n) ⊆ Metric.closedBall (0 : E₃) (radius r n) :=
    ((bump r hr n).tsupport_normed_eq (μ := μ)).le
  have hκmass (n : ℕ) : (∫ y, κ n y ∂μ) = 1 := (bump r hr n).integral_normed
  let F (w : Lp ℝ 2 μS) (n : ℕ) (x : E₃) := ∫ y, w y * κ n (x - y) ∂μS
  have hSmooth (w : Lp ℝ 2 μS) (n : ℕ) : ContDiff ℝ ∞ (F w n) :=
    (the_spatial_restricted_lp_has_its_actual_convolution_derivatives S hS hcompact w (κ n) (hκ n) (hκc n)).1
  have hDeriv (w g : Lp ℝ 2 μS) (i : Fin 3)
      (hw : OriginalWeakSpatialRowOn S (⇑w) (⇑g) i)
      (n : ℕ) (x : E₃) (hx : x ∈ C) :
      fderiv ℝ (F w n) x (capBasis i) = F g n x := by
    have ht := the_spatial_restricted_lp_has_its_actual_convolution_derivatives
      S hS hcompact w (κ n) (hκ n) (hκc n)
    refine ht.2.2 i g ?_ x (reflected_bump_support hr n hx)
    intro φ hφ hc hsub
    have e := hw φ hφ hc hsub
    simpa only [smul_eq_mul,mul_comm,neg_neg] using (congrArg Neg.neg e).symm
  have hSecond (n : ℕ) (x : E₃) (hx : x ∈ C) (i j : Fin 3) :
      fderiv ℝ (fun y => fderiv ℝ (F f n) y (capBasis j)) x (capBasis i) = F (Q i j) n x := by
    have ev : (fun y => fderiv ℝ (F f n) y (capBasis j)) =ᶠ[𝓝 x] F (D j) n := by
      have ex : ∀ᶠ y in 𝓝 x, y ∈ C := hC.mem_nhds hx
      filter_upwards [ex] with y hy using hDeriv f (D j) j (hD j) n y hy
    rw [ev.fderiv_eq]
    exact hDeriv (D j) (Q i j) i (hQ i j) n x hx
  have hMoll (w : Lp ℝ 2 μS) :=
    the_same_spatial_restricted_lp_has_its_actual_mollifier_limit S hS hcompact w (radius r) κ
      (radius_pos hr) (radius_tendsto r) hκ hκpos hκsupp hκmass
  obtain ⟨zf,sf,hzf,hNormF,hsf,hClampF,hErrF,limF⟩ := hMoll f
  choose zd sd hzd hNormD hsd hClampD hErrD limD using fun i : Fin 3 => hMoll (D i)
  choose zq sq hzq hNormQ hsq hClampQ hErrQ limQ using fun i j : Fin 3 => hMoll (Q i j)
  let : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  let res := LpToLpRestrictCLM E₃ ℝ ℝ μ 2 C
  have res_eq (v : Lp ℝ 2 μ) : ⇑(res v) =ᵐ[ν] ⇑v := LpToLpRestrictCLM_coeFn ℝ C v
  have hBase (w : Lp ℝ 2 μS) (z : Lp ℝ 2 μ)
      (hz : ⇑z =ᵐ[μ] S.indicator (fun x => w x)) : ⇑(res z) =ᵐ[ν] ⇑w := by
    filter_upwards [res_eq z,ae_restrict_of_ae (s := C) hz,ae_restrict_mem hC.measurableSet] with x hrz hzex hx
    rw [hrz,hzex,Set.indicator_of_mem (hCS hx)]
  have hApprox (w : Lp ℝ 2 μS) (s : ℕ → Lp ℝ 2 μ)
      (h : ∀ n, ⇑(s n) =ᵐ[μ] F w n) (n : ℕ) : ⇑(res (s n)) =ᵐ[ν] F w n :=
    (res_eq (s n)).trans (ae_restrict_of_ae (s := C) (h n))
  refine ⟨res zf,fun i => res (zd i),fun i j => res (zq i j),F f,
    fun n => res (sf n),fun i n => res (sd i n),fun i j n => res (sq i j n),
    hBase f zf hzf,fun i => hBase (D i) (zd i) (hzd i),fun i j => hBase (Q i j) (zq i j) (hzq i j),
    hSmooth f,hApprox f sf hsf,?_,?_,res.continuous.continuousAt.tendsto.comp limF,
    fun i => res.continuous.continuousAt.tendsto.comp (limD i),
    fun i j => res.continuous.continuousAt.tendsto.comp (limQ i j)⟩
  · intro i n
    filter_upwards [hApprox (D i) (sd i) (hsd i) n,ae_restrict_mem hC.measurableSet] with x hx hxb
    exact hx.trans (hDeriv f (D i) i (hD i) n x hxb).symm
  · intro i j n
    filter_upwards [hApprox (Q i j) (sq i j) (hsq i j) n,ae_restrict_mem hC.measurableSet] with x hx hxb
    exact hx.trans (hSecond n x hxb i j).symm

open private memLp_natural_power_as_actual_lintegral lpSlot_moment_as_actual_lintegral from
  KnotHolonomy.ProofExecution20261113.OriginalSmallCurvatureOnTheFixedNativeRoundSphereHasItsTwoLocalGauges

private theorem actualNorthToSouth_measurable : Measurable northToSouth :=
  (actualNativeCapInverse_measurable south).comp (actualCapChart_smooth north).continuous.measurable

theorem actual_overlap_chart_map_dominated_by_same_southern_volume :
    Measure.map northToSouth (overlapVolume north) ≤ (125:ℝ≥0∞) • overlapVolume south := by
  apply Measure.le_iff.2
  intro s hs
  let f : E₃ → ℝ≥0∞ := s.indicator (fun _ => 1)
  have hf : Measurable f := measurable_const.indicator hs
  have d := actualOverlap_north_read_lintegral_le_125 f hf
  have hN : (fun x => f (northToSouth x)) =
      (northToSouth ⁻¹' s).indicator (fun _ : E₃ => (1:ℝ≥0∞)) := by
    ext x
    by_cases hx : northToSouth x ∈ s <;> simp [f,hx]
  change (∫⁻ x, f (northToSouth x) ∂overlapVolume north) ≤
    (125:ℝ≥0∞) * ∫⁻ y, f y ∂overlapVolume south at d
  rw [hN,lintegral_indicator (actualNorthToSouth_measurable hs)] at d
  simp only [lintegral_const,one_mul] at d
  dsimp [f] at d
  rw [lintegral_indicator hs] at d
  simp only [lintegral_const,one_mul] at d
  rw [Measure.map_apply actualNorthToSouth_measurable hs,Measure.smul_apply]
  simpa only [Measure.restrict_apply_univ,smul_eq_mul] using d

theorem actual_overlap_chart_is_quasi_measure_preserving :
    Measure.QuasiMeasurePreserving northToSouth (overlapVolume north) (overlapVolume south) := by
  refine ⟨actualNorthToSouth_measurable,?_⟩
  intro s hs
  have h := actual_overlap_chart_map_dominated_by_same_southern_volume s
  rw [Measure.smul_apply,hs,smul_zero] at h
  exact le_antisymm h bot_le

private theorem actualSouthRead_memLp_naturalOnNorth {T : Type} [NormedAddCommGroup T]
    [MeasurableSpace T] [BorelSpace T] [SecondCountableTopology T]
    {f : E₃ → T} (hf : Measurable f) (p : ℕ) (hp : p ≠ 0)
    (hfS : MemLp f p (overlapVolume south)) :
    MemLp (f ∘ northToSouth) p (overlapVolume north) := by
  have hL := actualOverlap_north_read_lintegral_le_125 (fun y => ‖f y‖ₑ ^ p)
    (hf.enorm.pow_const p)
  have hFin : (∫⁻ x, ‖f (northToSouth x)‖ₑ ^ p ∂overlapVolume north) < ⊤ := by
    apply hL.trans_lt
    change (125:ℝ≥0∞) * (∫⁻ y, ‖f y‖ₑ ^ p ∂overlapVolume south) < ⊤
    rw [←memLp_natural_power_as_actual_lintegral p hp hfS]
    exact ENNReal.mul_lt_top (by simp) ENNReal.ofReal_lt_top
  have hp0 : (p:ℝ≥0∞) ≠ 0 := by exact_mod_cast hp
  have hpT : (p:ℝ≥0∞) ≠ ⊤ := by simp
  have hs : AEStronglyMeasurable (f ∘ northToSouth) (overlapVolume north) :=
    (hf.comp actualNorthToSouth_measurable).aestronglyMeasurable
  have hNorm : eLpNorm (f ∘ northToSouth) (p:ℝ≥0∞) (overlapVolume north) < ⊤ := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hpT hs,ENNReal.toReal_natCast]
    simp_rw [ENNReal.rpow_natCast]
    exact ENNReal.rpow_lt_top_of_nonneg (by positivity) hFin.ne
  exact memLp_iff.mpr hNorm

theorem actualSouthRead_Lp_moment_on_original_north_bound
    {T : Type} [NormedAddCommGroup T] [MeasurableSpace T] [BorelSpace T] [SecondCountableTopology T]
    {f : E₃ → T} (hf : Measurable f) (p : ℕ) (hp : p ≠ 0)
    [Fact (1 ≤ (p:ℝ≥0∞))] (hfS : MemLp f p (overlapVolume south)) :
    let F := actualSouthRead_memLp_naturalOnNorth hf p hp hfS
    ‖F.toLp (f ∘ northToSouth)‖ ^ p ≤ 125 * ‖hfS.toLp f‖ ^ p := by
  intro F
  have h := actualOverlap_north_read_lintegral_le_125 (fun y => ‖f y‖ₑ ^ p)
    (hf.enorm.pow_const p)
  change (∫⁻ x, ‖(f ∘ northToSouth) x‖ₑ ^ p ∂overlapVolume north) ≤
    (125:ℝ≥0∞) * (∫⁻ y, ‖f y‖ₑ ^ p ∂overlapVolume south) at h
  rw [←memLp_natural_power_as_actual_lintegral p hp F,←memLp_natural_power_as_actual_lintegral p hp hfS] at h
  rw [show (125:ℝ≥0∞) = ENNReal.ofReal 125 by norm_num,← ENNReal.ofReal_mul (by positivity)] at h
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h

private def actualNorthOverlapPullL2 {T : Type} [NormedAddCommGroup T]
    [MeasurableSpace T] [BorelSpace T] [SecondCountableTopology T]
    (f : Lp T 2 (overlapVolume south)) : Lp T 2 (overlapVolume north) :=
  let m := actualSouthRead_memLp_naturalOnNorth (Lp.stronglyMeasurable f).measurable 2 (by decide)
    (show MemLp (⇑f) ((2:ℕ):ℝ≥0∞) (overlapVolume south) from Lp.memLp f)
  m.toLp ((⇑f) ∘ northToSouth)

private theorem actualNorthOverlapPullL2_coe {T : Type} [NormedAddCommGroup T]
    [MeasurableSpace T] [BorelSpace T] [SecondCountableTopology T]
    (f : Lp T 2 (overlapVolume south)) :
    (⇑(actualNorthOverlapPullL2 f)) =ᵐ[overlapVolume north] (⇑f) ∘ northToSouth := by
  unfold actualNorthOverlapPullL2
  exact MemLp.coeFn_toLp _

private theorem actualNorthOverlapPullL2_sub {T : Type} [NormedAddCommGroup T]
    [MeasurableSpace T] [BorelSpace T] [SecondCountableTopology T]
    (f g : Lp T 2 (overlapVolume south)) :
    actualNorthOverlapPullL2 (f-g) = actualNorthOverlapPullL2 f - actualNorthOverlapPullL2 g := by
  apply Lp.ext
  filter_upwards [actualNorthOverlapPullL2_coe (f-g),actualNorthOverlapPullL2_coe f,
    actualNorthOverlapPullL2_coe g,Lp.coeFn_sub (actualNorthOverlapPullL2 f) (actualNorthOverlapPullL2 g),
    actual_overlap_chart_is_quasi_measure_preserving.ae_eq_comp (Lp.coeFn_sub f g)] with x h₀ h₁ h₂ h₃ h₄
  calc
    _ = (⇑(f-g) ∘ northToSouth) x := h₀
    _ = ((⇑f - ⇑g) ∘ northToSouth) x := h₄
    _ = _ := by
      rw [h₃,Pi.sub_apply,h₁,h₂]
      rfl

private theorem actualNorthOverlapPullL2_norm_le {T : Type} [NormedAddCommGroup T]
    [MeasurableSpace T] [BorelSpace T] [SecondCountableTopology T]
    (f : Lp T 2 (overlapVolume south)) :
    ‖actualNorthOverlapPullL2 f‖ ≤ 12 * ‖f‖ := by
  let : Fact (1 ≤ ((2:ℕ):ℝ≥0∞)) := ⟨by norm_num⟩
  have h := actualSouthRead_Lp_moment_on_original_north_bound (Lp.stronglyMeasurable f).measurable 2
    (by decide) (show MemLp (⇑f) ((2:ℕ):ℝ≥0∞) (overlapVolume south) from Lp.memLp f)
  have h₂ : ‖actualNorthOverlapPullL2 f‖ ^ 2 ≤ 125 * ‖f‖ ^ 2 := by
    simpa only [actualNorthOverlapPullL2,Lp.toLp_coeFn] using h
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity : 0 ≤ 12 * ‖f‖)).1
  exact h₂.trans (by nlinarith only [sq_nonneg ‖f‖])

/-- This is true strong convergence of the same south coefficient pulled by the
actual ψ, not just bare new L² membership in separate representatives. -/
theorem actualNorthOverlapPullL2_tendsto {T : Type} [NormedAddCommGroup T]
    [MeasurableSpace T] [BorelSpace T] [SecondCountableTopology T]
    (f : ℕ → Lp T 2 (overlapVolume south)) (u : Lp T 2 (overlapVolume south))
    (h : Tendsto f atTop (𝓝 u)) :
    Tendsto (fun n => actualNorthOverlapPullL2 (f n)) atTop (𝓝 (actualNorthOverlapPullL2 u)) := by
  rw [Metric.tendsto_atTop] at h ⊢
  intro ε hε
  obtain ⟨N,hN⟩ := h (ε / 12) (by positivity)
  refine ⟨N, fun n hn => ?_⟩
  rw [dist_eq_norm,←actualNorthOverlapPullL2_sub]
  have hsmall := hN n hn
  rw [dist_eq_norm] at hsmall
  exact (actualNorthOverlapPullL2_norm_le (f n-u)).trans_lt (by linarith only [hsmall])

open SpatialCubeNormalizedPrimitiveHasItsActualUniformBound
  (the_spatial_cube_normalized_primitive_has_its_actual_uniform_bound)

private abbrev trueSpatialD (i : Fin 3) (f : E₃ → ℝ) (x : E₃) : ℝ :=
  fderiv ℝ f x (capBasis i)

private theorem trueSpatialD_smooth {f : E₃ → ℝ}
    (hf : ContDiff ℝ ∞ f) (i : Fin 3) : ContDiff ℝ ∞ (trueSpatialD i f) :=
  (hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

private theorem trueSpatialD_sub {f g : E₃ → ℝ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (i : Fin 3) :
    trueSpatialD i (f-g) = trueSpatialD i f - trueSpatialD i g := by
  funext x
  change fderiv ℝ (f-g) x (capBasis i) = fderiv ℝ f x (capBasis i) - fderiv ℝ g x (capBasis i)
  rw [fderiv_sub (hf.differentiable (by simp) x) (hg.differentiable (by simp) x), _root_.sub_apply]

private theorem trueSpatialD_diag_sub {f g : E₃ → ℝ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (i : Fin 3) :
    trueSpatialD i (trueSpatialD i (f-g)) =
      trueSpatialD i (trueSpatialD i f) - trueSpatialD i (trueSpatialD i g) := by
  rw [trueSpatialD_sub hf hg, trueSpatialD_sub (trueSpatialD_smooth hf i) (trueSpatialD_smooth hg i)]

private theorem actualCube_norm_sq_read {ν : Measure E₃} (f : Lp ℝ 2 ν) :
    ‖f‖^2 = ∫ x, ‖f x‖^2 ∂ν := by
  calc
    _ = ⟪f,f⟫_ℝ := (real_inner_self_eq_norm_sq _).symm
    _ = ∫ x, ⟪f x,f x⟫_ℝ ∂ν := L2.inner_def _ _
    _ = _ := integral_congr_ae (Filter.Eventually.of_forall fun x => real_inner_self_eq_norm_sq _)

private theorem actualThree_norms_dominate_sq_sqrt (a : Fin 3 → ℝ) (ha : ∀ i, 0 ≤ a i) :
    Real.sqrt (∑ i, a i ^ 2) ≤ ∑ i, a i := by
  refine (Real.sqrt_le_iff).2 ⟨Finset.sum_nonneg (fun i _ => ha i), ?_⟩
  simp only [Fin.sum_univ_three]
  nlinarith only [mul_nonneg (ha 0) (ha 1),mul_nonneg (ha 0) (ha 2),mul_nonneg (ha 1) (ha 2)]

private def nativeScalarCube (r : ℝ) : Set E₃ :=
  {x | ∀ i : Fin 3, x i ∈ Icc (-r) r}

private def nativeScalarCubeMean (r : ℝ) (f : E₃ → ℝ) :=
  (∫ x in nativeScalarCube r, f x ∂originalLebesgue) / (originalLebesgue (nativeScalarCube r)).toReal

private theorem actualScalarCube_has_two_point_bound_for_smooth_original_derivatives
    (r : ℝ) (hr : 0 < r) (A : Set E₃) (χ : E₃ → ℝ) (hs : ContDiff ℝ ∞ χ)
    (hχc : HasCompactSupport χ) (hχQ : tsupport χ ⊆ nativeScalarCube r) (hχA : ∀ x ∈ A, χ x = 1) :
    ∃ K : ℝ, 0 < K ∧
      ∀ (f : E₃ → ℝ), ContDiff ℝ ∞ f →
        ∀ (D Q : Fin 3 → Lp ℝ 2 (originalLebesgue.restrict (nativeScalarCube r))),
        (∀ i, (⇑(D i)) =ᵐ[originalLebesgue.restrict (nativeScalarCube r)] trueSpatialD i f) →
        (∀ i, (⇑(Q i)) =ᵐ[originalLebesgue.restrict (nativeScalarCube r)] trueSpatialD i (trueSpatialD i f)) →
        ∀ x ∈ A, ∀ y ∈ A, ‖f x-f y‖ ≤ 2*K*((∑ i, ‖D i‖) + (∑ i, ‖Q i‖)) := by
  obtain ⟨K,hK,hThis⟩ := the_spatial_cube_normalized_primitive_has_its_actual_uniform_bound
    r hr A χ hs hχc hχQ hχA
  refine ⟨K,hK,?_⟩
  intro f hf D Q hD hQ x hx y hy
  let avg := nativeScalarCubeMean r f
  have hDenergy : (∑ i : Fin 3, ∫ z in nativeScalarCube r, ‖trueSpatialD i f z‖ ^ 2 ∂originalLebesgue) =
      ∑ i : Fin 3, ‖D i‖^2 := by
    apply Finset.sum_congr rfl
    intro i _
    exact (integral_congr_ae ((hD i).symm.mono (fun _ e => congrArg (fun a : ℝ => ‖a‖^2) e))).trans
      (actualCube_norm_sq_read _).symm
  have hQenergy :
      (∑ i : Fin 3, ∫ z in nativeScalarCube r, ‖trueSpatialD i (trueSpatialD i f) z‖ ^ 2 ∂originalLebesgue) =
        ∑ i : Fin 3, ‖Q i‖^2 := by
    apply Finset.sum_congr rfl
    intro i _
    exact (integral_congr_ae ((hQ i).symm.mono (fun _ e => congrArg (fun a : ℝ => ‖a‖^2) e))).trans
      (actualCube_norm_sq_read _).symm
  have hBound (z : E₃) (hz : z ∈ A) :
      ‖f z - avg‖ ≤ K*((∑ i, ‖D i‖) + (∑ i, ‖Q i‖)) := by
    have ha := hThis f hf z hz
    change ‖f z - avg‖ ≤ K*
      (Real.sqrt (∑ i : Fin 3, ∫ z in nativeScalarCube r, ‖trueSpatialD i f z‖ ^ 2 ∂originalLebesgue) +
       Real.sqrt (∑ i : Fin 3, ∫ z in nativeScalarCube r, ‖trueSpatialD i (trueSpatialD i f) z‖ ^ 2 ∂originalLebesgue)) at ha
    rw [hDenergy,hQenergy] at ha
    exact ha.trans (mul_le_mul_of_nonneg_left (add_le_add
      (actualThree_norms_dominate_sq_sqrt (fun i => ‖D i‖) (fun i => norm_nonneg _))
      (actualThree_norms_dominate_sq_sqrt (fun i => ‖Q i‖) (fun i => norm_nonneg _))) hK.le)
  calc
    _ = ‖(f x-avg)-(f y-avg)‖ := by congr 1; ring
    _ ≤ ‖f x-avg‖ + ‖f y-avg‖ := norm_sub_le _ _
    _ ≤ K*((∑ i, ‖D i‖) + (∑ i, ‖Q i‖)) + K*((∑ i, ‖D i‖) + (∑ i, ‖Q i‖)) :=
      add_le_add (hBound x hx) (hBound y hy)
    _ = _ := by ring


/-- A real cube coefficient's weak regularization has one actual continuous
representative. L² supplies a local anchor; all oscillation is from actual
derivative bounds. The physical alignment element later uses the fixed equator
point, not the auxiliary anchor selected in this proof. -/
theorem actualCubeWeakRegularization_gives_continuous_coefficient_and_oscillation
    (r : ℝ) (hr : 0 < r) (A : Set E₃) (χ : E₃ → ℝ) (hs : ContDiff ℝ ∞ χ)
    (hχc : HasCompactSupport χ) (hχQ : tsupport χ ⊆ nativeScalarCube r)
    (hχA : ∀ x ∈ A, χ x = 1) (hA : MeasurableSet A)
    (hApos : (originalLebesgue.restrict (nativeScalarCube r)) A ≠ 0) :
    ∃ K : ℝ, 0 < K ∧
      ∀ (F : ℕ → E₃ → ℝ), (∀ n, ContDiff ℝ ∞ (F n)) →
        let ν := originalLebesgue.restrict (nativeScalarCube r)
        ∀ (u : ℕ → Lp ℝ 2 ν) (D Q : Fin 3 → ℕ → Lp ℝ 2 ν)
          (u₀ : Lp ℝ 2 ν) (D₀ Q₀ : Fin 3 → Lp ℝ 2 ν),
          (∀ n, (⇑(u n)) =ᵐ[ν] F n) →
          (∀ i n, (⇑(D i n)) =ᵐ[ν] trueSpatialD i (F n)) →
          (∀ i n, (⇑(Q i n)) =ᵐ[ν] trueSpatialD i (trueSpatialD i (F n))) →
          Tendsto u atTop (𝓝 u₀) →
          (∀ i, Tendsto (D i) atTop (𝓝 (D₀ i))) →
          (∀ i, Tendsto (Q i) atTop (𝓝 (Q₀ i))) →
          ∃ F₀ : E₃ → ℝ, Measurable F₀ ∧ ContinuousOn F₀ A ∧
            (F₀ =ᵐ[ν.restrict A] ⇑u₀) ∧
            ∀ x ∈ A, ∀ y ∈ A,
              ‖F₀ x-F₀ y‖ ≤ 2*K*((∑ i, ‖D₀ i‖) + (∑ i, ‖Q₀ i‖)) := by
  obtain ⟨K,hK,hCube⟩ := actualScalarCube_has_two_point_bound_for_smooth_original_derivatives
    r hr A χ hs hχc hχQ hχA
  refine ⟨K,hK,?_⟩
  intro F hF ν u D Q u₀ D₀ Q₀ hU hD hQ limU limD limQ
  obtain ⟨σ,hσ,hσU⟩ := (tendstoInMeasure_of_tendsto_Lp limU).exists_seq_tendsto_ae
  have aeLim : ∀ᵐ x ∂ν, Tendsto (fun n => F (σ n) x) atTop (𝓝 (u₀ x)) := by
    filter_upwards [hσU,ae_all_iff.2 (fun n => hU n)] with x hx he
    exact hx.congr (fun n => he (σ n))
  have ha : ∃ x ∈ A, Tendsto (fun n => F (σ n) x) atTop (𝓝 (u₀ x)) := by
    by_contra h
    have hOutside : ∀ᵐ x ∂ν, x ∉ A := aeLim.mono fun x hx hxA => h ⟨x,hxA,hx⟩
    apply hApos
    change ν A = 0
    have h := ae_iff.1 hOutside
    have he : {x : E₃ | ¬ x ∉ A} = A := by ext x; simp
    exact he ▸ h
  obtain ⟨a,haA,haLim⟩ := ha
  have oscDiff (n m : ℕ) (x : E₃) (hx : x ∈ A) :
      ‖F (σ n) x-F (σ m) x‖ ≤
        2*K*((∑ i, ‖D i (σ n)-D i (σ m)‖) + (∑ i, ‖Q i (σ n)-Q i (σ m)‖)) +
        ‖F (σ n) a-F (σ m) a‖ := by
    have hrD (i : Fin 3) : (⇑(D i (σ n)-D i (σ m))) =ᵐ[ν] trueSpatialD i (F (σ n)-F (σ m)) := by
      rw [trueSpatialD_sub (hF _) (hF _)]
      filter_upwards [Lp.coeFn_sub (D i (σ n)) (D i (σ m)),hD i (σ n),hD i (σ m)]
        with z hdz h₁ h₂
      simpa only [Pi.sub_apply,h₁,h₂] using hdz
    have hrQ (i : Fin 3) : (⇑(Q i (σ n)-Q i (σ m))) =ᵐ[ν]
        trueSpatialD i (trueSpatialD i (F (σ n)-F (σ m))) := by
      rw [trueSpatialD_diag_sub (hF _) (hF _)]
      filter_upwards [Lp.coeFn_sub (Q i (σ n)) (Q i (σ m)),hQ i (σ n),hQ i (σ m)]
        with z hdq h₁ h₂
      simpa only [Pi.sub_apply,h₁,h₂] using hdq
    have hd := hCube (F (σ n)-F (σ m)) ((hF _).sub (hF _))
      (fun i => D i (σ n)-D i (σ m)) (fun i => Q i (σ n)-Q i (σ m)) hrD hrQ x hx a haA
    calc
      _ = ‖((F (σ n)-F (σ m)) x-(F (σ n)-F (σ m)) a) + (F (σ n)-F (σ m)) a‖ := by
        simp only [Pi.sub_apply,sub_add_cancel]
      _ ≤ _ + ‖(F (σ n)-F (σ m)) a‖ := norm_add_le _ _
      _ ≤ _ := add_le_add_left hd _
  have hd (i : Fin 3) : Tendsto (fun q : ℕ × ℕ => ‖D i (σ q.1)-D i (σ q.2)‖) atTop (𝓝 0) := by
    simpa only [dist_eq_norm,Function.comp_apply] using
      cauchySeq_iff_tendsto_dist_atTop_0.mp (((limD i).comp hσ.tendsto_atTop).cauchySeq)
  have hq (i : Fin 3) : Tendsto (fun q : ℕ × ℕ => ‖Q i (σ q.1)-Q i (σ q.2)‖) atTop (𝓝 0) := by
    simpa only [dist_eq_norm,Function.comp_apply] using
      cauchySeq_iff_tendsto_dist_atTop_0.mp (((limQ i).comp hσ.tendsto_atTop).cauchySeq)
  have ha0 : Tendsto (fun q : ℕ × ℕ => ‖F (σ q.1) a-F (σ q.2) a‖) atTop (𝓝 0) := by
    simpa only [dist_eq_norm] using cauchySeq_iff_tendsto_dist_atTop_0.mp haLim.cauchySeq
  have hsumD : Tendsto (fun q : ℕ × ℕ => ∑ i, ‖D i (σ q.1)-D i (σ q.2)‖) atTop (𝓝 0) := by
    simpa only [Finset.sum_const_zero] using tendsto_finsetSum Finset.univ (fun i _ => hd i)
  have hsumQ : Tendsto (fun q : ℕ × ℕ => ∑ i, ‖Q i (σ q.1)-Q i (σ q.2)‖) atTop (𝓝 0) := by
    simpa only [Finset.sum_const_zero] using tendsto_finsetSum Finset.univ (fun i _ => hq i)
  have htotal : Tendsto (fun q : ℕ × ℕ => 2*K*
        ((∑ i, ‖D i (σ q.1)-D i (σ q.2)‖)+(∑ i, ‖Q i (σ q.1)-Q i (σ q.2)‖))+
          ‖F (σ q.1) a-F (σ q.2) a‖) atTop (𝓝 0) := by
    simpa only [add_zero,mul_zero] using (((hsumD.add hsumQ).const_mul (2*K)).add ha0)
  have hc : UniformCauchySeqOn (fun n => F (σ n)) atTop A := by
    apply Metric.uniformCauchySeqOn_iff.2
    intro ε hε
    obtain ⟨N,hN⟩ := eventually_atTop.1 ((tendsto_order.1 htotal).2 ε hε)
    refine ⟨max N.1 N.2,fun n hn m hm x hx => ?_⟩
    rw [dist_eq_norm]
    exact (oscDiff n m x hx).trans_lt
      (hN (n,m) ⟨(le_max_left _ _).trans hn,(le_max_right _ _).trans hm⟩)
  classical
  have ex (x : E₃) (hx : x ∈ A) :
      ∃ b : ℝ, Tendsto (fun n => F (σ n) x) atTop (𝓝 b) :=
    cauchySeq_tendsto_of_complete (hc.cauchySeq hx)
  let G (x : E₃) := if hx : x ∈ A then Classical.choose (ex x hx) else 0
  have hG : TendstoUniformlyOn (fun n => F (σ n)) G atTop A := by
    refine hc.tendstoUniformlyOn_of_tendsto ?_
    intro x hx
    simpa [G,hx] using Classical.choose_spec (ex x hx)
  have hGc : ContinuousOn G A := hG.continuousOn
    (Filter.Eventually.of_forall (fun n => (hF (σ n)).continuous.continuousOn)).frequently
  have hGm : Measurable G := by
    have hm := hGc.measurable_piecewise (g := fun _ : E₃ => (0:ℝ)) continuousOn_const hA
    have he : A.piecewise G (fun _ => (0:ℝ)) = G := by
      funext x
      by_cases hx : x ∈ A <;> simp [G,Set.piecewise,hx]
    rw [he] at hm
    exact hm
  have hGae : G =ᵐ[ν.restrict A] ⇑u₀ := by
    filter_upwards [ae_restrict_of_ae (s := A) aeLim,ae_restrict_mem hA] with x hx hxA
    exact tendsto_nhds_unique (hG.tendsto_at hxA) hx
  refine ⟨G,hGm,hGc,hGae,?_⟩
  intro x hx y hy
  have hLeft := ((hG.tendsto_at hx).sub (hG.tendsto_at hy)).norm
  have hD0 : Tendsto (fun n => ∑ i, ‖D i (σ n)‖) atTop (𝓝 (∑ i, ‖D₀ i‖)) :=
    tendsto_finsetSum Finset.univ (fun i _ => ((limD i).comp hσ.tendsto_atTop).norm)
  have hQ0 : Tendsto (fun n => ∑ i, ‖Q i (σ n)‖) atTop (𝓝 (∑ i, ‖Q₀ i‖)) :=
    tendsto_finsetSum Finset.univ (fun i _ => ((limQ i).comp hσ.tendsto_atTop).norm)
  exact le_of_tendsto_of_tendsto hLeft ((hD0.add hQ0).const_mul (2*K))
    (Filter.Eventually.of_forall fun n => hCube (F (σ n)) (hF _)
      (fun i => D i (σ n)) (fun i => Q i (σ n)) (fun i => hD i _) (fun i => hQ i _) x hx y hy)




open private radius_le from
  KnotHolonomy.ProofExecution20261113.SpatialWeakScalarGradientsHaveTheirActualSmoothApproximation

/-- Smoothing on the original restricted measure, not a change of test patch or a
hypothesis of smooth approximability. Derivative equalities hold pointwise on the
same open neighborhood of the compact actual test support. -/
theorem actualWeakFirstRows_have_their_same_test_compact_mollification
    {O K : Set E₃} (hO : IsOpen O) (hOc : IsCompact (closure O))
    (hK : IsCompact K) (hKO : K ⊆ O)
    (f : Lp ℝ 2 (originalLebesgue.restrict O))
    (D : Fin 3 → Lp ℝ 2 (originalLebesgue.restrict O))
    (hd : ∀ i, OriginalWeakSpatialRowOn O (⇑f) (⇑(D i)) i) :
    ∃ (W : Set E₃) (F : ℕ → E₃ → ℝ) (G : Fin 3 → ℕ → E₃ → ℝ)
        (fₙ : ℕ → Lp ℝ 2 (originalLebesgue.restrict O))
        (Dₙ : Fin 3 → ℕ → Lp ℝ 2 (originalLebesgue.restrict O)),
      IsOpen W ∧ K ⊆ W ∧ W ⊆ O ∧
      (∀ n, ContDiff ℝ ∞ (F n)) ∧ (∀ i n, ContDiff ℝ ∞ (G i n)) ∧
      (∀ n, (⇑(fₙ n)) =ᵐ[originalLebesgue.restrict O] F n) ∧
      (∀ i n, (⇑(Dₙ i n)) =ᵐ[originalLebesgue.restrict O] G i n) ∧
      (∀ i n x, x ∈ W → fderiv ℝ (F n) x (capBasis i) = G i n x) ∧
      Tendsto fₙ atTop (𝓝 f) ∧ ∀ i, Tendsto (Dₙ i) atTop (𝓝 (D i)) := by
  obtain ⟨r,hr,hBuffer⟩ := hK.exists_thickening_subset_open hO hKO
  let W := Metric.thickening (r / 2) K
  have hW : IsOpen W := Metric.isOpen_thickening
  have hKW : K ⊆ W := Metric.self_subset_thickening (by positivity) K
  have hWO : W ⊆ O := by
    intro x hx
    obtain ⟨z,hz,hd⟩ := Metric.mem_thickening_iff.mp hx
    exact hBuffer (Metric.mem_thickening_iff.mpr ⟨z,hz,by linarith⟩)
  let μS := originalLebesgue.restrict O
  let μ := originalLebesgue
  let κ (n : ℕ) : E₃ → ℝ := (bump r hr n).normed μ
  have hκ (n : ℕ) : ContDiff ℝ ∞ (κ n) := (bump r hr n).contDiff_normed
  have hκc (n : ℕ) : HasCompactSupport (κ n) := (bump r hr n).hasCompactSupport_normed
  have hκpos (n : ℕ) (z : E₃) : 0 ≤ κ n z := (bump r hr n).nonneg_normed z
  have hκsupp (n : ℕ) : tsupport (κ n) ⊆ Metric.closedBall (0 : E₃) (radius r n) :=
    ((bump r hr n).tsupport_normed_eq (μ := μ)).le
  have hκmass (n : ℕ) : (∫ y, κ n y ∂μ) = 1 := (bump r hr n).integral_normed
  have refl (n : ℕ) (x : E₃) (hx : x ∈ W) : tsupport (fun y => κ n (x-y)) ⊆ O := by
    have hReflect : Continuous (fun y : E₃ => x-y) := continuous_const.sub continuous_id
    have hSupp : tsupport (fun y => κ n (x-y)) ⊆ (fun y => x-y) ⁻¹' tsupport (κ n) :=
      closure_minimal (fun _ hy => subset_closure hy) ((isClosed_tsupport _).preimage hReflect)
    obtain ⟨z,hz,hxz⟩ := Metric.mem_thickening_iff.mp hx
    intro y hy
    have hxy : dist y x ≤ radius r n := by
      have hd := hκsupp n (hSupp hy)
      simpa only [Metric.mem_closedBall,dist_zero_right,dist_comm y x,dist_eq_norm,sub_zero] using hd
    apply hBuffer
    refine Metric.mem_thickening_iff.mpr ⟨z,hz,?_⟩
    have hh := dist_triangle y x z
    linarith only [hh,hxy,hxz,radius_le hr n,hr]
  let F (w : Lp ℝ 2 μS) (n : ℕ) (x : E₃) := ∫ y, w y * κ n (x-y) ∂μS
  have hSmooth (w : Lp ℝ 2 μS) (n : ℕ) : ContDiff ℝ ∞ (F w n) :=
    (the_spatial_restricted_lp_has_its_actual_convolution_derivatives O hO hOc w (κ n) (hκ n) (hκc n)).1
  have hD (i : Fin 3) (n : ℕ) (x : E₃) (hx : x ∈ W) :
      fderiv ℝ (F f n) x (capBasis i) = F (D i) n x := by
    have ht := the_spatial_restricted_lp_has_its_actual_convolution_derivatives
      O hO hOc f (κ n) (hκ n) (hκc n)
    refine ht.2.2 i (D i) ?_ x (refl n x hx)
    intro φ hφ hc hsub
    have e := hd i φ hφ hc hsub
    simpa only [smul_eq_mul,mul_comm,neg_neg] using (congrArg Neg.neg e).symm
  have smoothLp (w : Lp ℝ 2 μS) :
      ∃ s : ℕ → Lp ℝ 2 μS, (∀ n, (⇑(s n)) =ᵐ[μS] F w n) ∧ Tendsto s atTop (𝓝 w) := by
    obtain ⟨z,s,hz,_,hs,_,_,hl⟩ :=
      the_same_spatial_restricted_lp_has_its_actual_mollifier_limit O hO hOc w (radius r) κ
        (radius_pos hr) (radius_tendsto r) hκ hκpos hκsupp hκmass
    let : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
    let res := LpToLpRestrictCLM E₃ ℝ ℝ μ 2 O
    have hRz : res z = w := by
      apply Lp.ext
      filter_upwards [LpToLpRestrictCLM_coeFn ℝ O z,ae_restrict_of_ae (s := O) hz,
        ae_restrict_mem hO.measurableSet] with x hx hz' hxO
      rw [hx,hz',Set.indicator_of_mem hxO]
    refine ⟨fun n => res (s n),fun n => ?_,?_⟩
    · exact (LpToLpRestrictCLM_coeFn ℝ O (s n)).trans (ae_restrict_of_ae (s := O) (hs n))
    · rw [← hRz]
      exact res.continuous.continuousAt.tendsto.comp hl
  obtain ⟨s,hs,hLim⟩ := smoothLp f
  choose t ht hLimD using fun i : Fin 3 => smoothLp (D i)
  exact ⟨W,F f,fun i => F (D i),s,t,hW,hKW,hWO,hSmooth f,fun i => hSmooth (D i),hs,ht,hD,hLim,hLimD⟩



private theorem actualSmoothFixedMultiplier_memLp_two {ν : Measure E₃}
    {φ g : E₃ → ℝ} (hφ : Continuous φ) (hc : HasCompactSupport φ) (hg : MemLp g 2 ν) :
    MemLp (fun x => φ x * g x) 2 ν := by
  obtain ⟨m,hm⟩ := hc.isCompact.exists_bound_of_continuousOn hφ.continuousOn
  have hM x : ‖φ x‖ ≤ max m 0 := by
    by_cases hx : x ∈ tsupport φ
    · exact (hm x hx).trans (le_max_left _ _)
    · rw [image_eq_zero_of_notMem_tsupport hx,norm_zero]
      exact le_max_right _ _
  exact hg.of_le_mul (c := max m 0) (hφ.aestronglyMeasurable.mul hg.aestronglyMeasurable)
    (Eventually.of_forall fun x => by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hM x) (norm_nonneg _))

private theorem actualScalarL2_pairing_keeps_same_test_limit {ν : Measure E₃}
    (u : ℕ → Lp ℝ 2 ν) (u₀ : Lp ℝ 2 ν)
    (v : E₃ → ℝ) (hv : MemLp v 2 ν) (hu : Tendsto u atTop (𝓝 u₀))
    (F : ℕ → E₃ → ℝ) (hF : ∀ n, (⇑(u n)) =ᵐ[ν] F n) :
    Tendsto (fun n => ∫ x, F n x * v x ∂ν) atTop (𝓝 (∫ x, u₀ x * v x ∂ν)) := by
  have h := scalarLp_test_pairing_tendsto u u₀ (hv.toLp v) hu
  have he (w : Lp ℝ 2 ν) : (∫ x, w x * hv.toLp v x ∂ν) = ∫ x, w x * v x ∂ν := by
    apply integral_congr_ae
    filter_upwards [hv.coeFn_toLp] with x hx
    rw [hx]
  change Tendsto (fun n => ∫ x, u n x * hv.toLp v x ∂ν) atTop
    (𝓝 (∫ x, u₀ x * hv.toLp v x ∂ν)) at h
  rw [he u₀] at h
  refine h.congr fun n => (he (u n)).trans ?_
  apply integral_congr_ae
  filter_upwards [hF n] with x hx
  rw [hx]

/-- Weak multiplication of the actual scalar entries in dimension three.
Only the four L² inputs are used for the distributional identity. Neither
representative is assumed smooth, nor is either multiplicand assumed L∞. -/
theorem actual_open_E3_weak_product_keeps_its_two_real_ordered_terms
    {O : Set E₃} (hO : IsOpen O) (hcO : IsCompact (closure O))
    (f : Lp ℝ 2 (originalLebesgue.restrict O))
    (D : Fin 3 → Lp ℝ 2 (originalLebesgue.restrict O))
    (hf : ∀ j, OriginalWeakSpatialRowOn O (⇑f) (⇑(D j)) j)
    (g Q : Lp ℝ 2 (originalLebesgue.restrict O)) (i : Fin 3)
    (hg : OriginalWeakSpatialRowOn O (⇑g) (⇑Q) i) :
    OriginalWeakSpatialRowOn O (fun x => f x * g x)
      (fun x => D i x * g x + f x * Q x) i := by
  intro φ hφ hφc hφO
  let ν := originalLebesgue.restrict O
  obtain ⟨W,F,G,s,t,hW,hKW,hWO,hF,hG,hs,ht,hDer,hLim,hLimD⟩ :=
    actualWeakFirstRows_have_their_same_test_compact_mollification hO hcO hφc.isCompact hφO f D hf
  let τ := fun x => fderiv ℝ φ x (capBasis i)
  have hτ : Continuous τ := (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hτc : HasCompactSupport τ := hφc.fderiv_apply ℝ (capBasis i)
  have hφg : MemLp (fun x => φ x * g x) 2 ν :=
    actualSmoothFixedMultiplier_memLp_two hφ.continuous hφc (Lp.memLp g)
  have hφQ : MemLp (fun x => φ x * Q x) 2 ν :=
    actualSmoothFixedMultiplier_memLp_two hφ.continuous hφc (Lp.memLp Q)
  have hτg : MemLp (fun x => τ x * g x) 2 ν :=
    actualSmoothFixedMultiplier_memLp_two hτ hτc (Lp.memLp g)
  have hStage (n : ℕ) :
      (∫ x, G i n x * (φ x * g x) ∂ν) + (∫ x, F n x * (φ x * Q x) ∂ν) =
        -(∫ x, F n x * (τ x * g x) ∂ν) := by
    let Ψ (x : E₃) := φ x * F n x
    have hΨ : ContDiff ℝ ∞ Ψ := hφ.mul (hF n)
    have hSupp : Function.support Ψ ⊆ Function.support φ := by
      intro x hx h₀
      exact hx (show Ψ x = 0 by simp [Ψ,show φ x = 0 from h₀])
    have hΨc : HasCompactSupport Ψ := hφc.mono hSupp
    have hDΨ (x : E₃) : fderiv ℝ Ψ x (capBasis i) =
        τ x * F n x + φ x * G i n x := by
      have h1 := (hφ.differentiable (by simp) x).hasFDerivAt
      have h2 := ((hF n).differentiable (by simp) x).hasFDerivAt
      change fderiv ℝ (φ * F n) x (capBasis i) = _
      rw [(h1.mul h2).fderiv]
      have ee : φ x * fderiv ℝ (F n) x (capBasis i) = φ x * G i n x := by
        by_cases hx : x ∈ tsupport φ
        · rw [hDer i n x (hKW hx)]
        · rw [image_eq_zero_of_notMem_tsupport hx,zero_mul,zero_mul]
      simpa only [_root_.add_apply,_root_.smul_apply,smul_eq_mul,
        mul_comm (F n x),add_comm] using congrArg (fun z => z + τ x * F n x) ee
    have e := hg Ψ hΨ hΨc ((closure_mono hSupp).trans hφO)
    change (∫ x, Ψ x * Q x ∂ν) = -(∫ x, fderiv ℝ Ψ x (capBasis i) * g x ∂ν) at e
    have eL : (fun x => Ψ x * Q x) = fun x => F n x * (φ x * Q x) := by
      funext x
      dsimp [Ψ]
      ring
    have eR : (fun x => fderiv ℝ Ψ x (capBasis i) * g x) =
        fun x => F n x * (τ x * g x) + G i n x * (φ x * g x) := by
      funext x
      rw [hDΨ x]
      ring
    have hFm : MemLp (F n) 2 ν := (memLp_congr_ae (hs n)).mp (Lp.memLp (s n))
    have hGm : MemLp (G i n) 2 ν := (memLp_congr_ae (ht i n)).mp (Lp.memLp (t i n))
    have hSum : (∫ x, F n x * (τ x * g x) + G i n x * (φ x * g x) ∂ν) =
        (∫ x, F n x * (τ x * g x) ∂ν) + (∫ x, G i n x * (φ x * g x) ∂ν) :=
      integral_add (hFm.integrable_mul hτg) (hGm.integrable_mul hφg)
    rw [eL,eR,hSum] at e
    linarith only [e]
  have h1 := actualScalarL2_pairing_keeps_same_test_limit (t i) (D i) _ hφg (hLimD i) (G i) (ht i)
  have h2 := actualScalarL2_pairing_keeps_same_test_limit s f _ hφQ hLim F hs
  have h3 := actualScalarL2_pairing_keeps_same_test_limit s f _ hτg hLim F hs
  have hLimEq := tendsto_nhds_unique ((h1.add h2).congr hStage) h3.neg
  change (∫ x, φ x * (D i x * g x + f x * Q x) ∂ν) = -(∫ x, τ x * (f x * g x) ∂ν)
  calc
    _ = (∫ x, D i x * (φ x * g x) + f x * (φ x * Q x) ∂ν) := by
      apply integral_congr_ae
      exact Eventually.of_forall fun x => by ring
    _ = _ := by
      have hSum : (∫ x, D i x * (φ x * g x) + f x * (φ x * Q x) ∂ν) =
          (∫ x, D i x * (φ x * g x) ∂ν) + (∫ x, f x * (φ x * Q x) ∂ν) :=
        integral_add ((Lp.memLp (D i)).integrable_mul hφg) ((Lp.memLp f).integrable_mul hφQ)
      rw [hSum,hLimEq]
      congr 1
      apply integral_congr_ae
      exact Eventually.of_forall fun x => by ring





open private exists_lp_pullback local_mul_continuous chain_partial ae_pullback
  testPairing testPairing_eq_of_ae sum_testPairing_eq local_smooth_ibp from
  KnotHolonomy.ProofExecution20261113.SpatialWeakGradientsPullBackThroughTheirActualSmoothChart

private theorem actualNativeSouthOverlap_closure_compact :
    IsCompact (closure (originalOverlapDomain south)) := by
  have hsub : originalOverlapDomain south ⊆ Metric.closedBall (0:E₃) (1/2:ℝ) :=
    (originalOverlap_subset_own_chart (Or.inr rfl)).trans Metric.ball_subset_closedBall
  exact (isCompact_closedBall _ _).of_isClosed_subset isClosed_closure
    (closure_minimal hsub Metric.isClosed_closedBall)

/-- The genuine south scalar weak row transported along the actual overlap
transition. Smooth approximants are taken on the original south measure, and
the derivative of each is used precisely on the image of the compact test support.
This theorem does not assume continuity of the given weak representative. -/
theorem actualWeakScalarRow_uses_its_actual_north_south_rechart
    (f : Lp ℝ 2 (overlapVolume south))
    (D : Fin 3 → Lp ℝ 2 (overlapVolume south))
    (hD : ∀ i, OriginalWeakSpatialRowOn (originalOverlapDomain south) (⇑f) (⇑(D i)) i) :
    ∀ i, OriginalWeakSpatialRowOn (originalOverlapDomain north) (fun x => f (northToSouth x))
      (fun x => ∑ l : Fin 3, D l (northToSouth x) * actualRechartFirst i l x) i := by
  let O := originalOverlapDomain north
  let O' := originalOverlapDomain south
  let μ := overlapVolume north
  let ν := overlapVolume south
  have ho : IsOpen O := originalOverlapDomain_open north
  have ho' : IsOpen O' := originalOverlapDomain_open south
  obtain ⟨_,_,_,_,_,_,_,_,_,hGeo,_,_⟩ := the_two_B2811_caps_have_their_actual_same_sphere_overlap_transition
  have hMap : MapsTo northToSouth O O' := fun x hx => (hGeo x hx).1
  have hψ : ContDiffOn ℝ ∞ northToSouth O := by
    intro x hx
    exact (hGeo x hx).2.2.2.1.contDiffWithinAt
  obtain ⟨pull,hPull⟩ := exists_lp_pullback (μ:=μ) (ν:=ν) (T:=northToSouth)
    actualNorthToSouth_measurable.aemeasurable (c:=(125:ℝ≥0∞)) (by norm_num)
    actual_overlap_chart_map_dominated_by_same_southern_volume
  intro i φ hφ hφc hφO
  let K := northToSouth '' tsupport φ
  have hK : IsCompact K := hφc.isCompact.image_of_continuousOn (hψ.continuousOn.mono hφO)
  have hKO : K ⊆ O' := by
    rintro y ⟨x,hx,rfl⟩
    exact hMap (hφO hx)
  obtain ⟨W,F,G,s,t,hW,hKW,hWO,hF,hG,hs,ht,hDer,hLim,hLimD⟩ :=
    actualWeakFirstRows_have_their_same_test_compact_mollification ho'
      actualNativeSouthOverlap_closure_compact hK hKO f D hD
  let b (l : Fin 3) (x : E₃) := actualRechartFirst i l x
  let τ (x : E₃) := fderiv ℝ φ x (capBasis i)
  have hτ : Continuous τ := (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hτc : HasCompactSupport τ := hφc.fderiv_apply ℝ (capBasis i)
  have hτm : MemLp τ 2 μ := (hτ.memLp_of_hasCompactSupport (μ:=originalLebesgue) hτc).restrict O
  have hm (l : Fin 3) : MemLp (fun x => b l x * φ x) 2 μ := by
    have hbc : ContinuousOn (b l) O :=
      (EuclideanSpace.proj l).continuous.comp_continuousOn
        ((hψ.continuousOn_fderiv_of_isOpen ho (by simp)).clm_apply continuousOn_const)
    exact ((local_mul_continuous ho hbc hφ.continuous hφO).memLp_of_hasCompactSupport
      (μ:=originalLebesgue) hφc.mul_left).restrict O
  have hRepF (n : ℕ) : (fun x => F n (northToSouth x)) =ᵐ[μ] ⇑(pull (s n)) :=
    (actual_overlap_chart_is_quasi_measure_preserving.ae_eq_comp (hs n)).symm.trans (hPull _).symm
  have hRepD (n : ℕ) (l : Fin 3) : (fun x => G l n (northToSouth x)) =ᵐ[μ] ⇑(pull (t l n)) :=
    (actual_overlap_chart_is_quasi_measure_preserving.ae_eq_comp (ht l n)).symm.trans (hPull _).symm
  have hRead (n : ℕ) : ∀ᵐ x ∂μ,
      (∑ l : Fin 3, G l n (northToSouth x) * b l x) =
      ∑ l : Fin 3, pull (t l n) x * b l x := by
    filter_upwards [ae_all_iff.2 (hRepD n)] with x hx
    exact Finset.sum_congr rfl (fun l _ => congrArg (fun z => z * b l x) (hx l))
  have hReadLimit : ∀ᵐ x ∂μ,
      (∑ l : Fin 3, D l (northToSouth x) * b l x) =
      ∑ l : Fin 3, pull (D l) x * b l x := by
    filter_upwards [ae_all_iff.2 (fun l : Fin 3 => hPull (D l))] with x hx
    exact Finset.sum_congr rfl (fun l _ => congrArg (fun z => z * b l x) (hx l).symm)
  let L (n : ℕ) := testPairing hτm (pull (s n))
  let R (n : ℕ) := ∑ l : Fin 3, testPairing (hm l) (pull (t l n))
  let L₀ := testPairing hτm (pull f)
  let R₀ := ∑ l : Fin 3, testPairing (hm l) (pull (D l))
  have stage (n : ℕ) : L n = -R n := by
    dsimp only [L,R]
    rw [testPairing_eq_of_ae hτm _ (hRepF n),sum_testPairing_eq b hm _ (hRead n)]
    have hOn : ContDiffOn ℝ ∞ (F n ∘ northToSouth) O :=
      (hF n).contDiffOn.comp hψ (mapsTo_univ _ _)
    have hEq := local_smooth_ibp ho hOn hφ hφc hφO i
    change (∫ x, F n (northToSouth x) * τ x ∂μ) =
      -(∫ x, fderiv ℝ (F n ∘ northToSouth) x (capBasis i) * φ x ∂μ) at hEq
    rw [hEq]
    congr 1
    apply integral_congr_ae
    exact Eventually.of_forall fun x => by
      change fderiv ℝ (F n ∘ northToSouth) x (capBasis i) * φ x =
        (∑ l : Fin 3, G l n (northToSouth x) * b l x) * φ x
      by_cases hx : x ∈ tsupport φ
      · have hxO := hφO hx
        have hMem : northToSouth x ∈ W := hKW ⟨x,hx,rfl⟩
        have hChain := chain_partial
          (((hψ x hxO).contDiffAt (ho.mem_nhds hxO)).differentiableAt (by simp))
          ((hF n).differentiable (by simp) (northToSouth x)) i
        change fderiv ℝ (F n ∘ northToSouth) x (capBasis i) =
          ∑ l : Fin 3, fderiv ℝ (F n) (northToSouth x) (capBasis l) * b l x at hChain
        rw [hChain]
        congr 1
        exact Finset.sum_congr rfl (fun l _ => congrArg (fun z => z * b l x) (hDer l n _ hMem))
      · rw [image_eq_zero_of_notMem_tsupport hx,mul_zero,mul_zero]
  have hL : Tendsto L atTop (𝓝 L₀) :=
    (testPairing hτm).continuous.continuousAt.tendsto.comp (pull.continuous.continuousAt.tendsto.comp hLim)
  have hR : Tendsto R atTop (𝓝 R₀) :=
    tendsto_finsetSum Finset.univ fun l _ =>
      (testPairing (hm l)).continuous.continuousAt.tendsto.comp
        (pull.continuous.continuousAt.tendsto.comp (hLimD l))
  have hLimEq : L₀ = -R₀ := tendsto_nhds_unique hL (hR.neg.congr fun n => (stage n).symm)
  have hl : L₀ = ∫ x, f (northToSouth x) * τ x ∂μ :=
    testPairing_eq_of_ae hτm _ (hPull f).symm
  have hr : R₀ = ∫ x, (∑ l : Fin 3, D l (northToSouth x) * b l x) * φ x ∂μ :=
    sum_testPairing_eq b hm _ hReadLimit
  rw [hl,hr] at hLimEq
  change (∫ x, φ x * (∑ l : Fin 3, D l (northToSouth x) * b l x) ∂μ) =
    -(∫ x, τ x * f (northToSouth x) ∂μ)
  simpa only [neg_neg,mul_comm] using (congrArg Neg.neg hLimEq).symm

/-- The compact alignment set is the actual connected equatorial band of the
original two charts. The norm bounds are the previously proved native values. -/
theorem originalAlignedNorthBand_is_preconnected :
    IsPreconnected (originalBandDomain north) := by
  let a := Real.sqrt (28/225:ℝ)
  let b := Real.sqrt (36/175:ℝ)
  let P : Set (ℝ × E₃) := Icc a b ×ˢ Metric.sphere (0:E₃) 1
  let F : ℝ × E₃ → E₃ := fun z => z.1 • z.2
  have ha : 0 < a := Real.sqrt_pos.2 (by norm_num)
  have hb : 0 ≤ b := Real.sqrt_nonneg _
  have ea : a^2 = (28/225:ℝ) := Real.sq_sqrt (by norm_num)
  have eb : b^2 = (36/175:ℝ) := Real.sq_sqrt (by norm_num)
  have hEq : F '' P = originalBandDomain north := by
    rw [originalClosedBand_has_its_actual_north_radial_bounds]
    ext x
    constructor
    · rintro ⟨⟨r,q⟩,hz,rfl⟩
      change (a ≤ r ∧ r ≤ b) ∧ q ∈ Metric.sphere (0:E₃) 1 at hz
      have hq : ‖q‖ = 1 := by simpa only [Metric.mem_sphere,dist_zero_right] using hz.2
      have hr : 0 ≤ r := ha.le.trans hz.1.1
      change (28/225:ℝ) ≤ ‖r • q‖^2 ∧ ‖r • q‖^2 ≤ (36/175:ℝ)
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hr,hq,mul_one,← ea,← eb]
      exact ⟨(sq_le_sq₀ ha.le hr).2 hz.1.1,(sq_le_sq₀ hr hb).2 hz.1.2⟩
    · intro hx
      change (28/225:ℝ) ≤ ‖x‖^2 ∧ ‖x‖^2 ≤ (36/175:ℝ) at hx
      rw [← ea,← eb] at hx
      have hax := (sq_le_sq₀ ha.le (norm_nonneg x)).1 hx.1
      have hxb := (sq_le_sq₀ (norm_nonneg x) hb).1 hx.2
      have hr : 0 < ‖x‖ := ha.trans_le hax
      let u : E₃ := ‖x‖⁻¹ • x
      have hu : ‖u‖ = 1 := by
        rw [show u = ‖x‖⁻¹ • x from rfl,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.2 hr)]
        exact inv_mul_cancel₀ hr.ne'
      refine ⟨(‖x‖,u),⟨⟨hax,hxb⟩,?_⟩,?_⟩
      · simpa only [Metric.mem_sphere,dist_zero_right] using hu
      · change ‖x‖ • (‖x‖⁻¹ • x) = x
        rw [smul_smul,mul_inv_cancel₀ hr.ne',one_smul]
  have hrank : 1 < Module.rank ℝ E₃ := by
    rw [← Module.finrank_eq_rank,finrank_euclideanSpace_fin]
    norm_num
  have hs := (isConnected_sphere hrank (0:E₃) (r:=1) (by norm_num)).isPreconnected
  have hP : IsPreconnected P := isPreconnected_Icc.prod hs
  have hc : Continuous F := continuous_fst.smul continuous_snd
  rw [← hEq]
  exact hP.image F hc.continuousOn




/-- Multiplication by the actual smooth chart coefficient needs only its
smoothness on O, because each original test is compactly supported in O. -/
private theorem actualWeakScalarRow_mul_local_smooth_coefficient
    {O : Set E₃} (ho : IsOpen O) {a f D : E₃ → ℝ}
    (ha : ContDiffOn ℝ ∞ a O)
    (hf : MemLp f 2 (originalLebesgue.restrict O))
    (hD : MemLp D 2 (originalLebesgue.restrict O))
    (i : Fin 3) (h : OriginalWeakSpatialRowOn O f D i) :
    OriginalWeakSpatialRowOn O (fun x => a x * f x)
      (fun x => fderiv ℝ a x (capBasis i) * f x + a x * D x) i := by
  intro φ hφ hc hφO
  let ν := originalLebesgue.restrict O
  let Ψ (x : E₃) := φ x * a x
  let τ (x : E₃) := fderiv ℝ φ x (capBasis i)
  let a' (x : E₃) := fderiv ℝ a x (capBasis i)
  have hΨs : Function.support Ψ ⊆ Function.support φ := by
    intro x hx h0
    exact hx (show Ψ x = 0 by simp [Ψ,show φ x = 0 from h0])
  have hΨc : HasCompactSupport Ψ := hc.mono hΨs
  have hΨO := (closure_mono hΨs).trans hφO
  have hΨ : ContDiff ℝ ∞ Ψ := by
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : x ∈ O
    · exact hφ.contDiffAt.mul ((ha x hx).contDiffAt (ho.mem_nhds hx))
    · have hne : x ∉ tsupport φ := fun t => hx (hφO t)
      have ev : ∀ᶠ y in 𝓝 x, y ∉ tsupport φ := (isClosed_tsupport φ).isOpen_compl.mem_nhds hne
      refine (contDiffAt_const (c:=(0:ℝ))).congr_of_eventuallyEq ?_
      exact ev.mono fun y hy => by simp [Ψ,image_eq_zero_of_notMem_tsupport hy]
  have hτc : HasCompactSupport τ := hc.fderiv_apply ℝ (capBasis i)
  have hτO : tsupport τ ⊆ O := (tsupport_fderiv_apply_subset ℝ (capBasis i)).trans hφO
  have hτ : Continuous τ := (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hDa : ContinuousOn a' O :=
    (ha.continuousOn_fderiv_of_isOpen ho (by simp)).clm_apply continuousOn_const
  have hT : ∀ x, fderiv ℝ Ψ x (capBasis i) = τ x * a x + φ x * a' x := by
    intro x
    by_cases hx : x ∈ O
    · have h1 := (hφ.differentiable (by simp) x).hasFDerivAt
      have h2 := (((ha x hx).contDiffAt (ho.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt
      change fderiv ℝ (φ * a) x (capBasis i) = _
      rw [(h1.mul h2).fderiv]
      simp [_root_.add_apply,_root_.smul_apply,smul_eq_mul,τ,a',mul_comm,add_comm]
    · have hs : x ∉ tsupport Ψ := fun h => hx (hΨO h)
      have hd : x ∉ tsupport (fun y => fderiv ℝ Ψ y (capBasis i)) :=
        fun h => hs (tsupport_fderiv_apply_subset ℝ (capBasis i) h)
      rw [image_eq_zero_of_notMem_tsupport hd,
        image_eq_zero_of_notMem_tsupport (fun h => hx (hτO h)),
        image_eq_zero_of_notMem_tsupport (fun h => hx (hφO h)),zero_mul,zero_mul,add_zero]
  have hΨm : MemLp Ψ 2 ν := (hΨ.continuous.memLp_of_hasCompactSupport (μ:=originalLebesgue) hΨc).restrict O
  have hτa : MemLp (fun x => τ x * a x) 2 ν := by
    have hm : MemLp (fun x => a x * τ x) 2 ν :=
      ((local_mul_continuous ho ha.continuousOn hτ hτO).memLp_of_hasCompactSupport
        (μ:=originalLebesgue) hτc.mul_left).restrict O
    simpa only [mul_comm] using hm
  have hφa' : MemLp (fun x => φ x * a' x) 2 ν := by
    have hm : MemLp (fun x => a' x * φ x) 2 ν :=
      ((local_mul_continuous ho hDa hφ.continuous hφO).memLp_of_hasCompactSupport
        (μ:=originalLebesgue) hc.mul_left).restrict O
    simpa only [mul_comm] using hm
  have e := h Ψ hΨ hΨc hΨO
  change (∫ x, Ψ x * D x ∂ν) = -(∫ x, fderiv ℝ Ψ x (capBasis i) * f x ∂ν) at e
  have t : (fun x => fderiv ℝ Ψ x (capBasis i) * f x) =
      fun x => (τ x * a x) * f x + (φ x * a' x) * f x := by
    funext x
    rw [hT,add_mul]
  have eAdd : (∫ x, (τ x * a x) * f x + (φ x * a' x) * f x ∂ν) =
      (∫ x, (τ x * a x) * f x ∂ν) + (∫ x, (φ x * a' x) * f x ∂ν) :=
    integral_add (hτa.integrable_mul hf) (hφa'.integrable_mul hf)
  rw [t,eAdd] at e
  change (∫ x, φ x * (a' x * f x + a x * D x) ∂ν) = -(∫ x, τ x * (a x * f x) ∂ν)
  have eL : (fun x => φ x * (a' x * f x + a x * D x)) =
      fun x => (φ x * a' x) * f x + Ψ x * D x := by funext x; dsimp [Ψ]; ring
  have eR : (fun x => τ x * (a x * f x)) = fun x => (τ x * a x) * f x := by funext x; ring
  have eSum : (∫ x, (φ x * a' x) * f x + Ψ x * D x ∂ν) =
      (∫ x, (φ x * a' x) * f x ∂ν) + (∫ x, Ψ x * D x ∂ν) :=
    integral_add (hφa'.integrable_mul hf) (hΨm.integrable_mul hD)
  rw [eL,eR,eSum]
  linarith only [e]

private theorem actualNativeScalarPull_product_coefficient_memLp
    {f : E₃ → ℝ} {p : ℕ} (hp : p ≠ 0) (hfM : Measurable f)
    (hf : MemLp f p (overlapVolume south)) (i l : Fin 3) :
    MemLp (fun x => f (northToSouth x) * actualRechartFirst i l x) p (overlapVolume north) := by
  let μ := overlapVolume north
  have hfN : MemLp (f ∘ northToSouth) p μ := actualSouthRead_memLp_naturalOnNorth hfM p hp hf
  obtain ⟨W,ho,hW,hSm⟩ := actualNorthToSouth_smooth_on_its_closure_neighborhood
  have h₀ : ContinuousOn (actualRechartFirst i l) W :=
    (EuclideanSpace.proj l).continuous.comp_continuousOn
      ((hSm.continuousOn_fderiv_of_isOpen ho (by simp)).clm_apply continuousOn_const)
  have hB : AEStronglyMeasurable (actualRechartFirst i l) μ :=
    (h₀.mono (subset_closure.trans hW)).aestronglyMeasurable (originalOverlapDomain_open north).measurableSet
  obtain ⟨M,hM,hD,_⟩ := the_actual_cap_rechart_has_bounded_first_and_second_ordered_rows
  exact hfN.of_le_mul (c:=M) (hfN.aestronglyMeasurable.mul hB) (by
    filter_upwards [ae_restrict_mem (originalOverlapDomain_open north).measurableSet (μ:=originalLebesgue)]
      with x hx
    rw [norm_mul,mul_comm ‖f (northToSouth x)‖,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hD x hx i l) (norm_nonneg _))

/-- The actual scalar covector components include the inhomogeneous Hessian
term in the same physical change of coordinates. No low-order or second
inverse-coordinate row is discarded. -/
theorem actualSouthScalarCovector_read_preserves_its_full_ordered_hessian_term
    (a : Fin 3 → Lp ℝ 2 (overlapVolume south))
    (d : Fin 3 → Fin 3 → Lp ℝ 2 (overlapVolume south))
    (ha : ∀ i l, OriginalWeakSpatialRowOn (originalOverlapDomain south) (⇑(a l)) (⇑(d i l)) i) :
    ∀ i j, OriginalWeakSpatialRowOn (originalOverlapDomain north)
      (fun x => ∑ l : Fin 3, actualRechartFirst j l x * a l (northToSouth x))
      (fun x => ∑ l : Fin 3, (actualRechartSecond i j l x * a l (northToSouth x) +
        actualRechartFirst j l x * (∑ k : Fin 3, d k l (northToSouth x) * actualRechartFirst i k x))) i := by
  intro i j
  let O := originalOverlapDomain north
  let μ := overlapVolume north
  let ν := overlapVolume south
  have ho : IsOpen O := originalOverlapDomain_open north
  obtain ⟨W,hWo,hW,hSm⟩ := actualNorthToSouth_smooth_on_its_closure_neighborhood
  have hWo' : O ⊆ W := subset_closure.trans hW
  have hfS (l : Fin 3) : ContDiffOn ℝ ∞ (actualRechartFirst j l) O := by
    have hD : ContDiffOn ℝ ∞ (fun x => fderiv ℝ northToSouth x (capBasis j)) W :=
      (hSm.fderiv_of_isOpen hWo (m:=∞) (by simp)).clm_apply contDiffOn_const
    exact ((EuclideanSpace.proj l).contDiff.comp_contDiffOn hD).mono hWo'
  have haN (l : Fin 3) : MemLp (fun x => a l (northToSouth x)) 2 μ :=
    actualSouthRead_memLp_naturalOnNorth (Lp.stronglyMeasurable (a l)).measurable 2 (by decide)
      (Lp.memLp (a l))
  have hdN (l : Fin 3) : MemLp (fun x => ∑ k : Fin 3, d k l (northToSouth x) * actualRechartFirst i k x) 2 μ := by
    change MemLp (∑ k : Fin 3, fun x => d k l (northToSouth x) * actualRechartFirst i k x) 2 μ
    exact memLp_finsetSum' _ fun k _ => actualNativeScalarPull_product_coefficient_memLp
      (p:=2) (by decide) (Lp.stronglyMeasurable (d k l)).measurable (Lp.memLp (d k l)) i k
  let b (l : Fin 3) (x : E₃) := actualRechartFirst j l x * a l (northToSouth x)
  let c (l : Fin 3) (x : E₃) := actualRechartSecond i j l x * a l (northToSouth x) +
    actualRechartFirst j l x * (∑ k : Fin 3, d k l (northToSouth x) * actualRechartFirst i k x)
  have hrow (l : Fin 3) : OriginalWeakSpatialRowOn O (b l) (c l) i :=
    actualWeakScalarRow_mul_local_smooth_coefficient ho (hfS l) (haN l) (hdN l) i
      (actualWeakScalarRow_uses_its_actual_north_south_rechart (a l) (fun k => d k l) (fun k => ha k l) i)
  intro φ hφ hc hφO
  let τ := fun x => fderiv ℝ φ x (capBasis i)
  have hτ : Continuous τ := (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hτc : HasCompactSupport τ := hc.fderiv_apply ℝ (capBasis i)
  let side (l : Fin 3) := fun x => actualRechartFirst j l x
  have hside (l : Fin 3) : ContinuousOn (side l) O := (hfS l).continuousOn
  have hA (l : Fin 3) : MemLp (fun x => τ x * side l x) 2 μ := by
    have hτO : tsupport τ ⊆ O := (tsupport_fderiv_apply_subset ℝ (capBasis i)).trans hφO
    have hl : MemLp (fun x => side l x * τ x) 2 μ :=
      ((local_mul_continuous ho (hside l) hτ hτO).memLp_of_hasCompactSupport
        (μ:=originalLebesgue) hτc.mul_left).restrict O
    simpa only [mul_comm] using hl
  have hB (l : Fin 3) : MemLp (fun x => φ x * side l x) 2 μ := by
    have hl : MemLp (fun x => side l x * φ x) 2 μ :=
      ((local_mul_continuous ho (hside l) hφ.continuous hφO).memLp_of_hasCompactSupport
        (μ:=originalLebesgue) hc.mul_left).restrict O
    simpa only [mul_comm] using hl
  have hC (l : Fin 3) : MemLp (fun x => φ x * actualRechartSecond i j l x) 2 μ := by
    have hcont : ContinuousOn (actualRechartSecond i j l) O :=
      ((hfS l).continuousOn_fderiv_of_isOpen ho (by simp)).clm_apply continuousOn_const
    have hl : MemLp (fun x => actualRechartSecond i j l x * φ x) 2 μ :=
      ((local_mul_continuous ho hcont hφ.continuous hφO).memLp_of_hasCompactSupport
        (μ:=originalLebesgue) hc.mul_left).restrict O
    simpa only [mul_comm] using hl
  have hRight (l : Fin 3) : Integrable (fun x => τ x * b l x) μ := by
    refine ((hA l).integrable_mul (haN l)).congr (Eventually.of_forall fun x => ?_)
    change (τ x * side l x) * a l (northToSouth x) = τ x * b l x
    simp only [side,b,mul_assoc]
  have hLeft (l : Fin 3) : Integrable (fun x => φ x * c l x) μ := by
    have hh := ((hC l).integrable_mul (haN l)).add ((hB l).integrable_mul (hdN l))
    refine hh.congr (Eventually.of_forall fun x => ?_)
    change ((φ x * actualRechartSecond i j l x) * a l (northToSouth x) +
      (φ x * side l x) * (∑ k : Fin 3, d k l (northToSouth x) * actualRechartFirst i k x)) =
        φ x * c l x
    dsimp [side,c]
    ring
  change (∫ x, φ x * ∑ l : Fin 3, c l x ∂μ) = -(∫ x, τ x * ∑ l : Fin 3, b l x ∂μ)
  simp_rw [Finset.mul_sum]
  rw [integral_finsetSum _ (fun l _ => hLeft l),integral_finsetSum _ (fun l _ => hRight l),
    ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun l _ => hrow l φ hφ hc hφO




/-- Convert quantitative local oscillations into a single bound on the same
connected compact physical band. This uses actual point values by the
intermediate value property, not a bound on the number of chart transitions. -/
private theorem actualOriginalBand_finite_cover_oscillation
    {T : Type} [PseudoMetricSpace T] {f : E₃ → T}
    (hf : ContinuousOn f (originalBandDomain north))
    (x₀ : E₃) (hx₀ : x₀ ∈ originalBandDomain north)
    {n : ℕ} (cap : Fin n → Set E₃)
    (hCov : ∀ x ∈ originalBandDomain north, ∃ j, x ∈ cap j)
    (M : ℝ) (hM : 0 ≤ M)
    (hNear : ∀ j x y, x ∈ originalBandDomain north → y ∈ originalBandDomain north →
      x ∈ cap j → y ∈ cap j → dist (f x) (f y) ≤ M) :
    ∀ x ∈ originalBandDomain north, dist (f x) (f x₀) ≤ (n:ℝ)*M := by
  classical
  intro x hx
  obtain ⟨j₀,hj₀⟩ := hCov x₀ hx₀
  have hn : 0 < n := Nat.zero_lt_of_lt j₀.isLt
  have hnR : (0:ℝ) < n := by exact_mod_cast hn
  let g (z : E₃) := dist (f z) (f x₀)
  have hGC : ContinuousOn g (originalBandDomain north) :=
    continuous_dist.comp_continuousOn (hf.prodMk continuousOn_const)
  have hZero : g x₀ = 0 := dist_self _
  change g x ≤ (n:ℝ)*M
  by_contra! hfar
  let d : ℝ := g x / n
  have hd : M < d := (lt_div_iff₀ hnR).2 (by simpa only [mul_comm M] using hfar)
  have hd' : 0 < d := hM.trans_lt hd
  have hdX : (n:ℝ)*d = g x := by
    dsimp [d]
    field_simp
  have hv (k : Fin (n+1)) :
      ∃ y ∈ originalBandDomain north, g y = (k.val:ℝ)*d := by
    have hkr : (k.val:ℝ) ≤ n := by exact_mod_cast (Nat.le_of_lt_succ k.isLt)
    have hm : (k.val:ℝ)*d ∈ Icc (g x₀) (g x) := by
      rw [hZero,← hdX]
      exact ⟨by positivity,mul_le_mul_of_nonneg_right hkr hd'.le⟩
    exact originalAlignedNorthBand_is_preconnected.intermediate_value hx₀ hx hGC hm
  choose y hyS hyG using hv
  choose j hj using fun k => hCov (y k) (hyS k)
  have hjInj : Function.Injective j := by
    have no_lt {k l : Fin (n+1)} (hkl : k < l) (hjkl : j k = j l) : False := by
      have hnle : (k.val:ℝ)+1 ≤ l.val := by exact_mod_cast hkl
      have hGap : g (y k)+d ≤ g (y l) := by
        rw [hyG,hyG]
        calc
          _ = ((k.val:ℝ)+1)*d := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right hnle hd'.le
      have hlocal := hNear (j k) (y l) (y k) (hyS l) (hyS k) (hjkl ▸ hj l) (hj k)
      have hT := dist_triangle (f (y l)) (f (y k)) (f x₀)
      change g (y l) ≤ dist (f (y l)) (f (y k)) + g (y k) at hT
      linarith only [hT,hlocal,hGap,hd]
    intro k l hh
    exact le_antisymm (le_of_not_gt (fun hlk => no_lt hlk hh.symm))
      (le_of_not_gt (fun hkl => no_lt hkl hh))
  have hC := Fintype.card_le_of_injective j hjInj
  simp only [Fintype.card_fin,Nat.not_succ_le_self] at hC




/-- Product and rechart assembly use integrability with the original physical
measure, to rule out vacuous totalized Bochner identities. -/
private def OriginalIntegrableWeakSpatialRowOn {T : Type} [NormedAddCommGroup T]
    [NormedSpace ℝ T] [CompleteSpace T] (O : Set E₃) (f D : E₃ → T) (i : Fin 3) : Prop :=
  MemLp f 1 (originalLebesgue.restrict O) ∧
    MemLp D 1 (originalLebesgue.restrict O) ∧ OriginalWeakSpatialRowOn O f D i

private theorem actualCompactTest_smul_integrable_L1
    {T : Type} [NormedAddCommGroup T] [NormedSpace ℝ T] [CompleteSpace T]
    {ν : Measure E₃} {φ : E₃ → ℝ} {f : E₃ → T}
    (hφ : Continuous φ) (hc : HasCompactSupport φ) (hf : MemLp f 1 ν) :
    Integrable (fun x => φ x • f x) ν := by
  obtain ⟨m,hm⟩ := hc.isCompact.exists_bound_of_continuousOn hφ.continuousOn
  have hM x : ‖φ x‖ ≤ max m 0 := by
    by_cases hx : x ∈ tsupport φ
    · exact (hm x hx).trans (le_max_left _ _)
    · rw [image_eq_zero_of_notMem_tsupport hx,norm_zero]
      exact le_max_right _ _
  exact memLp_one_iff_integrable.mp <|
    hf.of_le_mul (c := max m 0) (hφ.aestronglyMeasurable.smul hf.aestronglyMeasurable)
      (Eventually.of_forall fun x => by
        rw [norm_smul]
        exact mul_le_mul_of_nonneg_right (hM x) (norm_nonneg _))

private theorem actualIntegralWeakRow_commutes_with_fixed_real_CLM
    {T Z : Type} [NormedAddCommGroup T] [NormedSpace ℝ T] [CompleteSpace T]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]
    {O : Set E₃} (L : T →L[ℝ] Z) {f D : E₃ → T} {i : Fin 3}
    (h : OriginalIntegrableWeakSpatialRowOn O f D i) :
    OriginalIntegrableWeakSpatialRowOn O (L ∘ f) (L ∘ D) i := by
  refine ⟨L.comp_memLp' h.1,L.comp_memLp' h.2.1,?_⟩
  intro φ hφ hc hsub
  let ν := originalLebesgue.restrict O
  let τ (x : E₃) := fderiv ℝ φ x (capBasis i)
  have hL := actualCompactTest_smul_integrable_L1 hφ.continuous hc h.2.1
  have hR := actualCompactTest_smul_integrable_L1
    ((hφ.continuous_fderiv (by simp)).clm_apply continuous_const) (hc.fderiv_apply ℝ (capBasis i)) h.1
  change (∫ x, φ x • L (D x) ∂ν) = -(∫ x, τ x • L (f x) ∂ν)
  calc
    _ = L (∫ x, φ x • D x ∂ν) := by
      simpa only [Function.comp_apply,map_smul] using L.integral_comp_comm hL
    _ = -L (∫ x, τ x • f x ∂ν) := by rw [h.2.2 φ hφ hc hsub,map_neg]
    _ = _ := by
      simpa only [Function.comp_apply,map_smul,τ,ν] using congrArg Neg.neg (L.integral_comp_comm hR).symm

private theorem actualIntegralWeakRow_add_same_test
    {T : Type} [NormedAddCommGroup T] [NormedSpace ℝ T] [CompleteSpace T]
    {O : Set E₃} {f D g Q : E₃ → T} {i : Fin 3}
    (hf : OriginalIntegrableWeakSpatialRowOn O f D i)
    (hg : OriginalIntegrableWeakSpatialRowOn O g Q i) :
    OriginalIntegrableWeakSpatialRowOn O (f+g) (D+Q) i := by
  refine ⟨hf.1.add hg.1,hf.2.1.add hg.2.1,?_⟩
  intro φ hφ hc hsub
  let ν := originalLebesgue.restrict O
  let τ (x : E₃) := fderiv ℝ φ x (capBasis i)
  have hτ : Continuous τ := (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hτc : HasCompactSupport τ := hc.fderiv_apply ℝ (capBasis i)
  have eL : (∫ x, φ x • D x + φ x • Q x ∂ν) =
    (∫ x, φ x • D x ∂ν) + (∫ x, φ x • Q x ∂ν) :=
    integral_add (actualCompactTest_smul_integrable_L1 hφ.continuous hc hf.2.1)
      (actualCompactTest_smul_integrable_L1 hφ.continuous hc hg.2.1)
  have eR : (∫ x, τ x • f x + τ x • g x ∂ν) =
    (∫ x, τ x • f x ∂ν) + (∫ x, τ x • g x ∂ν) :=
    integral_add (actualCompactTest_smul_integrable_L1 hτ hτc hf.1)
      (actualCompactTest_smul_integrable_L1 hτ hτc hg.1)
  change (∫ x, φ x • (D x + Q x) ∂ν) = -(∫ x, τ x • (f x+g x) ∂ν)
  simp_rw [smul_add]
  rw [eL,eR,hf.2.2 φ hφ hc hsub,hg.2.2 φ hφ hc hsub,neg_add]

private theorem actualIntegralWeakRow_neg_same_test
    {T : Type} [NormedAddCommGroup T] [NormedSpace ℝ T] [CompleteSpace T]
    {O : Set E₃} {f D : E₃ → T} {i : Fin 3}
    (h : OriginalIntegrableWeakSpatialRowOn O f D i) :
    OriginalIntegrableWeakSpatialRowOn O (-f) (-D) i := by
  refine ⟨h.1.neg,h.2.1.neg,?_⟩
  intro φ hφ hc hsub
  simpa only [Pi.neg_apply,smul_neg,integral_neg,neg_neg] using congrArg Neg.neg (h.2.2 φ hφ hc hsub)

private theorem actualIntegralWeakRow_sub_same_test
    {T : Type} [NormedAddCommGroup T] [NormedSpace ℝ T] [CompleteSpace T]
    {O : Set E₃} {f D g Q : E₃ → T} {i : Fin 3}
    (hf : OriginalIntegrableWeakSpatialRowOn O f D i)
    (hg : OriginalIntegrableWeakSpatialRowOn O g Q i) :
    OriginalIntegrableWeakSpatialRowOn O (f-g) (D-Q) i := by
  simpa only [sub_eq_add_neg] using actualIntegralWeakRow_add_same_test hf (actualIntegralWeakRow_neg_same_test hg)

private theorem actualIntegralWeakRow_sum_same_test
    {T : Type} [NormedAddCommGroup T] [NormedSpace ℝ T] [CompleteSpace T]
    {ι : Type} (s : Finset ι) {O : Set E₃} {f D : ι → E₃ → T} {i : Fin 3}
    (h : ∀ j ∈ s, OriginalIntegrableWeakSpatialRowOn O (f j) (D j) i) :
    OriginalIntegrableWeakSpatialRowOn O (∑ j ∈ s, f j) (∑ j ∈ s, D j) i := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact ⟨MemLp.zero,MemLp.zero,by
      intro φ hφ hc hO
      simp only [Pi.zero_apply,smul_zero,integral_zero,neg_zero]⟩
  | insert j s hj ih =>
    rw [Finset.sum_insert hj,Finset.sum_insert hj]
    exact actualIntegralWeakRow_add_same_test (h j (Finset.mem_insert_self j s))
      (ih fun k hk => h k (Finset.mem_insert_of_mem hk))

open private entryReCLM entryImCLM entryCLM entryCLM_apply
  su2_norm_le_one norm_matrix_mul_le mulBoundConst mulBoundConst_pos from
  KnotHolonomy.ProofExecution20261113.OriginalCoulombOverlapHasItsActualRelativeGauge

private theorem actualMatrixWeakRow_iff_its_all_real_ordered_entries
    {O : Set E₃} {f D : E₃ → Matrix2} {i : Fin 3}
    (hf : MemLp f 1 (originalLebesgue.restrict O))
    (hD : MemLp D 1 (originalLebesgue.restrict O)) :
    OriginalWeakSpatialRowOn O f D i ↔
      ∀ a b : Fin 2,
        OriginalWeakSpatialRowOn O (entryReCLM a b ∘ f) (entryReCLM a b ∘ D) i ∧
        OriginalWeakSpatialRowOn O (entryImCLM a b ∘ f) (entryImCLM a b ∘ D) i := by
  constructor
  · intro h a b
    exact ⟨(actualIntegralWeakRow_commutes_with_fixed_real_CLM (entryReCLM a b) ⟨hf,hD,h⟩).2.2,
      (actualIntegralWeakRow_commutes_with_fixed_real_CLM (entryImCLM a b) ⟨hf,hD,h⟩).2.2⟩
  · intro h φ hφ hc hO
    let ν := originalLebesgue.restrict O
    let τ (x : E₃) := fderiv ℝ φ x (capBasis i)
    have hτ : Continuous τ := (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
    have hτc : HasCompactSupport τ := hc.fderiv_apply ℝ (capBasis i)
    have hL := actualCompactTest_smul_integrable_L1 hφ.continuous hc hD
    have hR := actualCompactTest_smul_integrable_L1 hτ hτc hf
    apply Matrix.ext
    intro a b
    apply Complex.ext
    · have e := (h a b).1 φ hφ hc hO
      change (∫ x, φ x • entryReCLM a b (D x) ∂ν) =
        -(∫ x, τ x • entryReCLM a b (f x) ∂ν) at e
      simp_rw [← (entryReCLM a b).map_smul] at e
      rw [(entryReCLM a b).integral_comp_comm hL,(entryReCLM a b).integral_comp_comm hR,← map_neg] at e
      exact e
    · have e := (h a b).2 φ hφ hc hO
      change (∫ x, φ x • entryImCLM a b (D x) ∂ν) =
        -(∫ x, τ x • entryImCLM a b (f x) ∂ν) at e
      simp_rw [← (entryImCLM a b).map_smul] at e
      rw [(entryImCLM a b).integral_comp_comm hL,(entryImCLM a b).integral_comp_comm hR,← map_neg] at e
      exact e




private theorem actualWeakSpatialRow_ae_congr_same_chart
    {T : Type} [NormedAddCommGroup T] [NormedSpace ℝ T] [CompleteSpace T]
    {O : Set E₃} {f g P Q : E₃ → T} {i : Fin 3}
    (h0 : f =ᵐ[originalLebesgue.restrict O] g) (h1 : P =ᵐ[originalLebesgue.restrict O] Q)
    (h : OriginalWeakSpatialRowOn O f P i) :
    OriginalWeakSpatialRowOn O g Q i := by
  intro φ hφ hc hO
  calc
    _ = (∫ x, φ x • P x ∂(originalLebesgue.restrict O)) :=
      (integral_congr_ae (h1.mono fun x hx => congrArg (φ x • ·) hx)).symm
    _ = _ := (h φ hφ hc hO).trans (congrArg Neg.neg
      (integral_congr_ae (h0.mono fun x hx => congrArg (fderiv ℝ φ x (capBasis i) • ·) hx)))

private theorem actualNatWeakScalarProduct_from_real_L2_functions
    {O : Set E₃} (hO : IsOpen O) (hcO : IsCompact (closure O))
    {f g Q : E₃ → ℝ} {D : Fin 3 → E₃ → ℝ} (i : Fin 3)
    (hf : MemLp f 2 (originalLebesgue.restrict O))
    (hD : ∀ j, MemLp (D j) 2 (originalLebesgue.restrict O))
    (hg : MemLp g 2 (originalLebesgue.restrict O))
    (hQ : MemLp Q 2 (originalLebesgue.restrict O))
    (hfW : ∀ j, OriginalWeakSpatialRowOn O f (D j) j)
    (hgW : OriginalWeakSpatialRowOn O g Q i) :
    OriginalIntegrableWeakSpatialRowOn O (f*g) (D i*g+f*Q) i := by
  have hfL (j : Fin 3) : OriginalWeakSpatialRowOn O (⇑(hf.toLp f)) (⇑((hD j).toLp (D j))) j :=
    actualWeakSpatialRow_ae_congr_same_chart hf.coeFn_toLp.symm (hD j).coeFn_toLp.symm (hfW j)
  have hgL : OriginalWeakSpatialRowOn O (⇑(hg.toLp g)) (⇑(hQ.toLp Q)) i :=
    actualWeakSpatialRow_ae_congr_same_chart hg.coeFn_toLp.symm hQ.coeFn_toLp.symm hgW
  refine ⟨memLp_one_iff_integrable.2 (hf.integrable_mul hg),
    memLp_one_iff_integrable.2 (((hD i).integrable_mul hg).add (hf.integrable_mul hQ)),?_⟩
  have h :=
    actual_open_E3_weak_product_keeps_its_two_real_ordered_terms hO hcO (hf.toLp f)
      (fun j => (hD j).toLp (D j)) hfL (hg.toLp g) (hQ.toLp Q) i hgL
  apply actualWeakSpatialRow_ae_congr_same_chart _ _ h
  · filter_upwards [hf.coeFn_toLp,hg.coeFn_toLp] with x hx hy
    change _ = f x * g x
    rw [hx,hy]
  · filter_upwards [hf.coeFn_toLp,hg.coeFn_toLp,(hD i).coeFn_toLp,hQ.coeFn_toLp] with x hx hy hd hq
    change _ = D i x*g x+f x*Q x
    rw [hx,hy,hd,hq]

private theorem actualMatrixProduct_L2_pair_to_L1
    {ν : Measure E₃} {u v : E₃ → Matrix2}
    (hu : MemLp u 2 ν) (hv : MemLp v 2 ν) :
    MemLp (u*v) 1 ν := by
  have hN : MemLp (fun x => ‖u x‖ * ‖v x‖) 1 ν :=
    memLp_one_iff_integrable.2 (hu.norm.integrable_mul hv.norm)
  exact hN.of_le_mul (c := mulBoundConst) (hu.aestronglyMeasurable.mul hv.aestronglyMeasurable)
    (Eventually.of_forall fun x => by
      change ‖u x*v x‖ ≤ mulBoundConst * ‖‖u x‖*‖v x‖‖
      rw [Real.norm_eq_abs,abs_of_nonneg (by positivity),←mul_assoc]
      exact norm_matrix_mul_le _ _)

/-- Ordered matrix product on the actual three-dimensional overlap with
bare L² rows. No assumption of an E4 patch, L∞ coefficient, or stronger
unproven gauge derivative is used in the weak identity. -/
theorem actualNativeE3_weak_matrix_product_keeps_its_ordered_rows
    {O : Set E₃} (hO : IsOpen O) (hcO : IsCompact (closure O))
    {f g Q : E₃ → Matrix2} {D : Fin 3 → E₃ → Matrix2} (i : Fin 3)
    (hf : MemLp f 2 (originalLebesgue.restrict O))
    (hD : ∀ j, MemLp (D j) 2 (originalLebesgue.restrict O))
    (hg : MemLp g 2 (originalLebesgue.restrict O))
    (hQ : MemLp Q 2 (originalLebesgue.restrict O))
    (hfW : ∀ j, OriginalWeakSpatialRowOn O f (D j) j)
    (hgW : OriginalWeakSpatialRowOn O g Q i) :
    OriginalWeakSpatialRowOn O (f*g) (D i*g+f*Q) i := by
  let ν := originalLebesgue.restrict O
  let : IsFiniteMeasure ν := ⟨by
    rw [Measure.restrict_apply_univ]
    exact (measure_mono subset_closure).trans_lt hcO.measure_lt_top⟩
  apply (actualMatrixWeakRow_iff_its_all_real_ordered_entries
    (actualMatrixProduct_L2_pair_to_L1 hf hg)
    ((actualMatrixProduct_L2_pair_to_L1 (hD i) hg).add (actualMatrixProduct_L2_pair_to_L1 hf hQ))).2
  have fMap (L : Matrix2 →L[ℝ] ℝ) (j : Fin 3) :
      OriginalWeakSpatialRowOn O (L ∘ f) (L ∘ D j) j :=
    (actualIntegralWeakRow_commutes_with_fixed_real_CLM L
      ⟨hf.mono_exponent (by norm_num),(hD j).mono_exponent (by norm_num),hfW j⟩).2.2
  have gMap (L : Matrix2 →L[ℝ] ℝ) :
      OriginalWeakSpatialRowOn O (L ∘ g) (L ∘ Q) i :=
    (actualIntegralWeakRow_commutes_with_fixed_real_CLM L
      ⟨hg.mono_exponent (by norm_num),hQ.mono_exponent (by norm_num),hgW⟩).2.2
  have prod (L R : Matrix2 →L[ℝ] ℝ) :
      OriginalIntegrableWeakSpatialRowOn O
        ((L ∘ f)*(R ∘ g)) ((L ∘ D i)*(R ∘ g)+(L ∘ f)*(R ∘ Q)) i :=
    actualNatWeakScalarProduct_from_real_L2_functions hO hcO i
      (L.comp_memLp' hf) (fun j => L.comp_memLp' (hD j))
      (R.comp_memLp' hg) (R.comp_memLp' hQ) (fMap L) (gMap R)
  intro a b
  let ff (l : Fin 2) := entryReCLM a l ∘ f
  let gg (l : Fin 2) := entryReCLM l b ∘ g
  let fi (l : Fin 2) := entryImCLM a l ∘ f
  let gi (l : Fin 2) := entryImCLM l b ∘ g
  let df (l : Fin 2) := entryReCLM a l ∘ D i
  let dg (l : Fin 2) := entryReCLM l b ∘ Q
  let di (l : Fin 2) := entryImCLM a l ∘ D i
  let dj (l : Fin 2) := entryImCLM l b ∘ Q
  have hR := actualIntegralWeakRow_sum_same_test (s:=Finset.univ) (ι:=Fin 2)
    (f:=fun l => ff l*gg l-fi l*gi l)
    (D:=fun l => (df l*gg l+ff l*dg l)-(di l*gi l+fi l*dj l))
    (fun l _ => actualIntegralWeakRow_sub_same_test (prod (entryReCLM a l) (entryReCLM l b))
      (prod (entryImCLM a l) (entryImCLM l b)))
  have hI := actualIntegralWeakRow_sum_same_test (s:=Finset.univ) (ι:=Fin 2)
    (f:=fun l => ff l*gi l+fi l*gg l)
    (D:=fun l => (df l*gi l+ff l*dj l)+(di l*gg l+fi l*dg l))
    (fun l _ => actualIntegralWeakRow_add_same_test (prod (entryReCLM a l) (entryImCLM l b))
      (prod (entryImCLM a l) (entryReCLM l b)))
  constructor
  · apply actualWeakSpatialRow_ae_congr_same_chart _ _ hR.2.2
    · exact Eventually.of_forall fun x => by
        change (∑ l : Fin 2, ((f x a l).re*(g x l b).re-(f x a l).im*(g x l b).im)) =
          ((f x*g x) a b).re
        simp only [Matrix.mul_apply,Complex.re_sum,Complex.mul_re]
    · exact Eventually.of_forall fun x => by
        change (∑ l : Fin 2, (((D i x a l).re*(g x l b).re+(f x a l).re*(Q x l b).re)-
            ((D i x a l).im*(g x l b).im+(f x a l).im*(Q x l b).im))) =
          (((D i x*g x)+(f x*Q x)) a b).re
        simp only [Matrix.add_apply,Matrix.mul_apply,Complex.add_re,Complex.re_sum,Complex.mul_re]
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun l _ => by ring
  · apply actualWeakSpatialRow_ae_congr_same_chart _ _ hI.2.2
    · exact Eventually.of_forall fun x => by
        change (∑ l : Fin 2, ((f x a l).re*(g x l b).im+(f x a l).im*(g x l b).re)) =
          ((f x*g x) a b).im
        simp only [Matrix.mul_apply,Complex.im_sum,Complex.mul_im]
    · exact Eventually.of_forall fun x => by
        change (∑ l : Fin 2, (((D i x a l).re*(g x l b).im+(f x a l).re*(Q x l b).im)+
            ((D i x a l).im*(g x l b).re+(f x a l).im*(Q x l b).re))) =
          (((D i x*g x)+(f x*Q x)) a b).im
        simp only [Matrix.add_apply,Matrix.mul_apply,Complex.add_im,Complex.im_sum,Complex.mul_im]
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun l _ => by ring



private theorem actualNativeRechartFirst_is_aemeasurable_on_own_north (i k : Fin 3) :
    AEMeasurable (actualRechartFirst i k) (overlapVolume north) := by
  obtain ⟨W,hW,hcl,hSmooth⟩ := actualNorthToSouth_smooth_on_its_closure_neighborhood
  have hC : ContinuousOn (actualRechartFirst i k) W :=
    (EuclideanSpace.proj k).continuous.comp_continuousOn
      ((hSmooth.continuousOn_fderiv_of_isOpen hW (by simp)).clm_apply continuousOn_const)
  exact ((hC.mono (subset_closure.trans hcl)).aestronglyMeasurable
    (originalOverlapDomain_open north).measurableSet).aemeasurable

private theorem actualSouthRead_with_exact_first_or_second_factor_memLp
    {T : Type} [NormedAddCommGroup T] [NormedSpace ℝ T]
    [MeasurableSpace T] [BorelSpace T] [SecondCountableTopology T]
    {f : E₃ → T} (p : ℕ) (hp : p ≠ 0) (hfM : Measurable f) (hf : MemLp f p (overlapVolume south))
    {a : E₃ → ℝ} (ha : AEStronglyMeasurable a (overlapVolume north))
    (M : ℝ) (hM : ∀ x ∈ originalOverlapDomain north, |a x| ≤ M) :
    MemLp (fun x => a x • f (northToSouth x)) p (overlapVolume north) := by
  have hfN := actualSouthRead_memLp_naturalOnNorth hfM p hp hf
  exact hfN.of_le_mul (c:=M) (ha.smul hfN.aestronglyMeasurable) (by
    filter_upwards [ae_restrict_mem (originalOverlapDomain_open north).measurableSet (μ:=originalLebesgue)]
      with x hx
    rw [norm_smul,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hM x hx) (norm_nonneg _))

private def actualSouthMatrixDirectionalRead (D : Fin 3 → E₃ → Matrix2)
    (i : Fin 3) (x : E₃) :=
  ∑ k : Fin 3, actualRechartFirst i k x • D k (northToSouth x)

private theorem actualSouthMatrixDirectionalRead_memLp
    {D : Fin 3 → E₃ → Matrix2} (p : ℕ) (hp : p ≠ 0) (hM : ∀ k, Measurable (D k))
    (hD : ∀ k, MemLp (D k) p (overlapVolume south)) (i : Fin 3) :
    MemLp (actualSouthMatrixDirectionalRead D i) p (overlapVolume north) := by
  obtain ⟨M,hMpos,hRow,_⟩ := the_actual_cap_rechart_has_bounded_first_and_second_ordered_rows
  have hh (k : Fin 3) : MemLp (fun x => actualRechartFirst i k x • D k (northToSouth x))
      p (overlapVolume north) :=
    actualSouthRead_with_exact_first_or_second_factor_memLp p hp (hM k) (hD k)
      ((actualNativeRechartFirst_is_aemeasurable_on_own_north i k).aestronglyMeasurable) M
      (fun x hx => hRow x hx i k)
  have e : actualSouthMatrixDirectionalRead D i =
      ∑ k : Fin 3, fun x => actualRechartFirst i k x • D k (northToSouth x) := by
    funext x
    simp only [actualSouthMatrixDirectionalRead,Finset.sum_apply]
  rw [e]
  exact memLp_finsetSum' _ fun k _ => hh k

/-- Matrix coefficients from the very same south gauge have the actual north
weak first derivative with every one of the three native slots. This is a
genuine consumer of the scalar transport, not just a coordinate definition. -/
theorem actualSouthReadOfNativeMatrixWeakJet_has_its_original_north_gradient
    {f : E₃ → Matrix2} {D : Fin 3 → E₃ → Matrix2}
    (hfM : Measurable f) (hf : MemLp f 2 (overlapVolume south))
    (hDM : ∀ k, Measurable (D k)) (hD : ∀ k, MemLp (D k) 2 (overlapVolume south))
    (hRow : ∀ k, OriginalWeakSpatialRowOn (originalOverlapDomain south) f (D k) k) :
    ∀ i, OriginalWeakSpatialRowOn (originalOverlapDomain north)
      (f ∘ northToSouth) (actualSouthMatrixDirectionalRead D i) i := by
  let ν := overlapVolume south
  let μ := overlapVolume north
  have hS : IsFiniteMeasure ν := ⟨by
    rw [Measure.restrict_apply_univ]
    exact (measure_mono subset_closure).trans_lt actualNativeSouthOverlap_closure_compact.measure_lt_top⟩
  have hN : IsFiniteMeasure μ := ⟨by
    rw [Measure.restrict_apply_univ]
    exact (measure_mono subset_closure).trans_lt actualNativeNorthOverlap_closure_compact.measure_lt_top⟩
  intro i
  have hfN : MemLp (f ∘ northToSouth) 2 μ := actualSouthRead_memLp_naturalOnNorth hfM 2 (by decide) hf
  have hDN : MemLp (actualSouthMatrixDirectionalRead D i) 2 μ :=
    actualSouthMatrixDirectionalRead_memLp 2 (by decide) hDM hD i
  apply (actualMatrixWeakRow_iff_its_all_real_ordered_entries
    (hfN.mono_exponent (by norm_num)) (hDN.mono_exponent (by norm_num))).2
  have transport (L : Matrix2 →L[ℝ] ℝ) :
      OriginalWeakSpatialRowOn (originalOverlapDomain north)
        (L ∘ f ∘ northToSouth) (L ∘ actualSouthMatrixDirectionalRead D i) i := by
    have hF := L.comp_memLp' hf
    have hG (k : Fin 3) := L.comp_memLp' (hD k)
    have southWeak (k : Fin 3) : OriginalWeakSpatialRowOn (originalOverlapDomain south) (L ∘ f) (L ∘ D k) k :=
      (actualIntegralWeakRow_commutes_with_fixed_real_CLM L
        ⟨hf.mono_exponent (by norm_num),(hD k).mono_exponent (by norm_num),hRow k⟩).2.2
    have sr (k : Fin 3) :
        OriginalWeakSpatialRowOn (originalOverlapDomain south) (⇑(hF.toLp (L ∘ f)))
          (⇑((hG k).toLp (L ∘ D k))) k :=
      actualWeakSpatialRow_ae_congr_same_chart hF.coeFn_toLp.symm (hG k).coeFn_toLp.symm (southWeak k)
    apply actualWeakSpatialRow_ae_congr_same_chart _ _
      (actualWeakScalarRow_uses_its_actual_north_south_rechart (hF.toLp (L ∘ f))
        (fun k => (hG k).toLp (L ∘ D k)) sr i)
    · exact actual_overlap_chart_is_quasi_measure_preserving.ae_eq_comp hF.coeFn_toLp
    · filter_upwards [ae_all_iff.2 (fun k =>
        actual_overlap_chart_is_quasi_measure_preserving.ae_eq_comp (hG k).coeFn_toLp)] with x hx
      unfold actualSouthMatrixDirectionalRead
      simp only [Function.comp_apply,map_sum,map_smul,smul_eq_mul]
      exact Finset.sum_congr rfl fun k _ => by
        change ((hG k).toLp (L ∘ D k)) (northToSouth x) * actualRechartFirst i k x =
          actualRechartFirst i k x * L (D k (northToSouth x))
        rw [show ((hG k).toLp (L ∘ D k)) (northToSouth x) = L (D k (northToSouth x)) from hx k,mul_comm]
  intro a b
  exact ⟨transport (entryReCLM a b),transport (entryImCLM a b)⟩



open private actualCapBasis_expansion from
  KnotHolonomy.ProofExecution20261113.B2818ActualNativeCapOverlapGeometry

private theorem actualCenteredCube_is_closed (s : ℝ) : IsClosed (nativeScalarCube s) := by
  classical
  change IsClosed {x : E₃ | ∀ j : Fin 3, x j ∈ Icc (-s) s}
  have he : {x : E₃ | ∀ j : Fin 3, x j ∈ Icc (-s) s} =
      ⋂ j : Fin 3, (EuclideanSpace.proj j) ⁻¹' Icc (-s) s := by ext x; simp
  rw [he]
  exact isClosed_iInter fun j => isClosed_Icc.preimage (EuclideanSpace.proj j).continuous

private theorem actualCenteredCube_norm_le_three_width
    (s : ℝ) (x : E₃) (hx : x ∈ nativeScalarCube s) : ‖x‖ ≤ 3*s := by
  calc
    ‖x‖ = ‖∑ j : Fin 3, x j • capBasis j‖ := congrArg norm (actualCapBasis_expansion x).symm
    _ ≤ ∑ j : Fin 3, ‖x j • capBasis j‖ := norm_sum_le _ _
    _ ≤ ∑ _j : Fin 3, s := by
      apply Finset.sum_le_sum
      intro j _
      have h := hx j
      have he : ‖capBasis j‖ = 1 := (EuclideanSpace.basisFun (Fin 3) ℝ).norm_eq_one j
      rw [norm_smul,Real.norm_eq_abs,he,mul_one]
      exact abs_le.2 h
    _ = _ := by norm_num

/-- Physical translation uses the original Haar measure on this cube,
with no rescaling of its ordered Euclidean derivative rows. -/
private theorem actualTranslatedCube_pullback_is_bounded_by_same_ball_measure
    (a : E₃) (r s : ℝ) (hSR : 3*s < r) :
    Measure.map (fun x => a+x) (originalLebesgue.restrict (nativeScalarCube s)) ≤
      (1:ℝ≥0∞) • originalLebesgue.restrict (Metric.ball a r) := by
  let f (x : E₃) := a+x
  have hm : MeasurePreserving f originalLebesgue originalLebesgue :=
    measurePreserving_add_left originalLebesgue a
  have hC := (actualCenteredCube_is_closed s).measurableSet
  have hBall : MeasurableSet (Metric.ball a r) := Metric.isOpen_ball.measurableSet
  have hMap : MapsTo f (nativeScalarCube s) (Metric.ball a r) := by
    intro x hx
    change dist (a+x) a < r
    rw [dist_eq_norm,add_sub_cancel_left]
    exact (actualCenteredCube_norm_le_three_width s x hx).trans_lt hSR
  apply Measure.le_iff.2
  intro U hU
  rw [Measure.map_apply hm.measurable hU,one_smul,Measure.restrict_apply hU,
    Measure.restrict_apply (hm.measurable hU)]
  have hU' := hU.inter hBall
  calc
    originalLebesgue (f ⁻¹' U ∩ nativeScalarCube s) ≤
        originalLebesgue (f ⁻¹' (U ∩ Metric.ball a r)) := by
      apply measure_mono
      exact fun x hx => ⟨hx.1,hMap hx.2⟩
    _ = originalLebesgue (U ∩ Metric.ball a r) := by
      rw [← Measure.map_apply hm.measurable hU',hm.map_eq]

private theorem actualCenteredCube_inner_ball_has_fixed_cutoff
    (s : ℝ) (hs : 0 < s) :
    ∃ χ : E₃ → ℝ, ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧
      tsupport χ ⊆ nativeScalarCube s ∧ (∀ x ∈ Metric.ball (0:E₃) (s/2), χ x = 1) ∧
      (originalLebesgue.restrict (nativeScalarCube s)) (Metric.ball (0:E₃) (s/2)) ≠ 0 := by
  let θ : ContDiffBump (0:E₃) :=
    ⟨s/2,3*s/4,by linarith,by linarith⟩
  have into (x : E₃) (hx : ‖x‖ ≤ 3*s/4) : x ∈ nativeScalarCube s := by
    intro j
    have h := PiLp.norm_apply_le x j
    have hj : |x j| < s := (show |x j| ≤ 3*s/4 by simpa only [Real.norm_eq_abs] using h.trans hx).trans_lt (by linarith)
    exact abs_le.1 hj.le
  have hB : Metric.ball (0:E₃) (s/2) ⊆ nativeScalarCube s := by
    intro x hx
    apply into
    have hh : ‖x‖ < s/2 := by simpa only [Metric.mem_ball,dist_zero_right] using hx
    linarith
  refine ⟨θ,θ.contDiff,θ.hasCompactSupport,?_,fun x hx => θ.one_of_mem_closedBall (Metric.ball_subset_closedBall hx),?_⟩
  · rw [θ.tsupport_eq]
    intro x hx
    exact into x (by simpa only [Metric.mem_closedBall,dist_zero_right,θ] using hx)
  · rw [Measure.restrict_apply Metric.isOpen_ball.measurableSet,Set.inter_eq_left.2 hB]
    exact (Metric.measure_ball_pos originalLebesgue (0:E₃) (by positivity : 0 < s/2)).ne'

private theorem actualPhysicalTranslation_keeps_ordered_derivative
    {F : E₃ → ℝ} (hF : ContDiff ℝ ∞ F) (a x : E₃) (i : Fin 3) :
    trueSpatialD i (fun z => F (a+z)) x = trueSpatialD i F (a+x) := by
  have hT : HasFDerivAt (fun z : E₃ => a + z) (ContinuousLinearMap.id ℝ E₃) x :=
    (hasFDerivAt_id x).const_add a
  change fderiv ℝ (F ∘ (fun z : E₃ => a+z)) x (capBasis i) = _
  rw [(((hF.differentiable (by simp) _).hasFDerivAt).comp x hT).fderiv]
  rfl



private theorem actualWeakRow_restricts_to_actual_open_subset
    {T : Type} [NormedAddCommGroup T] [NormedSpace ℝ T] [CompleteSpace T]
    {O S : Set E₃} (ho : IsOpen O) (hs : IsOpen S) (hSO : S ⊆ O)
    {u D : E₃ → T} {i : Fin 3} (h : OriginalWeakSpatialRowOn O u D i) :
    OriginalWeakSpatialRowOn S u D i := by
  intro φ hφ hc hφS
  have h1 : Function.support (fun x => φ x • D x) ⊆ S :=
    (originalTestProduct_support φ D).trans ((subset_tsupport φ).trans hφS)
  have h2 : Function.support (fun x => fderiv ℝ φ x (capBasis i) • u x) ⊆ S :=
    (originalTestProduct_support (fun x => fderiv ℝ φ x (capBasis i)) u).trans
      ((subset_tsupport _).trans ((tsupport_fderiv_apply_subset ℝ (capBasis i)).trans hφS))
  have hh := h φ hφ hc (hφS.trans hSO)
  change (∫ x, φ x • D x ∂(originalLebesgue.restrict O)) =
    -(∫ x, fderiv ℝ φ x (capBasis i) • u x ∂(originalLebesgue.restrict O)) at hh
  change (∫ x, φ x • D x ∂(originalLebesgue.restrict S)) =
    -(∫ x, fderiv ℝ φ x (capBasis i) • u x ∂(originalLebesgue.restrict S))
  rw [sameGlobalIntegral_of_support _ ho.measurableSet _ (h1.trans hSO),
    sameGlobalIntegral_of_support _ ho.measurableSet _ (h2.trans hSO)] at hh
  rwa [sameGlobalIntegral_of_support _ hs.measurableSet _ h1,sameGlobalIntegral_of_support _ hs.measurableSet _ h2]

private theorem actualTranslateOriginalBall_volume_eq (a b : E₃) (r : ℝ) :
    Measure.map (fun x => a + x) (originalLebesgue.restrict (Metric.ball b r)) =
      originalLebesgue.restrict (Metric.ball (a+b) r) := by
  let t (x : E₃) := a+x
  have hm : MeasurePreserving t originalLebesgue originalLebesgue := measurePreserving_add_left originalLebesgue a
  apply Measure.ext
  intro S hS
  rw [Measure.map_apply hm.measurable hS,Measure.restrict_apply (hm.measurable hS),Measure.restrict_apply hS]
  have he : (t ⁻¹' S ∩ Metric.ball b r) = t ⁻¹' (S ∩ Metric.ball (a+b) r) := by
    ext x
    change (t x ∈ S ∧ dist x b < r) ↔ (t x ∈ S ∧ dist (a+x) (a+b) < r)
    rw [dist_add_left]
  rw [he,← Measure.map_apply hm.measurable (hS.inter Metric.isOpen_ball.measurableSet),hm.map_eq]

/-- An actual weak H² coefficient on the native original overlap has a
continuous representative around each fixed point, with local oscillation
controlled solely by the same ordered weak derivative rows on that overlap.
The constant and the local patch depend only on that original point/geometry. -/
theorem actualWeakNativeH2_has_its_continuous_coefficient_on_each_physical_cube
    (a : E₃) (ha : a ∈ originalOverlapDomain north) :
    ∃ (t K : ℝ), 0 < t ∧ 0 < K ∧ Metric.ball a t ⊆ originalOverlapDomain north ∧
      ∀ (f : Lp ℝ 2 (overlapVolume north))
        (D : Fin 3 → Lp ℝ 2 (overlapVolume north))
        (Q : Fin 3 → Fin 3 → Lp ℝ 2 (overlapVolume north)),
        (∀ i, OriginalWeakSpatialRowOn (originalOverlapDomain north) (⇑f) (⇑(D i)) i) →
        (∀ i j, OriginalWeakSpatialRowOn (originalOverlapDomain north) (⇑(D j)) (⇑(Q i j)) i) →
        ∃ g : E₃ → ℝ, Measurable g ∧ ContinuousOn g (Metric.ball a t) ∧
          (g =ᵐ[originalLebesgue.restrict (Metric.ball a t)] ⇑f) ∧
          ∀ x ∈ Metric.ball a t, ∀ y ∈ Metric.ball a t,
            ‖g x-g y‖ ≤ K*((∑ i : Fin 3, ‖D i‖)+(∑ i : Fin 3, ‖Q i i‖)) := by
  let O := originalOverlapDomain north
  let μ := overlapVolume north
  have hO : IsOpen O := originalOverlapDomain_open north
  obtain ⟨R,hR,hROS⟩ := Metric.isOpen_iff.mp hO a ha
  let r := R/2
  have hr : 0 < r := by positivity
  let s := r/4
  have hs : 0 < s := by positivity
  have hsr : 3*s < r := by dsimp [s]; linarith
  let S := Metric.ball a (3*r/2)
  let Y := Metric.ball a r
  let Z := nativeScalarCube s
  let T := Metric.ball (0:E₃) (s/2)
  let W := Metric.ball a (s/2)
  let μS := originalLebesgue.restrict S
  let μY := originalLebesgue.restrict Y
  let μZ := originalLebesgue.restrict Z
  let μT := originalLebesgue.restrict T
  let μW := originalLebesgue.restrict W
  have hSO : S ⊆ O := (Metric.ball_subset_ball (by dsimp [r]; linarith)).trans hROS
  have hYS : Y ⊆ S := Metric.ball_subset_ball (by linarith)
  have hWO : W ⊆ O := (Metric.ball_subset_ball (by dsimp [W,s,r]; linarith)).trans hROS
  have hZO := (actualCenteredCube_is_closed s).measurableSet
  have hT : IsOpen T := Metric.isOpen_ball
  have hW : IsOpen W := Metric.isOpen_ball
  have hTZ : T ⊆ Z := by
    intro x hx j
    change dist x 0 < s/2 at hx
    have hh : ‖x‖ < s/2 := by simpa only [dist_zero_right] using hx
    have hc := (PiLp.norm_apply_le x j).trans_lt hh
    have hd : |x j| ≤ s := (show |x j| < s/2 by simpa only [Real.norm_eq_abs] using hc).le.trans (by linarith)
    exact abs_le.1 hd
  let : Fact (1 ≤ (2:ℝ≥0∞)) := ⟨by norm_num⟩
  let toS : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μS :=
    Lp.LpToLpOfMeasureLeSMul (c:=(1:ℝ≥0∞)) (by norm_num)
      (by simpa only [one_smul] using (Measure.restrict_mono_set originalLebesgue hSO))
  let toY : Lp ℝ 2 μS →L[ℝ] Lp ℝ 2 μY :=
    Lp.LpToLpOfMeasureLeSMul (c:=(1:ℝ≥0∞)) (by norm_num)
      (by simpa only [one_smul] using (Measure.restrict_mono_set originalLebesgue hYS))
  have hiS (v : Lp ℝ 2 μ) : (⇑(toS v)) =ᵐ[μS] ⇑v :=
    Lp.coeFn_LpToLpOfMeasureLeSMul (by norm_num) _ v
  have hiY (v : Lp ℝ 2 μS) : (⇑(toY v)) =ᵐ[μY] ⇑v :=
    Lp.coeFn_LpToLpOfMeasureLeSMul (by norm_num) _ v
  have hTMeas : Measurable (fun z : E₃ => a+z) := (continuous_const.add continuous_id).measurable
  have hVT := actualTranslatedCube_pullback_is_bounded_by_same_ball_measure a r s hsr
  obtain ⟨pull,hPull⟩ := exists_lp_pullback hTMeas.aemeasurable (c:=(1:ℝ≥0∞)) (by norm_num) hVT
  obtain ⟨χ,hχ,hχc,hχZ,hχT,hTpos⟩ := actualCenteredCube_inner_ball_has_fixed_cutoff s hs
  obtain ⟨K,hK,hCube⟩ := actualCubeWeakRegularization_gives_continuous_coefficient_and_oscillation
    s hs T χ hχ hχc hχZ hχT hT.measurableSet hTpos
  let P := ‖pull‖ * (‖toY‖ * ‖toS‖)
  have hP : 0 ≤ P := by dsimp [P]; positivity
  refine ⟨s/2,1+2*K*P,by positivity,by positivity,hWO,?_⟩
  intro f D Q hD hQ
  have hS : IsOpen S := Metric.isOpen_ball
  have hD' k : OriginalWeakSpatialRowOn S (⇑(toS f)) (⇑(toS (D k))) k :=
    actualWeakSpatialRow_ae_congr_same_chart (hiS f).symm (hiS (D k)).symm
      (actualWeakRow_restricts_to_actual_open_subset hO hS hSO (hD k))
  have hQ' i j : OriginalWeakSpatialRowOn S (⇑(toS (D j))) (⇑(toS (Q i j))) i :=
    actualWeakSpatialRow_ae_congr_same_chart (hiS (D j)).symm (hiS (Q i j)).symm
      (actualWeakRow_restricts_to_actual_open_subset hO hS hSO (hQ i j))
  obtain ⟨f₀,D₀,Q₀,F,ff,dd,qq,hf₀,hD₀,hQ₀,hF,hFrep,hDrep,hQrep,hfLim,hDLim,hQLim⟩ :=
    actualWeakSecondRows_have_their_common_interior_mollification a r hr
      (toS f) (fun k => toS (D k)) (fun i j => toS (Q i j)) hD' hQ'
  let G (n : ℕ) (z : E₃) := F n (a+z)
  have hG n : ContDiff ℝ ∞ (G n) := (hF n).comp (contDiff_const.add contDiff_id)
  have hRes (w : Lp ℝ 2 μY) {u : E₃ → ℝ} (h : (⇑w) =ᵐ[μY] u) :
      (⇑(pull w)) =ᵐ[μZ] fun z => u (a+z) :=
    (hPull w).trans (ae_pullback hTMeas.aemeasurable hVT h)
  have gF (n : ℕ) : (⇑(pull (ff n))) =ᵐ[μZ] G n := hRes _ (hFrep n)
  have gD (i : Fin 3) (n : ℕ) : (⇑(pull (dd i n))) =ᵐ[μZ] trueSpatialD i (G n) :=
    (hRes _ (hDrep i n)).trans (Eventually.of_forall fun z =>
      (actualPhysicalTranslation_keeps_ordered_derivative (hF n) a z i).symm)
  have gQ (i : Fin 3) (n : ℕ) : (⇑(pull (qq i i n))) =ᵐ[μZ] trueSpatialD i (trueSpatialD i (G n)) := by
    refine (hRes _ (hQrep i i n)).trans (Eventually.of_forall fun z => ?_)
    have hC : trueSpatialD i (G n) = fun w => trueSpatialD i (F n) (a+w) :=
      funext fun w => actualPhysicalTranslation_keeps_ordered_derivative (hF n) a w i
    rw [hC,actualPhysicalTranslation_keeps_ordered_derivative (trueSpatialD_smooth (hF n) i)]
  obtain ⟨g,hm,hc,hGae,hOsc⟩ := hCube G hG (fun n => pull (ff n))
    (fun i n => pull (dd i n)) (fun i n => pull (qq i i n))
    (pull f₀) (fun i => pull (D₀ i)) (fun i => pull (Q₀ i i)) gF gD gQ
    (pull.continuous.continuousAt.tendsto.comp hfLim)
    (fun i => pull.continuous.continuousAt.tendsto.comp (hDLim i))
    (fun i => pull.continuous.continuousAt.tendsto.comp (hQLim i i))
  have hYle : μY ≤ μS := Measure.restrict_mono_set originalLebesgue hYS
  have fOrig : (⇑(pull f₀)) =ᵐ[μZ] fun z => f (a+z) :=
    hRes f₀ (hf₀.trans (ae_mono hYle (hiS f)))
  have hGphys : ∀ᵐ x ∂μT, g x = f (a+x) := by
    have a₁ : μZ.restrict T = μT := Measure.restrict_restrict_of_subset hTZ
    have a₂ := hGae.trans (ae_restrict_of_ae (s:=T) fOrig)
    rwa [a₁] at a₂
  let gp (x : E₃) := g (x-a)
  have hBack : MapsTo (fun x : E₃ => x-a) W T := by
    intro x hx
    change dist (x-a) 0 < s/2
    rw [dist_zero_right]
    simpa only [dist_eq_norm] using (show dist x a < s/2 from hx)
  refine ⟨gp,hm.comp (continuous_id.sub continuous_const).measurable,
    hc.comp (continuous_id.sub continuous_const).continuousOn hBack,?_,?_⟩
  · have hv : Measure.map (fun x : E₃ => x-a) μW = μT := by
      have ht := actualTranslateOriginalBall_volume_eq (-a) a (s/2)
      change Measure.map (fun x : E₃ => x-a) (originalLebesgue.restrict (Metric.ball a (s/2))) =
        originalLebesgue.restrict (Metric.ball (0:E₃) (s/2))
      simpa only [sub_eq_add_neg,add_comm (-a),add_neg_cancel] using ht
    have hMa : AEMeasurable (fun x : E₃ => x-a) μW :=
      (continuous_id.sub continuous_const).measurable.aemeasurable
    have htP : ∀ᵐ y ∂Measure.map (fun x : E₃ => x-a) μW, g y = f (a+y) := by
      rw [hv]
      exact hGphys
    have ho := ae_of_ae_map hMa htP
    filter_upwards [ho] with x hx
    change g (x-a) = f x
    simpa only [add_comm a,sub_add_cancel] using hx
  · have bound (v : Lp ℝ 2 μ) (w : Lp ℝ 2 μY) (hw : (⇑w) =ᵐ[μY] ⇑(toS v)) :
        ‖pull w‖ ≤ P * ‖v‖ := by
      have he : w = toY (toS v) := Lp.ext (hw.trans (hiY _).symm)
      rw [he]
      dsimp [P]
      calc
        _ ≤ ‖pull‖ * ‖toY (toS v)‖ := pull.le_opNorm _
        _ ≤ ‖pull‖ * (‖toY‖ * ‖toS v‖) :=
          mul_le_mul_of_nonneg_left (toY.le_opNorm _) (norm_nonneg _)
        _ ≤ _ := by
          simp only [mul_assoc]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (toS.le_opNorm _) (norm_nonneg _)) (norm_nonneg _)
    intro x hx y hy
    have hDSum := Finset.sum_le_sum (fun i (_:i∈Finset.univ) => bound (D i) (D₀ i) (hD₀ i))
    have hQSum := Finset.sum_le_sum (fun i (_:i∈Finset.univ) => bound (Q i i) (Q₀ i i) (hQ₀ i i))
    have h := hOsc (x-a) (hBack hx) (y-a) (hBack hy)
    rw [← Finset.mul_sum] at hDSum hQSum
    refine h.trans ?_
    calc
      _ ≤ 2*K*(P*(∑ i : Fin 3, ‖D i‖)+P*(∑ i : Fin 3, ‖Q i i‖)) :=
        mul_le_mul_of_nonneg_left (add_le_add hDSum hQSum) (by positivity)
      _ ≤ _ := by
        rw [← mul_add,←mul_assoc]
        exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)



def actualSouthMatrixCovectorHessian (a : Fin 3 → E₃ → Matrix2)
    (D : Fin 3 → Fin 3 → E₃ → Matrix2) (i j : Fin 3) (x : E₃) : Matrix2 :=
  ∑ l : Fin 3, (actualRechartSecond i j l x • a l (northToSouth x) +
    actualRechartFirst j l x • (∑ k : Fin 3, actualRechartFirst i k x • D k l (northToSouth x)))

private theorem actualNativeRechartSecond_is_aemeasurable_on_north (i j l : Fin 3) :
    AEStronglyMeasurable (actualRechartSecond i j l) (overlapVolume north) := by
  obtain ⟨W,hW,hcl,hSmooth⟩ := actualNorthToSouth_smooth_on_its_closure_neighborhood
  have hF : ContDiffOn ℝ ∞ (fun x => fderiv ℝ northToSouth x (capBasis j)) W :=
    (hSmooth.fderiv_of_isOpen hW (m:=∞) (by simp)).clm_apply contDiffOn_const
  have hG : ContDiffOn ℝ ∞ (actualRechartFirst j l) W := by
    change ContDiffOn ℝ ∞ ((EuclideanSpace.proj l) ∘ fun x => fderiv ℝ northToSouth x (capBasis j)) W
    exact (EuclideanSpace.proj l).contDiff.comp_contDiffOn hF
  have hC : ContinuousOn (actualRechartSecond i j l) W :=
    (hG.continuousOn_fderiv_of_isOpen hW (by simp)).clm_apply continuousOn_const
  exact (hC.mono (subset_closure.trans hcl)).aestronglyMeasurable (originalOverlapDomain_open north).measurableSet

private theorem actualSouthMatrixCovectorHessian_memLp
    {a : Fin 3 → E₃ → Matrix2} {D : Fin 3 → Fin 3 → E₃ → Matrix2}
    (haM : ∀ l, Measurable (a l)) (hDM : ∀ k l, Measurable (D k l))
    (ha : ∀ l, MemLp (a l) 2 (overlapVolume south))
    (hD : ∀ k l, MemLp (D k l) 2 (overlapVolume south)) (i j : Fin 3) :
    MemLp (actualSouthMatrixCovectorHessian a D i j) 2 (overlapVolume north) := by
  let μ := overlapVolume north
  obtain ⟨M,hM,hF,hJ⟩ := the_actual_cap_rechart_has_bounded_first_and_second_ordered_rows
  have hb (l : Fin 3) :
      MemLp (fun x => actualRechartSecond i j l x • a l (northToSouth x)) 2 μ :=
    actualSouthRead_with_exact_first_or_second_factor_memLp 2 (by decide) (haM l) (ha l)
      (actualNativeRechartSecond_is_aemeasurable_on_north i j l) M (fun x hx => hJ x hx i j l)
  have hSum (l : Fin 3) :
      MemLp (fun x => ∑ k : Fin 3, actualRechartFirst i k x • D k l (northToSouth x)) 2 μ :=
    actualSouthMatrixDirectionalRead_memLp 2 (by decide) (fun k => hDM k l) (fun k => hD k l) i
  have hB (l : Fin 3) : MemLp
      (fun x => actualRechartFirst j l x • (∑ k : Fin 3, actualRechartFirst i k x • D k l (northToSouth x))) 2 μ := by
    have hC := (actualNativeRechartFirst_is_aemeasurable_on_own_north j l).aestronglyMeasurable
    exact (hSum l).of_le_mul (c:=M) (hC.smul (hSum l).aestronglyMeasurable) (by
      filter_upwards [ae_restrict_mem (originalOverlapDomain_open north).measurableSet (μ:=originalLebesgue)]
        with x hx
      rw [norm_smul,Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hF x hx j l) (norm_nonneg _))
  have e : actualSouthMatrixCovectorHessian a D i j =
      ∑ l : Fin 3, fun x => (actualRechartSecond i j l x • a l (northToSouth x) +
        actualRechartFirst j l x • (∑ k : Fin 3, actualRechartFirst i k x • D k l (northToSouth x))) := by
    funext x
    simp only [actualSouthMatrixCovectorHessian,Finset.sum_apply]
  rw [e]
  exact memLp_finsetSum' _ fun l _ => (hb l).add (hB l)

theorem actualSouthMatrixCovector_has_its_true_weak_north_hessian
    {a : Fin 3 → E₃ → Matrix2} {D : Fin 3 → Fin 3 → E₃ → Matrix2}
    (haM : ∀ l, Measurable (a l)) (hDM : ∀ k l, Measurable (D k l))
    (ha : ∀ l, MemLp (a l) 2 (overlapVolume south))
    (hD : ∀ k l, MemLp (D k l) 2 (overlapVolume south))
    (hW : ∀ k l, OriginalWeakSpatialRowOn (originalOverlapDomain south) (a l) (D k l) k) :
    ∀ i j, OriginalWeakSpatialRowOn (originalOverlapDomain north)
      (actualSouthMatrixDirectionalRead a j) (actualSouthMatrixCovectorHessian a D i j) i := by
  let ν := overlapVolume south
  let μ := overlapVolume north
  have hS : IsFiniteMeasure ν := ⟨by
    rw [Measure.restrict_apply_univ]
    exact (measure_mono subset_closure).trans_lt actualNativeSouthOverlap_closure_compact.measure_lt_top⟩
  have hN : IsFiniteMeasure μ := ⟨by
    rw [Measure.restrict_apply_univ]
    exact (measure_mono subset_closure).trans_lt actualNativeNorthOverlap_closure_compact.measure_lt_top⟩
  intro i j
  have hA := actualSouthMatrixDirectionalRead_memLp 2 (by decide) haM ha j
  have hH := actualSouthMatrixCovectorHessian_memLp haM hDM ha hD i j
  apply (actualMatrixWeakRow_iff_its_all_real_ordered_entries
    (hA.mono_exponent (by norm_num)) (hH.mono_exponent (by norm_num))).2
  have pull (L : Matrix2 →L[ℝ] ℝ) :
      OriginalWeakSpatialRowOn (originalOverlapDomain north)
        (L ∘ actualSouthMatrixDirectionalRead a j) (L ∘ actualSouthMatrixCovectorHessian a D i j) i := by
    have aR (l : Fin 3) := L.comp_memLp' (ha l)
    have dR (k l : Fin 3) := L.comp_memLp' (hD k l)
    let v (l : Fin 3) := (aR l).toLp (L ∘ a l)
    let w (k l : Fin 3) := (dR k l).toLp (L ∘ D k l)
    have hRows (k l : Fin 3) :
        OriginalWeakSpatialRowOn (originalOverlapDomain south) (⇑(v l)) (⇑(w k l)) k := by
      have hp := (actualIntegralWeakRow_commutes_with_fixed_real_CLM L
        ⟨(ha l).mono_exponent (by norm_num),(hD k l).mono_exponent (by norm_num),hW k l⟩).2.2
      exact actualWeakSpatialRow_ae_congr_same_chart (aR l).coeFn_toLp.symm (dR k l).coeFn_toLp.symm hp
    have aeV (l : Fin 3) := actual_overlap_chart_is_quasi_measure_preserving.ae_eq_comp (aR l).coeFn_toLp
    have aeW (k l : Fin 3) := actual_overlap_chart_is_quasi_measure_preserving.ae_eq_comp (dR k l).coeFn_toLp
    apply actualWeakSpatialRow_ae_congr_same_chart _ _
      (actualSouthScalarCovector_read_preserves_its_full_ordered_hessian_term v w hRows i j)
    · filter_upwards [ae_all_iff.2 aeV] with x hx
      simp only [Function.comp_apply,actualSouthMatrixDirectionalRead,map_sum,map_smul,smul_eq_mul]
      exact Finset.sum_congr rfl fun l _ => congrArg (actualRechartFirst j l x * ·) (hx l)
    · filter_upwards [ae_all_iff.2 aeV,ae_all_iff.2 fun k : Fin 3 => ae_all_iff.2 (aeW k)] with x hx hw
      simp only [Function.comp_apply,actualSouthMatrixCovectorHessian,map_sum,map_add,map_smul,smul_eq_mul]
      apply Finset.sum_congr rfl
      intro l _
      congr 1
      · exact congrArg (actualRechartSecond i j l x * ·) (hx l)
      · congr 1
        apply Finset.sum_congr rfl
        intro k _
        have he := hw k l
        change w k l (northToSouth x) = L (D k l (northToSouth x)) at he
        rw [he,mul_comm]
  intro a₀ b₀
  exact ⟨pull (entryReCLM a₀ b₀),pull (entryImCLM a₀ b₀)⟩

end KnotHolonomy.ProofExecution20261113.OriginalFixedRoundCapGaugesHaveTheirActualAlignedOverlap
