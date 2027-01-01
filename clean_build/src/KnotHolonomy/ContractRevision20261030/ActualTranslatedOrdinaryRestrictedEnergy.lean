import KnotHolonomy.ContractRevision20261030.ActualTranslatedOrdinaryTensorReadout
import KnotHolonomy.ContractRevision20261030.ActualCanonicalH0PhysicalReadout

/-!
SOURCE_ONLY: not elaborated, built, or recursively axiom checked.

One fixed original ordinary chart and one fixed genuine end anchor give
an actual translated scalar-coefficient L2 bound.  The constant precedes
the translation and tensor.  The right side is the SAME original E21
physical tensor energy restricted to the actual translated image.

Only diagonal bounds for the original compact chart metric and the
already available genuine end-coordinate measure comparison are used.
No chart invariance, smooth preferred-frame selector, higher physical
jet input, or repeated global solution norm is assumed.  The last
corollary identifies this energy with the actual original H0 zero jet.
The all-shift ordinary PDE and higher-jet reconstruction are separate
obligations; this file does not assert either of them.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold Filter MeasureTheory
open scoped Topology ContDiff Manifold BigOperators ENNReal

namespace KnotHolonomy.ContractRevision20261030.ActualTranslatedOrdinaryRestrictedEnergy
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint CovariantSobolev
open KnotHolonomy.ContractRevision20261020
open PositiveWeightSupply NativeEndReferenceCalculus NativeEndPhysicalInverse
open NativeOrdinaryEndParameterChart NativeEndTranslationMeasure NativeEndScalarIntegralBounds
open NativeRiemannianParameterGram NativeModelScalarCoordinates NativeMetricCoordinates
open NativeRegularizedNormLimit
open KnotHolonomy.ContractRevision20261021.ASDDomains
open KnotHolonomy.ContractRevision20261021.CovariantWeakSobolev
open KnotHolonomy.ContractRevision20261021.FaithfulCompletion
open ActualOrdinaryEndGauge ActualOrdinaryEndGeometry ActualTranslatedOrdinaryTensorReadout

private theorem enorm_sq_of_norm_le
    {X Y : Type*} [NormedAddCommGroup X] [NormedAddCommGroup Y]
    (x : X) (y : Y) (B : ℝ) (hB : 0 ≤ B) (h : ‖x‖ ≤ B*‖y‖) :
    ‖x‖ₑ^(2 : ℕ) ≤ (ENNReal.ofReal B)^(2 : ℕ)*‖y‖ₑ^(2 : ℕ) := by
  have he := ENNReal.ofReal_le_ofReal h
  rw [ENNReal.ofReal_mul hB,ofReal_norm,ofReal_norm] at he
  simpa only [mul_pow] using ENNReal.pow_le_pow_left (n := 2) he

private theorem diagonal_lt_fixed_sum (M : Fin 4 → ℝ) (i : Fin 4) :
    M i ≤ 1+∑ a : Fin 4, |M a| := by
  have h := Finset.single_le_sum (fun a (_ : a ∈ (Finset.univ : Finset (Fin 4))) =>
    abs_nonneg (M a)) (Finset.mem_univ i)
  exact (le_abs_self _).trans (h.trans (by linarith))

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)
local instance : MeasurableSpace (ASDGeometry.Complement S.completion) :=
  borel (ASDGeometry.Complement S.completion)
local instance : BorelSpace (ASDGeometry.Complement S.completion) := ⟨rfl⟩
local instance : FiberBundle AdjointModel (Fiber S.bundle) := S.adjoint.fiberBundle
local instance : VectorBundle ℝ AdjointModel (Fiber S.bundle) := S.adjoint.vectorBundle
local instance : ContMDiffVectorBundle ∞ AdjointModel (Fiber S.bundle) (𝓡 4) := S.adjoint.smoothBundle

variable (side : Bool) (anchor : endSource (G := S.completion) side)
  (q : ASDGeometry.Complement S.completion) (Q : Set (Model 4))
  (hQ : IsCompact Q) (hsub : Q ⊆ chartDomain AdjointModel (V := Fiber S.bundle) q)
  (hend : ∀ z ∈ Q, ((extChartAt (𝓡 4) q).symm z).val ∈ actualEndOpen S.completion side)
  (ht : ∀ z ∈ Q, 1 < actualAttachedTime d ((extChartAt (𝓡 4) q).symm z).val)

/-- The actual coordinate map is the existing genuine end parameter
chart, including its original totalization.  This is not an assertion
that the original atlas is translation invariant. -/
theorem actualTranslatedOrdinaryBase_eq_native (c : ℝ) (hc : 0 ≤ c) :
    actualTranslatedOrdinaryBase S side anchor c hc q =
      nativeTranslatedEndChart S.completion side c hc anchor
        (nativeOrdinaryEndParameterChart S.completion side anchor q) := by
  rfl

include hS hQ hsub hend ht in
/-- A fixed scalar coordinate has one physical norm constant before all
outward translations and all pointwise tensors, even rough tensors. -/
theorem actualTranslatedOrdinaryScalar_compact_norm_bound
    (p : ℕ) (out : Fin coefficientDimension) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (c : ℝ) (hc : 0 ≤ c)
      (T : CovariantTensor S.bundle p) (index : Fin p → Fin 4) (z : Model 4), z ∈ Q →
      ‖actualTranslatedOrdinaryScalar S side anchor c hc q T index out z‖ ≤
        B*‖weightedTensor AdjointModel S.metricData.metric coefficientBasis
          (fun _ => 1) T (actualTranslatedOrdinaryBase S side anchor c hc q z)‖ := by
  classical
  have hdiag (i : Fin 4) : ∃ M : ℝ, ∀ z ∈ Q,
      chartMetric S.metricData.metric q z i i ≤ M := by
    obtain ⟨M,hM⟩ := hQ.bddAbove_image
      (((S.metricData.metric.coefficients_smooth q i i).continuousOn).mono
        (fun z hz => (hsub hz).1))
    exact ⟨M,fun z hz => hM (mem_image_of_mem _ hz)⟩
  choose M hM using hdiag
  let A : ℝ := Real.sqrt (1+∑ i : Fin 4, |M i|)
  have hA : 0 ≤ A := Real.sqrt_nonneg _
  letI : FiniteDimensional ℝ AdjointModel := coefficientBasis.finiteDimensional_of_finite
  let L : AdjointModel →L[ℝ] ℝ := (coefficientBasis.coord out).toContinuousLinearMap
  let B : ℝ := ‖L‖*(4*A)^p
  refine ⟨B,mul_nonneg L.opNorm_nonneg (pow_nonneg (mul_nonneg (by norm_num) hA) _),?_⟩
  intro c hc T index z hz
  let F := actualTranslatedOrdinaryBase S side anchor c hc q
  let D := actualParameterTangent S.completion F z
  let e : Fin p → Model 4 := fun j => EuclideanSpace.basisFun (Fin 4) ℝ (index j)
  let N := ‖KnotHolonomy.FullContracts20261013.CovariantWeakSobolev.weightedTensor
    AdjointModel S.metricData.metric coefficientBasis (fun _ => 1) T (F z)‖
  have hg := (actualTranslatedOrdinaryMetric_germ S hS side anchor c hc q z
    (hsub hz).1 (hend z hz) (ht z hz)).eq_of_nhds
  have hd (i : Fin 4) : Real.sqrt (S.metricData.metric.tensor (F z)
      (D (EuclideanSpace.basisFun (Fin 4) ℝ i))
      (D (EuclideanSpace.basisFun (Fin 4) ℝ i))) ≤ A := by
    change Real.sqrt (actualParameterGram S.completion S.metricData.metric F z i i) ≤ A
    rw [hg]
    exact Real.sqrt_le_sqrt ((hM i z hz).trans (diagonal_lt_fixed_sum M i))
  have hp : (∏ j : Fin p, Real.sqrt (S.metricData.metric.tensor (F z) (D (e j)) (D (e j)))) ≤
      A^p := by
    have h := Finset.prod_le_prod₀ (s := Finset.univ) (fun (j : Fin p) _ => Real.sqrt_nonneg
      (S.metricData.metric.tensor (F z) (D (e j)) (D (e j))))
      (fun j _ => hd (index j))
    simpa only [Finset.prod_const,Finset.card_univ,Fintype.card_fin] using h
  have hv := actualTensor_evaluation_norm_le AdjointModel S.metricData.metric
    coefficientBasis T (F z) (fun j => D (e j))
  have heval : ‖T (F z) (fun j => D (e j))‖ ≤ (4*A)^p*N := by
    calc
      _ ≤ (∑ _index : Fin p → Fin 4,
        ∏ j : Fin p, Real.sqrt (S.metricData.metric.tensor (F z) (D (e j)) (D (e j))))*N := hv
      _ ≤ (∑ _index : Fin p → Fin 4, A^p)*N :=
        mul_le_mul_of_nonneg_right (Finset.sum_le_sum (fun _ _ => hp)) (norm_nonneg _)
      _ = (4*A)^p*N := by
        simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fun,Fintype.card_fin,
          nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat,mul_pow]
  have hread : ‖actualTranslatedOrdinaryScalar S side anchor c hc q T index out z‖ ≤
      B*N := by
    change ‖L (actualTranslatedOrdinaryTensor S side anchor c hc q T z e)‖ ≤ _
    calc
      _ ≤ ‖L‖*‖actualTranslatedOrdinaryTensor S side anchor c hc q T z e‖ := L.le_opNorm _
      _ = ‖L‖*‖T (F z) (fun j => D (e j))‖ := by
        change ‖L‖*‖actualTranslatedOrdinaryFiberMap S side anchor c hc q z
          (T (F z) (fun j => D (e j)))‖ = _
        rw [actualTranslatedOrdinaryFiberMap_norm S side anchor c hc q z
          (hsub hz) (hend z hz)]
      _ ≤ ‖L‖*((4*A)^p*N) := mul_le_mul_of_nonneg_left heval L.opNorm_nonneg
      _ = B*N := by dsimp only [B]; ring
  rw [weightedTensor_norm_eq_original]
  exact hread

private theorem actual_physical_energy_measurable {p : ℕ}
    (T : CovariantTensor S.bundle p) (hT : SmoothTensor AdjointModel T) :
    Measurable (fun a => ‖weightedTensor AdjointModel S.metricData.metric coefficientBasis
      (fun _ => 1) T a‖ₑ^(2 : ℕ)) := by
  have hn := actualAdjointTensorNorm_continuous S.bundle S.adjoint S.metricData.metric
    coefficientBasis T hT
  have hm := hn.measurable.enorm.pow_const (2 : ℕ)
  convert hm using 1
  funext a
  rw [enorm_norm,← ofReal_norm,← ofReal_norm,weightedTensor_norm_eq_original]

include hS hQ hsub hend ht in
/-- Restricted L2 energy, with constants fixed before the actual shift,
tensor and measurable subpatch.  The image is the literal physical one. -/
theorem actualTranslatedOrdinaryScalar_restricted_energy
    (p : ℕ) (out : Fin coefficientDimension) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ (c : ℝ) (hc : 0 ≤ c)
      (T : CovariantTensor S.bundle p) (hT : SmoothTensor AdjointModel T)
      (index : Fin p → Fin 4) (P : Set (Model 4)), MeasurableSet P → P ⊆ Q →
      (∫⁻ z in P, ‖actualTranslatedOrdinaryScalar S side anchor c hc q T index out z‖ₑ^(2 : ℕ)) ≤
        C*∫⁻ a in actualTranslatedOrdinaryBase S side anchor c hc q '' P,
          ‖weightedTensor AdjointModel S.metricData.metric coefficientBasis
            (fun _ => 1) T a‖ₑ^(2 : ℕ) ∂S.measure := by
  let e := nativeOrdinaryEndParameterChart S.completion side anchor q
  have hQe : Q ⊆ e.source := by
    intro z hz
    apply (nativeOrdinaryEndParameterChart_source_iff S.completion side anchor q z).mpr
    refine ⟨?_,hend z hz⟩
    simpa [extChartAt_target] using (hsub hz).1
  obtain ⟨A,hA,hpull⟩ := nativeTranslatedEndChart_compact_pullback_lintegral_le
    S.completion nu S.metricData hS.metric S.measure hS.volume side anchor e
    (nativeOrdinaryEndParameterChart_contMDiffOn S.completion side anchor q)
    (nativeOrdinaryEndParameterChart_symm_contMDiffOn S.completion side anchor q) Q hQ hQe
  obtain ⟨B,hB,hpoint⟩ := actualTranslatedOrdinaryScalar_compact_norm_bound
    S hS side anchor q Q hQ hsub hend ht p out
  refine ⟨(ENNReal.ofReal B)^2*A,ENNReal.mul_lt_top
    (ENNReal.pow_lt_top ENNReal.ofReal_lt_top) hA,?_⟩
  intro c hc T hT index P hP hPQ
  let H := fun a => ‖weightedTensor AdjointModel S.metricData.metric coefficientBasis
    (fun _ => 1) T a‖ₑ^(2 : ℕ)
  have htime : ∀ z ∈ P, 1 < (e z).val.2.val := by
    intro z hz
    rw [nativeOrdinaryEndParameterChart_time S.completion side anchor q z (hQe (hPQ hz))]
    exact ht z (hPQ hz)
  have hmeasure := hpull c hc P hP hPQ htime H (actual_physical_energy_measurable S T hT)
  rw [← actualTranslatedOrdinaryBase_eq_native S side anchor q c hc] at hmeasure
  calc
    _ ≤ ∫⁻ z in P, (ENNReal.ofReal B)^2*H (actualTranslatedOrdinaryBase S side anchor c hc q z) := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem hP] with z hz
      exact enorm_sq_of_norm_le _ _ B hB (hpoint c hc T index z (hPQ hz))
    _ = (ENNReal.ofReal B)^2*(∫⁻ z in P, H (actualTranslatedOrdinaryBase S side anchor c hc q z)) :=
      lintegral_const_mul' _ _ (ENNReal.pow_lt_top ENNReal.ofReal_lt_top).ne
    _ ≤ (ENNReal.ofReal B)^2*(A*(∫⁻ a in actualTranslatedOrdinaryBase S side anchor c hc q '' P,
        H a ∂S.measure)) := _root_.mul_le_mul_right hmeasure _
    _ = _ := by rw [mul_assoc]

include hS hQ hsub hend ht in
/-- Same actual original H0 class; the physical realization discharges
the norm substitution inside the SAME translated restricted integral. -/
theorem actualTranslatedOrdinaryScalar_H0_restricted_energy
    (p : ℕ) (out : Fin coefficientDimension) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ (c : ℝ) (hc : 0 ≤ c)
      (v : OriginalTensorSobolevModule S p 0)
      (T : CovariantTensor S.bundle p) (hT : SmoothTensor AdjointModel T),
      PhysicalRealization S.bundle S.adjoint S.atlas S.metricData.metric S.measure
        S.reference.val.val S.nativeAdjoint p 0 (fun _ => 1) v T →
      ∀ (index : Fin p → Fin 4) (P : Set (Model 4)), MeasurableSet P → P ⊆ Q →
      (∫⁻ z in P, ‖actualTranslatedOrdinaryScalar S side anchor c hc q T index out z‖ₑ^(2 : ℕ)) ≤
        C*∫⁻ a in actualTranslatedOrdinaryBase S side anchor c hc q '' P,
          ‖v.val 0 a‖ₑ^(2 : ℕ) ∂S.measure := by
  obtain ⟨C,hC,hbound⟩ := actualTranslatedOrdinaryScalar_restricted_energy
    S hS side anchor q Q hQ hsub hend ht p out
  refine ⟨C,hC,?_⟩
  intro c hc v T hT hphysical index P hP hPQ
  have he : (fun a => ‖weightedTensor AdjointModel S.metricData.metric coefficientBasis
      (fun _ => 1) T a‖ₑ^(2 : ℕ)) =ᵐ[S.measure]
      (fun a => ‖v.val 0 a‖ₑ^(2 : ℕ)) := by
    filter_upwards [hphysical] with a ha
    change weightedTensor AdjointModel S.metricData.metric coefficientBasis
      (fun _ => 1) T a = (1 : ℝ) • v.val 0 a at ha
    rw [one_smul] at ha
    rw [ha]
  have hb := hbound c hc T hT index P hP hPQ
  rw [lintegral_congr_ae (ae_restrict_of_ae he)] at hb
  exact hb

#print axioms actualTranslatedOrdinaryBase_eq_native
#print axioms actualTranslatedOrdinaryScalar_compact_norm_bound
#print axioms actualTranslatedOrdinaryScalar_restricted_energy
#print axioms actualTranslatedOrdinaryScalar_H0_restricted_energy
end KnotHolonomy.ContractRevision20261030.ActualTranslatedOrdinaryRestrictedEnergy
end
