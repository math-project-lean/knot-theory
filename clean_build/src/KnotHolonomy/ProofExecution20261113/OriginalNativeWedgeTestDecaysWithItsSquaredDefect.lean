import VerticalPart036
import TrivialKernel036
import FlatSourceRealize036
import IncomingPoint
import AddedFlat
import TestDensity036
import WeakClosure036
import FlatTwoForm036
import SignAt036
import PhysicalSeven
import FullGreen036
import ScalarCohomology036
import OutgoingCapGap
import RelativePoint
import OppositeExact036
import WeightedReading036
import ClosedIntersection036

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 18000
set_option maxHeartbeats 6500000
set_option synthInstance.maxHeartbeats 300000

open Set Filter Topology MeasureTheory Function
open scoped Topology ContDiff RealInnerProductSpace
open Knot036.Chart Knot036.Trivial Knot036.Clear Knot036.Coh
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint ASDCharacteristicNumbers
open KnotHolonomy.FullContracts20261013.ASDNormalConventions
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
open KnotHolonomy.ContractRevision20261110 SourceActualTwoCapGluing001 SourceActualTwoCapCompact001
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open Geometry.GG02 Geometry.GG26CanonicalFibre GG28Construction
open P036OriginalTargetDensity P037SameWitness P043NativeChannelCores
open NativeFiniteJets NativeTargetJets NativeInvariantSmoothing NativeExteriorJets
open I13OriginalNormalizedConjugation KnotHolonomy.P007I13.GaugeTrace GG29Construction
open P039OriginalChannelDensity P043ChannelMeasureTransport

open scoped InnerProductSpace
open P053N12OriginalChannelDifferential

open OX07 SC24 SC22R1 SC25 Knot036.Forms Knot036.Pairing

namespace KnotHolonomy.ProofExecution20261113.OriginalNativeWedgeTestDecaysWithItsSquaredDefect

universe u

/- The sign is the one from alternatization.  Keeping the product complex
   until the triangle inequality avoids separate estimates on real and
   imaginary parts of the one-form and the three-form. -/
private theorem signed_product_norm (j : ℕ) (z w : ℂ) :
    ‖(-1 : ℤ) ^ j • (z * w)‖ = ‖z‖ * ‖w‖ := by
  rw [norm_zsmul ℝ]
  simp [norm_pow]

private theorem weighted_product (t : ℝ) (ht : 0 < t) (x y : ℝ) :
    x * y ≤ t * x ^ 2 + t⁻¹ * y ^ 2 := by
  apply le_of_mul_le_mul_left _ ht
  have hc : t * (t⁻¹ * y ^ 2) = y ^ 2 := by
    rw [← mul_assoc, mul_inv_cancel₀ ht.ne', one_mul]
  rw [mul_add, hc]
  linarith only [sq_nonneg (t * x - y), sq_nonneg (t * x), sq_nonneg y]

private theorem weighted_sum (t : ℝ) (ht : 0 < t) (x y : Fin 4 → ℂ) :
    ‖∑ i : Fin 4, (-1 : ℤ) ^ (i : ℕ) • (x i * y i)‖ ≤
      t * (∑ i : Fin 4, ‖x i‖ ^ 2) + t⁻¹ * (∑ i : Fin 4, ‖y i‖ ^ 2) := by
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  rw [signed_product_norm]
  exact weighted_product t ht _ _

private theorem wedge_bound {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    (a : U [⋀^Fin 1]→L[ℝ] ℂ) (b : U [⋀^Fin 3]→L[ℝ] ℂ) (F : Fin 4 → U)
    (t : ℝ) (ht : 0 < t) (A D : ℝ)
    (ha : (∑ i : Fin 4, ‖a (fun _ => F i)‖ ^ 2) ≤ A)
    (hb : (∑ i : Fin 4, ‖b (i.removeNth F)‖ ^ 2) ≤ D) :
    ‖(SC03.complexWedge₁ 3 a b F).re‖ ≤ t * A + t⁻¹ * D := by
  rw [Real.norm_eq_abs]
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [SC03.complexWedge₁_apply]
  refine (weighted_sum t ht (fun i => a (fun _ => F i))
    (fun i => b (i.removeNth F))).trans ?_
  exact add_le_add (mul_le_mul_of_nonneg_left ha ht.le)
    (mul_le_mul_of_nonneg_left hb (inv_nonneg.mpr ht.le))

/- Only the scalar majorants and the full wedge have to be integrable.
   In particular the chart choice can vary arbitrarily with the point. -/
private theorem integral_weighted_bound {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (W A D : X → ℝ) (t : ℝ)
    (hw : Integrable W μ) (ha : Integrable A μ) (hd : Integrable D μ)
    (hb : ∀ᵐ p ∂μ, ‖W p‖ ≤ t * A p + t⁻¹ * D p) :
    ‖∫ p, W p ∂μ‖ ≤ t * (∫ p, A p ∂μ) + t⁻¹ * (∫ p, D p ∂μ) := by
  have htA : Integrable (fun p => t * A p) μ := ha.const_mul t
  have htD : Integrable (fun p => t⁻¹ * D p) μ := hd.const_mul t⁻¹
  calc
    ‖∫ p, W p ∂μ‖ ≤ ∫ p, ‖W p‖ ∂μ := norm_integral_le_integral_norm W
    _ ≤ ∫ p, t * A p + t⁻¹ * D p ∂μ := integral_mono_ae hw.norm (htA.add htD) hb
    _ = _ := by rw [integral_add htA htD, integral_const_mul, integral_const_mul]

/- Choose the weight before choosing the tail. This works even when the
   test majorant has zero integral, and requires no uniformity in the test. -/
private theorem choose_weight (a ε : ℝ) (hε : 0 < ε) :
    ∃ t : ℝ, 0 < t ∧ t * a < ε / 2 := by
  have hd : 0 < |a| + 1 := by positivity
  let t := (ε / 2) / (|a| + 1)
  have ht : 0 < t := div_pos (half_pos hε) hd
  refine ⟨t, ht, ?_⟩
  calc
    t * a < t * (|a| + 1) :=
      mul_lt_mul_of_pos_left ((le_abs_self a).trans_lt (by linarith)) ht
    _ = ε / 2 := div_mul_cancel₀ _ hd.ne'

private theorem decay_of_weighted_majorants {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (W : ℕ → X → ℝ) (A : X → ℝ) (D : ℕ → X → ℝ)
    (hw : ∀ m, Integrable (W m) μ)
    (ha : Integrable A μ) (hd : ∀ m, Integrable (D m) μ)
    (hD : Tendsto (fun m => ∫ p, D m p ∂μ) atTop (𝓝 0))
    (hb : ∀ t : ℝ, 0 < t → ∀ m, ∀ᵐ p ∂μ, ‖W m p‖ ≤ t * A p + t⁻¹ * D m p) :
    Tendsto (fun m => ∫ p, W m p ∂μ) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨t, ht, htA⟩ := choose_weight (∫ p, A p ∂μ) ε hε
  have htD : Tendsto (fun m => t⁻¹ * ∫ p, D m p ∂μ) atTop (𝓝 0) := by
    simpa only [mul_zero] using hD.const_mul t⁻¹
  filter_upwards [htD.eventually (Iio_mem_nhds (half_pos hε))] with m hm
  change t⁻¹ * (∫ p, D m p ∂μ) < ε / 2 at hm
  rw [dist_zero_right]
  refine (integral_weighted_bound μ (W m) A (D m) t (hw m) ha (hd m) (hb t ht m)).trans_lt ?_
  exact (add_lt_add htA hm).trans_eq (add_halves ε)

/- Both readings live in the same Euclidean space at each point. The
   isometry in the projection need not vary continuously with the point.
   Its norm identity suffices for the following contraction estimate. -/
private theorem averaged_isometry_contraction
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (J : V ≃ₗᵢ[ℝ] V) (v : V) :
    ‖(2⁻¹ : ℝ) • (v + J v)‖ ^ 2 ≤ ‖v‖ ^ 2 := by
  apply pow_le_pow_left₀ (norm_nonneg _)
  rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2⁻¹)]
  have ht := norm_add_le v (J v)
  rw [J.norm_map] at ht
  linarith only [ht]

private theorem small_integral_pair {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (E : ℕ → X → ℝ) (he : ∀ m, Integrable (E m) μ)
    (h0 : Tendsto (fun m => ∫ p, E m p ∂μ) atTop (𝓝 0)) (ε : ℝ) (hε : 0 < ε) :
    ∃ k : ℕ, ∀ᶠ m in atTop,
      Integrable (fun p => 2 * (E m p + E k p)) μ ∧
      (∫ p, 2 * (E m p + E k p) ∂μ) < ε := by
  have hδ : 0 < ε / 4 := by positivity
  have tail : ∀ᶠ m in atTop, (∫ p, E m p ∂μ) < ε / 4 :=
    h0.eventually (Iio_mem_nhds hδ)
  obtain ⟨k, hk⟩ := tail.exists
  refine ⟨k, ?_⟩
  filter_upwards [tail] with m hm
  refine ⟨((he m).add (he k)).const_mul (2 : ℝ), ?_⟩
  rw [integral_const_mul, integral_add (he m) (he k)]
  linarith only [hk, hm]

/- For each tolerance the second index is frozen before taking the
   eventual first index. The exceptional null set may depend on both. -/
private theorem projected_cauchy {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (J : V ≃ₗᵢ[ℝ] V) (h : ℕ → X → V) (E : ℕ → X → ℝ)
    (he : ∀ m, Integrable (E m) μ)
    (hb : ∀ m k, ∀ᵐ p ∂μ, ‖h m p - h k p‖ ^ 2 ≤ 2 * (E m p + E k p))
    (h0 : Tendsto (fun m => ∫ p, E m p ∂μ) atTop (𝓝 0)) :
    let j := J.toContinuousLinearEquiv.toContinuousLinearMap
    let P := (2⁻¹ : ℝ) • (ContinuousLinearMap.id ℝ V + j)
    ∀ ε : ℝ, 0 < ε → ∃ k : ℕ, ∀ᶠ m in atTop, ∃ e : X → ℝ,
      Integrable e μ ∧ (∫ p, e p ∂μ) < ε ∧
        ∀ᵐ p ∂μ, ‖P (h m p - h k p)‖ ^ 2 ≤ e p := by
  intro j P ε hε
  obtain ⟨k, hk⟩ := small_integral_pair μ E he h0 ε hε
  refine ⟨k, ?_⟩
  filter_upwards [hk] with m hm
  refine ⟨fun p => 2 * (E m p + E k p), hm.1, hm.2, ?_⟩
  filter_upwards [hb m k] with p hp
  exact (averaged_isometry_contraction J (h m p - h k p)).trans hp


theorem native_wedge_test_decays_with_its_squared_defect :
  ∀ (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) [NeZero n]
    (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
    (hAb : EndpointIndexContracts.AbelianBoundary S) (pos : PositiveNormalConvention S)
    (anchor : Circle) (hn : 0 < n) (w : Paired x d n S hn anchor)
    (hR : ReductionEndCondition S.bundle S.normalReduction)
    {reducible : Bool → Prop}
    (hphi : KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions S reducible)
    (mu : Bool → ℝ), 2 < n →
    let CC := clearChannel x d n S hS hAb pos anchor hn w hR hphi mu
    let V := EuclideanSpace ℝ (Fin 6)
    let e := Function.Involutive.toPerm complementaryPair (by intro i; fin_cases i <;> rfl)
    let J : V ≃ₗᵢ[ℝ] V := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ e
    let j := J.toContinuousLinearEquiv.toContinuousLinearMap
    let P := (2⁻¹ : ℝ) • (ContinuousLinearMap.id ℝ V + j)
    let valid := fun (χ : CC.Base → CC.atlas.Chart) (z : CC.Base → CC.atlas.Model) =>
      ∀ y, z y ∈ CC.atlas.domain (χ y) ∧ CC.atlas.projection (χ y) (z y) = y
    ∀ χ z, valid χ z →
      ∀ c : EuclideanSpace ℝ (Fin 3), ‖c‖ = 1 →
      let read := fun (y : CC.Base) (a : NativeAlternating CC.atlas.dimension 2 (CC.colour (χ y))) =>
        let F := fun b : Fin 4 => Geometry.GG37.nativeMetricFrame CC.atlas CC.metric (χ y) (z y)
          (Fin.cast CC.dimension_four.symm b)
        let L := fun b : CC.colour (χ y) =>
          inner ℝ c (Geometry.GG37.nativeColour CC.atlas CC.colour CC.adjoint (χ y) b)
        (WithLp.toLp 2 (fun k => L (a ![F (pairFirst k), F (pairSecond k)])) : V)
      let _d₀ := fun (s : CC.SourceCore) (y : CC.Base) =>
        Real.sqrt 2 • read y (realAlternationLinear CC.atlas.dimension 2 (CC.colour (χ y))
          (orderedCovariantTensor CC.connection (χ y) (s.val (χ y)) (z y)))
      let F := fun (p : CC.Base) (i : Fin 4) =>
        Geometry.GG37.nativeMetricFrame CC.atlas CC.metric (χ p) (z p) (Fin.cast CC.dimension_four.symm i)
      let R := fun (β : InvariantForm CC.atlas 2) (p : CC.Base) =>
        (WithLp.toLp 2 (fun k => (β.coefficient (χ p) (z p)
          ![F p (pairFirst k), F p (pairSecond k)]).re) : V)
      let _Q := fun (a b : CC.Base → V) p => inner ℝ (a p) (J (b p))
      ∀ β : ℕ → InvariantForm CC.atlas 2,
      let h := fun n => R (β n)
      let W := fun (a : InvariantForm CC.atlas 1) (n : ℕ) p =>
        (SC03.complexWedge₁ 3 (a.coefficient (χ p) (z p))
          ((derivForm (β n)).coefficient (χ p) (z p)) (F p)).re
      (∃ E : ℕ → CC.Base → ℝ,
          (∀ m, Integrable (E m) CC.measure) ∧
          (∀ m k, ∀ᵐ p ∂CC.measure, ‖h m p - h k p‖ ^ 2 ≤ 2 * (E m p + E k p)) ∧
          Tendsto (fun m => ∫ p, E m p ∂CC.measure) atTop (𝓝 0)) →
        (∃ D : ℕ → CC.Base → ℝ,
          (∀ m, Integrable (D m) CC.measure ∧
            ∀ᵐ p ∂CC.measure, (∑ i : Fin 4,
              ‖(derivForm (β m)).coefficient (χ p) (z p) (i.removeNth (F p))‖ ^ 2) ≤ D m p) ∧
          Tendsto (fun m => ∫ p, D m p ∂CC.measure) atTop (𝓝 0)) →
        (∀ ε : ℝ, 0 < ε → ∃ k : ℕ, ∀ᶠ m in atTop, ∃ f : CC.Base → ℝ,
          Integrable f CC.measure ∧ (∫ p, f p ∂CC.measure) < ε ∧
            ∀ᵐ p ∂CC.measure, ‖P (h m p - h k p)‖ ^ 2 ≤ f p) ∧
        ∀ a : InvariantForm CC.atlas 1,
        (∃ A : CC.Base → ℝ, Integrable A CC.measure ∧
          ∀ᵐ p ∂CC.measure, (∑ i : Fin 4,
            ‖a.coefficient (χ p) (z p) (fun _ => F p i)‖ ^ 2) ≤ A p) →
        (∀ m, Integrable (W a m) CC.measure) →
        Tendsto (fun m => ∫ p, W a m p ∂CC.measure) atTop (𝓝 0) := by
  intro x d n _ S hS hAb pos anchor hn w hR reducible hphi mu h3 CC V e J j P valid
    χ z hz c hc read d₀ F R Q β h W hE hD
  obtain ⟨E, he, hb, h0⟩ := hE
  refine ⟨projected_cauchy CC.measure J h E he hb h0, ?_⟩
  intro a hA hW
  obtain ⟨A, hAi, hAa⟩ := hA
  obtain ⟨D, hDb, hD0⟩ := hD
  refine decay_of_weighted_majorants CC.measure (W a) A D hW hAi
    (fun m => (hDb m).1) hD0 ?_
  intro t ht m
  filter_upwards [hAa, (hDb m).2] with p hap hdp
  exact wedge_bound (a.coefficient (χ p) (z p))
    ((derivForm (β m)).coefficient (χ p) (z p)) (F p) t ht (A p) (D m p) hap hdp

private theorem checkedExpected :
  ∀ (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) [NeZero n]
    (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
    (hAb : EndpointIndexContracts.AbelianBoundary S) (pos : PositiveNormalConvention S)
    (anchor : Circle) (hn : 0 < n) (w : Paired x d n S hn anchor)
    (hR : ReductionEndCondition S.bundle S.normalReduction)
    {reducible : Bool → Prop}
    (hphi : KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions S reducible)
    (mu : Bool → ℝ), 2 < n →
    let CC := clearChannel x d n S hS hAb pos anchor hn w hR hphi mu
    let V := EuclideanSpace ℝ (Fin 6)
    let e := Function.Involutive.toPerm complementaryPair (by intro i; fin_cases i <;> rfl)
    let J : V ≃ₗᵢ[ℝ] V := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ e
    let j := J.toContinuousLinearEquiv.toContinuousLinearMap
    let P := (2⁻¹ : ℝ) • (ContinuousLinearMap.id ℝ V + j)
    let valid := fun (χ : CC.Base → CC.atlas.Chart) (z : CC.Base → CC.atlas.Model) =>
      ∀ y, z y ∈ CC.atlas.domain (χ y) ∧ CC.atlas.projection (χ y) (z y) = y
    ∀ χ z, valid χ z →
      ∀ c : EuclideanSpace ℝ (Fin 3), ‖c‖ = 1 →
      let read := fun (y : CC.Base) (a : NativeAlternating CC.atlas.dimension 2 (CC.colour (χ y))) =>
        let F := fun b : Fin 4 => Geometry.GG37.nativeMetricFrame CC.atlas CC.metric (χ y) (z y)
          (Fin.cast CC.dimension_four.symm b)
        let L := fun b : CC.colour (χ y) =>
          inner ℝ c (Geometry.GG37.nativeColour CC.atlas CC.colour CC.adjoint (χ y) b)
        (WithLp.toLp 2 (fun k => L (a ![F (pairFirst k), F (pairSecond k)])) : V)
      let _d₀ := fun (s : CC.SourceCore) (y : CC.Base) =>
        Real.sqrt 2 • read y (realAlternationLinear CC.atlas.dimension 2 (CC.colour (χ y))
          (orderedCovariantTensor CC.connection (χ y) (s.val (χ y)) (z y)))
      let F := fun (p : CC.Base) (i : Fin 4) =>
        Geometry.GG37.nativeMetricFrame CC.atlas CC.metric (χ p) (z p) (Fin.cast CC.dimension_four.symm i)
      let R := fun (β : InvariantForm CC.atlas 2) (p : CC.Base) =>
        (WithLp.toLp 2 (fun k => (β.coefficient (χ p) (z p)
          ![F p (pairFirst k), F p (pairSecond k)]).re) : V)
      let _Q := fun (a b : CC.Base → V) p => inner ℝ (a p) (J (b p))
      ∀ β : ℕ → InvariantForm CC.atlas 2,
      let h := fun n => R (β n)
      let W := fun (a : InvariantForm CC.atlas 1) (n : ℕ) p =>
        (SC03.complexWedge₁ 3 (a.coefficient (χ p) (z p))
          ((derivForm (β n)).coefficient (χ p) (z p)) (F p)).re
      (∃ E : ℕ → CC.Base → ℝ,
          (∀ m, Integrable (E m) CC.measure) ∧
          (∀ m k, ∀ᵐ p ∂CC.measure, ‖h m p - h k p‖ ^ 2 ≤ 2 * (E m p + E k p)) ∧
          Tendsto (fun m => ∫ p, E m p ∂CC.measure) atTop (𝓝 0)) →
        (∃ D : ℕ → CC.Base → ℝ,
          (∀ m, Integrable (D m) CC.measure ∧
            ∀ᵐ p ∂CC.measure, (∑ i : Fin 4,
              ‖(derivForm (β m)).coefficient (χ p) (z p) (i.removeNth (F p))‖ ^ 2) ≤ D m p) ∧
          Tendsto (fun m => ∫ p, D m p ∂CC.measure) atTop (𝓝 0)) →
        (∀ ε : ℝ, 0 < ε → ∃ k : ℕ, ∀ᶠ m in atTop, ∃ f : CC.Base → ℝ,
          Integrable f CC.measure ∧ (∫ p, f p ∂CC.measure) < ε ∧
            ∀ᵐ p ∂CC.measure, ‖P (h m p - h k p)‖ ^ 2 ≤ f p) ∧
        ∀ a : InvariantForm CC.atlas 1,
        (∃ A : CC.Base → ℝ, Integrable A CC.measure ∧
          ∀ᵐ p ∂CC.measure, (∑ i : Fin 4,
            ‖a.coefficient (χ p) (z p) (fun _ => F p i)‖ ^ 2) ≤ A p) →
        (∀ m, Integrable (W a m) CC.measure) →
        Tendsto (fun m => ∫ p, W a m p ∂CC.measure) atTop (𝓝 0) := native_wedge_test_decays_with_its_squared_defect.{u}

end KnotHolonomy.ProofExecution20261113.OriginalNativeWedgeTestDecaysWithItsSquaredDefect
