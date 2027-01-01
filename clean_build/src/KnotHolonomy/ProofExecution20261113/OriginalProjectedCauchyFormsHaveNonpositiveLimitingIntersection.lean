import K036IncomingHom
import K036OutgoingHom
import KnotHolonomy.ProofExecution20261113.OriginalSixColourReadingsAreControlledByTargetEnergy
import SilentPhysicalNatural036
import ChartOrtho036
import KnotHolonomy.ProofExecution20261113.OriginalNativePureTargetReadsThePositiveProjectionOfEverySmoothForm
import KnotHolonomy.ProofExecution20261113.OriginalNativeCompactChannelStokesForActualMeasure
import SurfaceRegion036
import CokerTesting036
import OriginalCycles036
import SurfacePoint036
import SilentSourceParallel036
import FlatActualModelRow036
import KnotHolonomy.ProofExecution20261113.OriginalNativeMixedPairingIsTheExteriorDefect
import KnotHolonomy.ProofExecution20261113.OriginalSmoothNeutralProjectionAdmitsAnIsotropicApproximation

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async true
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

namespace KnotHolonomy.ProofExecution20261113.OriginalProjectedCauchyFormsHaveNonpositiveLimitingIntersection

universe u

private theorem point_bound {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (J : V ≃ₗᵢ[ℝ] V) (hJ : Involutive J) (x z : V) :
    inner ℝ x (J x) ≤ 2 * inner ℝ x (J z) - inner ℝ z (J z) +
      ‖(2⁻¹ : ℝ) • ((x - z) + J (x - z))‖ ^ 2 := by
  have aux (v : V) : inner ℝ v (J v) ≤ ‖(2⁻¹ : ℝ) • (v + J v)‖ ^ 2 := by
    rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2⁻¹), mul_pow,
      norm_add_sq_real]
    have hp := sq_nonneg ‖v - J v‖
    rw [norm_sub_sq_real] at hp
    linarith only [hp]
  have hs : inner ℝ z (J x) = inner ℝ x (J z) := by
    rw [← J.inner_map_map z (J x), hJ x, real_inner_comm]
  have h := aux (x - z)
  conv at h =>
    lhs
    rw [map_sub, inner_sub_left, inner_sub_right, inner_sub_right, hs]
  linarith only [h]

private theorem two_errors :
  ∀ {Y : Type u} [MeasurableSpace Y] (μ : Measure Y),
    let V := EuclideanSpace ℝ (Fin 6)
    let e := Function.Involutive.toPerm complementaryPair (by intro i; fin_cases i <;> rfl)
    let J : V ≃ₗᵢ[ℝ] V := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ e
    let j := J.toContinuousLinearEquiv.toContinuousLinearMap
    let P := (2⁻¹ : ℝ) • (ContinuousLinearMap.id ℝ V + j)
    let Q := fun (a b : Y → V) (y : Y) => inner ℝ (a y) (J (b y))
    ∀ (h d t : Y → V) (f g : Y → ℝ),
      Integrable (Q h h) μ → Integrable (Q h d) μ → Integrable (Q d d) μ →
      Integrable f μ → Integrable g μ →
      (∀ᵐ y ∂μ, ‖P (h y - t y)‖ ^ 2 ≤ f y ∧ ‖P (t y - d y)‖ ^ 2 ≤ g y) →
      (∫ y, Q h h y ∂μ) ≤ 2 * (∫ y, Q h d y ∂μ) - (∫ y, Q d d y ∂μ) +
        2 * (∫ y, f y ∂μ) + 2 * (∫ y, g y ∂μ) := by
  intro Y _ μ V e J j P Q h d t f g hh hd dd hf hg herr

  have hJ : Involutive J := by
    intro v
    ext k
    fin_cases k <;> rfl
  have hpoint (x z w : V) (a b : ℝ) (ha : ‖P (x - w)‖ ^ 2 ≤ a)
      (hb : ‖P (w - z)‖ ^ 2 ≤ b) :
      inner ℝ x (J x) ≤ 2 * inner ℝ x (J z) - inner ℝ z (J z) + 2 * a + 2 * b := by
    have hq : inner ℝ x (J x) ≤ 2 * inner ℝ x (J z) - inner ℝ z (J z) +
        ‖P (x - z)‖ ^ 2 := point_bound J hJ x z
    have ht := norm_add_le (P (x - w)) (P (w - z))
    rw [← map_add, sub_add_sub_cancel] at ht
    have ht2 := pow_le_pow_left₀ (norm_nonneg _) ht 2
    linarith only [hq, ht2, ha, hb, sq_nonneg (‖P (x - w)‖ - ‖P (w - z)‖)]
  have hi : Integrable (fun y => 2 * Q h d y - Q d d y) μ :=
    (hd.const_mul (2 : ℝ)).sub dd
  have hj : Integrable (fun y => 2 * Q h d y - Q d d y + 2 * f y) μ :=
    hi.add (hf.const_mul (2 : ℝ))
  calc
    (∫ y, Q h h y ∂μ) ≤
        ∫ y, 2 * Q h d y - Q d d y + 2 * f y + 2 * g y ∂μ := by
      apply integral_mono_ae hh (hj.add (hg.const_mul (2 : ℝ)))
      filter_upwards [herr] with y hy
      exact hpoint (h y) (d y) (t y) (f y) (g y) hy.1 hy.2
    _ = _ := by
      rw [integral_add hj (hg.const_mul (2 : ℝ)), integral_add hi (hf.const_mul (2 : ℝ)),
        integral_sub (hd.const_mul (2 : ℝ)) dd, integral_const_mul, integral_const_mul,
        integral_const_mul]

theorem projected_cauchy_forms_have_nonpositive_limiting_intersection :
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
      let Q := fun (a b : CC.Base → V) p => inner ℝ (a p) (J (b p))
      ∀ β : ℕ → InvariantForm CC.atlas 2,
      let h := fun n => R (β n)
      let W := fun (a : InvariantForm CC.atlas 1) (n : ℕ) p =>
        (SC03.complexWedge₁ 3 (a.coefficient (χ p) (z p))
          ((derivForm (β n)).coefficient (χ p) (z p)) (F p)).re
      ∀ I : ℝ, (∀ n, Integrable (Q (h n) (h n)) CC.measure) →
        Tendsto (fun n => ∫ p, Q (h n) (h n) p ∂CC.measure) atTop (𝓝 I) →
        (∀ ε : ℝ, 0 < ε → ∃ n : ℕ, ∀ᶠ m in atTop, ∃ e : CC.Base → ℝ,
          Integrable e CC.measure ∧ (∫ p, e p ∂CC.measure) < ε ∧
            ∀ᵐ p ∂CC.measure, ‖P (h m p - h n p)‖ ^ 2 ≤ e p) →
        (∀ a : InvariantForm CC.atlas 1, (∀ m, Integrable (W a m) CC.measure) ∧
          Tendsto (fun m => ∫ p, W a m p ∂CC.measure) atTop (𝓝 0)) →
        I ≤ 0 := by
  intro x d n _ S hS hAb pos anchor hn w hR reducible hphi mu h3 CC V e J j P valid
    χ z hz c hc read d₀ F R Q β h W I hh hI hC hW
  by_contra! hpos
  have hε : 0 < I / 8 := by positivity
  obtain ⟨k, hk⟩ := hC _ hε
  obtain ⟨s, hs, hs0, g, hg, hgl, hge⟩ := OriginalSmoothNeutralProjectionAdmitsAnIsotropicApproximation.smooth_neutral_projection_admits_an_isotropic_approximation
    x d n S hS hAb pos anchor hn w hR hphi mu h3 χ z hz c hc (β k) _ hε
  obtain ⟨a, _, ha⟩ := OriginalNativeMixedPairingIsTheExteriorDefect.native_mixed_pairing_is_the_exterior_defect
    x d n S hS hAb pos anchor hn w hR hphi mu χ z hz c s
  obtain ⟨hw, hw0⟩ := hW a
  have hlim : Tendsto (fun m => Real.sqrt 2 * ∫ p, W a m p ∂CC.measure) atTop (𝓝 0) := by
    simpa using hw0.const_mul (Real.sqrt 2)
  obtain ⟨m, ⟨f, hf, hfl, hfe⟩, hml, hmu⟩ :=
    (hk.and ((hI.eventually (Ioi_mem_nhds (show 7 * (I / 8) < I by linarith))).and
      (hlim.eventually (Iio_mem_nhds hε)))).exists
  obtain ⟨hd, hd0⟩ := (ha (β m)).2.2 (hw m)
  have hb := two_errors CC.measure (h m) (d₀ s) (h k) f g (hh m) hd hs hf hg (hfe.and hge)
  have hmix : (∫ p, Q (h m) (d₀ s) p ∂CC.measure) < I / 8 := hd0.trans_lt hmu
  change 7 * (I / 8) < (∫ p, Q (h m) (h m) p ∂CC.measure) at hml
  change (∫ p, Q (h m) (h m) p ∂CC.measure) ≤
    2 * (∫ p, Q (h m) (d₀ s) p ∂CC.measure) - (∫ p, Q (d₀ s) (d₀ s) p ∂CC.measure) +
      2 * (∫ p, f p ∂CC.measure) + 2 * (∫ p, g p ∂CC.measure) at hb
  linarith only [hb, hmix, hfl, hgl, hs0, hml, hpos]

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
      let Q := fun (a b : CC.Base → V) p => inner ℝ (a p) (J (b p))
      ∀ β : ℕ → InvariantForm CC.atlas 2,
      let h := fun n => R (β n)
      let W := fun (a : InvariantForm CC.atlas 1) (n : ℕ) p =>
        (SC03.complexWedge₁ 3 (a.coefficient (χ p) (z p))
          ((derivForm (β n)).coefficient (χ p) (z p)) (F p)).re
      ∀ I : ℝ, (∀ n, Integrable (Q (h n) (h n)) CC.measure) →
        Tendsto (fun n => ∫ p, Q (h n) (h n) p ∂CC.measure) atTop (𝓝 I) →
        (∀ ε : ℝ, 0 < ε → ∃ n : ℕ, ∀ᶠ m in atTop, ∃ e : CC.Base → ℝ,
          Integrable e CC.measure ∧ (∫ p, e p ∂CC.measure) < ε ∧
            ∀ᵐ p ∂CC.measure, ‖P (h m p - h n p)‖ ^ 2 ≤ e p) →
        (∀ a : InvariantForm CC.atlas 1, (∀ m, Integrable (W a m) CC.measure) ∧
          Tendsto (fun m => ∫ p, W a m p ∂CC.measure) atTop (𝓝 0)) →
        I ≤ 0 := projected_cauchy_forms_have_nonpositive_limiting_intersection.{u}

end KnotHolonomy.ProofExecution20261113.OriginalProjectedCauchyFormsHaveNonpositiveLimitingIntersection
