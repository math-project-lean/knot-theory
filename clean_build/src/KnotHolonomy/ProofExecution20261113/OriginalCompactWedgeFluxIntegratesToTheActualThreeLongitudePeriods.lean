import KnotHolonomy.ProofExecution20261113.OriginalLongitudeAverageIsExactlyTheActualOrientedPeriod
import KnotHolonomy.ProofExecution20261113.OriginalThreeCollarFormsReadTheSignedRadialFluxPointwise
import KnotHolonomy.ProofExecution20261113.OriginalSignedRadialFluxIntegratesAgainstTheTruePatchedConeMeasure

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Set Function Filter MeasureTheory Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane

open KnotHolonomy.Dots.Development
open SphereIntegration SingularAnalysis SingularAnalysis.FixedCone GaugeGeometry ReferenceConnection
open ManifoldConnections SU2HilbertTrace SU2OneForm BoundaryTransport
open scoped _root_.Topology ContDiff Manifold InnerProductSpace Matrix Matrix.Norms.Elementwise
attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 12500000
set_option maxRecDepth 9000
open KnotHolonomy.Family.KnotTubeMap KnotHolonomy.Family.KnotNormalTwoFrame
open KnotHolonomy.Unknotting.DiagramEquivalence.DiagramReparametrization
open NormalCone
open KnotHolonomy.Family.KnotBoundaryTorus
open KnotHolonomy.Dots.Development.HolonomyPerturbation
open KnotHolonomy.ProofExecution20261021.SourceOriginalCollarGaugeNormalization
open SmoothTorusDescent
local instance : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
open DiagonalCutoff KnotHolonomy.Family.KnotTubularNeighborhood
open KnotHolonomy.ProofExecution20261113
open OriginalLongitudeAverageIsExactlyTheActualOrientedPeriod
open OriginalThreeCollarFormsReadTheSignedRadialFluxPointwise
open OriginalSignedRadialFluxIntegratesAgainstTheTruePatchedConeMeasure
set_option maxHeartbeats 24500000
set_option maxRecDepth 14100

namespace KnotHolonomy.ProofExecution20261113.OriginalCompactWedgeFluxIntegratesToTheActualThreeLongitudePeriods

theorem the_actual_smooth_native_cutoff_flux_integrates_to_the_signed_cross_terms_of_the_original_three_periods :
  ∀ (K : Representative) (ν : ℝ), 0 < ν →
    ∀ (A B C : TangentMatrixForm (𝓡 3) (M := Complement K))
      (f g h : ℝ) (α β γ : CircleForm)
      (R : ℝ), R ≤ innerRadius K → BetaSmooth α → BetaSmooth β → BetaSmooth γ →
      NativeCollarNormalForm K A f α R →
      NativeCollarNormalForm K B g β R → NativeCollarNormalForm K C h γ R →
      ∀ a b : ConeSmoothOneForm K HilbertSU2,
      (∀ p v, SU2HilbertTrace.toMatrix (a p v) = A p v - B p v) →
      (∀ p v, SU2HilbertTrace.toMatrix (b p v) = C p v - B p v) →
      ∀ (L : ℝ), 0 < L → Real.exp (-L) < R →
    let z : ℝ → Circle := fun t => Circle.exp (2 * Real.pi * t)
    let P := fun (a : CircleForm) => ∫ t in (0 : ℝ)..1,
      a (z t) (realCurveTangent (𝓡 1) z t)
    let μ := patchedConeMeasure K ν
    let flux := fun p : Complement K =>
      nativeConeOneFormInner K ν 1 p
        (patchedConeHodgeTwo K ν 1 p
          (scalarColoredWedge K p (mvfderiv (𝓡 3) (nativeCutoff K L) p) (a p))) (b p)
    Integrable flux μ ∧ (∫ p, flux p ∂μ) =
      2 * Real.pi * ((g - f) * (P γ - P β) - (P α - P β) * (g - h)) := by
  classical
  intro K ν hν A B C f g h α β γ R hinner hα hβ hγ hA hB hC a b ha hb L hL hR z P μ flux
  let c := fun (δ : CircleForm) (s : Circle) => δ s (angularDirection s)
  let σ := fun s : TubeAngle => AddCircle.homeomorphCircle' s
  let T := fun s => (g - f) * (c γ s - c β s) - (c α s - c β s) * (g - h)
  obtain ⟨hcα, _, hpα⟩ :=
    the_actual_haar_average_times_the_positive_angular_length_is_the_original_longitude_period α hα
  obtain ⟨hcβ, _, hpβ⟩ :=
    the_actual_haar_average_times_the_positive_angular_length_is_the_original_longitude_period β hβ
  obtain ⟨hcγ, _, hpγ⟩ :=
    the_actual_haar_average_times_the_positive_angular_length_is_the_original_longitude_period γ hγ
  have hT : Continuous T :=
    (continuous_const.mul (hcγ.sub hcβ)).sub ((hcα.sub hcβ).mul continuous_const)
  have hRt : R ≤ tubeRadius K :=
    hinner.trans ((innerRadius_lt_outerRadius K).trans (outerRadius_lt_tubeRadius K)).le
  have hsupp (p : Complement K) (hp : p ∉ complementTubeBall K R) : flux p = 0 := by
    have hz := nativeCutoff_mvfderiv_zero_outside K hL
      ((hR.trans_le hinner).trans (innerRadius_lt_outerRadius K)).le hRt hR hp
    simp [flux, hz, nativeConeOneFormInner, patchedConeHodgeTwo_apply, scalarColoredWedge_apply]
  have hread (x : nativeTubeSourceOpen K) (hx : ‖x.1.2‖ < R) :
      flux (nativeTubeParam K x) =
        cutoffSlope L ‖x.1.2‖ * (ν / ‖x.1.2‖) * (T x.1.1 / tubeLongitudinalSpeed K x.1.1) :=
    the_actual_three_native_collar_forms_give_the_complete_signed_tube_flux_with_the_original_slope_and_speed
      K ν hν A B C f g h α β γ R hA hB hC a b ha hb L hL x hx (hx.le.trans hinner)
  have hmeas : Measurable flux := by
    let U := complementTubeBall K R
    let D := fun p : Complement K =>
      cutoffSlope L ‖(tubeInverse K p).2‖ * (ν / ‖(tubeInverse K p).2‖) *
        (T (tubeInverse K p).1 / tubeLongitudinalSpeed K (tubeInverse K p).1)
    have he : flux = U.piecewise D (fun _ => 0) := by
      funext p
      by_cases hp : p ∈ U
      · simp only [Set.piecewise, ite_eq_left hp]
        obtain ⟨ht, hx⟩ := (mem_complementTubeBall_iff K hRt p).mp hp
        have hv := hread (nativeTubeSourceOfPoint K p ht) hx
        rw [nativeTubeParam_sourceOfPoint] at hv
        exact hv
      · simp only [Set.piecewise, ite_eq_right hp]
        exact hsupp p hp
    have hd : ContinuousOn D U := by
      intro p hp
      have ht := (mem_complementTubeBall_iff K hRt p).mp hp |>.1
      have hn : 0 < ‖(tubeInverse K p).2‖ := norm_pos_iff.mpr (tubeInverse_normal_ne_zero K ht)
      have hi := (tubeInverse_contMDiffAt K ht).continuousAt
      have hs : ContinuousAt (cutoffSlope L) ‖(tubeInverse K p).2‖ :=
        (cutoffSlope_continuousOn_positive hL).continuousAt (isOpen_Ioi.mem_nhds hn)
      have hr := hi.snd.norm
      have hl := hi.fst
      exact (((hs.comp (f := fun q => ‖(tubeInverse K q).2‖) hr).mul (continuousAt_const.div hr hn.ne')).mul
        ((hT.continuousAt.comp (f := fun q => (tubeInverse K q).1) hl).div
          ((tubeLongitudinalSpeed_continuous K).continuousAt.comp (f := fun q => (tubeInverse K q).1) hl)
          (tubeLongitudinalSpeed_pos K _).ne')).continuousWithinAt
    rw [he]
    exact hd.measurable_piecewise continuousOn_const (complementTubeBall_isOpen K hRt).measurableSet
  obtain ⟨hi, he⟩ :=
    the_whole_native_polar_flux_integrates_to_the_signed_longitudinal_average_with_both_haar_factors
      K ν L R hν hL hR hinner T flux hT hmeas hsupp hread
  refine ⟨hi, he.trans ?_⟩
  let H := AddCircle.haarAddCircle (T := 2 * Real.pi)
  let Y := fun (δ : CircleForm) (s : TubeAngle) => c δ (σ s)
  have integr (δ : CircleForm) (hc : Continuous (c δ)) : Integrable (Y δ) H := by
    have hcont : Continuous (Y δ) := hc.comp AddCircle.homeomorphCircle'.continuous
    exact integrableOn_univ.mp (hcont.continuousOn.integrableOn_compact isCompact_univ)
  have ia := integr α hcα
  have ib := integr β hcβ
  have ig := integr γ hcγ
  change (2 * Real.pi)^2 * (∫ s, (g - f) * (Y γ s - Y β s) -
    (Y α s - Y β s) * (g - h) ∂H) = _
  have igb : Integrable (fun s => Y γ s - Y β s) H := ig.sub ib
  have iab : Integrable (fun s => Y α s - Y β s) H := ia.sub ib
  rw [integral_sub (igb.const_mul (g - f)) (iab.mul_const (g - h)),
    integral_const_mul, integral_mul_const, integral_sub ig ib, integral_sub ia ib]
  have eα : (2 * Real.pi) * (∫ s, Y α s ∂H) = P α := hpα
  have eβ : (2 * Real.pi) * (∫ s, Y β s ∂H) = P β := hpβ
  have eγ : (2 * Real.pi) * (∫ s, Y γ s ∂H) = P γ := hpγ
  rw [← eγ, ← eβ, ← eα]
  ring

end KnotHolonomy.ProofExecution20261113.OriginalCompactWedgeFluxIntegratesToTheActualThreeLongitudePeriods
