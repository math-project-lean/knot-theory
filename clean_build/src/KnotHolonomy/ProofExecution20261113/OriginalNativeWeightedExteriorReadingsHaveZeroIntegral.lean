import KnotHolonomy.ProofExecution20261113.OriginalNativePatchReadsItsTrueNormalizedMeasure
import GaugeShift
import TraceRowsDecay036
import ScaledFirst036
import KnotHolonomy.ProofExecution20261113.OriginalNativePatchExteriorIntegralVanishes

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

open Knot036.Box

open KnotHolonomy.ContractRevision20261109 SourcePositiveMetricGram SourceMetricDensityPullback

namespace KnotHolonomy.ProofExecution20261113.OriginalNativeWeightedExteriorReadingsHaveZeroIntegral

universe u

private theorem exterior_continuous (W : Set Plane) (ho : IsOpen W)
    (g : Plane → Plane [⋀^Fin 3]→L[ℝ] ℂ) (hg : ContDiffOn ℝ ∞ g W) :
    ContinuousOn (fun y => (extDeriv g y Knot036.Chart.unit).re) W := by
  let ev := ContinuousAlternatingMap.apply ℝ Plane ℂ Knot036.Chart.unit
  let l := (Complex.reCLM.comp ev).comp
    (ContinuousAlternatingMap.alternatizeUncurryFinCLM (n := 3) ℝ Plane ℂ)
  exact l.continuous.comp_continuousOn (hg.fderiv_of_isOpen ho (m := ∞) (by simp)).continuousOn

private theorem exterior_zero (g : Plane → Plane [⋀^Fin 3]→L[ℝ] ℂ) (z : Plane)
    (hg : g =ᶠ[𝓝 z] fun _ => 0) : (extDeriv g z Knot036.Chart.unit).re = 0 := by
  rw [hg.extDeriv_eq]
  let ev := ContinuousAlternatingMap.apply ℝ Plane ℂ Knot036.Chart.unit
  let l := (Complex.reCLM.comp ev).comp
    (ContinuousAlternatingMap.alternatizeUncurryFinCLM (n := 3) ℝ Plane ℂ)
  change l (fderiv ℝ (fun _ : Plane => (0 : Plane [⋀^Fin 3]→L[ℝ] ℂ)) z) = 0
  simp

private theorem density_cont :
    Continuous (fun G : Plane →L[ℝ] Plane →L[ℝ] ℝ => metricDensity (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis G) := by
  unfold metricDensity
  apply Continuous.sqrt
  apply Continuous.matrix_det
  apply continuous_matrix
  intro i j
  change Continuous (fun G : Plane →L[ℝ] Plane →L[ℝ] ℝ => G _ _)
  exact (continuous_id.clm_apply continuous_const).clm_apply continuous_const

theorem original_native_weighted_exterior_readings_have_zero_integral :
  ∀ (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) [NeZero n]
    (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
    (hAb : EndpointIndexContracts.AbelianBoundary S) (pos : PositiveNormalConvention S)
    (anchor : Circle) (hn : 0 < n) (w : Paired x d n S hn anchor)
    (hR : ReductionEndCondition S.bundle S.normalReduction)
    {reducible : Bool → Prop}
    (hphi : KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions S reducible)
    (mu : Bool → ℝ),
    let CC := clearChannel x d n S hS hAb pos anchor hn w hR hphi mu
    ∀ (i : CC.atlas.Chart) (f : CC.Base → ℝ), SmoothScalar CC.atlas f →
      tsupport f ⊆ CC.atlas.projection i '' CC.atlas.domain i →
      ∀ a : InvariantForm CC.atlas 3,
        let g := fun (j : CC.atlas.Chart) y => f (CC.atlas.projection j y) • a.coefficient j y
        ∀ H : CC.Base → ℝ,
          (∀ j y, y ∈ CC.atlas.domain j →
            metricDensity (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis (CC.metric.tensor j y) * H (CC.atlas.projection j y) =
              (extDeriv (g j) y Knot036.Chart.unit).re) →
          Integrable H CC.measure ∧ (∫ p, H p ∂CC.measure) = 0 := by
  intro x d n _ S hS hAb pos anchor hn w hR reducible hphi mu CC i f hf hs a g H hH
  have hp (j : CC.atlas.Chart) (y : Plane) (hy : y ∈ CC.atlas.domain j) :
      0 < metricDensity (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis (CC.metric.tensor j y) :=
    metricDensity_pos _ _ (CC.metric.symmetric j y hy) (CC.metric.positive j y hy)
  have hc (j : CC.atlas.Chart) : ContinuousOn (H ∘ CC.atlas.projection j) (CC.atlas.domain j) := by
    have hd := exterior_continuous _ (CC.atlas.domain_open j) (g j) ((hf j).smul (a.smooth j))
    have hr := density_cont.comp_continuousOn (CC.metric.smooth j).continuousOn
    refine (hd.div hr (fun y hy => (hp j y hy).ne')).congr ?_
    intro y hy
    exact (eq_div_iff (hp j y hy).ne').mpr ((mul_comm _ _).trans (hH j y hy))
  have hz (p : CC.Base) (h : p ∉ CC.atlas.projection i '' CC.atlas.domain i) : H p = 0 := by
    obtain ⟨j, z, hz, rfl⟩ := CC.atlas.covers p
    have he := notMem_tsupport_iff_eventuallyEq.mp (show CC.atlas.projection j z ∉ tsupport f from
      fun ht => h (hs ht))
    have hπ := (CC.atlas.projection_continuous j).continuousAt ((CC.atlas.domain_open j).mem_nhds hz)
    have hg : g j =ᶠ[𝓝 z] fun _ => 0 := by
      filter_upwards [hπ.eventually he] with y hy
      change f (CC.atlas.projection j y) = 0 at hy
      simp only [g, hy]
      exact zero_smul ℝ (a.coefficient j y)
    exact (mul_eq_zero.mp ((hH j z hz).trans (exterior_zero (g j) z hg))).resolve_left (hp j z hz).ne'
  have hm := OriginalNativePatchReadsItsTrueNormalizedMeasure.original_native_patch_reads_its_true_normalized_measure
    x d n S hS hAb pos anchor hn w hR hphi mu i H hc hz
  have he := OriginalNativePatchExteriorIntegralVanishes.native_patch_exterior_integral_vanishes
    x d n S hS hAb pos anchor hn w hR hphi mu i f hf hs a
  refine ⟨hm.1, hm.2.trans ?_⟩
  have hi : (∫ y in CC.atlas.domain i, metricDensity (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis (CC.metric.tensor i y) *
      H (CC.atlas.projection i y)) = 0 := by
    refine Eq.trans ?_ he.2
    exact setIntegral_congr_fun (CC.atlas.domain_open i).measurableSet (fun y hy => hH i y hy)
  exact (congrArg (fun t : ℝ => (CC.atlas.order i : ℝ)⁻¹ * t) hi).trans (mul_zero _)

private theorem checkedExpected :
  ∀ (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) [NeZero n]
    (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
    (hAb : EndpointIndexContracts.AbelianBoundary S) (pos : PositiveNormalConvention S)
    (anchor : Circle) (hn : 0 < n) (w : Paired x d n S hn anchor)
    (hR : ReductionEndCondition S.bundle S.normalReduction)
    {reducible : Bool → Prop}
    (hphi : KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions S reducible)
    (mu : Bool → ℝ),
    let CC := clearChannel x d n S hS hAb pos anchor hn w hR hphi mu
    ∀ (i : CC.atlas.Chart) (f : CC.Base → ℝ), SmoothScalar CC.atlas f →
      tsupport f ⊆ CC.atlas.projection i '' CC.atlas.domain i →
      ∀ a : InvariantForm CC.atlas 3,
        let g := fun (j : CC.atlas.Chart) y => f (CC.atlas.projection j y) • a.coefficient j y
        ∀ H : CC.Base → ℝ,
          (∀ j y, y ∈ CC.atlas.domain j →
            metricDensity (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis (CC.metric.tensor j y) * H (CC.atlas.projection j y) =
              (extDeriv (g j) y Knot036.Chart.unit).re) →
          Integrable H CC.measure ∧ (∫ p, H p ∂CC.measure) = 0 := original_native_weighted_exterior_readings_have_zero_integral.{u}

end KnotHolonomy.ProofExecution20261113.OriginalNativeWeightedExteriorReadingsHaveZeroIntegral
