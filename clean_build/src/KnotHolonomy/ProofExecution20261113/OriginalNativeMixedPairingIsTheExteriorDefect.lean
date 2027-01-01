import K036IncomingHom
import K036OutgoingHom
import SilentPhysicalNatural036
import ChartOrtho036
import KnotHolonomy.ProofExecution20261113.OriginalNativeCompactChannelStokesForActualMeasure
import SurfaceRegion036
import CokerTesting036
import OriginalCycles036
import SurfacePoint036
import SilentSourceParallel036
import FlatActualModelRow036
import KnotHolonomy.ProofExecution20261113.OriginalNativeMixedExteriorProductHasActualDifferential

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

namespace KnotHolonomy.ProofExecution20261113.OriginalNativeMixedPairingIsTheExteriorDefect

universe u

private theorem integrate_defect {Y : Type} [MeasurableSpace Y] (μ : Measure Y) (q W g : Y → ℝ)
    (eq : ∀ p, Real.sqrt 2 * g p = q p - Real.sqrt 2 * W p)
    (hg : Integrable g μ ∧ (∫ p, g p ∂μ) = 0) :
    Integrable (fun p => q p - Real.sqrt 2 * W p) μ ∧
    (∫ p, q p - Real.sqrt 2 * W p ∂μ) = 0 ∧
    (Integrable W μ → Integrable q μ ∧
      (∫ p, q p ∂μ) = Real.sqrt 2 * ∫ p, W p ∂μ) := by
  rw [← funext eq]
  refine ⟨hg.1.const_mul _, ?_, ?_⟩
  · rw [integral_const_mul, hg.2, mul_zero]
  intro hw
  have he : q = fun p => Real.sqrt 2 * g p + Real.sqrt 2 * W p := by
    funext p
    rw [eq, sub_add_cancel]
  rw [he]
  have h₁ := hg.1.const_mul (Real.sqrt 2)
  have h₂ := hw.const_mul (Real.sqrt 2)
  refine ⟨h₁.add h₂, ?_⟩
  rw [integral_add h₁ h₂, integral_const_mul, integral_const_mul, hg.2, mul_zero, zero_add]

theorem native_mixed_pairing_is_the_exterior_defect :
  ∀ (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) [NeZero n]
    (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
    (hAb : EndpointIndexContracts.AbelianBoundary S) (pos : PositiveNormalConvention S)
    (anchor : Circle) (hn : 0 < n) (w : Paired x d n S hn anchor)
    (hR : ReductionEndCondition S.bundle S.normalReduction)
    {reducible : Bool → Prop}
    (hphi : KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions S reducible)
    (mu : Bool → ℝ),
    let CC := clearChannel x d n S hS hAb pos anchor hn w hR hphi mu
    let V := EuclideanSpace ℝ (Fin 6)
    let e := Function.Involutive.toPerm complementaryPair (by intro i; fin_cases i <;> rfl)
    let J : V ≃ₗᵢ[ℝ] V := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ e
    let valid := fun (χ : CC.Base → CC.atlas.Chart) (z : CC.Base → CC.atlas.Model) =>
      ∀ y, z y ∈ CC.atlas.domain (χ y) ∧ CC.atlas.projection (χ y) (z y) = y
    ∀ χ z, valid χ z →
      ∀ c : EuclideanSpace ℝ (Fin 3),
      let read := fun (y : CC.Base) (a : NativeAlternating CC.atlas.dimension 2 (CC.colour (χ y))) =>
        let F := fun b : Fin 4 => Geometry.GG37.nativeMetricFrame CC.atlas CC.metric (χ y) (z y)
          (Fin.cast CC.dimension_four.symm b)
        let L := fun b : CC.colour (χ y) =>
          inner ℝ c (Geometry.GG37.nativeColour CC.atlas CC.colour CC.adjoint (χ y) b)
        (WithLp.toLp 2 (fun k => L (a ![F (pairFirst k), F (pairSecond k)])) : V)
      let d₀ := fun (s : CC.SourceCore) (y : CC.Base) =>
        Real.sqrt 2 • read y (realAlternationLinear CC.atlas.dimension 2 (CC.colour (χ y))
          (orderedCovariantTensor CC.connection (χ y) (s.val (χ y)) (z y)))
      let F := fun (p : CC.Base) (i : Fin 4) =>
        Geometry.GG37.nativeMetricFrame CC.atlas CC.metric (χ p) (z p) (Fin.cast CC.dimension_four.symm i)
      let R := fun (β : InvariantForm CC.atlas 2) (p : CC.Base) =>
        (WithLp.toLp 2 (fun k => (β.coefficient (χ p) (z p)
          ![F p (pairFirst k), F p (pairSecond k)]).re) : V)
      ∀ s : CC.SourceCore, ∃ a : InvariantForm CC.atlas 1,
        (∀ (i : CC.atlas.Chart) (y : CC.atlas.Model) (v : Fin 1 → CC.atlas.Model),
          a.coefficient i y v =
            (↑(inner ℝ c (Geometry.GG37.nativeColour CC.atlas CC.colour CC.adjoint i
              (s.val i y v))) : ℂ)) ∧
        ∀ β : InvariantForm CC.atlas 2,
          let q := fun p => inner ℝ (R β p) (J (d₀ s p))
          let W := fun p => (SC03.complexWedge₁ 3 (a.coefficient (χ p) (z p))
            ((derivForm β).coefficient (χ p) (z p)) (F p)).re
          Integrable (fun p => q p - Real.sqrt 2 * W p) CC.measure ∧
          (∫ p, q p - Real.sqrt 2 * W p ∂CC.measure) = 0 ∧
          (Integrable W CC.measure → Integrable q CC.measure ∧
            (∫ p, q p ∂CC.measure) = Real.sqrt 2 * ∫ p, W p ∂CC.measure) := by
  intro x d n _ S hS hAb pos anchor hn w hR reducible hphi mu CC V e J valid χ z hz c read d₀ F R s
  obtain ⟨a, ha, hd⟩ := OriginalNativeMixedExteriorProductHasActualDifferential.native_mixed_exterior_product_has_actual_differential
    x d n S hS hAb pos anchor hn w hR hphi mu χ z hz c s
  refine ⟨a, ha, ?_⟩
  intro β q W
  obtain ⟨t, ht⟩ := hd β
  refine integrate_defect CC.measure q W
    (fun p => ((derivForm t).coefficient (χ p) (z p) (F p)).re) ht ?_
  exact OriginalNativeCompactChannelStokesForActualMeasure.native_compact_channel_stokes_for_actual_measure
    x d n S hS hAb pos anchor hn w hR hphi mu χ z hz t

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
    let V := EuclideanSpace ℝ (Fin 6)
    let e := Function.Involutive.toPerm complementaryPair (by intro i; fin_cases i <;> rfl)
    let J : V ≃ₗᵢ[ℝ] V := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ e
    let valid := fun (χ : CC.Base → CC.atlas.Chart) (z : CC.Base → CC.atlas.Model) =>
      ∀ y, z y ∈ CC.atlas.domain (χ y) ∧ CC.atlas.projection (χ y) (z y) = y
    ∀ χ z, valid χ z →
      ∀ c : EuclideanSpace ℝ (Fin 3),
      let read := fun (y : CC.Base) (a : NativeAlternating CC.atlas.dimension 2 (CC.colour (χ y))) =>
        let F := fun b : Fin 4 => Geometry.GG37.nativeMetricFrame CC.atlas CC.metric (χ y) (z y)
          (Fin.cast CC.dimension_four.symm b)
        let L := fun b : CC.colour (χ y) =>
          inner ℝ c (Geometry.GG37.nativeColour CC.atlas CC.colour CC.adjoint (χ y) b)
        (WithLp.toLp 2 (fun k => L (a ![F (pairFirst k), F (pairSecond k)])) : V)
      let d₀ := fun (s : CC.SourceCore) (y : CC.Base) =>
        Real.sqrt 2 • read y (realAlternationLinear CC.atlas.dimension 2 (CC.colour (χ y))
          (orderedCovariantTensor CC.connection (χ y) (s.val (χ y)) (z y)))
      let F := fun (p : CC.Base) (i : Fin 4) =>
        Geometry.GG37.nativeMetricFrame CC.atlas CC.metric (χ p) (z p) (Fin.cast CC.dimension_four.symm i)
      let R := fun (β : InvariantForm CC.atlas 2) (p : CC.Base) =>
        (WithLp.toLp 2 (fun k => (β.coefficient (χ p) (z p)
          ![F p (pairFirst k), F p (pairSecond k)]).re) : V)
      ∀ s : CC.SourceCore, ∃ a : InvariantForm CC.atlas 1,
        (∀ (i : CC.atlas.Chart) (y : CC.atlas.Model) (v : Fin 1 → CC.atlas.Model),
          a.coefficient i y v =
            (↑(inner ℝ c (Geometry.GG37.nativeColour CC.atlas CC.colour CC.adjoint i
              (s.val i y v))) : ℂ)) ∧
        ∀ β : InvariantForm CC.atlas 2,
          let q := fun p => inner ℝ (R β p) (J (d₀ s p))
          let W := fun p => (SC03.complexWedge₁ 3 (a.coefficient (χ p) (z p))
            ((derivForm β).coefficient (χ p) (z p)) (F p)).re
          Integrable (fun p => q p - Real.sqrt 2 * W p) CC.measure ∧
          (∫ p, q p - Real.sqrt 2 * W p ∂CC.measure) = 0 ∧
          (Integrable W CC.measure → Integrable q CC.measure ∧
            (∫ p, q p ∂CC.measure) = Real.sqrt 2 * ∫ p, W p ∂CC.measure) := native_mixed_pairing_is_the_exterior_defect.{u}

end KnotHolonomy.ProofExecution20261113.OriginalNativeMixedPairingIsTheExteriorDefect
