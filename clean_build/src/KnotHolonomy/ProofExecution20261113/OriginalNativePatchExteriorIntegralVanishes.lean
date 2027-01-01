import KnotHolonomy.ProofExecution20261113.OriginalNativePatchLiftsItsCompactSupports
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

open Knot036.Box

namespace KnotHolonomy.ProofExecution20261113.OriginalNativePatchExteriorIntegralVanishes

universe u

private theorem plane_cut (W : Set Plane) (ho : IsOpen W)
    (g : Plane → Plane [⋀^Fin 3]→L[ℝ] ℂ) (hg : ContDiffOn ℝ ∞ g W)
    (K : Set Plane) (hc : IsCompact K) (hs : K ⊆ W)
    (hK : ∀ z ∈ W, g z ≠ 0 → z ∈ K) :
    IntegrableOn (fun z => (extDeriv g z Knot036.Chart.unit).re) W volume ∧
    (∫ z in W, (extDeriv g z Knot036.Chart.unit).re) = 0 := by
  let a := W.indicator g
  have he : EqOn a g W := fun _ hz => indicator_of_mem hz _
  have ha := hg.congr he
  have ht : tsupport a ⊆ K := by
    apply closure_minimal _ hc.isClosed
    intro z hz
    change a z ≠ 0 at hz
    by_cases hw : z ∈ W
    · exact hK z hw (by rwa [← he hw])
    exact (hz (indicator_of_notMem hw _)).elim
  have hk : HasCompactSupport a := hc.of_isClosed_subset (isClosed_tsupport _) ht
  have hglobal : ContDiff ℝ ∞ a := by
    apply contDiff_iff_contDiffAt.mpr
    intro z
    by_cases hz : z ∈ W
    · exact ha.contDiffAt (ho.mem_nhds hz)
    exact (contDiffAt_const (c := (0 : Plane [⋀^Fin 3]→L[ℝ] ℂ))).congr_of_eventuallyEq
      (notMem_tsupport_iff_eventuallyEq.mp (fun h => hz (hs (ht h))))
  let ev := ContinuousAlternatingMap.apply ℝ Plane ℂ Knot036.Chart.unit
  let l := (Complex.reCLM.comp ev).comp
    (ContinuousAlternatingMap.alternatizeUncurryFinCLM (n := 3) ℝ Plane ℂ)
  have hcont : Continuous (l ∘ fderiv ℝ a) :=
    l.continuous.comp (hglobal.fderiv_right (m := ∞) (by simp)).continuous
  have hsupp : tsupport (l ∘ fderiv ℝ a) ⊆ tsupport a :=
    (tsupport_comp_subset (map_zero l) _).trans (tsupport_fderiv_subset ℝ)
  have hi := hcont.integrable_of_hasCompactSupport (μ := volume)
    (hk.of_isClosed_subset (isClosed_tsupport _) hsupp)
  have hd (z : Plane) (hz : z ∈ W) : extDeriv a z = extDeriv g z :=
    (show a =ᶠ[𝓝 z] g from (ho.eventually_mem hz).mono (fun _ h => he h)).extDeriv_eq
  constructor
  · apply hi.integrableOn.congr_fun _ ho.measurableSet
    intro z hz
    change (extDeriv a z Knot036.Chart.unit).re = _
    rw [hd z hz]
  · refine Eq.trans ?_ (Knot036.Chart.three_integral_zero W ho a ha hk (ht.trans hs))
    apply setIntegral_congr_fun ho.measurableSet
    intro z hz
    change (extDeriv g z Knot036.Chart.unit).re = (extDerivWithin a W z Knot036.Chart.unit).re
    rw [← hd z hz, extDeriv, extDerivWithin, fderivWithin_of_isOpen ho hz]

theorem native_patch_exterior_integral_vanishes :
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
        let g := fun y => f (CC.atlas.projection i y) • a.coefficient i y
        let h := fun y => (extDeriv g y Knot036.Chart.unit).re
        IntegrableOn h (CC.atlas.domain i) volume ∧ (∫ y in CC.atlas.domain i, h y) = 0 := by
  intro x d n _ S hS hAb pos anchor hn w hR reducible hphi mu CC i f hf hs a g h
  let _ : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
    Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
  let _ : T2Space (ActualTwoCapAttachment x d S.completion) :=
    actualTwoCapAttachment_t2Space x d S.completion
  let _ : CompactSpace CC.Base :=
    actualTwoCapAttachment_compactSpace x d S.completion
  have hc := OriginalNativePatchLiftsItsCompactSupports.native_patch_lifts_its_compact_supports
    CC.Base CC.atlas CC.atlasLaws i (tsupport f) (isClosed_tsupport f).isCompact hs
  refine plane_cut _ (CC.atlas.domain_open i) g ((hf i).smul (a.smooth i)) _ hc inter_subset_left ?_
  intro z hz hnz
  refine ⟨hz, subset_tsupport f ?_⟩
  change f (CC.atlas.projection i z) ≠ 0
  intro hzero
  apply hnz
  simp only [g, hzero]
  exact zero_smul ℝ (a.coefficient i z)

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
        let g := fun y => f (CC.atlas.projection i y) • a.coefficient i y
        let h := fun y => (extDeriv g y Knot036.Chart.unit).re
        IntegrableOn h (CC.atlas.domain i) volume ∧ (∫ y in CC.atlas.domain i, h y) = 0 := native_patch_exterior_integral_vanishes.{u}

end KnotHolonomy.ProofExecution20261113.OriginalNativePatchExteriorIntegralVanishes
