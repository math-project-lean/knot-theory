import KnotHolonomy.ProofExecution20261113.OriginalNativeVolumeDensityReadsTheActualFourForm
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

open KnotHolonomy.ContractRevision20261109 SourcePositiveMetricGram SourceMetricDensityPullback

namespace KnotHolonomy.ProofExecution20261113.OriginalNativeInvariantTopReadingsAgreeOnAllLifts

universe u

set_option quotPrecheck false
local notation "bb" => (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
private theorem density4_pull (L : Plane →L[ℝ] Plane) (G H : (Plane →L[ℝ] Plane →L[ℝ] ℝ))
    (h : ∀ v w, H (L v) (L w) = G v w) :
    metricDensity bb G = |L.det| * metricDensity bb H := by
  have he : G = metricLinearPullback L H := by
    ext v w
    exact (h v w).symm
  rw [he,metricDensity_linearPullback]
  have he' : (metricBasisMatrix bb L).det = L.det := by
    have hM : metricBasisMatrix bb L = LinearMap.toMatrix bb bb L.toLinearMap := by
      ext i j
      rw [LinearMap.toMatrix_apply]; rfl
    rw [hM,LinearMap.det_toMatrix]
  rw [he']

private theorem top_transform (B : Plane [⋀^Fin 4]→L[ℝ] ℂ) (T : Plane →L[ℝ] Plane) :
    (B (T ∘ Knot036.Chart.unit)).re = T.det * (B Knot036.Chart.unit).re := by
  let e := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
  let f := (Complex.reCLM.compContinuousAlternatingMap B).toAlternatingMap
  have he : ⇑e = Knot036.Chart.unit := by
    funext i
    simp only [e, OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply]
  rw [← he]
  change f (T.toLinearMap ∘ e) = T.toLinearMap.det * f e
  have h := congrArg (fun a : Plane [⋀^Fin 4]→ₗ[ℝ] ℝ => a (T.toLinearMap ∘ e))
    (f.eq_smul_basis_det e)
  simp only [AlternatingMap.smul_apply, smul_eq_mul, Module.Basis.det_comp,
    Module.Basis.det_self, mul_one] at h
  exact h.trans (mul_comm _ _)

private theorem compare (L : Plane →L[ℝ] Plane)
    (G H : Plane →L[ℝ] Plane →L[ℝ] ℝ)
    (U V : Plane [⋀^Fin 4]→L[ℝ] ℂ) (r s : ℝ)
    (hp : 0 < L.det) (hg : ∀ v w, H (L v) (L w) = G v w)
    (ha : V.compContinuousLinearMap L = U)
    (h₀ : 0 < metricDensity bb G)
    (hr : metricDensity bb G * r = (U Knot036.Chart.unit).re)
    (hs : metricDensity bb H * s = (V Knot036.Chart.unit).re) :
    r = s := by
  have hd := density4_pull L G H hg
  rw [abs_of_pos hp] at hd
  apply mul_left_cancel₀ h₀.ne'
  rw [hr, hd, mul_assoc, hs, ← ha]
  exact top_transform V L

theorem native_invariant_top_readings_agree_on_all_lifts :
  ∀ (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) [NeZero n]
    (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
    (hAb : EndpointIndexContracts.AbelianBoundary S) (pos : PositiveNormalConvention S)
    (anchor : Circle) (hn : 0 < n) (w : Paired x d n S hn anchor)
    (hR : ReductionEndCondition S.bundle S.normalReduction)
    {reducible : Bool → Prop}
    (hphi : KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions S reducible)
    (mu : Bool → ℝ),
    let CC := clearChannel x d n S hS hAb pos anchor hn w hR hphi mu
    let F (i : CC.atlas.Chart) (z : CC.atlas.Model) := fun a : Fin 4 =>
      Geometry.GG37.nativeMetricFrame CC.atlas CC.metric i z (Fin.cast CC.dimension_four.symm a)
    ∀ (b : InvariantForm CC.atlas 4) (i j : CC.atlas.Chart) (y z : CC.atlas.Model),
      y ∈ CC.atlas.domain i → z ∈ CC.atlas.domain j →
      CC.atlas.projection i y = CC.atlas.projection j z →
        (b.coefficient i y (F i y)).re = (b.coefficient j z (F j z)).re := by
  intro x d n _ S hS hAb pos anchor hn w hR reducible hphi mu CC F b i j y z hy hz hp
  let _ : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
    Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
  have hv := OriginalNativeVolumeDensityReadsTheActualFourForm.native_volume_density_reads_the_actual_four_form
    x d n S hS hAb pos anchor hn w hR hphi mu
  obtain ⟨a, hi, hj, ha, hay⟩ := CC.atlasLaws.lift_complete i j y z hy hz hp
  subst i j z
  let L := (CC.atlas.derivative a y).toContinuousLinearMap
  have hpos : 0 < L.det := CC.atlasLaws.arrow_orientation a y ha
  exact compare L (CC.metric.tensor (CC.atlas.sourceChart a) y)
    (CC.metric.tensor (CC.atlas.targetChart a) (CC.atlas.arrow a y))
    (b.coefficient (CC.atlas.sourceChart a) y)
    (b.coefficient (CC.atlas.targetChart a) (CC.atlas.arrow a y)) _ _
    hpos (CC.metric.arrow_covariant a y ha) (b.arrow_invariant a y ha)
    (hv _ _ hy).1 ((hv _ _ hy).2 _) ((hv _ _ hz).2 _)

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
    let F (i : CC.atlas.Chart) (z : CC.atlas.Model) := fun a : Fin 4 =>
      Geometry.GG37.nativeMetricFrame CC.atlas CC.metric i z (Fin.cast CC.dimension_four.symm a)
    ∀ (b : InvariantForm CC.atlas 4) (i j : CC.atlas.Chart) (y z : CC.atlas.Model),
      y ∈ CC.atlas.domain i → z ∈ CC.atlas.domain j →
      CC.atlas.projection i y = CC.atlas.projection j z →
        (b.coefficient i y (F i y)).re = (b.coefficient j z (F j z)).re := native_invariant_top_readings_agree_on_all_lifts.{u}

end KnotHolonomy.ProofExecution20261113.OriginalNativeInvariantTopReadingsAgreeOnAllLifts
