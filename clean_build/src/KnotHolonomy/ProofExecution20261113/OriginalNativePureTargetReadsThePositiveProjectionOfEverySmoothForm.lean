import KnotHolonomy.ProofExecution20261113.OriginalNativeStarAndProjectedSixReadings
import FlatSourceDeckObservation036
import NeutralOp036
import RecoverSource036
import PhysicalMixed
import CapClosedOutside
import IncomingCapGap
import EraseActual
import RecoverTarget036
import KnotHolonomy.ProofExecution20261113.OriginalSmoothNativeTwoFormSuppliesAPureNeutralTarget
import SheetOrbit036
import FoldSheet036
import ClearSheet036
import TwoCurlRows036
import RowsIntegrable036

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

namespace KnotHolonomy.ProofExecution20261113.OriginalNativePureTargetReadsThePositiveProjectionOfEverySmoothForm

universe u

private theorem read_form (D : OriginalNativeAnalyticChannel.{0,u})
    (hstar : ∀ (i : D.atlas.Chart) (z : D.atlas.Model), z ∈ D.atlas.domain i →
      let F := fun a : Fin 4 => Geometry.GG37.nativeMetricFrame D.atlas D.metric i z
        (Fin.cast D.dimension_four.symm a)
      ∀ (u : NativeAlternating D.atlas.dimension 2 (D.colour i)) (k : Fin 6),
        D.hodge.star i z u ![F (pairFirst k), F (pairSecond k)] =
          u ![F (pairFirst (complementaryPair k)), F (pairSecond (complementaryPair k))])
    (hform : ∀ (a : InvariantForm D.atlas 2) (c : EuclideanSpace ℝ (Fin 3)),
      ∃ t : D.TargetCore, t.1 = 0 ∧
        ∀ (i : D.atlas.Chart) (z : D.atlas.Model), z ∈ D.atlas.domain i →
          ∃ b : NativeAlternating D.atlas.dimension 2 (D.colour i),
            (∀ v, Geometry.GG37.nativeColour D.atlas D.colour D.adjoint i (b v) =
              (a.coefficient i z v).re • c) ∧
            t.2.val.val i z = (2⁻¹ : ℝ) • (b + D.hodge.star i z b)) :
    let V := EuclideanSpace ℝ (Fin 6)
    let e := Function.Involutive.toPerm complementaryPair (by intro i; fin_cases i <;> rfl)
    let J : V ≃ₗᵢ[ℝ] V := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ e
    let j := J.toContinuousLinearEquiv.toContinuousLinearMap
    let P := (2⁻¹ : ℝ) • (ContinuousLinearMap.id ℝ V + j)
    let valid := fun (χ : D.Base → D.atlas.Chart) (z : D.Base → D.atlas.Model) =>
      ∀ y, z y ∈ D.atlas.domain (χ y) ∧ D.atlas.projection (χ y) (z y) = y
    ∀ χ z, valid χ z →
      ∀ c : EuclideanSpace ℝ (Fin 3), ‖c‖ = 1 →
      let read := fun (y : D.Base) (a : NativeAlternating D.atlas.dimension 2 (D.colour (χ y))) =>
        let F := fun b : Fin 4 => Geometry.GG37.nativeMetricFrame D.atlas D.metric (χ y) (z y)
          (Fin.cast D.dimension_four.symm b)
        let L := fun b : D.colour (χ y) =>
          inner ℝ c (Geometry.GG37.nativeColour D.atlas D.colour D.adjoint (χ y) b)
        (WithLp.toLp 2 (fun k => L (a ![F (pairFirst k), F (pairSecond k)])) : V)
      let T := fun (t : D.TargetCore) (y : D.Base) => read y (t.2.val.val (χ y) (z y))
      ∀ a : InvariantForm D.atlas 2, ∃ t : D.TargetCore, t.1 = 0 ∧
        ∀ p : D.Base,
          let F := fun b : Fin 4 => Geometry.GG37.nativeMetricFrame D.atlas D.metric (χ p) (z p)
            (Fin.cast D.dimension_four.symm b)
          T t p = P (WithLp.toLp 2 (fun k =>
            (a.coefficient (χ p) (z p) ![F (pairFirst k), F (pairSecond k)]).re) : V) := by
  intro V e J j P valid χ z hz c hc read T a
  obtain ⟨t, ht, hb⟩ := hform a c
  refine ⟨t, ht, ?_⟩
  intro p F
  obtain ⟨b, hcol, hval⟩ := hb (χ p) (z p) (hz p).1
  let s := fun k => ![F (pairFirst k), F (pairSecond k)]
  let C := Geometry.GG37.nativeColour D.atlas D.colour D.adjoint (χ p)
  have hs (k : Fin 6) : D.hodge.star (χ p) (z p) b (s k) = b (s (complementaryPair k)) :=
    hstar (χ p) (z p) (hz p).1 b k
  have hcc : inner ℝ c c = 1 := by rw [real_inner_self_eq_norm_sq, hc, one_pow]
  ext k
  change inner ℝ c (C (t.2.val.val (χ p) (z p) (s k))) =
    (2⁻¹ : ℝ) * ((a.coefficient (χ p) (z p) (s k)).re +
      (a.coefficient (χ p) (z p) (s (complementaryPair k))).re)
  rw [hval]
  change inner ℝ c (C ((2⁻¹ : ℝ) • (b (s k) + D.hodge.star (χ p) (z p) b (s k)))) = _
  rw [hs, map_smul, map_add, hcol, hcol, inner_smul_right, inner_add_right,
    inner_smul_right, inner_smul_right, hcc, mul_one, mul_one]

theorem native_pure_target_reads_the_positive_projection_of_every_smooth_form :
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
      let T := fun (t : CC.TargetCore) (y : CC.Base) => read y (t.2.val.val (χ y) (z y))
      ∀ a : InvariantForm CC.atlas 2, ∃ t : CC.TargetCore, t.1 = 0 ∧
        ∀ p : CC.Base,
          let F := fun b : Fin 4 => Geometry.GG37.nativeMetricFrame CC.atlas CC.metric (χ p) (z p)
            (Fin.cast CC.dimension_four.symm b)
          T t p = P (WithLp.toLp 2 (fun k =>
            (a.coefficient (χ p) (z p) ![F (pairFirst k), F (pairSecond k)]).re) : V) := by
  intro x d n _ S hS hAb pos anchor hn w hR reducible hphi mu h3 CC
  have hstar := (OriginalNativeStarAndProjectedSixReadings.native_star_and_projected_six_readings
    x d n S hS hAb pos anchor hn w hR hphi mu h3).1
  have hform := OriginalSmoothNativeTwoFormSuppliesAPureNeutralTarget.smooth_native_two_form_supplies_a_pure_neutral_target
    x d n S hS hAb pos anchor hn w hR hphi mu
  k036_bind (read_form CC) from_slots [hstar, hform]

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
      let T := fun (t : CC.TargetCore) (y : CC.Base) => read y (t.2.val.val (χ y) (z y))
      ∀ a : InvariantForm CC.atlas 2, ∃ t : CC.TargetCore, t.1 = 0 ∧
        ∀ p : CC.Base,
          let F := fun b : Fin 4 => Geometry.GG37.nativeMetricFrame CC.atlas CC.metric (χ p) (z p)
            (Fin.cast CC.dimension_four.symm b)
          T t p = P (WithLp.toLp 2 (fun k =>
            (a.coefficient (χ p) (z p) ![F (pairFirst k), F (pairSecond k)]).re) : V) := native_pure_target_reads_the_positive_projection_of_every_smooth_form.{u}

end KnotHolonomy.ProofExecution20261113.OriginalNativePureTargetReadsThePositiveProjectionOfEverySmoothForm
