import FlatSourceDeckObservation036
import NeutralOp036
import RecoverSource036
import PhysicalMixed
import CapClosedOutside
import IncomingCapGap
import EraseActual
import RecoverTarget036
import KnotHolonomy.ProofExecution20261113.OriginalNativeInvariantTopReadingsAreContinuous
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

open KnotHolonomy.ContractRevision20261109 SourcePositiveMetricGram SourceMetricDensityPullback

namespace KnotHolonomy.ProofExecution20261113.OriginalNativeSmoothIntersectionAndDefectAreIntegrable

universe u

variable {M : Type} [TopologicalSpace M] {N : NativeAtlasData M}

private def realSlots (β : InvariantForm N 2) : InvariantForm N 2 := by
  let L := ContinuousLinearMap.compContinuousAlternatingMapCLM ℝ N.Model ℂ ℂ (Fin 2)
    (Complex.ofRealCLM.comp Complex.reCLM)
  refine .mk (fun i y => L (β.coefficient i y))
    (fun i => L.contDiff.comp_contDiffOn (β.smooth i)) ?_ ?_
  · intro i g y hy
    exact congrArg L (β.deck_invariant i g y hy)
  · intro j y hy
    exact congrArg L (β.arrow_invariant j y hy)

private def mixedTop (a : InvariantForm N 1) (b : InvariantForm N 3) : InvariantForm N 4 := by
  refine .mk (fun i z => SC03.complexWedge₁ 3 (a.coefficient i z) (b.coefficient i z))
    (fun i => SC03.complexWedge₁_smooth (a.smooth i) (b.smooth i)) ?_ ?_
  · intro i g z hz
    exact (SC03.complexWedge₁_comp 3 (a.coefficient i (N.deck i g z))
      (b.coefficient i (N.deck i g z)) (N.deckDerivative i g z).toContinuousLinearMap).trans
      (congrArg₂ (SC03.complexWedge₁ 3) (a.deck_invariant i g z hz) (b.deck_invariant i g z hz))
  · intro j z hz
    exact (SC03.complexWedge₁_comp 3 (a.coefficient (N.targetChart j) (N.arrow j z))
      (b.coefficient (N.targetChart j) (N.arrow j z)) (N.derivative j z).toContinuousLinearMap).trans
      (congrArg₂ (SC03.complexWedge₁ 3) (a.arrow_invariant j z hz) (b.arrow_invariant j z hz))

private theorem wedge_slots (β : Plane [⋀^Fin 2]→L[ℝ] ℂ) (e : Fin 4 → Plane) :
    SC03.complexWedge₂₂ β β e =
      ∑ k : Fin 6, β ![e (pairFirst k), e (pairSecond k)] *
        β ![e (pairFirst (complementaryPair k)), e (pairSecond (complementaryPair k))] := by
  have hSwap : β ![e 1, e 3] = -β ![e 3, e 1] := by
    have h := β.toAlternatingMap.map_swap ![e 3, e 1] (by decide : (0 : Fin 2) ≠ 1)
    convert h using 1
    apply congrArg β
    funext j
    fin_cases j <;> rfl
  rw [SC03.complexWedge₂₂_apply, hSwap]
  norm_num [Fin.sum_univ_succ, pairFirst, pairSecond, complementaryPair]
  ring

private theorem wedge_inner (α β : Plane [⋀^Fin 2]→L[ℝ] ℂ)
    (hα : ∀ v, α v = (↑(β v).re : ℂ)) (F : Fin 4 → Plane) :
    let V := EuclideanSpace ℝ (Fin 6)
    let e := Function.Involutive.toPerm complementaryPair (by intro i; fin_cases i <;> rfl)
    let J : V ≃ₗᵢ[ℝ] V := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ e
    let B : V := WithLp.toLp 2 (fun k => (β ![F (pairFirst k), F (pairSecond k)]).re)
    (SC03.complexWedge₂₂ α α F).re = inner ℝ B (J B) := by
  intro V e J B
  rw [PiLp.inner_apply, wedge_slots]
  change Complex.reCLM (∑ k : Fin 6, α ![F (pairFirst k), F (pairSecond k)] *
    α ![F (pairFirst (complementaryPair k)), F (pairSecond (complementaryPair k))]) = _
  rw [map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [Complex.reCLM_apply, hα, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    mul_zero, sub_zero, Real.inner_apply]
  rfl

theorem native_smooth_intersection_and_defect_are_integrable :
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
      let F := fun (p : CC.Base) (i : Fin 4) =>
        Geometry.GG37.nativeMetricFrame CC.atlas CC.metric (χ p) (z p) (Fin.cast CC.dimension_four.symm i)
      let R := fun (β : InvariantForm CC.atlas 2) (p : CC.Base) =>
        (WithLp.toLp 2 (fun k => (β.coefficient (χ p) (z p)
          ![F p (pairFirst k), F p (pairSecond k)]).re) : V)
      let Q := fun (a b : CC.Base → V) p => inner ℝ (a p) (J (b p))
      ∀ β : InvariantForm CC.atlas 2,
        Integrable (Q (R β) (R β)) CC.measure ∧
        ∀ a : InvariantForm CC.atlas 1,
          Integrable (fun p => (SC03.complexWedge₁ 3 (a.coefficient (χ p) (z p))
            ((derivForm β).coefficient (χ p) (z p)) (F p)).re) CC.measure := by
  intro x d n _ S hS hAb pos anchor hn w hR reducible hphi mu CC V e J valid χ z hz F R Q β
  have integrals := OriginalNativeInvariantTopReadingsAreContinuous.native_invariant_top_readings_are_continuous
    x d n S hS hAb pos anchor hn w hR hphi mu χ z hz
  constructor
  · let α := realSlots β
    let b := topWedgeForm CC.atlas 2 α α
    have eq : (fun p => (b.coefficient (χ p) (z p) (F p)).re) = Q (R β) (R β) := by
      funext p
      exact wedge_inner (α.coefficient (χ p) (z p)) (β.coefficient (χ p) (z p))
        (fun _ => rfl) (F p)
    rw [← eq]
    exact (integrals b).2
  · intro a
    exact (integrals (mixedTop a (derivForm β))).2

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
      let F := fun (p : CC.Base) (i : Fin 4) =>
        Geometry.GG37.nativeMetricFrame CC.atlas CC.metric (χ p) (z p) (Fin.cast CC.dimension_four.symm i)
      let R := fun (β : InvariantForm CC.atlas 2) (p : CC.Base) =>
        (WithLp.toLp 2 (fun k => (β.coefficient (χ p) (z p)
          ![F p (pairFirst k), F p (pairSecond k)]).re) : V)
      let Q := fun (a b : CC.Base → V) p => inner ℝ (a p) (J (b p))
      ∀ β : InvariantForm CC.atlas 2,
        Integrable (Q (R β) (R β)) CC.measure ∧
        ∀ a : InvariantForm CC.atlas 1,
          Integrable (fun p => (SC03.complexWedge₁ 3 (a.coefficient (χ p) (z p))
            ((derivForm β).coefficient (χ p) (z p)) (F p)).re) CC.measure := native_smooth_intersection_and_defect_are_integrable.{u}

end KnotHolonomy.ProofExecution20261113.OriginalNativeSmoothIntersectionAndDefectAreIntegrable
