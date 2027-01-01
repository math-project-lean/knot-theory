import VerticalPart036
import K036IncomingHom
import K036OutgoingHom
import FullGreen036
import ScalarCohomology036
import SilentPhysicalNatural036
import ChartOrtho036
import SurfaceRegion036
import CokerTesting036
import OriginalCycles036
import SurfacePoint036
import SilentSourceParallel036
import FlatActualModelRow036
import KnotHolonomy.ProofExecution20261113.OriginalFlatSourceColourFormAndExteriorDerivative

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

namespace KnotHolonomy.ProofExecution20261113.OriginalFlatSourceOppositeSquareAndCyclePeriod

universe u

open private wedge_slots from SignedWedge036

private theorem six_inner (l : Fin 6 → ℝ) :
      let V := EuclideanSpace ℝ (Fin 6)
      let p := Function.Involutive.toPerm complementaryPair (by intro i; fin_cases i <;> rfl)
      let J : V ≃ₗᵢ[ℝ] V := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ p
      let D := Real.sqrt 2 • (WithLp.toLp 2 l : V)
      (-(∑ k : Fin 6, l k * l (complementaryPair k))) =
        -(1 / 2 : ℝ) * inner ℝ D (J D) := by
  intro V p J D
  let L : V := WithLp.toLp 2 l
  have h : inner ℝ L (J L) = ∑ k : Fin 6, l k * l (complementaryPair k) := by
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Real.inner_apply]
    rfl
  change _ = -(1 / 2 : ℝ) * inner ℝ (Real.sqrt 2 • L) (J (Real.sqrt 2 • L))
  rw [map_smul, real_inner_smul_left, real_inner_smul_right, h, ← mul_assoc (Real.sqrt 2),
    Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  ring

private theorem opposite_slots (β : Plane [⋀^Fin 2]→L[ℝ] ℂ) (e : Fin 4 → Plane)
    (L : Plane → Plane → ℝ) (q : ℂ)
    (hβ : ∀ u v, β ![u,v] = (↑(L u v) : ℂ)) (hq : q = -SC03.complexWedge₂₂ β β e) :
      let V := EuclideanSpace ℝ (Fin 6)
      let p := Function.Involutive.toPerm complementaryPair (by intro i; fin_cases i <;> rfl)
      let J : V ≃ₗᵢ[ℝ] V := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ p
      let l := fun k => L (e (pairFirst k)) (e (pairSecond k))
      let D := Real.sqrt 2 • (WithLp.toLp 2 l : V)
      q.re = -(1 / 2 : ℝ) * inner ℝ D (J D) := by
  intro V p J l D
  refine Eq.trans ?_ (six_inner l)
  rw [hq, Complex.neg_re, wedge_slots]
  apply congrArg Neg.neg
  change Complex.reCLM (∑ k : Fin 6, β ![e (pairFirst k), e (pairSecond k)] *
    β ![e (pairFirst (complementaryPair k)), e (pairSecond (complementaryPair k))]) = _
  rw [map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [Complex.reCLM_apply, hβ, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    mul_zero, sub_zero, l]

theorem flat_source_opposite_square_and_cycle_period :
  ∀ (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) [NeZero n]
    (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
    (hAb : EndpointIndexContracts.AbelianBoundary S) (pos : PositiveNormalConvention S)
    (anchor : Circle) (hn : 0 < n) (w : Paired x d n S hn anchor)
    (hR : ReductionEndCondition S.bundle S.normalReduction)
    {reducible : Bool → Prop}
    (hphi : KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions S reducible)
    (mu : Bool → ℝ),
    let CC := clearChannel x d n S hS hAb pos anchor hn w hR hphi mu
    ∀ (s : CC.SourceCore) (b : RGB), ∃ a : InvariantForm CC.atlas 1,
      (∀ (i : CC.atlas.Chart) (z : CC.atlas.Model) (v : Fin 1 → CC.atlas.Model),
        a.coefficient i z v =
          (↑(inner ℝ b (Geometry.GG37.nativeColour CC.atlas CC.colour CC.adjoint i
            (s.val i z v))) : ℂ)) ∧
      (∀ (i : CC.atlas.Chart) (z : CC.atlas.Model), z ∈ CC.atlas.domain i →
        ∀ u v : CC.atlas.Model, (derivForm a).coefficient i z ![u,v] =
          (↑(inner ℝ b (Geometry.GG37.nativeColour CC.atlas CC.colour CC.adjoint i
            ((realAlternationLinear 4 2 (CC.colour i)
              (orderedCovariantTensor CC.connection i (s.val i) z)) ![u,v]))) : ℂ)) ∧
      (let V := EuclideanSpace ℝ (Fin 6)
       let p := Function.Involutive.toPerm complementaryPair (by intro i; fin_cases i <;> rfl)
       let J : V ≃ₗᵢ[ℝ] V := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ p
       ∀ (i : CC.atlas.Chart) (z : CC.atlas.Model), z ∈ CC.atlas.domain i →
       ∀ e : Fin 4 → CC.atlas.Model,
         let T := realAlternationLinear 4 2 (CC.colour i)
           (orderedCovariantTensor CC.connection i (s.val i) z)
         let l := fun k => inner ℝ b (Geometry.GG37.nativeColour CC.atlas CC.colour CC.adjoint i
           (T ![e (pairFirst k), e (pairSecond k)]))
         let D := Real.sqrt 2 • (WithLp.toLp 2 l : V)
         ((oppositeExact a).coefficient i z e).re = -(1 / 2 : ℝ) * inner ℝ D (J D)) ∧
      (∀ c : Knot036.Pairing.Cycle (nativeSSet CC.atlas) 4,
        ((integration CC.atlas (original_lift CC.atlasLaws) 4 (oppositeExact a)).hom
          (((Cx (nativeSSet CC.atlas)).iCycles 4).hom c)).re = 0) := by
  intro x d n _ S hS hAb pos anchor hn w hR reducible hphi mu CC s b
  obtain ⟨a, ha, hd⟩ :=
    OriginalFlatSourceColourFormAndExteriorDerivative.flat_source_colour_form_and_exterior_derivative
      x d n S hS hAb pos anchor hn w hR hphi mu s b
  refine ⟨a, ha, hd, ?_, ?_⟩
  · intro V p J i z hz e T l D
    let L := fun u v : CC.atlas.Model =>
      inner ℝ b (Geometry.GG37.nativeColour CC.atlas CC.colour CC.adjoint i (T ![u,v]))
    k036_bind (opposite_slots ((derivForm a).coefficient i z) e L
      ((oppositeExact a).coefficient i z e)) from_slots [hd i z hz, opposite_read a i z hz e]
  · intro c
    k036_done opposite_zero (original_lift CC.atlasLaws) a c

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
    ∀ (s : CC.SourceCore) (b : RGB), ∃ a : InvariantForm CC.atlas 1,
      (∀ (i : CC.atlas.Chart) (z : CC.atlas.Model) (v : Fin 1 → CC.atlas.Model),
        a.coefficient i z v =
          (↑(inner ℝ b (Geometry.GG37.nativeColour CC.atlas CC.colour CC.adjoint i
            (s.val i z v))) : ℂ)) ∧
      (∀ (i : CC.atlas.Chart) (z : CC.atlas.Model), z ∈ CC.atlas.domain i →
        ∀ u v : CC.atlas.Model, (derivForm a).coefficient i z ![u,v] =
          (↑(inner ℝ b (Geometry.GG37.nativeColour CC.atlas CC.colour CC.adjoint i
            ((realAlternationLinear 4 2 (CC.colour i)
              (orderedCovariantTensor CC.connection i (s.val i) z)) ![u,v]))) : ℂ)) ∧
      (let V := EuclideanSpace ℝ (Fin 6)
       let p := Function.Involutive.toPerm complementaryPair (by intro i; fin_cases i <;> rfl)
       let J : V ≃ₗᵢ[ℝ] V := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ p
       ∀ (i : CC.atlas.Chart) (z : CC.atlas.Model), z ∈ CC.atlas.domain i →
       ∀ e : Fin 4 → CC.atlas.Model,
         let T := realAlternationLinear 4 2 (CC.colour i)
           (orderedCovariantTensor CC.connection i (s.val i) z)
         let l := fun k => inner ℝ b (Geometry.GG37.nativeColour CC.atlas CC.colour CC.adjoint i
           (T ![e (pairFirst k), e (pairSecond k)]))
         let D := Real.sqrt 2 • (WithLp.toLp 2 l : V)
         ((oppositeExact a).coefficient i z e).re = -(1 / 2 : ℝ) * inner ℝ D (J D)) ∧
      (∀ c : Knot036.Pairing.Cycle (nativeSSet CC.atlas) 4,
        ((integration CC.atlas (original_lift CC.atlasLaws) 4 (oppositeExact a)).hom
          (((Cx (nativeSSet CC.atlas)).iCycles 4).hom c)).re = 0) := flat_source_opposite_square_and_cycle_period.{u}

end KnotHolonomy.ProofExecution20261113.OriginalFlatSourceOppositeSquareAndCyclePeriod
