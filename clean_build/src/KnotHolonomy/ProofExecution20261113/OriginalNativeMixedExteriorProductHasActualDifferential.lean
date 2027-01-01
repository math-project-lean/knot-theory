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

namespace KnotHolonomy.ProofExecution20261113.OriginalNativeMixedExteriorProductHasActualDifferential

universe u

variable {M : Type} [TopologicalSpace M] {N : NativeAtlasData M}

private def mixed (a : InvariantForm N 1) (b : InvariantForm N 2) : InvariantForm N 3 := by
  refine .mk (fun i z => SC03.complexWedge₁ 2 (a.coefficient i z) (b.coefficient i z))
    (fun i => SC03.complexWedge₁_smooth (a.smooth i) (b.smooth i)) ?_ ?_
  · intro i g z hz
    exact (SC03.complexWedge₁_comp 2 (a.coefficient i (N.deck i g z))
      (b.coefficient i (N.deck i g z)) (N.deckDerivative i g z).toContinuousLinearMap).trans
      (congrArg₂ (SC03.complexWedge₁ 2) (a.deck_invariant i g z hz) (b.deck_invariant i g z hz))
  · intro j z hz
    exact (SC03.complexWedge₁_comp 2 (a.coefficient (N.targetChart j) (N.arrow j z))
      (b.coefficient (N.targetChart j) (N.arrow j z)) (N.derivative j z).toContinuousLinearMap).trans
      (congrArg₂ (SC03.complexWedge₁ 2) (a.arrow_invariant j z hz) (b.arrow_invariant j z hz))

private theorem mixed_read (a : InvariantForm N 1) (b : InvariantForm N 2)
    (i : N.Chart) (z : N.Model) (hz : z ∈ N.domain i) (v : Fin 4 → N.Model) :
    ((derivForm (mixed a b)).coefficient i z v).re =
      (SC03.complexWedge₂₂ ((derivForm a).coefficient i z) (b.coefficient i z) v).re -
      (SC03.complexWedge₁ 3 (a.coefficient i z) ((derivForm b).coefficient i z) v).re := by
  have h := SC03.localWedgeLeibniz₁₂ (a.coefficient i) (b.coefficient i) (N.domain i) z
    (a.smooth i) (b.smooth i) hz ((N.domain_open i).uniqueDiffOn z hz)
  rw [deriv_read a i z hz, deriv_read b i z hz] at h
  rw [← deriv_read (mixed a b) i z hz]
  exact congrArg (fun t : N.Model [⋀^Fin 4]→L[ℝ] ℂ => (t v).re) h

private theorem mixed_slots (α β : Plane [⋀^Fin 2]→L[ℝ] ℂ) (e : Fin 4 → Plane) :
    SC03.complexWedge₂₂ α β e =
      ∑ k : Fin 6, β ![e (pairFirst k), e (pairSecond k)] *
        α ![e (pairFirst (complementaryPair k)), e (pairSecond (complementaryPair k))] := by
  have hSwap (γ : Plane [⋀^Fin 2]→L[ℝ] ℂ) : γ ![e 1, e 3] = -γ ![e 3, e 1] := by
    have h := γ.toAlternatingMap.map_swap ![e 3, e 1] (by decide : (0 : Fin 2) ≠ 1)
    convert h using 1
    apply congrArg γ
    funext j
    fin_cases j <;> rfl
  rw [SC03.complexWedge₂₂_apply, hSwap α, hSwap β]
  norm_num [Fin.sum_univ_succ, pairFirst, pairSecond, complementaryPair]
  ring

private theorem mixed_inner (α β : Plane [⋀^Fin 2]→L[ℝ] ℂ) (e : Fin 4 → Plane)
    (L : Plane → Plane → ℝ) (hα : ∀ u v, α ![u,v] = (↑(L u v) : ℂ)) :
      let V := EuclideanSpace ℝ (Fin 6)
      let p := Function.Involutive.toPerm complementaryPair (by intro i; fin_cases i <;> rfl)
      let J : V ≃ₗᵢ[ℝ] V := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ p
      let l := fun k => L (e (pairFirst k)) (e (pairSecond k))
      let B : V := WithLp.toLp 2 (fun k => (β ![e (pairFirst k), e (pairSecond k)]).re)
      Real.sqrt 2 * (SC03.complexWedge₂₂ α β e).re =
        inner ℝ B (J (Real.sqrt 2 • (WithLp.toLp 2 l : V))) := by
  intro V p J l B
  rw [map_smul, real_inner_smul_right, PiLp.inner_apply, mixed_slots]
  apply congrArg (Real.sqrt 2 * ·)
  change Complex.reCLM (∑ k : Fin 6, β ![e (pairFirst k), e (pairSecond k)] *
    α ![e (pairFirst (complementaryPair k)), e (pairSecond (complementaryPair k))]) = _
  rw [map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [Complex.reCLM_apply, hα, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    mul_zero, sub_zero, Real.inner_apply]
  rfl

theorem native_mixed_exterior_product_has_actual_differential :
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
          ∃ t : InvariantForm CC.atlas 3, ∀ p,
            Real.sqrt 2 * ((derivForm t).coefficient (χ p) (z p) (F p)).re =
              q p - Real.sqrt 2 * W p := by
  intro x d n _ S hS hAb pos anchor hn w hR reducible hphi mu CC V e J valid χ z hz c read d₀ F R s
  obtain ⟨a, ha, hd⟩ := OriginalFlatSourceColourFormAndExteriorDerivative.flat_source_colour_form_and_exterior_derivative
    x d n S hS hAb pos anchor hn w hR hphi mu s c
  refine ⟨a, ha, ?_⟩
  intro β q W
  refine ⟨mixed a β, ?_⟩
  intro p
  rw [mixed_read a β (χ p) (z p) (hz p).1, mul_sub]
  apply congrArg (· - Real.sqrt 2 * W p)
  let T := realAlternationLinear 4 2 (CC.colour (χ p))
    (orderedCovariantTensor CC.connection (χ p) (s.val (χ p)) (z p))
  let L := fun u v : CC.atlas.Model =>
    inner ℝ c (Geometry.GG37.nativeColour CC.atlas CC.colour CC.adjoint (χ p) (T ![u,v]))
  exact mixed_inner ((derivForm a).coefficient (χ p) (z p)) (β.coefficient (χ p) (z p))
    (F p) L (hd (χ p) (z p) (hz p).1)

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
          ∃ t : InvariantForm CC.atlas 3, ∀ p,
            Real.sqrt 2 * ((derivForm t).coefficient (χ p) (z p) (F p)).re =
              q p - Real.sqrt 2 * W p := native_mixed_exterior_product_has_actual_differential.{u}

end KnotHolonomy.ProofExecution20261113.OriginalNativeMixedExteriorProductHasActualDifferential
