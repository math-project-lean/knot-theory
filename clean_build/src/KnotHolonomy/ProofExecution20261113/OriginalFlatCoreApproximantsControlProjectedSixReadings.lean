import KnotHolonomy.ProofExecution20261113.OriginalNativeStarAndProjectedSixReadings
import VerticalPart036
import K036IncomingHom
import K036OutgoingHom
import KnotHolonomy.ProofExecution20261113.OriginalSixColourReadingsAreControlledByTargetEnergy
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
import KnotHolonomy.ProofExecution20261113.OriginalFlatCoreApproximantsControlSixColourReadings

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
open KnotHolonomy.ProofExecution20261113

open scoped InnerProductSpace
open P053N12OriginalChannelDifferential

namespace KnotHolonomy.ProofExecution20261113.OriginalFlatCoreApproximantsControlProjectedSixReadings

universe u

private theorem approximate_projected (D : OriginalNativeAnalyticChannel.{0,u})
    (B : NativeAdjointLaws D.atlas D.atlasLaws D.colour D.adjoint) :
    let P₀ := Knot036.NativeGraph.plain D B
    (∀ t : D.TargetCore, t.1 = 0 →
      ∀ ε : ℝ, 0 < ε → ∃ s : D.SourceCore,
        let δ := t - P₀ s
        Integrable (targetEnergy D 0 δ) D.measure ∧
        (∫ y, targetEnergy D 0 δ y ∂D.measure) < ε ∧
        ∀ i z, z ∈ D.atlas.domain i →
        ∀ c : EuclideanSpace ℝ (Fin 3), ‖c‖ ≤ 1 →
        ∀ r s' : Fin 6 → Fin D.atlas.dimension,
          let F := Geometry.GG37.nativeMetricFrame D.atlas D.metric i z
          let L := fun e : D.colour i =>
            inner ℝ c (Geometry.GG37.nativeColour D.atlas D.colour D.adjoint i e)
          let A := (Knot036.Cutoff.project D.metric D.hodge i z
            (orderedCovariantTensor D.connection i (s.val i) z)).2
          let read := fun a : NativeAlternating D.atlas.dimension 2 (D.colour i) =>
            (WithLp.toLp 2 (fun j => L (a ![F (r j), F (s' j)])) : EuclideanSpace ℝ (Fin 6))
          ‖read (t.2.val.val i z) - read A‖ ^ 2 ≤ 12 * targetEnergy D 0 δ (D.atlas.projection i z)) →
    (let V := EuclideanSpace ℝ (Fin 6)
    let e := Function.Involutive.toPerm complementaryPair (by intro i; fin_cases i <;> rfl)
    let J : V ≃ₗᵢ[ℝ] V := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ e
    let j := J.toContinuousLinearEquiv.toContinuousLinearMap
    let P := (2⁻¹ : ℝ) • (ContinuousLinearMap.id ℝ V + j)
    ∀ (i : D.atlas.Chart) (z : D.atlas.Model), z ∈ D.atlas.domain i →
      let F := fun a : Fin 4 => Geometry.GG37.nativeMetricFrame D.atlas D.metric i z
        (Fin.cast D.dimension_four.symm a)
      ∀ (c : EuclideanSpace ℝ (Fin 3)) (T : NativeOrdered D.atlas.dimension 2 (D.colour i)),
        let L := fun b : D.colour i =>
          inner ℝ c (Geometry.GG37.nativeColour D.atlas D.colour D.adjoint i b)
        let read := fun a : NativeAlternating D.atlas.dimension 2 (D.colour i) =>
          (WithLp.toLp 2 (fun k => L (a ![F (pairFirst k), F (pairSecond k)])) : V)
        read (Knot036.Cutoff.project D.metric D.hodge i z T).2 =
          P (Real.sqrt 2 • read (realAlternationLinear D.atlas.dimension 2 (D.colour i) T))) →
    let V := EuclideanSpace ℝ (Fin 6)
    let e := Function.Involutive.toPerm complementaryPair (by intro i; fin_cases i <;> rfl)
    let J : V ≃ₗᵢ[ℝ] V := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ e
    let j := J.toContinuousLinearEquiv.toContinuousLinearMap
    let P := (2⁻¹ : ℝ) • (ContinuousLinearMap.id ℝ V + j)
    ∀ t : D.TargetCore, t.1 = 0 →
      ∀ ε : ℝ, 0 < ε → ∃ s : D.SourceCore,
        let δ := t - P₀ s
        Integrable (targetEnergy D 0 δ) D.measure ∧
        (∫ y, targetEnergy D 0 δ y ∂D.measure) < ε ∧
        ∀ i z, z ∈ D.atlas.domain i →
        ∀ c : EuclideanSpace ℝ (Fin 3), ‖c‖ ≤ 1 →
        let F := fun a : Fin 4 => Geometry.GG37.nativeMetricFrame D.atlas D.metric i z
          (Fin.cast D.dimension_four.symm a)
        let L := fun b : D.colour i =>
          inner ℝ c (Geometry.GG37.nativeColour D.atlas D.colour D.adjoint i b)
        let read := fun a : NativeAlternating D.atlas.dimension 2 (D.colour i) =>
          (WithLp.toLp 2 (fun k => L (a ![F (pairFirst k), F (pairSecond k)])) : V)
        let T := orderedCovariantTensor D.connection i (s.val i) z
        ‖read (t.2.val.val i z) -
          P (Real.sqrt 2 • read (realAlternationLinear D.atlas.dimension 2 (D.colour i) T))‖ ^ 2 ≤
            12 * targetEnergy D 0 δ (D.atlas.projection i z) := by
  intro P₀ happ hread V e J j P t ht ε hε
  obtain ⟨s, hInt, hεs, hs⟩ := happ t ht ε hε
  refine ⟨s, hInt, hεs, ?_⟩
  intro i z hz c hc F L read T
  have hr : read (Knot036.Cutoff.project D.metric D.hodge i z T).2 =
      P (Real.sqrt 2 • read (realAlternationLinear D.atlas.dimension 2 (D.colour i) T)) :=
    hread i z hz c T
  rw [← hr]
  exact hs i z hz c hc (fun k => Fin.cast D.dimension_four.symm (pairFirst k))
    (fun k => Fin.cast D.dimension_four.symm (pairSecond k))

theorem flat_core_approximants_control_projected_six_readings :
  ∀ (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) [NeZero n]
    (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
    (hAb : EndpointIndexContracts.AbelianBoundary S) (pos : PositiveNormalConvention S)
    (anchor : Circle) (hn : 0 < n) (w : Paired x d n S hn anchor)
    (hR : ReductionEndCondition S.bundle S.normalReduction)
    {reducible : Bool → Prop}
    (hphi : KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions S reducible)
    (mu : Bool → ℝ), 2 < n →
    let CC := clearChannel x d n S hS hAb pos anchor hn w hR hphi mu
    let P₀ := Knot036.NativeGraph.plain CC (clearLaws x d n S hS hAb pos anchor hn w hR hphi mu)
    let V := EuclideanSpace ℝ (Fin 6)
    let e := Function.Involutive.toPerm complementaryPair (by intro i; fin_cases i <;> rfl)
    let J : V ≃ₗᵢ[ℝ] V := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ e
    let j := J.toContinuousLinearEquiv.toContinuousLinearMap
    let P := (2⁻¹ : ℝ) • (ContinuousLinearMap.id ℝ V + j)
    ∀ t : CC.TargetCore, t.1 = 0 →
      ∀ ε : ℝ, 0 < ε → ∃ s : CC.SourceCore,
        let δ := t - P₀ s
        Integrable (targetEnergy CC 0 δ) CC.measure ∧
        (∫ y, targetEnergy CC 0 δ y ∂CC.measure) < ε ∧
        ∀ i z, z ∈ CC.atlas.domain i →
        ∀ c : EuclideanSpace ℝ (Fin 3), ‖c‖ ≤ 1 →
        let F := fun a : Fin 4 => Geometry.GG37.nativeMetricFrame CC.atlas CC.metric i z
          (Fin.cast CC.dimension_four.symm a)
        let L := fun b : CC.colour i =>
          inner ℝ c (Geometry.GG37.nativeColour CC.atlas CC.colour CC.adjoint i b)
        let read := fun a : NativeAlternating CC.atlas.dimension 2 (CC.colour i) =>
          (WithLp.toLp 2 (fun k => L (a ![F (pairFirst k), F (pairSecond k)])) : V)
        let T := orderedCovariantTensor CC.connection i (s.val i) z
        ‖read (t.2.val.val i z) -
          P (Real.sqrt 2 • read (realAlternationLinear CC.atlas.dimension 2 (CC.colour i) T))‖ ^ 2 ≤
            12 * targetEnergy CC 0 δ (CC.atlas.projection i z) := by
  intro x d n _ S hS hAb pos anchor hn w hR reducible hphi mu h3 CC P₀
  have happ := OriginalFlatCoreApproximantsControlSixColourReadings.flat_core_approximants_control_six_colour_readings
    x d n S hS hAb pos anchor hn w hR hphi mu h3
  have hread := (OriginalNativeStarAndProjectedSixReadings.native_star_and_projected_six_readings
    x d n S hS hAb pos anchor hn w hR hphi mu h3).2
  k036_bind (approximate_projected CC (clearLaws x d n S hS hAb pos anchor hn w hR hphi mu))
    from_slots [happ, hread]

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
    let P₀ := Knot036.NativeGraph.plain CC (clearLaws x d n S hS hAb pos anchor hn w hR hphi mu)
    let V := EuclideanSpace ℝ (Fin 6)
    let e := Function.Involutive.toPerm complementaryPair (by intro i; fin_cases i <;> rfl)
    let J : V ≃ₗᵢ[ℝ] V := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ e
    let j := J.toContinuousLinearEquiv.toContinuousLinearMap
    let P := (2⁻¹ : ℝ) • (ContinuousLinearMap.id ℝ V + j)
    ∀ t : CC.TargetCore, t.1 = 0 →
      ∀ ε : ℝ, 0 < ε → ∃ s : CC.SourceCore,
        let δ := t - P₀ s
        Integrable (targetEnergy CC 0 δ) CC.measure ∧
        (∫ y, targetEnergy CC 0 δ y ∂CC.measure) < ε ∧
        ∀ i z, z ∈ CC.atlas.domain i →
        ∀ c : EuclideanSpace ℝ (Fin 3), ‖c‖ ≤ 1 →
        let F := fun a : Fin 4 => Geometry.GG37.nativeMetricFrame CC.atlas CC.metric i z
          (Fin.cast CC.dimension_four.symm a)
        let L := fun b : CC.colour i =>
          inner ℝ c (Geometry.GG37.nativeColour CC.atlas CC.colour CC.adjoint i b)
        let read := fun a : NativeAlternating CC.atlas.dimension 2 (CC.colour i) =>
          (WithLp.toLp 2 (fun k => L (a ![F (pairFirst k), F (pairSecond k)])) : V)
        let T := orderedCovariantTensor CC.connection i (s.val i) z
        ‖read (t.2.val.val i z) -
          P (Real.sqrt 2 • read (realAlternationLinear CC.atlas.dimension 2 (CC.colour i) T))‖ ^ 2 ≤
            12 * targetEnergy CC 0 δ (CC.atlas.projection i z) := flat_core_approximants_control_projected_six_readings.{u}

end KnotHolonomy.ProofExecution20261113.OriginalFlatCoreApproximantsControlProjectedSixReadings
