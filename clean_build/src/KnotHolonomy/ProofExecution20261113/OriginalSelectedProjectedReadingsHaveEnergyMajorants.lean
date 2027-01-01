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
import KnotHolonomy.ProofExecution20261113.OriginalFlatCoreApproximantsControlProjectedSixReadings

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

namespace KnotHolonomy.ProofExecution20261113.OriginalSelectedProjectedReadingsHaveEnergyMajorants

universe u

private theorem select_readings (D : OriginalNativeAnalyticChannel.{0,u})
    (B : NativeAdjointLaws D.atlas D.atlasLaws D.colour D.adjoint) :
    let P₀ := Knot036.NativeGraph.plain D B
    (let V := EuclideanSpace ℝ (Fin 6)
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
            12 * targetEnergy D 0 δ (D.atlas.projection i z)) →
    let V := EuclideanSpace ℝ (Fin 6)
    let e := Function.Involutive.toPerm complementaryPair (by intro i; fin_cases i <;> rfl)
    let J : V ≃ₗᵢ[ℝ] V := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ e
    let j := J.toContinuousLinearEquiv.toContinuousLinearMap
    let P := (2⁻¹ : ℝ) • (ContinuousLinearMap.id ℝ V + j)
    let valid := fun (χ : D.Base → D.atlas.Chart) (z : D.Base → D.atlas.Model) =>
      ∀ y, z y ∈ D.atlas.domain (χ y) ∧ D.atlas.projection (χ y) (z y) = y
    (∃ χ z, valid χ z) ∧
    ∀ χ z, valid χ z →
      ∀ c : EuclideanSpace ℝ (Fin 3), ‖c‖ ≤ 1 →
      let read := fun (y : D.Base) (a : NativeAlternating D.atlas.dimension 2 (D.colour (χ y))) =>
        let F := fun b : Fin 4 => Geometry.GG37.nativeMetricFrame D.atlas D.metric (χ y) (z y)
          (Fin.cast D.dimension_four.symm b)
        let L := fun b : D.colour (χ y) =>
          inner ℝ c (Geometry.GG37.nativeColour D.atlas D.colour D.adjoint (χ y) b)
        (WithLp.toLp 2 (fun k => L (a ![F (pairFirst k), F (pairSecond k)])) : V)
      let T := fun (t : D.TargetCore) (y : D.Base) => read y (t.2.val.val (χ y) (z y))
      let d₀ := fun (s : D.SourceCore) (y : D.Base) =>
        Real.sqrt 2 • read y (realAlternationLinear D.atlas.dimension 2 (D.colour (χ y))
          (orderedCovariantTensor D.connection (χ y) (s.val (χ y)) (z y)))
      ∀ t : D.TargetCore, t.1 = 0 →
        ∀ ε : ℝ, 0 < ε → ∃ s : D.SourceCore, ∃ g : D.Base → ℝ,
          Integrable g D.measure ∧ (∫ y, g y ∂D.measure) < ε ∧
          ∀ y, ‖T t y - P (d₀ s y)‖ ^ 2 ≤ 12 * g y := by
  intro P₀ happ V e J j P valid
  constructor
  · choose χ z hz using D.atlas.covers
    exact ⟨χ, z, hz⟩
  intro χ z hz c hc read T d₀ t ht ε hε
  obtain ⟨s, hi, he, hs⟩ := happ t ht ε hε
  refine ⟨s, targetEnergy D 0 (t - P₀ s), hi, he, ?_⟩
  intro y
  have h := hs (χ y) (z y) (hz y).1 c hc
  rw [(hz y).2] at h
  exact h

theorem selected_projected_readings_have_energy_majorants :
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
    (∃ χ z, valid χ z) ∧
    ∀ χ z, valid χ z →
      ∀ c : EuclideanSpace ℝ (Fin 3), ‖c‖ ≤ 1 →
      let read := fun (y : CC.Base) (a : NativeAlternating CC.atlas.dimension 2 (CC.colour (χ y))) =>
        let F := fun b : Fin 4 => Geometry.GG37.nativeMetricFrame CC.atlas CC.metric (χ y) (z y)
          (Fin.cast CC.dimension_four.symm b)
        let L := fun b : CC.colour (χ y) =>
          inner ℝ c (Geometry.GG37.nativeColour CC.atlas CC.colour CC.adjoint (χ y) b)
        (WithLp.toLp 2 (fun k => L (a ![F (pairFirst k), F (pairSecond k)])) : V)
      let T := fun (t : CC.TargetCore) (y : CC.Base) => read y (t.2.val.val (χ y) (z y))
      let d₀ := fun (s : CC.SourceCore) (y : CC.Base) =>
        Real.sqrt 2 • read y (realAlternationLinear CC.atlas.dimension 2 (CC.colour (χ y))
          (orderedCovariantTensor CC.connection (χ y) (s.val (χ y)) (z y)))
      ∀ t : CC.TargetCore, t.1 = 0 →
        ∀ ε : ℝ, 0 < ε → ∃ s : CC.SourceCore, ∃ g : CC.Base → ℝ,
          Integrable g CC.measure ∧ (∫ y, g y ∂CC.measure) < ε ∧
          ∀ y, ‖T t y - P (d₀ s y)‖ ^ 2 ≤ 12 * g y := by
  intro x d n _ S hS hAb pos anchor hn w hR reducible hphi mu h3 CC
  have happ := OriginalFlatCoreApproximantsControlProjectedSixReadings.flat_core_approximants_control_projected_six_readings
    x d n S hS hAb pos anchor hn w hR hphi mu h3
  k036_bind (select_readings CC (clearLaws x d n S hS hAb pos anchor hn w hR hphi mu))
    from_slots [happ]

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
    (∃ χ z, valid χ z) ∧
    ∀ χ z, valid χ z →
      ∀ c : EuclideanSpace ℝ (Fin 3), ‖c‖ ≤ 1 →
      let read := fun (y : CC.Base) (a : NativeAlternating CC.atlas.dimension 2 (CC.colour (χ y))) =>
        let F := fun b : Fin 4 => Geometry.GG37.nativeMetricFrame CC.atlas CC.metric (χ y) (z y)
          (Fin.cast CC.dimension_four.symm b)
        let L := fun b : CC.colour (χ y) =>
          inner ℝ c (Geometry.GG37.nativeColour CC.atlas CC.colour CC.adjoint (χ y) b)
        (WithLp.toLp 2 (fun k => L (a ![F (pairFirst k), F (pairSecond k)])) : V)
      let T := fun (t : CC.TargetCore) (y : CC.Base) => read y (t.2.val.val (χ y) (z y))
      let d₀ := fun (s : CC.SourceCore) (y : CC.Base) =>
        Real.sqrt 2 • read y (realAlternationLinear CC.atlas.dimension 2 (CC.colour (χ y))
          (orderedCovariantTensor CC.connection (χ y) (s.val (χ y)) (z y)))
      ∀ t : CC.TargetCore, t.1 = 0 →
        ∀ ε : ℝ, 0 < ε → ∃ s : CC.SourceCore, ∃ g : CC.Base → ℝ,
          Integrable g CC.measure ∧ (∫ y, g y ∂CC.measure) < ε ∧
          ∀ y, ‖T t y - P (d₀ s y)‖ ^ 2 ≤ 12 * g y := selected_projected_readings_have_energy_majorants.{u}

end KnotHolonomy.ProofExecution20261113.OriginalSelectedProjectedReadingsHaveEnergyMajorants
