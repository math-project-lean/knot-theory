import NeutralSpace036
import AddedStar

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
open Knot036.Trivial
open Knot036.Clear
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

namespace KnotHolonomy.ProofExecution20261113.OriginalNativeStarAndProjectedSixReadings

universe u

open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open private normalized_frame from MetricSymbol

private theorem projection_value :
    let V := EuclideanSpace ℝ (Fin 6)
    let e := Function.Involutive.toPerm complementaryPair (by intro i; fin_cases i <;> rfl)
    let J : V ≃ₗᵢ[ℝ] V := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ e
    let j := J.toContinuousLinearEquiv.toContinuousLinearMap
    let P := (2⁻¹ : ℝ) • (ContinuousLinearMap.id ℝ V + j)
    ∀ (a : V) (k : Fin 6), P a k = (a k + a (complementaryPair k)) / 2 := by
  intro V e J j P a k
  change (2⁻¹ : ℝ) * (a k + a (complementaryPair k)) = _
  ring

private theorem project_readings (D : OriginalNativeAnalyticChannel.{0,u})
    (hstar : ∀ (i : D.atlas.Chart) (z : D.atlas.Model), z ∈ D.atlas.domain i →
      let F := fun a : Fin 4 => Geometry.GG37.nativeMetricFrame D.atlas D.metric i z
        (Fin.cast D.dimension_four.symm a)
      ∀ (u : NativeAlternating D.atlas.dimension 2 (D.colour i)) (k : Fin 6),
        D.hodge.star i z u ![F (pairFirst k), F (pairSecond k)] =
          u ![F (pairFirst (complementaryPair k)), F (pairSecond (complementaryPair k))]) :
    let V := EuclideanSpace ℝ (Fin 6)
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
          P (Real.sqrt 2 • read (realAlternationLinear D.atlas.dimension 2 (D.colour i) T)) := by
  intro V e J j P i z hz F c T L read
  let a := realAlternationLinear D.atlas.dimension 2 (D.colour i) T
  ext k
  have hP : ∀ (v : V) (k : Fin 6), P v k = (v k + v (complementaryPair k)) / 2 :=
    projection_value
  rw [hP]
  let s := fun k => ![F (pairFirst k), F (pairSecond k)]
  have hs : D.hodge.star i z a (s k) = a (s (complementaryPair k)) := hstar i z hz a k
  change L (Real.sqrt 2 • ((1 / 2 : ℝ) • (a (s k) + D.hodge.star i z a (s k)))) =
    (Real.sqrt 2 * L (a (s k)) + Real.sqrt 2 * L (a (s (complementaryPair k)))) / 2
  rw [hs]
  dsimp only [L]
  rw [map_smul, map_smul, map_add, inner_smul_right, inner_smul_right, inner_add_right]
  ring

theorem native_star_and_projected_six_readings :
  ∀ (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) [NeZero n]
    (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
    (hAb : EndpointIndexContracts.AbelianBoundary S) (pos : PositiveNormalConvention S)
    (anchor : Circle) (hn : 0 < n) (w : Paired x d n S hn anchor)
    (hR : ReductionEndCondition S.bundle S.normalReduction)
    {reducible : Bool → Prop}
    (hphi : KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions S reducible)
    (mu : Bool → ℝ), 2 < n →
    let CC := clearChannel x d n S hS hAb pos anchor hn w hR hphi mu
    (∀ (i : CC.atlas.Chart) (z : CC.atlas.Model), z ∈ CC.atlas.domain i →
      let F := fun a : Fin 4 => Geometry.GG37.nativeMetricFrame CC.atlas CC.metric i z
        (Fin.cast CC.dimension_four.symm a)
      ∀ (u : NativeAlternating CC.atlas.dimension 2 (CC.colour i)) (k : Fin 6),
        CC.hodge.star i z u ![F (pairFirst k), F (pairSecond k)] =
          u ![F (pairFirst (complementaryPair k)), F (pairSecond (complementaryPair k))]) ∧
    (let V := EuclideanSpace ℝ (Fin 6)
    let e := Function.Involutive.toPerm complementaryPair (by intro i; fin_cases i <;> rfl)
    let J : V ≃ₗᵢ[ℝ] V := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ e
    let j := J.toContinuousLinearEquiv.toContinuousLinearMap
    let P := (2⁻¹ : ℝ) • (ContinuousLinearMap.id ℝ V + j)
    ∀ (i : CC.atlas.Chart) (z : CC.atlas.Model), z ∈ CC.atlas.domain i →
      let F := fun a : Fin 4 => Geometry.GG37.nativeMetricFrame CC.atlas CC.metric i z
        (Fin.cast CC.dimension_four.symm a)
      ∀ (c : EuclideanSpace ℝ (Fin 3)) (T : NativeOrdered CC.atlas.dimension 2 (CC.colour i)),
        let L := fun b : CC.colour i =>
          inner ℝ c (Geometry.GG37.nativeColour CC.atlas CC.colour CC.adjoint i b)
        let read := fun a : NativeAlternating CC.atlas.dimension 2 (CC.colour i) =>
          (WithLp.toLp 2 (fun k => L (a ![F (pairFirst k), F (pairSecond k)])) : V)
        read (Knot036.Cutoff.project CC.metric CC.hodge i z T).2 =
          P (Real.sqrt 2 • read (realAlternationLinear CC.atlas.dimension 2 (CC.colour i) T))) := by
  intro x d n _ S hS hAb pos anchor hn w hR reducible hphi mu h3 CC
  suffices hstar : ∀ (i : CC.atlas.Chart) (z : CC.atlas.Model), z ∈ CC.atlas.domain i →
      let F := fun a : Fin 4 => Geometry.GG37.nativeMetricFrame CC.atlas CC.metric i z
        (Fin.cast CC.dimension_four.symm a)
      ∀ (u : NativeAlternating CC.atlas.dimension 2 (CC.colour i)) (k : Fin 6),
        CC.hodge.star i z u ![F (pairFirst k), F (pairSecond k)] =
          u ![F (pairFirst (complementaryPair k)), F (pairSecond (complementaryPair k))] from
    ⟨hstar, project_readings CC hstar⟩
  intro i z hz F u k
  let _ : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
    Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
  let A := w.Q.D7.native
  let g := w.Q.D8.metric
  let V := selectedFibre x d n S hS hAb anchor hn w.Q.D7
  let e := Geometry.GG37.nativeMetricFrame A g i z
  have ht := normalized_frame (g.tensor i z) e (Geometry.GG37.nativeMetricFrameCLE A g i z hz)
    (Geometry.GG37.nativeMetricFrameCLE_apply_basis A g i z hz)
    (Geometry.GG37.nativeMetricFrame_positive_Gram A g i z hz).1
    (Geometry.GG37.nativeMetricFrame_orthonormal A g i z hz) u
  have ha := Knot036.Added.selected_star x d n S hn w.Q.g w.Q.D7 w.Q.D8 V i z u
  have h0 := congrArg (fun t => actualTwoFormFrameCoefficient t e) ha
  k036_done congrFun (h0.trans ht) k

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
    (∀ (i : CC.atlas.Chart) (z : CC.atlas.Model), z ∈ CC.atlas.domain i →
      let F := fun a : Fin 4 => Geometry.GG37.nativeMetricFrame CC.atlas CC.metric i z
        (Fin.cast CC.dimension_four.symm a)
      ∀ (u : NativeAlternating CC.atlas.dimension 2 (CC.colour i)) (k : Fin 6),
        CC.hodge.star i z u ![F (pairFirst k), F (pairSecond k)] =
          u ![F (pairFirst (complementaryPair k)), F (pairSecond (complementaryPair k))]) ∧
    (let V := EuclideanSpace ℝ (Fin 6)
    let e := Function.Involutive.toPerm complementaryPair (by intro i; fin_cases i <;> rfl)
    let J : V ≃ₗᵢ[ℝ] V := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ e
    let j := J.toContinuousLinearEquiv.toContinuousLinearMap
    let P := (2⁻¹ : ℝ) • (ContinuousLinearMap.id ℝ V + j)
    ∀ (i : CC.atlas.Chart) (z : CC.atlas.Model), z ∈ CC.atlas.domain i →
      let F := fun a : Fin 4 => Geometry.GG37.nativeMetricFrame CC.atlas CC.metric i z
        (Fin.cast CC.dimension_four.symm a)
      ∀ (c : EuclideanSpace ℝ (Fin 3)) (T : NativeOrdered CC.atlas.dimension 2 (CC.colour i)),
        let L := fun b : CC.colour i =>
          inner ℝ c (Geometry.GG37.nativeColour CC.atlas CC.colour CC.adjoint i b)
        let read := fun a : NativeAlternating CC.atlas.dimension 2 (CC.colour i) =>
          (WithLp.toLp 2 (fun k => L (a ![F (pairFirst k), F (pairSecond k)])) : V)
        read (Knot036.Cutoff.project CC.metric CC.hodge i z T).2 =
          P (Real.sqrt 2 • read (realAlternationLinear CC.atlas.dimension 2 (CC.colour i) T))) := native_star_and_projected_six_readings.{u}

end KnotHolonomy.ProofExecution20261113.OriginalNativeStarAndProjectedSixReadings
