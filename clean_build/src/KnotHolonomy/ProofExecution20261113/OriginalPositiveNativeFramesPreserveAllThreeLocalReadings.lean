import GaugeShift
import TraceRowsDecay036
import ScaledFirst036
import KnotHolonomy.ProofExecution20261113.OriginalThreeReadingsAgreeInEquallyOrientedMetricFrames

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

open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment SourceActualTwoCapGluing001
  SourceActualTwoCapCompact001 SourceActualTwoCapShrunkCover
open KnotHolonomy.ContractRevision20261111.SourceActualTwoCapMeasureTransport001
open KnotHolonomy.ContractRevision20261020.PositiveWeightSupply
open KnotHolonomy.P002I02 KnotHolonomy.P036OriginalNativePhysicalCore
open Geometry.GG02 Geometry.GG02.NormalizedFamily809 Geometry.GG41Original GG28Construction
open P037SameWitness

attribute [local instance] KnotHolonomy.P002I02.originalAmbientMeasurableSpace
  KnotHolonomy.P002I02.originalAmbientBorelSpace

namespace KnotHolonomy.ProofExecution20261113.OriginalPositiveNativeFramesPreserveAllThreeLocalReadings

universe u

/- The columns, not the rows, of the basis matrix are coordinates of
   the metric frame. Keep the coordinate calculation independent of the
   chart and of any choices involved in the atlas construction. -/
section Coordinates

variable (B : Module.Basis (Fin 4) ℝ Plane)
    (G : Plane →L[ℝ] Plane →L[ℝ] ℝ)
    (f : Fin 4 → Plane)

private theorem expand_frame_vector (a : Fin 4) :
    f a = ∑ j, B.toMatrix f j a • B j := by
  exact (B.sum_repr (f a)).symm

private theorem expand_metric_covector (a : Fin 4) :
    G (f a) = ∑ j, B.toMatrix f j a • G (B j) := by
  calc
    G (f a) = G (∑ j, B.toMatrix f j a • B j) :=
      congrArg G (expand_frame_vector B f a)
    _ = ∑ j, B.toMatrix f j a • G (B j) := by
      rw [map_sum]
      simp only [map_smul]

/- The first product in the Gram identity has one frame argument
   and one argument still in the reference basis. -/
private theorem mixed_metric_entry (a j : Fin 4) :
    ((B.toMatrix f).transpose * SourcePositiveMetricGram.metricGram B G) a j =
      G (f a) (B j) := by
  rw [Matrix.mul_apply, expand_metric_covector B G f a, _root_.sum_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Matrix.transpose_apply, _root_.smul_apply, smul_eq_mul]
  rfl

private theorem metric_in_frame (a b : Fin 4) :
    ((B.toMatrix f).transpose * SourcePositiveMetricGram.metricGram B G *
      B.toMatrix f) a b = G (f a) (f b) := by
  calc
    _ = ∑ j, G (f a) (B j) * B.toMatrix f j b := by
      rw [Matrix.mul_apply]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [mixed_metric_entry B G f a j]
    _ = G (f a) (∑ j, B.toMatrix f j b • B j) := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_smul, smul_eq_mul, mul_comm]
    _ = G (f a) (f b) := congrArg (G (f a)) (expand_frame_vector B f b).symm

private theorem positive_orthonormal_columns
    (h : 0 < (B.toMatrix f).det ∧
      (B.toMatrix f).transpose * SourcePositiveMetricGram.metricGram B G *
        B.toMatrix f = 1) :
    0 < B.det f ∧
      ∀ a b, G (f a) (f b) = if a = b then 1 else 0 := by
  constructor
  · rw [Module.Basis.det_apply]
    exact h.1
  · intro a b
    rw [← metric_in_frame B G f a b, h.2, Matrix.one_apply]

end Coordinates

/- Keep the real six coordinates and the complex three-form norm
   separate. The exterior derivative is read with its full norm, even
   when only the real part of the two-form is being compared. -/
private theorem specialize_readings
    (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (J : V ≃ₗᵢ[ℝ] V)
    (r : (Plane [⋀^Fin 2]→L[ℝ] ℂ) → (Fin 4 → Plane) → V)
    (e f : Fin 4 → Plane)
    (h : ∀ (a a' : Plane [⋀^Fin 2]→L[ℝ] ℂ) (d : Plane [⋀^Fin 3]→L[ℝ] ℂ),
      inner ℝ (r a f) (J (r a f)) = inner ℝ (r a e) (J (r a e)) ∧
      ‖r a f - r a' f‖ ^ 2 = ‖r a e - r a' e‖ ^ 2 ∧
      (∑ j : Fin 4, ‖d (j.removeNth f)‖ ^ 2) =
        ∑ j : Fin 4, ‖d (j.removeNth e)‖ ^ 2)
    (a a' : Plane [⋀^Fin 2]→L[ℝ] ℂ) (d : Plane [⋀^Fin 3]→L[ℝ] ℂ) :
    let A := r a
    let A' := r a'
    let err := fun g => ∑ j : Fin 4, ‖d (j.removeNth g)‖ ^ 2
    inner ℝ (A f) (J (A f)) = inner ℝ (A e) (J (A e)) ∧
    ‖A f - A' f‖ ^ 2 = ‖A e - A' e‖ ^ 2 ∧
    err f = err e ∧
    ∀ (v w : V) (D : ℝ), A e = v → A' e = w → err e ≤ D →
      inner ℝ (A f) (J (A f)) = inner ℝ v (J v) ∧
      ‖A f - A' f‖ ^ 2 = ‖v - w‖ ^ 2 ∧
      err f ≤ D := by
  intro A A' err
  obtain ⟨hQ, hdiff, hder⟩ := h a a' d
  refine ⟨hQ, hdiff, hder, ?_⟩
  intro v w D hv hw hd
  subst v
  subst w
  exact ⟨hQ, hdiff, hder.trans_le hd⟩

/- At a fixed chart point the input frame may depend on both forms.
   Neither a field of frames nor a measurable choice is used. -/

theorem positive_native_frames_preserve_all_three_local_readings :
  ∀ (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) [NeZero n]
    (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
    (hAb : EndpointIndexContracts.AbelianBoundary S) (pos : PositiveNormalConvention S)
    (anchor : Circle) (hn : 0 < n) (w : Paired x d n S hn anchor)
    (hR : ReductionEndCondition S.bundle S.normalReduction)
    {reducible : Bool → Prop}
    (hphi : KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions S reducible)
    (mu : Bool → ℝ),
    let CC := clearChannel x d n S hS hAb pos anchor hn w hR hphi mu
    ∀ (i : CC.atlas.Chart) (z : CC.atlas.Model), z ∈ CC.atlas.domain i →
      let F := fun b : Fin 4 =>
        Geometry.GG37.nativeMetricFrame CC.atlas CC.metric i z
          (Fin.cast CC.dimension_four.symm b)
      let refBasis := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
      let G := CC.metric.tensor i z
      0 < refBasis.det F ∧
      (∀ a b, G (F a) (F b) = if a = b then 1 else 0) ∧
      ∀ e : Fin 4 → Plane,
        (∀ a b, G (e a) (e b) = if a = b then 1 else 0) →
        0 < refBasis.det e →
        let V := EuclideanSpace ℝ (Fin 6)
        let p := Function.Involutive.toPerm complementaryPair (by intro j; fin_cases j <;> rfl)
        let J : V ≃ₗᵢ[ℝ] V := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ p
        ∀ β β' : InvariantForm CC.atlas 2,
          let R := fun (α : InvariantForm CC.atlas 2) (f : Fin 4 → Plane) =>
            (WithLp.toLp 2 (fun k => (α.coefficient i z
              ![f (pairFirst k), f (pairSecond k)]).re) : V)
          let err := fun f => ∑ j : Fin 4,
            ‖(derivForm β).coefficient i z (j.removeNth f)‖ ^ 2
          inner ℝ (R β F) (J (R β F)) = inner ℝ (R β e) (J (R β e)) ∧
          ‖R β F - R β' F‖ ^ 2 = ‖R β e - R β' e‖ ^ 2 ∧
          err F = err e ∧
          ∀ (v w : V) (D : ℝ), R β e = v → R β' e = w → err e ≤ D →
            inner ℝ (R β F) (J (R β F)) = inner ℝ v (J v) ∧
            ‖R β F - R β' F‖ ^ 2 = ‖v - w‖ ^ 2 ∧
            err F ≤ D := by
  intro x d n _ S hS hAb pos anchor hn w hR reducible hphi mu CC
    i z hz F refBasis G
  let _ : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
    Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
  let A := w.Q.D7.native
  let g := w.Q.D8.metric
  have hnative := Geometry.GG37.nativeMetricFrame_positive_Gram A g i z hz
  have hf := positive_orthonormal_columns refBasis G F hnative
  refine ⟨hf.1, hf.2, ?_⟩
  intro e he hp V p J β β' R err
  have hor : 0 < refBasis.det e * refBasis.det F := mul_pos hp hf.1
  have invariant :=
    OriginalThreeReadingsAgreeInEquallyOrientedMetricFrames.three_readings_agree_in_equally_oriented_metric_frames
      G e F he hf.2 hor
  let r := fun (a : Plane [⋀^Fin 2]→L[ℝ] ℂ) (f : Fin 4 → Plane) =>
    (WithLp.toLp 2 (fun k => (a ![f (pairFirst k), f (pairSecond k)]).re) : V)
  exact specialize_readings V J r e F invariant
    (β.coefficient i z) (β'.coefficient i z) ((derivForm β).coefficient i z)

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
    ∀ (i : CC.atlas.Chart) (z : CC.atlas.Model), z ∈ CC.atlas.domain i →
      let F := fun b : Fin 4 =>
        Geometry.GG37.nativeMetricFrame CC.atlas CC.metric i z
          (Fin.cast CC.dimension_four.symm b)
      let refBasis := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
      let G := CC.metric.tensor i z
      0 < refBasis.det F ∧
      (∀ a b, G (F a) (F b) = if a = b then 1 else 0) ∧
      ∀ e : Fin 4 → Plane,
        (∀ a b, G (e a) (e b) = if a = b then 1 else 0) →
        0 < refBasis.det e →
        let V := EuclideanSpace ℝ (Fin 6)
        let p := Function.Involutive.toPerm complementaryPair (by intro j; fin_cases j <;> rfl)
        let J : V ≃ₗᵢ[ℝ] V := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ p
        ∀ β β' : InvariantForm CC.atlas 2,
          let R := fun (α : InvariantForm CC.atlas 2) (f : Fin 4 → Plane) =>
            (WithLp.toLp 2 (fun k => (α.coefficient i z
              ![f (pairFirst k), f (pairSecond k)]).re) : V)
          let err := fun f => ∑ j : Fin 4,
            ‖(derivForm β).coefficient i z (j.removeNth f)‖ ^ 2
          inner ℝ (R β F) (J (R β F)) = inner ℝ (R β e) (J (R β e)) ∧
          ‖R β F - R β' F‖ ^ 2 = ‖R β e - R β' e‖ ^ 2 ∧
          err F = err e ∧
          ∀ (v w : V) (D : ℝ), R β e = v → R β' e = w → err e ≤ D →
            inner ℝ (R β F) (J (R β F)) = inner ℝ v (J v) ∧
            ‖R β F - R β' F‖ ^ 2 = ‖v - w‖ ^ 2 ∧
            err F ≤ D := positive_native_frames_preserve_all_three_local_readings.{u}

end KnotHolonomy.ProofExecution20261113.OriginalPositiveNativeFramesPreserveAllThreeLocalReadings
