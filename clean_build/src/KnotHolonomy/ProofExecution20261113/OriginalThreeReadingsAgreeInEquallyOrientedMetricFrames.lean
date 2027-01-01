import KnotHolonomy.ProofExecution20261113.OriginalTwoAndThreeFormReadingsPreserveTheirSquaredNorms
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

open KnotHolonomy.ProofExecution20261113

namespace KnotHolonomy.ProofExecution20261113.OriginalThreeReadingsAgreeInEquallyOrientedMetricFrames

open private wedge_slots from SignedWedge036

/- Use the same coordinate determinant as the native chart orientation.
   Only its sign relative to the second frame enters the proof. -/
private theorem basis_of_orientation (e f : Fin 4 → Plane)
    (refBasis : Module.Basis (Fin 4) ℝ Plane)
    (hor : 0 < refBasis.det e * refBasis.det f) :
    ∃ B : Module.Basis (Fin 4) ℝ Plane, ⇑B = e := by
  have hn : refBasis.det e ≠ 0 := by
    intro hz
    rw [hz, zero_mul] at hor
    exact lt_irrefl _ hor
  obtain ⟨hli, hs⟩ := (refBasis.is_basis_iff_det (v := e)).mpr (isUnit_iff_ne_zero.mpr hn)
  exact ⟨Module.Basis.mk hli hs.ge, Module.Basis.coe_mk _ _⟩

/- R is indexed by the new vector first, whereas Basis.toMatrix
   contains one new vector in each column. -/
private theorem transition_rows (B : Module.Basis (Fin 4) ℝ Plane)
    (e f : Fin 4 → Plane) (he : ⇑B = e) :
    ∀ i, f i = ∑ j, (B.toMatrix f).transpose i j • e j := by
  intro i
  rw [← he]
  exact (B.sum_repr (f i)).symm

private theorem right_coefficient (G : Plane →L[ℝ] Plane →L[ℝ] ℝ)
    (e f : Fin 4 → Plane) (R : Matrix (Fin 4) (Fin 4) ℝ)
    (he : ∀ i j, G (e i) (e j) = if i = j then 1 else 0)
    (hR : ∀ i, f i = ∑ j, R i j • e j) (k i : Fin 4) :
    G (e k) (f i) = R i k := by
  rw [hR, map_sum]
  simp only [map_smul, smul_eq_mul, he]
  simp [mul_ite]

private theorem metric_rows (G : Plane →L[ℝ] Plane →L[ℝ] ℝ)
    (e f : Fin 4 → Plane) (R : Matrix (Fin 4) (Fin 4) ℝ)
    (he : ∀ i j, G (e i) (e j) = if i = j then 1 else 0)
    (hf : ∀ i j, G (f i) (f j) = if i = j then 1 else 0)
    (hR : ∀ i, f i = ∑ j, R i j • e j) :
    R * R.transpose = 1 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply, ← hf i j]
  have expand : G (f i) = ∑ k, R i k • G (e k) := by
    rw [hR, map_sum]
    simp only [map_smul]
  rw [expand, _root_.sum_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [_root_.smul_apply, smul_eq_mul, right_coefficient G e f R he hR]
  rfl

private theorem metric_columns (R : Matrix (Fin 4) (Fin 4) ℝ)
    (h : R * R.transpose = 1) :
    ∀ j k, ∑ i, R i j * R i k = if j = k then 1 else 0 := by
  have ht : R.transpose * R = 1 := mul_eq_one_comm.mp h
  intro j k
  have entry := congrArg (fun T : Matrix (Fin 4) (Fin 4) ℝ => T j k) ht
  simpa only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] using entry

/- Every real top form, including a coordinate determinant, has the
   same change of frame factor. This also fixes the order of R. -/
private theorem top_factor (W : Plane [⋀^Fin 4]→ₗ[ℝ] ℝ)
    (B : Module.Basis (Fin 4) ℝ Plane) (e f : Fin 4 → Plane) (he : ⇑B = e) :
    W f = W e * (B.toMatrix f).transpose.det := by
  have eq : W f = W B * B.det f :=
    congrArg (fun A : Plane [⋀^Fin 4]→ₗ[ℝ] ℝ => A f) (W.eq_smul_basis_det B)
  rw [he, Module.Basis.det_apply] at eq
  rw [Matrix.det_transpose]
  exact eq

private theorem transition_positive (refBasis B : Module.Basis (Fin 4) ℝ Plane)
    (e f : Fin 4 → Plane) (he : ⇑B = e) (hor : 0 < refBasis.det e * refBasis.det f) :
    0 < (B.toMatrix f).transpose.det := by
  rw [top_factor refBasis.det B e f he, ← mul_assoc] at hor
  exact pos_of_mul_pos_right hor (mul_self_nonneg _)

private theorem determinant_one (R : Matrix (Fin 4) (Fin 4) ℝ)
    (h : R * R.transpose = 1) (hp : 0 < R.det) :
    R.det = 1 := by
  have hh := congrArg Matrix.det h
  rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at hh
  have hz : (R.det - 1) * (R.det + 1) = 0 := by
    calc
      _ = R.det * R.det - 1 := by ring
      _ = 0 := by rw [hh, sub_self]
  exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_right (ne_of_gt (by positivity)))

private theorem oriented_transition (G : Plane →L[ℝ] Plane →L[ℝ] ℝ)
    (e f : Fin 4 → Plane)
    (he : ∀ i j, G (e i) (e j) = if i = j then 1 else 0)
    (hf : ∀ i j, G (f i) (f j) = if i = j then 1 else 0)
    (refBasis : Module.Basis (Fin 4) ℝ Plane)
    (hor : 0 < refBasis.det e * refBasis.det f) :
    ∃ R : Matrix (Fin 4) (Fin 4) ℝ,
      (∀ i, f i = ∑ j, R i j • e j) ∧
      (∀ j k, ∑ i, R i j * R i k = if j = k then 1 else 0) ∧
      R.det = 1 ∧
      ∀ W : Plane [⋀^Fin 4]→ₗ[ℝ] ℝ, W f = W e * R.det := by
  obtain ⟨B, hB⟩ := basis_of_orientation e f refBasis hor
  let R := (B.toMatrix f).transpose
  have rows := transition_rows B e f hB
  have orth := metric_rows G e f R he hf rows
  have pos := transition_positive refBasis B e f hB hor
  exact ⟨R, rows, metric_columns R orth, determinant_one R orth pos,
    fun W => top_factor W B e f hB⟩

/- Projection to the real part precedes the wedge. For arbitrary
   complex coefficients the real part of the unprojected wedge
   would also contain products of imaginary components. -/
private def projected (b : Plane [⋀^Fin 2]→L[ℝ] ℂ) : Plane [⋀^Fin 2]→L[ℝ] ℂ :=
  (Complex.ofRealCLM.comp Complex.reCLM).compContinuousAlternatingMap b

private theorem projected_apply (b : Plane [⋀^Fin 2]→L[ℝ] ℂ) (v : Fin 2 → Plane) :
    projected b v = ((b v).re : ℂ) := by
  rfl

private def square_form (b : Plane [⋀^Fin 2]→L[ℝ] ℂ) : Plane [⋀^Fin 4]→ₗ[ℝ] ℝ :=
  (Complex.reCLM.compContinuousAlternatingMap
    (SC03.complexWedge₂₂ (projected b) (projected b))).toAlternatingMap

private theorem square_components (b : Plane [⋀^Fin 2]→L[ℝ] ℂ) (e : Fin 4 → Plane) :
    let s := fun k => (b ![e (pairFirst k),e (pairSecond k)]).re
    square_form b e = ∑ k, s k * s (complementaryPair k) := by
  intro s
  change (SC03.complexWedge₂₂ (projected b) (projected b) e).re = _
  rw [wedge_slots]
  change Complex.reCLM (∑ k : Fin 6, projected b ![e (pairFirst k), e (pairSecond k)] *
    projected b ![e (pairFirst (complementaryPair k)), e (pairSecond (complementaryPair k))]) = _
  rw [map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [Complex.reCLM_apply, projected_apply, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, mul_zero, sub_zero, s]

private theorem permutation_pairing (s : Fin 6 → ℝ) :
    let V := EuclideanSpace ℝ (Fin 6)
    let p := Function.Involutive.toPerm complementaryPair (by intro i; fin_cases i <;> rfl)
    let J : V ≃ₗᵢ[ℝ] V := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ p
    let a : V := WithLp.toLp 2 s
    inner ℝ a (J a) = ∑ k, s k * s (complementaryPair k) := by
  intro V p J a
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Real.inner_apply]
  rfl

private theorem square_reading (b : Plane [⋀^Fin 2]→L[ℝ] ℂ) (e : Fin 4 → Plane) :
    let V := EuclideanSpace ℝ (Fin 6)
    let p := Function.Involutive.toPerm complementaryPair (by intro i; fin_cases i <;> rfl)
    let J : V ≃ₗᵢ[ℝ] V := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ p
    let a : V := WithLp.toLp 2 (fun k => (b ![e (pairFirst k),e (pairSecond k)]).re)
    inner ℝ a (J a) = square_form b e := by
  intro V p J a
  exact (permutation_pairing (fun k => (b ![e (pairFirst k),e (pairSecond k)]).re)).trans
    (square_components b e).symm

private theorem pairing_preserved (e f : Fin 4 → Plane)
    (R : Matrix (Fin 4) (Fin 4) ℝ)
    (hd : R.det = 1)
    (hw : ∀ W : Plane [⋀^Fin 4]→ₗ[ℝ] ℝ, W f = W e * R.det)
    (b : Plane [⋀^Fin 2]→L[ℝ] ℂ) :
    let V := EuclideanSpace ℝ (Fin 6)
    let p := Function.Involutive.toPerm complementaryPair (by intro i; fin_cases i <;> rfl)
    let J : V ≃ₗᵢ[ℝ] V := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ p
    let r := fun g : Fin 4 → Plane =>
      (WithLp.toLp 2 (fun k => (b ![g (pairFirst k),g (pairSecond k)]).re) : V)
    inner ℝ (r f) (J (r f)) = inner ℝ (r e) (J (r e)) := by
  intro V p J r
  have h := hw (square_form b)
  rw [hd, mul_one] at h
  exact (square_reading b f).trans (h.trans (square_reading b e).symm)

theorem three_readings_agree_in_equally_oriented_metric_frames :
  ∀ (G : Plane →L[ℝ] Plane →L[ℝ] ℝ) (e f : Fin 4 → Plane),
    (∀ i j, G (e i) (e j) = if i = j then 1 else 0) →
    (∀ i j, G (f i) (f j) = if i = j then 1 else 0) →
    let refBasis := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
    0 < refBasis.det e * refBasis.det f →
    let V := EuclideanSpace ℝ (Fin 6)
    let p := Function.Involutive.toPerm complementaryPair (by intro i; fin_cases i <;> rfl)
    let J : V ≃ₗᵢ[ℝ] V := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ p
    let r := fun (a : Plane [⋀^Fin 2]→L[ℝ] ℂ) (g : Fin 4 → Plane) =>
      (WithLp.toLp 2 (fun k => (a ![g (pairFirst k),g (pairSecond k)]).re) : V)
    ∀ (b b' : Plane [⋀^Fin 2]→L[ℝ] ℂ) (d : Plane [⋀^Fin 3]→L[ℝ] ℂ),
      inner ℝ (r b f) (J (r b f)) = inner ℝ (r b e) (J (r b e)) ∧
      ‖r b f - r b' f‖ ^ 2 = ‖r b e - r b' e‖ ^ 2 ∧
      (∑ i : Fin 4, ‖d (i.removeNth f)‖ ^ 2) = ∑ i : Fin 4, ‖d (i.removeNth e)‖ ^ 2 := by
  intro G e f he hf refBasis hor V p J r
  obtain ⟨R, hR, hcol, hd, hw⟩ := oriented_transition G e f he hf refBasis hor
  have norms :=
    OriginalTwoAndThreeFormReadingsPreserveTheirSquaredNorms.two_and_three_form_readings_preserve_their_squared_norms
      e f R hR hcol
  intro b b' d
  exact ⟨pairing_preserved e f R hd hw b, norms b b' d⟩

private theorem checkedExpected :
  ∀ (G : Plane →L[ℝ] Plane →L[ℝ] ℝ) (e f : Fin 4 → Plane),
    (∀ i j, G (e i) (e j) = if i = j then 1 else 0) →
    (∀ i j, G (f i) (f j) = if i = j then 1 else 0) →
    let refBasis := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
    0 < refBasis.det e * refBasis.det f →
    let V := EuclideanSpace ℝ (Fin 6)
    let p := Function.Involutive.toPerm complementaryPair (by intro i; fin_cases i <;> rfl)
    let J : V ≃ₗᵢ[ℝ] V := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ p
    let r := fun (a : Plane [⋀^Fin 2]→L[ℝ] ℂ) (g : Fin 4 → Plane) =>
      (WithLp.toLp 2 (fun k => (a ![g (pairFirst k),g (pairSecond k)]).re) : V)
    ∀ (b b' : Plane [⋀^Fin 2]→L[ℝ] ℂ) (d : Plane [⋀^Fin 3]→L[ℝ] ℂ),
      inner ℝ (r b f) (J (r b f)) = inner ℝ (r b e) (J (r b e)) ∧
      ‖r b f - r b' f‖ ^ 2 = ‖r b e - r b' e‖ ^ 2 ∧
      (∑ i : Fin 4, ‖d (i.removeNth f)‖ ^ 2) = ∑ i : Fin 4, ‖d (i.removeNth e)‖ ^ 2 := three_readings_agree_in_equally_oriented_metric_frames

end KnotHolonomy.ProofExecution20261113.OriginalThreeReadingsAgreeInEquallyOrientedMetricFrames
