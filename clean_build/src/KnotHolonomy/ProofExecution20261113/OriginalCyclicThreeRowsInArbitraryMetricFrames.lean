import KnotHolonomy.ProofExecution20261113.OriginalTwoAndThreeFormReadingsPreserveTheirSquaredNorms
import NativeSites036
import TwistedMatrix
import ActualJacobian
import SaturatedSets
import K036RetainedPhysical
import P043GlobalOriginalCylinderOutgoingCoreReadback
import P043SourceIncomingCanonicalReadPrefix
import NeutralSpace036

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 18000
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 300000

open Set Filter Topology MeasureTheory Function
open scoped Topology ContDiff RealInnerProductSpace
open Knot036.Chart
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
open KnotHolonomy.ContractRevision20261020.PositiveWeightSupply
open KnotHolonomy.ContractRevision20261110.SourceActualTwoCapShrunkCover
open KnotHolonomy.ContractRevision20261111.SourceActualTwoCapMeasureTransport001
open SourceActualTwoCapSmooth001 SourceActualCapAttachment SourceOpenCollarGluing SourceActualTwoCapDivisor001
open Geometry.GG06 Geometry.GG06.Rescue809 OriginalFrame809 NormalizedFamily809

open Manifold KnotHolonomy.Unknotting.KnotType
open scoped Manifold
open KnotHolonomy.Dots.Development.SingularAnalysis

open Geometry.GG41Original
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open KnotHolonomy.P002I02 KnotHolonomy.P036OriginalNativePhysicalCore

attribute [local instance] KnotHolonomy.P002I02.originalAmbientMeasurableSpace
  KnotHolonomy.P002I02.originalAmbientBorelSpace

open GG08Reentry1029 GG08Reentry1032

open scoped InnerProductSpace
open P053N12OriginalChannelDifferential P039OriginalChannelDensity P043ChannelMeasureTransport

namespace KnotHolonomy.ProofExecution20261113.OriginalCyclicThreeRowsInArbitraryMetricFrames

/- Evaluation in the second slot extracts each coefficient. This
   needs no determinant sign, symmetry or background Euclidean metric. -/
private theorem metricIndependent (G : Plane →L[ℝ] Plane →L[ℝ] ℝ)
    (e : Fin 4 → Plane)
    (he : ∀ i j, G (e i) (e j) = if i = j then 1 else 0) :
    LinearIndependent ℝ e := by
  refine Fintype.linearIndependent_iff.mpr ?_
  intro c h i
  have hzero := congrArg (G (e i)) h
  rw [map_sum, map_zero] at hzero
  simp only [map_smul, smul_eq_mul, he] at hzero
  simpa [mul_ite] using hzero

private theorem metricBasis (G : Plane →L[ℝ] Plane →L[ℝ] ℝ)
    (e : Fin 4 → Plane)
    (he : ∀ i j, G (e i) (e j) = if i = j then 1 else 0) :
    ∃ B : Module.Basis (Fin 4) ℝ Plane, ⇑B = e := by
  have hi := metricIndependent G e he
  have hd : Fintype.card (Fin 4) = Module.finrank ℝ Plane :=
    (finrank_euclideanSpace (𝕜 := ℝ) (ι := Fin 4)).symm
  exact ⟨basisOfLinearIndependentOfCardEqFinrank hi hd,
    coe_basisOfLinearIndependentOfCardEqFinrank hi hd⟩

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

private theorem metricTransition (G : Plane →L[ℝ] Plane →L[ℝ] ℝ)
    (e f : Fin 4 → Plane)
    (he : ∀ i j, G (e i) (e j) = if i = j then 1 else 0)
    (hf : ∀ i j, G (f i) (f j) = if i = j then 1 else 0) :
    ∃ R : Matrix (Fin 4) (Fin 4) ℝ,
      (∀ i, f i = ∑ j, R i j • e j) ∧
      (∀ j k, ∑ i, R i j * R i k = if j = k then 1 else 0) := by
  obtain ⟨B, hB⟩ := metricBasis G e he
  let R := (B.toMatrix f).transpose
  have hR := transition_rows B e f hB
  exact ⟨R, hR, metric_columns R (metric_rows G e f R he hf hR)⟩

/- Two slots have the opposite sign from the increasing complement.
   Keep the signed values until after taking a norm. -/
private def cyclic (d : Plane [⋀^Fin 3]→L[ℝ] ℂ) (e : Fin 4 → Plane) : Fin 4 → ℂ :=
  ![d ![e 1,e 2,e 3],d ![e 0,e 3,e 2],d ![e 0,e 1,e 3],d ![e 0,e 2,e 1]]

private theorem reverseLast (d : Plane [⋀^Fin 3]→L[ℝ] ℂ) (x y z : Plane) :
    d ![x,z,y] = -d ![x,y,z] := by
  have swap : (![x,y,z] : Fin 3 → Plane) ∘ Equiv.swap 1 2 = ![x,z,y] := by
    funext i
    fin_cases i <;> rfl
  rw [← swap]
  exact d.map_swap (v := ![x,y,z]) (i := 1) (j := 2) (by decide)

private theorem cyclicNorm (d : Plane [⋀^Fin 3]→L[ℝ] ℂ) (e : Fin 4 → Plane)
    (j : Fin 4) :
    ‖cyclic d e j‖ = ‖d (j.removeNth e)‖ := by
  fin_cases j
  · have h : (0 : Fin 4).removeNth e = ![e 1,e 2,e 3] := by
      funext k
      fin_cases k <;> rfl
    change ‖d ![e 1,e 2,e 3]‖ = ‖d ((0 : Fin 4).removeNth e)‖
    rw [h]
  · have h : (1 : Fin 4).removeNth e = ![e 0,e 2,e 3] := by
      funext k
      fin_cases k <;> rfl
    change ‖d ![e 0,e 3,e 2]‖ = ‖d ((1 : Fin 4).removeNth e)‖
    rw [h, reverseLast d (e 0) (e 2) (e 3), norm_neg]
  · have h : (2 : Fin 4).removeNth e = ![e 0,e 1,e 3] := by
      funext k
      fin_cases k <;> rfl
    change ‖d ![e 0,e 1,e 3]‖ = ‖d ((2 : Fin 4).removeNth e)‖
    rw [h]
  · have h : (3 : Fin 4).removeNth e = ![e 0,e 1,e 2] := by
      funext k
      fin_cases k <;> rfl
    change ‖d ![e 0,e 2,e 1]‖ = ‖d ((3 : Fin 4).removeNth e)‖
    rw [h, reverseLast d (e 0) (e 1) (e 2), norm_neg]

private theorem cyclicEnergy (d : Plane [⋀^Fin 3]→L[ℝ] ℂ) (e : Fin 4 → Plane) :
    (∑ j : Fin 4, ‖cyclic d e j‖ ^ 2) = ∑ j : Fin 4, ‖d (j.removeNth e)‖ ^ 2 := by
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [cyclicNorm]

private theorem realEnergy (d : Plane [⋀^Fin 3]→L[ℝ] ℂ) (e : Fin 4 → Plane)
    (W : Fin 4 → ℝ) (hW : ∀ j, cyclic d e j = (W j : ℂ)) :
    (∑ j : Fin 4, ‖d (j.removeNth e)‖ ^ 2) = ∑ j : Fin 4, (W j) ^ 2 := by
  rw [← cyclicEnergy]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hW, Complex.norm_real, Real.norm_eq_abs, sq_abs]

/- The imaginary projection is real-linear. Feeding this second
   alternating form to the very same transition separates reality
   of the readings from invariance of the full complex norm. -/
private def imaginary (d : Plane [⋀^Fin 3]→L[ℝ] ℂ) : Plane [⋀^Fin 3]→L[ℝ] ℂ :=
  (Complex.ofRealCLM.comp Complex.imCLM).compContinuousAlternatingMap d

private theorem imaginaryRow (d : Plane [⋀^Fin 3]→L[ℝ] ℂ) (e : Fin 4 → Plane)
    (j : Fin 4) :
    cyclic (imaginary d) e j = ((cyclic d e j).im : ℂ) := by
  fin_cases j <;> rfl

private theorem imaginaryZero (d : Plane [⋀^Fin 3]→L[ℝ] ℂ) (e : Fin 4 → Plane)
    (W : Fin 4 → ℝ) (hW : ∀ j, cyclic d e j = (W j : ℂ)) :
    (∑ j : Fin 4, ‖imaginary d (j.removeNth e)‖ ^ 2) = 0 := by
  rw [← cyclicEnergy]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [imaginaryRow, hW, Complex.ofReal_im, Complex.ofReal_zero, norm_zero]
  exact zero_pow (by decide)

private theorem zeroComponent (a : Fin 4 → ℂ)
    (ha : (∑ j, ‖a j‖ ^ 2) = 0) (j : Fin 4) : a j = 0 := by
  have hle : ‖a j‖ ^ 2 ≤ ∑ k, ‖a k‖ ^ 2 :=
    Finset.single_le_sum (f := fun k => ‖a k‖ ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
  rw [ha] at hle
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hle (sq_nonneg _)))

private theorem recoverReal (d : Plane [⋀^Fin 3]→L[ℝ] ℂ) (f : Fin 4 → Plane)
    (h : (∑ j : Fin 4, ‖imaginary d (j.removeNth f)‖ ^ 2) = 0) :
    ∀ j, cyclic d f j = ((cyclic d f j).re : ℂ) := by
  rw [← cyclicEnergy] at h
  intro j
  have hz := zeroComponent (cyclic (imaginary d) f) h j
  rw [imaginaryRow, Complex.ofReal_eq_zero] at hz
  apply Complex.ext
  · exact (Complex.ofReal_re _).symm
  · exact hz.trans (Complex.ofReal_im _).symm

private theorem realTransport (e f : Fin 4 → Plane)
    (h : ∀ d : Plane [⋀^Fin 3]→L[ℝ] ℂ,
      (∑ j : Fin 4, ‖d (j.removeNth f)‖ ^ 2) = ∑ j : Fin 4, ‖d (j.removeNth e)‖ ^ 2)
    (d : Plane [⋀^Fin 3]→L[ℝ] ℂ)
    (W : Fin 4 → ℝ) (hW : ∀ j, cyclic d e j = (W j : ℂ)) :
    ∃ W' : Fin 4 → ℝ, (∀ j, cyclic d f j = (W' j : ℂ)) ∧
      (∑ j, (W' j) ^ 2) = ∑ j, (W j) ^ 2 := by
  have hz := (h (imaginary d)).trans (imaginaryZero d e W hW)
  let W' := fun j => (cyclic d f j).re
  have hr : ∀ j, cyclic d f j = (W' j : ℂ) := recoverReal d f hz
  refine ⟨W', hr, ?_⟩
  calc
    _ = ∑ j : Fin 4, ‖d (j.removeNth f)‖ ^ 2 := (realEnergy d f W' hr).symm
    _ = ∑ j : Fin 4, ‖d (j.removeNth e)‖ ^ 2 := h d
    _ = ∑ j, (W j) ^ 2 := realEnergy d e W hW

set_option maxHeartbeats 7500000 in

theorem cyclicThreeRowsInArbitraryMetricFrames :
  ∀ (G : Plane →L[ℝ] Plane →L[ℝ] ℝ) (e f : Fin 4 → Plane),
    (∀ i j, G (e i) (e j) = if i = j then 1 else 0) →
    (∀ i j, G (f i) (f j) = if i = j then 1 else 0) →
    (∃ R : Matrix (Fin 4) (Fin 4) ℝ,
      (∀ i, f i = ∑ j, R i j • e j) ∧
      (∀ j k, ∑ i, R i j * R i k = if j = k then 1 else 0)) ∧
    ∀ d : Plane [⋀^Fin 3]→L[ℝ] ℂ,
      ((∑ i : Fin 4, ‖d (i.removeNth f)‖ ^ 2) = ∑ i : Fin 4, ‖d (i.removeNth e)‖ ^ 2) ∧
      ∀ W : Fin 4 → ℝ,
        (∀ j : Fin 4,
          ![d ![e 1,e 2,e 3],d ![e 0,e 3,e 2],
            d ![e 0,e 1,e 3],d ![e 0,e 2,e 1]] j = (W j : ℂ)) →
        ∃ W' : Fin 4 → ℝ,
          (∀ j : Fin 4,
            ![d ![f 1,f 2,f 3],d ![f 0,f 3,f 2],
              d ![f 0,f 1,f 3],d ![f 0,f 2,f 1]] j = (W' j : ℂ)) ∧
          (∑ j : Fin 4, (W' j) ^ 2) = ∑ j : Fin 4, (W j) ^ 2 := by
  intro G e f he hf
  obtain ⟨R, hR, hcols⟩ := metricTransition G e f he hf
  have hpreserve (d : Plane [⋀^Fin 3]→L[ℝ] ℂ) :
      (∑ i : Fin 4, ‖d (i.removeNth f)‖ ^ 2) = ∑ i : Fin 4, ‖d (i.removeNth e)‖ ^ 2 :=
    (KnotHolonomy.ProofExecution20261113.OriginalTwoAndThreeFormReadingsPreserveTheirSquaredNorms.two_and_three_form_readings_preserve_their_squared_norms
      e f R hR hcols 0 0 d).2
  exact ⟨⟨R, hR, hcols⟩, fun d => ⟨hpreserve d, realTransport e f hpreserve d⟩⟩

private theorem checkedExpected :
  ∀ (G : Plane →L[ℝ] Plane →L[ℝ] ℝ) (e f : Fin 4 → Plane),
    (∀ i j, G (e i) (e j) = if i = j then 1 else 0) →
    (∀ i j, G (f i) (f j) = if i = j then 1 else 0) →
    (∃ R : Matrix (Fin 4) (Fin 4) ℝ,
      (∀ i, f i = ∑ j, R i j • e j) ∧
      (∀ j k, ∑ i, R i j * R i k = if j = k then 1 else 0)) ∧
    ∀ d : Plane [⋀^Fin 3]→L[ℝ] ℂ,
      ((∑ i : Fin 4, ‖d (i.removeNth f)‖ ^ 2) = ∑ i : Fin 4, ‖d (i.removeNth e)‖ ^ 2) ∧
      ∀ W : Fin 4 → ℝ,
        (∀ j : Fin 4,
          ![d ![e 1,e 2,e 3],d ![e 0,e 3,e 2],
            d ![e 0,e 1,e 3],d ![e 0,e 2,e 1]] j = (W j : ℂ)) →
        ∃ W' : Fin 4 → ℝ,
          (∀ j : Fin 4,
            ![d ![f 1,f 2,f 3],d ![f 0,f 3,f 2],
              d ![f 0,f 1,f 3],d ![f 0,f 2,f 1]] j = (W' j : ℂ)) ∧
          (∑ j : Fin 4, (W' j) ^ 2) = ∑ j : Fin 4, (W j) ^ 2 := cyclicThreeRowsInArbitraryMetricFrames

end KnotHolonomy.ProofExecution20261113.OriginalCyclicThreeRowsInArbitraryMetricFrames
