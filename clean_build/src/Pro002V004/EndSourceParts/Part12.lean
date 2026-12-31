import Pro002V004.EndSourceParts.Part10
import Pro002V004.EndSourceParts.Part11

section
noncomputable section
open Set Function Filter MeasureTheory
open scoped Topology ENNReal ContDiff
open Pro002Resume.ProductL2Profile
open Pro002V004.OriginalHalfLineCutoffWeakTime
open Pro002V004.OriginalHalfLineLinearProfile
open Pro002V004.OriginalSignedEndCoefficientAlgebra
open Pro002V004.OriginalEndJetCoefficientMaps
open Pro002V004.OriginalEndLiteralReferenceRead
open Pro002V004.OriginalEndGivenReferenceHalfRead
open Pro002V004.OriginalEndNativeEntranceReferenceRow
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false

namespace Pro002V004.OriginalEndSameNativeReferenceBridge

/-- The same original zero and first arrays determine both sides of the
reference entrance identity. The native time and Hessian contractions are
the fixed maps already used to build the actual complete cylinder. -/
theorem same_original_native_arrays_and_profiles_give_the_exact_reference_entrance
    {Core X : Type*} {B E : Type} [MeasurableSpace B]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [TopologicalSpace.SeparableSpace E]
    (mu : Measure B) [SFinite mu] [IsSeparable mu]
    (core : Core → X) (hDense : DenseRange core)
    (sigma : ℝ) (hSign : sigma = 1 ∨ sigma = -1) (shift : ℝ)
    (rho : ℝ → ℝ) (hRho : ContDiff ℝ ∞ rho)
    (C0 C1 : ℝ) (hRhoBound : ∀ t, ‖rho t‖ ≤ C0)
    (hDerivBound : ∀ t, ‖deriv rho t‖ ≤ C1) :
    let H := ValueArray (E := E)
    let J := FirstArray (E := E)
    let halfMeasure := mu.prod halfTimeMeasure
    let L := Lp (Lp H 2 mu) 2 (volume : Measure ℝ)
    ∀ (read0 : X →L[ℝ] Lp H 2 halfMeasure)
      (read1 : X →L[ℝ] Lp J 2 halfMeasure)
      (reference : X →L[ℝ] Lp H 2 halfMeasure)
      (zero : Core → B × HalfTime → H)
      (first : Core → B × HalfTime → J),
      (∀ a, (fun p => read0 (core a) p) =ᵐ[halfMeasure] zero a) →
      (∀ a, (fun p => read1 (core a) p) =ᵐ[halfMeasure] first a) →
      (∀ a, (fun p => reference (core a) p) =ᵐ[halfMeasure] fun p =>
        principalMatrix sigma (fun i j => first a p ![i,j]) +
          shift • temporalSignedRead sigma (zero a p)) →
    ∀ (W DW : L →L[ℝ] L),
      (∀ f, (fun t => W f t) =ᵐ[(volume : Measure ℝ)] fun t => rho t • f t) →
      (∀ f, (fun t => DW f t) =ᵐ[(volume : Measure ℝ)] fun t => deriv rho t • f t) →
    ∀ (Cyl : ClosedSubmodule ℝ (L × L × L)) (I : X →L[ℝ] Cyl)
      (Pi : Cyl →L[ℝ] L),
      (∀ v, Pi v = sigma • v.val.2.1 + v.val.2.2 + shift • v.val.1) →
      (∀ a,
        ((I (core a)).val.1 =ᵐ[(volume : Measure ℝ)]
          boundaryProfile mu (literalZeroExtension (fun p =>
            rho p.2.val • temporalSignedRead sigma (zero a p)))) ∧
        ((I (core a)).val.2.1 =ᵐ[(volume : Measure ℝ)]
          boundaryProfile mu (literalZeroExtension (fun p =>
            deriv rho p.2.val • temporalSignedRead sigma (zero a p) +
              rho p.2.val • timeMap sigma hSign (first a p)))) ∧
        ((I (core a)).val.2.2 =ᵐ[(volume : Measure ℝ)]
          boundaryProfile mu (literalZeroExtension (fun p =>
            rho p.2.val • hessianMap sigma hSign (first a p))))) →
      ∀ x, Pi (I x) = W (fullCylinderLinearProfile (reference x)) +
        sigma • DW (fullCylinderLinearProfile
          ((temporalSignedIsometry (E := E) sigma hSign).toContinuousLinearEquiv.toContinuousLinearMap.compLpL 2 halfMeasure (read0 x))) := by
  intro H J halfMeasure L read0 read1 reference zero first hRead0 hRead1
    hRefCore W DW hW hDW Cyl I Pi hPi hI
  let sign : H →L[ℝ] H := (temporalSignedIsometry (E := E) sigma hSign).toContinuousLinearEquiv.toContinuousLinearMap
  let time : J →L[ℝ] H := timeMap sigma hSign
  let hessian : J →L[ℝ] H := hessianMap sigma hSign
  let V : X →L[ℝ] Lp H 2 halfMeasure := (sign.compLpL 2 halfMeasure).comp read0
  let D : X →L[ℝ] Lp H 2 halfMeasure := (time.compLpL 2 halfMeasure).comp read1
  let B0 : X →L[ℝ] Lp H 2 halfMeasure := (hessian.compLpL 2 halfMeasure).comp read1
  have hRefRead (a : Core) : (fun p => reference (core a) p) =ᵐ[halfMeasure]
      fun p => principalMatrix sigma (fun i j => read1 (core a) p ![i,j]) +
        shift • temporalSignedRead sigma (read0 (core a) p) := by
    filter_upwards [hRefCore a,hRead0 a,hRead1 a] with p hr h0 h1
    rw [hr,h0,h1]
  have hReference : reference = sigma • D + B0 + shift • V :=
    same_dense_reference_end_rows_keep_the_original_completed_native_reads
      halfMeasure core hDense sigma hSign shift read0 read1 reference hRefRead
  have hV (a : Core) : (fun p => V (core a) p) =ᵐ[halfMeasure]
      fun p => temporalSignedRead sigma (zero a p) := by
    filter_upwards [sign.coeFn_compLpL (read0 (core a)),hRead0 a] with p hs h0
    exact hs.trans (congrArg sign h0)
  have hD (a : Core) : (fun p => D (core a) p) =ᵐ[halfMeasure]
      fun p => timeMap sigma hSign (first a p) := by
    filter_upwards [time.coeFn_compLpL (read1 (core a)),hRead1 a] with p ht h1
    exact ht.trans (congrArg time h1)
  have hB (a : Core) : (fun p => B0 (core a) p) =ᵐ[halfMeasure]
      fun p => hessianMap sigma hSign (first a p) := by
    filter_upwards [hessian.coeFn_compLpL (read1 (core a)),hRead1 a] with p hh h1
    exact hh.trans (congrArg hessian h1)
  exact same_original_native_core_profiles_give_the_exact_completed_entrance_row
    mu core hDense rho hRho C0 C1 hRhoBound hDerivBound W DW hW hDW V D B0 reference
      (fun a p => temporalSignedRead sigma (zero a p))
      (fun a p => timeMap sigma hSign (first a p))
      (fun a p => hessianMap sigma hSign (first a p)) hV hD hB sigma shift hReference
      Cyl I Pi hPi hI

end Pro002V004.OriginalEndSameNativeReferenceBridge
end

end -- isolated original source unit
