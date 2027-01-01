import KnotHolonomy.ContractRevision20261030.ActualReferencePairWeightIsometry
import Mathlib.Analysis.Normed.Operator.Fredholm.Basic

set_option maxHeartbeats 8000000

set_option synthInstance.maxHeartbeats 1000000

/-!
SOURCE_ONLY: not elaborated or kernel checked.

The existing actual pair and target weight isometries intertwine the SAME
output projection.  A Raw-free Fredholm/index lemma then transports the
already supplied low-pair Fredholm conclusion to the weighted presentation.
No equality between the two complete pair-space operator types is formed.

Only delta and weight are replaced.  The original Raw, genuine target,
source order, measure, physical readouts, and D0 are unchanged.  The hB
premise is the already proved intermediate low-pair Fredholm result; it is
not a new final-contract assumption.  No analytic or numerical index
calibration is asserted here.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold

namespace KnotHolonomy.ContractRevision20261030.ActualReferencePairOutputWeightTransport
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.FullContracts20261013.EndpointIndexContracts
open KnotHolonomy.ContractRevision20261030
open ActualRegularBackgroundDifference ActualOriginalLowerClosure ActualReferencePairClosure
open ActualReferenceWeightReadoutIdentities ActualReferencePairWeightIsometry

/-- The operator equality and both index compositions are checked without
any Raw or closure-definition parameters in scope. -/
private theorem fredholm_index_of_pointwise_intertwining
    {Xw X Yw Y : Type*}
    [NormedAddCommGroup Xw] [NormedSpace ℝ Xw]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Yw] [NormedSpace ℝ Yw]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (eX : Xw ≃L[ℝ] X) (eY : Yw ≃L[ℝ] Y)
    (Bw : Xw →L[ℝ] Yw) (B : X →L[ℝ] Y)
    (hintertwines : ∀ x, B (eX x) = eY (Bw x))
    (hB : B.IsFredholm) :
    Bw.IsFredholm ∧ Bw.index = B.index := by
  have hcomm : B.comp eX.toContinuousLinearMap =
      eY.toContinuousLinearMap.comp Bw := by
    apply ContinuousLinearMap.ext
    intro x
    exact hintertwines x
  have heX : eX.toContinuousLinearMap.IsFredholm :=
    ContinuousLinearEquiv.isFredholm eX
  have heY : eY.toContinuousLinearMap.IsFredholm :=
    ContinuousLinearEquiv.isFredholm eY
  have hleft : (B.comp eX.toContinuousLinearMap).IsFredholm :=
    ContinuousLinearMap.IsFredholm.comp hB heX
  have hright : (eY.toContinuousLinearMap.comp Bw).IsFredholm :=
    hcomm ▸ hleft
  have hBw : Bw.IsFredholm :=
    (ContinuousLinearMap.IsFredholm.comp_iff_right heY).mp hright
  have heXzero : eX.toContinuousLinearMap.index = 0 := by
    change eX.toLinearEquiv.toLinearMap.index = 0
    exact LinearEquiv.index_eq_zero (e := eX.toLinearEquiv)
  have heYzero : eY.toContinuousLinearMap.index = 0 := by
    change eY.toLinearEquiv.toLinearMap.index = 0
    exact LinearEquiv.index_eq_zero (e := eY.toLinearEquiv)
  have hleftIndex : (B.comp eX.toContinuousLinearMap).index = B.index := by
    simpa only [heXzero, add_zero] using
      (ContinuousLinearMap.IsFredholm.index_comp hB heX)
  have hrightIndex : (eY.toContinuousLinearMap.comp Bw).index = Bw.index := by
    simpa only [heYzero, zero_add] using
      (ContinuousLinearMap.IsFredholm.index_comp heY hBw)
  refine ⟨hBw, ?_⟩
  calc
    Bw.index = (eY.toContinuousLinearMap.comp Bw).index := hrightIndex.symm
    _ = (B.comp eX.toContinuousLinearMap).index :=
      congrArg (fun L : Xw →L[ℝ] Y => L.index) hcomm.symm
    _ = B.index := hleftIndex

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega)
local instance : MeasurableSpace (ASDGeometry.Complement S.completion) :=
  borel (ASDGeometry.Complement S.completion)
local instance : BorelSpace (ASDGeometry.Complement S.completion) := ⟨rfl⟩

/-- The second actual zero-jet projection commutes with the already
constructed pair and target isometries. -/
theorem actualReferencePairOutput_withWeight_intertwines
    (delta : Bool → ℝ) (phi : ASDGeometry.Complement S.completion → ℝ)
    (D0 : actualGraphSource S →L[ℝ] actualGraphTarget S)
    (x : actualReferencePairSpace (withWeight S delta phi) D0) :
    actualReferencePairOutput S D0 (actualReferencePairWeightEquiv S delta phi D0 x) =
      actualAuxiliaryTargetWeightEquiv S delta phi
        (actualReferencePairOutput (withWeight S delta phi) D0 x) := by
  change (actualReferencePairWeightEquiv S delta phi D0 x).val.ofLp.2 =
    actualAuxiliaryTargetWeightEquiv S delta phi x.val.ofLp.2
  rw [actualReferencePairWeightEquiv_value]
  exact congrArg Prod.snd (actualReferencePairAmbientWeightEquiv_value S delta phi x.val)

/-- Transport only the original low-pair Fredholm result and its same
integer index; no geometric condition or extra analytic input is used. -/
theorem actualReferencePairOutput_withWeight_fredholm_index
    (delta : Bool → ℝ) (phi : ASDGeometry.Complement S.completion → ℝ)
    (D0 : actualGraphSource S →L[ℝ] actualGraphTarget S)
    (hB : (actualReferencePairOutput S D0).IsFredholm) :
    (actualReferencePairOutput (withWeight S delta phi) D0).IsFredholm ∧
      (actualReferencePairOutput (withWeight S delta phi) D0).index =
        (actualReferencePairOutput S D0).index := by
  let eX : actualReferencePairSpace (withWeight S delta phi) D0 ≃L[ℝ]
      actualReferencePairSpace S D0 :=
    (actualReferencePairWeightEquiv S delta phi D0).toContinuousLinearEquiv
  let eY : actualAuxiliaryTarget (withWeight S delta phi) ≃L[ℝ]
      actualAuxiliaryTarget S :=
    (actualAuxiliaryTargetWeightEquiv S delta phi).toContinuousLinearEquiv
  have hintertwines : ∀ x : actualReferencePairSpace (withWeight S delta phi) D0,
      actualReferencePairOutput S D0 (eX x) =
        eY (actualReferencePairOutput (withWeight S delta phi) D0 x) := by
    intro x
    exact actualReferencePairOutput_withWeight_intertwines S delta phi D0 x
  exact fredholm_index_of_pointwise_intertwining eX eY
    (actualReferencePairOutput (withWeight S delta phi) D0)
    (actualReferencePairOutput S D0) hintertwines hB

#print axioms actualReferencePairOutput_withWeight_intertwines
#print axioms actualReferencePairOutput_withWeight_fredholm_index
end KnotHolonomy.ContractRevision20261030.ActualReferencePairOutputWeightTransport
end
