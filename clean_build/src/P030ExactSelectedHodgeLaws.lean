import P030ExactSelectedHodge
import P026WholeOriginal

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false

open Set Function MeasureTheory
open scoped Topology BigOperators

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P030ExactHodge
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
open KnotHolonomy.ContractRevision20261110.SourceActualTwoCapGluing001
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open KnotHolonomy.ContractRevision20261114.IntrinsicHodgeCoefficients067
open ASDNormalConventions ASDCharacteristicNumbers
open P026OriginalContext GG28Construction P026Hodge
universe u v

private theorem mappedPairs {W : Type v} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (b : Module.Basis (Fin 4) ℝ FourModel) (f : FourModel ≃L[ℝ] FourModel)
    (T : FourForm W) (k : Fin 6) :
    T ![f (b (pairFirst k)),f (b (pairSecond k))] =
      actualTwoFormCoefficientPullback (baseMatrix b f)
        (actualTwoFormFrameCoefficient T b) k := by
  rw [← actualTwoForm_matrix_frame_apply, baseMatrix_sum, baseMatrix_sum]

private theorem mappedPair_inverse (f : FourModel ≃L[ℝ] FourModel)
    (v w : FourModel) :
    (fun j : Fin 2 => f.symm (![f v,f w] j)) = ![v,w] := by
  funext j
  fin_cases j <;> simp

section Covariance
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hn : 0 < n)
  (gcap : ∀ _z : CapFilledCarrier x d n, FourModel →L[ℝ] FourModel →L[ℝ] ℝ)
  (D7 : GG07Data x d n S hn) (D8 : GG08Data x d n S hn gcap D7)

local instance : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion

variable (V : D7.native.Chart → Type v) [∀ i, NormedAddCommGroup (V i)]
  [∀ i, InnerProductSpace ℝ (V i)]
  (B : NativeAdjointData D7.native V) (R : NativeAlternatingTensorData D7.native V B 2)

local notation "A" => D7.native
local notation "e" => selectedBasis x d n S hn D7
local notation "H" => selectedHodgeTwo x d n S hn gcap D7 D8 V

/-- Natural action for the exact constructed star, not an alternate unrelated H.
Actual P026 inverse-Gram arrow and actual exterior transport are both used. -/
theorem selectedHodge_overlap (a : (A).Arrow) (z : (A).Model) (hz : z ∈ (A).arrowDomain a)
    (T : NativeAlternating (A).dimension 2 (V ((A).sourceChart a))) :
    (H).star ((A).targetChart a) ((A).arrow a z) (R.toNativeLinearTransport.overlap a z T) =
      R.toNativeLinearTransport.overlap a z ((H).star ((A).sourceChart a) z T) := by
  let f : FourModel ≃L[ℝ] FourModel := (A).derivative a z
  let lhs := (H).star ((A).targetChart a) ((A).arrow a z) (R.toNativeLinearTransport.overlap a z T)
  let U := (H).star ((A).sourceChart a) z T
  apply twoForm_eq_of_six_frame_values ((e).map f.toLinearEquiv)
  intro k
  change lhs ![f (e (pairFirst k)),f (e (pairSecond k))] =
    R.toNativeLinearTransport.overlap a z U ![f (e (pairFirst k)),f (e (pairSecond k))]
  have hL := mappedPairs e f lhs k
  have hA := congrFun (P026Hodge.actual_GG34_arrow x d n S hn gcap D7 D8 V B R a z hz T) k
  have hleft : actualTwoFormFrameCoefficient lhs e =
    tensorHodgeCoefficients e (D8.metric.tensor ((A).targetChart a) ((A).arrow a z))
      (R.toNativeLinearTransport.overlap a z T) :=
    selectedStar_coefficients x d n S hn gcap D7 D8 V ((A).targetChart a) ((A).arrow a z) _
  have hright : actualTwoFormFrameCoefficient U e =
    tensorHodgeCoefficients e (D8.metric.tensor ((A).sourceChart a) z) T :=
    selectedStar_coefficients x d n S hn gcap D7 D8 V ((A).sourceChart a) z T
  have hR := R.overlap_apply a z hz U ![f (e (pairFirst k)),f (e (pairSecond k))]
  have hInv := mappedPair_inverse f (e (pairFirst k)) (e (pairSecond k))
  calc
    lhs ![f (e (pairFirst k)),f (e (pairSecond k))] =
        actualTwoFormCoefficientPullback (baseMatrix e f) (actualTwoFormFrameCoefficient lhs e) k := hL
    _ = actualTwoFormCoefficientPullback (baseMatrix e f) 
          (tensorHodgeCoefficients e (D8.metric.tensor ((A).targetChart a) ((A).arrow a z))
            (R.toNativeLinearTransport.overlap a z T)) k :=
      congrArg (fun q : Fin 6 → V ((A).targetChart a) => actualTwoFormCoefficientPullback (baseMatrix e f) q k) hleft
    _ = B.transition a z (tensorHodgeCoefficients e (D8.metric.tensor ((A).sourceChart a) z) T k) := hA
    _ = B.transition a z (actualTwoFormFrameCoefficient U e k) :=
      congrArg (B.transition a z) (congrFun hright k).symm
    _ = B.transition a z (U (fun j : Fin 2 => f.symm (![f (e (pairFirst k)),f (e (pairSecond k))] j))) :=
      congrArg (fun q : Fin 2 → FourModel => B.transition a z (U q)) hInv.symm
    _ = R.toNativeLinearTransport.overlap a z U ![f (e (pairFirst k)),f (e (pairSecond k))] :=
      hR.symm

/-- The same original deck derivative, colour action and alternating transport
give naturality on full native charts, including real fixed loci. -/
theorem selectedHodge_deck (i : (A).Chart) (g : ZMod ((A).order i)) (z : (A).Model)
    (hz : z ∈ (A).domain i) (T : NativeAlternating (A).dimension 2 (V i)) :
    (H).star i ((A).deck i g z) (R.toNativeLinearTransport.deck i g z T) =
      R.toNativeLinearTransport.deck i g z ((H).star i z T) := by
  let f : FourModel ≃L[ℝ] FourModel := (A).deckDerivative i g z
  let lhs := (H).star i ((A).deck i g z) (R.toNativeLinearTransport.deck i g z T)
  let U := (H).star i z T
  apply twoForm_eq_of_six_frame_values ((e).map f.toLinearEquiv)
  intro k
  change lhs ![f (e (pairFirst k)),f (e (pairSecond k))] =
    R.toNativeLinearTransport.deck i g z U ![f (e (pairFirst k)),f (e (pairSecond k))]
  have hL := mappedPairs e f lhs k
  have hA := congrFun (P026Hodge.actual_GG34_deck x d n S hn gcap D7 D8 V B R i g z hz T) k
  have hleft : actualTwoFormFrameCoefficient lhs e =
    tensorHodgeCoefficients e (D8.metric.tensor i ((A).deck i g z))
      (R.toNativeLinearTransport.deck i g z T) :=
    selectedStar_coefficients x d n S hn gcap D7 D8 V i ((A).deck i g z) _
  have hright : actualTwoFormFrameCoefficient U e =
    tensorHodgeCoefficients e (D8.metric.tensor i z) T :=
    selectedStar_coefficients x d n S hn gcap D7 D8 V i z T
  have hR := R.deck_apply i g z hz U ![f (e (pairFirst k)),f (e (pairSecond k))]
  have hInv := mappedPair_inverse f (e (pairFirst k)) (e (pairSecond k))
  calc
    lhs ![f (e (pairFirst k)),f (e (pairSecond k))] =
        actualTwoFormCoefficientPullback (baseMatrix e f) (actualTwoFormFrameCoefficient lhs e) k := hL
    _ = actualTwoFormCoefficientPullback (baseMatrix e f) 
          (tensorHodgeCoefficients e (D8.metric.tensor i ((A).deck i g z))
            (R.toNativeLinearTransport.deck i g z T)) k :=
      congrArg (fun q : Fin 6 → V i => actualTwoFormCoefficientPullback (baseMatrix e f) q k) hleft
    _ = B.deck i g (tensorHodgeCoefficients e (D8.metric.tensor i z) T k) := hA
    _ = B.deck i g (actualTwoFormFrameCoefficient U e k) :=
      congrArg (B.deck i g) (congrFun hright k).symm
    _ = B.deck i g (U (fun j : Fin 2 => f.symm (![f (e (pairFirst k)),f (e (pairSecond k))] j))) :=
      congrArg (fun q : Fin 2 → FourModel => B.deck i g (U q)) hInv.symm
    _ = R.toNativeLinearTransport.deck i g z U ![f (e (pairFirst k)),f (e (pairSecond k))] :=
      hR.symm

def selectedHodgeTwoLaws : NativeHodgeTwoLaws A V B R H where
  deck := selectedHodge_deck x d n S hn gcap D7 D8 V B R
  overlap := selectedHodge_overlap x d n S hn gcap D7 D8 V B R
end Covariance

section ExactOriginalC0
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : EndpointIndexContracts.AbelianBoundary S)
  (pos : PositiveNormalConvention S) (anchor : Circle) (hn : 0 < n)

local instance : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion

local instance : MeasurableSpace (ActualTwoCapAttachment x d S.completion) := borel _
local instance : BorelSpace (ActualTwoCapAttachment x d S.completion) := ⟨rfl⟩

variable (Q : C0 x d n S hn anchor)
  (hReduction : ReductionEndCondition S.bundle S.normalReduction)
local notation "P" => P026Original.ofOriginal x d n S hS hAb pos anchor hn Q hReduction
local notation "F" => selectedFibre x d n S hS hAb anchor hn Q.D7

/-- Exact original C0 D7/D8 and original P026 selected D28 fibre family.
No replacement atlas, metric, or target form is admitted. -/
def originalSelectedHodge : NativeHodgeTwoData Q.D7.native F :=
  selectedHodgeTwo x d n S hn Q.g Q.D7 Q.D8 F

/-- The SAME H, with the actual D28 colour and D29 exterior map from
the original later P026 object. Reduction remains late. -/
def originalSelectedHodgeLaws :
    NativeHodgeTwoLaws Q.D7.native F (P).D28.native ((P).D29.tensor.alternating 2)
      (originalSelectedHodge x d n S hS hAb anchor hn Q) :=
  selectedHodgeTwoLaws x d n S hn Q.g Q.D7 Q.D8 F
    (P).D28.native ((P).D29.tensor.alternating 2)
end ExactOriginalC0
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P030ExactHodge
