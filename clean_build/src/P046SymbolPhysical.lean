import OriginalPhysicalSymbol
import P046SymbolMatrix

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096
open Set Function
open scoped ContDiff Topology BigOperators Matrix

namespace P046.SymbolMatrix
section Colour
variable {V : Type*} [AddCommGroup V] [Module ℝ V]

def asdModule (ξ : Fin 4 → ℝ) (a : Fin 4 → V) : Fin 4 → V :=
  ![-(ξ 0 • a 0 + ξ 1 • a 1 + ξ 2 • a 2 + ξ 3 • a 3),
    -ξ 1 • a 0 + ξ 0 • a 1 - ξ 3 • a 2 + ξ 2 • a 3,
    -ξ 2 • a 0 + ξ 3 • a 1 + ξ 0 • a 2 - ξ 1 • a 3,
    -ξ 3 • a 0 - ξ 2 • a 1 + ξ 1 • a 2 + ξ 0 • a 3]

def asdTransposeModule (ξ : Fin 4 → ℝ) (a : Fin 4 → V) : Fin 4 → V :=
  ![-(ξ 0 • a 0 + ξ 1 • a 1 + ξ 2 • a 2 + ξ 3 • a 3),
    -ξ 1 • a 0 + ξ 0 • a 1 + ξ 3 • a 2 - ξ 2 • a 3,
    -ξ 2 • a 0 - ξ 3 • a 1 + ξ 0 • a 2 + ξ 1 • a 3,
    -ξ 3 • a 0 + ξ 2 • a 1 - ξ 1 • a 2 + ξ 0 • a 3]

theorem asdModule_gram (ξ : Fin 4 → ℝ) (a : Fin 4 → V) :
    asdTransposeModule ξ (asdModule ξ a) = covectorSquare ξ • a := by
  funext k
  fin_cases k <;>
    simp [asdTransposeModule, asdModule, covectorSquare, Fin.sum_univ_succ] <;> module

theorem asdModule_cogram (ξ : Fin 4 → ℝ) (a : Fin 4 → V) :
    asdModule ξ (asdTransposeModule ξ a) = covectorSquare ξ • a := by
  funext k
  fin_cases k <;>
    simp [asdTransposeModule, asdModule, covectorSquare, Fin.sum_univ_succ] <;> module

end Colour
end P046.SymbolMatrix

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P046Physical
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
open KnotHolonomy.ContractRevision20261110.SourceActualTwoCapGluing001
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open ASDNormalConventions ASDCharacteristicNumbers
open P026OriginalContext GG28Construction P030ExactHodge NativeFiniteJets
open P038Geometry P038Commutator

universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : EndpointIndexContracts.AbelianBoundary S) (pos : PositiveNormalConvention S)
  (anchor : Circle) (hn : 0 < n)
local instance : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
local instance : T2Space (ActualTwoCapAttachment x d S.completion) :=
  actualTwoCapAttachment_t2Space x d S.completion
variable (Q : C0 x d n S hn anchor)
  (hReduction : ReductionEndCondition S.bundle S.normalReduction)
local notation "P" => P026Original.ofOriginal x d n S hS hAb pos anchor hn Q hReduction
local notation "A" => Q.D7.native
local notation "F" => selectedFibre x d n S hS hAb anchor hn Q.D7
local notation "H" => originalSelectedHodge x d n S hS hAb anchor hn Q
local notation "B" => (P).D28.native

def covectorComponents (i : (A).Chart) (z : E4) (ξ : E4 →L[ℝ] ℝ) : Fin 4 → ℝ :=
  fun j => ξ (actualTangentFrame Q.D8.metric i z j)

def sourceComponents (i : (A).Chart) (z : E4) (a : NativeOrdered 4 1 (F i)) : Fin 4 → F i :=
  fun j => a (fun _ => actualTangentFrame Q.D8.metric i z j)

theorem actual_trace_components (i : (A).Chart) (z : E4) (hz : z ∈ (A).domain i)
    (ξ : E4 →L[ℝ] ℝ) (a : NativeOrdered 4 1 (F i)) :
    originalTrace x d n S hS hAb anchor hn Q i z
      (pureTensor x d n S hS hAb anchor hn Q i ξ a) =
      ∑ j : Fin 4, covectorComponents x d n S anchor hn Q i z ξ j •
        sourceComponents x d n S hS hAb anchor hn Q i z a j := by
  apply ext_inner_right ℝ
  intro f
  rw [originalSymbol_trace_pairing x d n S hS hAb anchor hn Q i z hz ξ a f]
  simp only [sum_inner, real_inner_smul_left, covectorComponents, sourceComponents]

def genuineTargetComponents (i : (A).Chart) (z : E4) (hz : z ∈ (A).domain i)
    (p : P030PointwiseTarget.Exterior A F H Q.D8.metric B i z hz) : Fin 4 → F i :=
  normalizedTargetBlocks
    (p.1, firstThree (actualTwoFormFrameCoefficient p.2.val
      (actualTangentBasis Q.D8.metric i z)))

/-- Exact coefficient readback of the original GG31/GG35/GG37 operator.
Both square-root factors and the positive-projection half occur explicitly. -/
theorem actual_symbol_components (i : (A).Chart) (z : E4) (hz : z ∈ (A).domain i)
    (ξ : E4 →L[ℝ] ℝ) (a : NativeOrdered 4 1 (F i)) :
    genuineTargetComponents x d n S hS hAb pos anchor hn Q hReduction i z hz
      (originalSymbol x d n S hS hAb pos anchor hn Q hReduction i z hz ξ a) =
    P046.SymbolMatrix.asdModule
      (covectorComponents x d n S anchor hn Q i z ξ)
      (sourceComponents x d n S hS hAb anchor hn Q i z a) := by
  let e : Fin 4 → E4 := actualTangentFrame Q.D8.metric i z
  let T := originalAlternation x d n S hS hAb pos anchor hn Q hReduction i
    (pureTensor x d n S hS hAb anchor hn Q i ξ a)
  let c := actualTwoFormFrameCoefficient T (actualTangentBasis Q.D8.metric i z)
  have he : (actualTangentBasis Q.D8.metric i z : Fin 4 → E4) = e := by
    funext j
    change actualTangentBasis Q.D8.metric i z j = actualTangentFrame Q.D8.metric i z j
    erw [actualTangentBasis_on Q.D8.metric i z hz, metricUnitBasis_apply,
      actualTangentFrame_on Q.D8.metric i z hz]
  have hc (k : Fin 6) : c k =
      ξ (e (pairFirst k)) • a (fun _ => e (pairSecond k)) -
        ξ (e (pairSecond k)) • a (fun _ => e (pairFirst k)) := by
    change ContinuousMultilinearMap.alternatization
      (pureTensor x d n S hS hAb anchor hn Q i ξ a)
      ![actualTangentBasis Q.D8.metric i z (pairFirst k),
        actualTangentBasis Q.D8.metric i z (pairSecond k)] = _
    rw [he, alternatization_two_apply]
    have ht (u v : E4) : Fin.tail ![u,v] = (fun _ : Fin 1 => v) := by
      funext j; fin_cases j; rfl
    simp only [pureTensor_apply, Matrix.cons_val_zero, ht]
  have hproj (k : Fin 6) : actualTwoFormFrameCoefficient
      (I06956.positiveProjection H i z T) (actualTangentBasis Q.D8.metric i z) k =
      (1/2:ℝ) • (c k + actualTwoFormCoefficientHodge c k) := by
    change (1/2:ℝ) • (T _ + (H).star i z T _) = _
    congr 1
    congr 1
    exact congrFun (originalHodge_smoothFrame x d n S hS hAb anchor hn Q i z hz T) k
  have hcoeff (k : Fin 6) : actualTwoFormFrameCoefficient
      (originalSymbol x d n S hS hAb pos anchor hn Q hReduction i z hz ξ a).2.val
      (actualTangentBasis Q.D8.metric i z) k =
      Real.sqrt 2 • ((1/2:ℝ) • (c k + actualTwoFormCoefficientHodge c k)) := by
    change Real.sqrt 2 • actualTwoFormFrameCoefficient
      (I06956.positiveProjection H i z T) (actualTangentBasis Q.D8.metric i z) k = _
    rw [hproj]
  have hroot : Real.sqrt 2 * (Real.sqrt 2 * (1/2:ℝ)) = 1 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  funext k
  fin_cases k
  · change -originalTrace x d n S hS hAb anchor hn Q i z
      (pureTensor x d n S hS hAb anchor hn Q i ξ a) = _
    rw [actual_trace_components x d n S hS hAb anchor hn Q i z hz ξ a]
    simp [P046.SymbolMatrix.asdModule, Fin.sum_univ_succ]
    module
  all_goals
    change Real.sqrt 2 • actualTwoFormFrameCoefficient
      (originalSymbol x d n S hS hAb pos anchor hn Q hReduction i z hz ξ a).2.val
      (actualTangentBasis Q.D8.metric i z) _ = _
    rw [hcoeff]
    simp only [smul_smul, mul_assoc, hroot, one_smul]
    simp only [actualTwoFormCoefficientHodge]
    simp only [hc]
    simp [P046.SymbolMatrix.asdModule, covectorComponents, sourceComponents,
      pairFirst, pairSecond, complementaryPair, e]
    module

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P046Physical
