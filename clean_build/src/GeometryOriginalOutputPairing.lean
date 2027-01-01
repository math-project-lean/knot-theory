import OriginalTraceFrame
import GeometryAlternationPairing

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096
open Set Function MeasureTheory
open scoped ContDiff Topology BigOperators Matrix
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P038Geometry
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier SourcePositiveMetricGram
open KnotHolonomy.ContractRevision20261110.SourceActualTwoCapGluing001
open KnotHolonomy.ContractRevision20261020.NativeEuclideanMetricTensor
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open ASDNormalConventions ASDCharacteristicNumbers
open P026OriginalContext GG28Construction P030ExactHodge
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

open Geometry.GG02 Geometry.GG02.NormalizedFamily809 Geometry.GG02.Reentry983 Geometry.GG02.Reentry984
open Geometry.GG06.Rescue809 Geometry.GG02.OriginalFrame809
open KnotHolonomy.ContractRevision20261020.NativeNormalCoverCovariantTensor
open KnotHolonomy.ContractRevision20261020.NativeNormalCoverLeviCivita
open KnotHolonomy.ContractRevision20261020.NativeModelCovariantTensor

open KnotHolonomy.ContractRevision20261020.NativeSmoothNormalCoverMetric
open KnotHolonomy.ContractRevision20261020.NativeNormalCoverMetricGram
open KnotHolonomy.ContractRevision20261020.NativeNormalChartVolume
open KnotHolonomy.ContractRevision20261029.ActualNormalCoverDensity

open NativeFiniteJets

open P038Commutator

/-- Literal GG37-normalized original output paired in the genuine target.
This supplies exactly (-scalar,sqrt(2)*form) to the original Green theorem. -/
theorem originalOutput_frame_pairing
    (i : (A).Chart) (v : E4) (hv : v ∈ (A).domain i)
    (T : NativeOrdered 4 2 (F i))
    (t : P030PointwiseTarget.Exterior A F H Q.D8.metric B i v hv) :
    inner ℝ (originalOutput x d n S hS hAb pos anchor hn Q hReduction i v hv T) t =
      (∑ j : Fin 4, inner ℝ
        (T ![actualTangentFrame Q.D8.metric i v j,actualTangentFrame Q.D8.metric i v j])
        (normalizedScalarLift («A»:=A) (V:=F) i (t.1,t.2.val) ![])) +
      ∑ j : Fin 4, ∑ k : Fin 4, inner ℝ
        (T ![actualTangentFrame Q.D8.metric i v j,actualTangentFrame Q.D8.metric i v k])
        (normalizedFormLift («A»:=A) (V:=F) i (t.1,t.2.val)
          ![actualTangentFrame Q.D8.metric i v j,actualTangentFrame Q.D8.metric i v k]) := by
  let e : Fin 4 → E4 := actualTangentFrame Q.D8.metric i v
  let Alt := originalAlternation x d n S hS hAb pos anchor hn Q hReduction i T
  have he : (actualTangentBasis Q.D8.metric i v : Fin 4 → E4) = e := by
    funext j
    change actualTangentBasis Q.D8.metric i v j = actualTangentFrame Q.D8.metric i v j
    erw [actualTangentBasis_on Q.D8.metric i v hv,metricUnitBasis_apply,
      actualTangentFrame_on Q.D8.metric i v hv]
  have hscalar : (originalOutput x d n S hS hAb pos anchor hn Q hReduction i v hv T).1 =
      -originalTrace x d n S hS hAb anchor hn Q i v T := rfl
  have hcoeff (k : Fin 6) : actualTwoFormFrameCoefficient
      (originalOutput x d n S hS hAb pos anchor hn Q hReduction i v hv T).2.val
        (actualTangentBasis Q.D8.metric i v) k =
      Real.sqrt 2 • actualTwoFormFrameCoefficient (I06956.positiveProjection H i v Alt)
        (actualTangentBasis Q.D8.metric i v) k := rfl
  rw [originalExterior_pairing_six_smoothFrame x d n S hS hAb pos anchor hn Q hReduction
    i ⟨v,hv⟩,hscalar,inner_neg_left,
    originalTrace_frame_pairing x d n S hS hAb anchor hn Q i v hv T t.1]
  simp_rw [hcoeff,real_inner_smul_left]
  rw [← Finset.mul_sum,
    originalProjection_pairing x d n S hS hAb pos anchor hn Q hReduction i v hv Alt t.2]
  simp only [he]
  have halt : Alt = ContinuousMultilinearMap.alternatization T := rfl
  have hpairs := alternatization_six_full_pairing (E:=E4) (V:=F i) e T t.2.val
  rw [halt,hpairs]
  have h0 : normalizedScalarLift («A»:=A) (V:=F) i (t.1,t.2.val) ![] = -t.1 := rfl
  have h2 (j k : Fin 4) : normalizedFormLift («A»:=A) (V:=F) i (t.1,t.2.val)
      ![e j,e k] = Real.sqrt 2 • t.2.val ![e j,e k] := rfl
  change _ = (∑ j : Fin 4, inner ℝ (T ![e j,e j])
      (normalizedScalarLift («A»:=A) (V:=F) i (t.1,t.2.val) ![])) +
    ∑ j : Fin 4, ∑ k : Fin 4, inner ℝ (T ![e j,e k])
      (normalizedFormLift («A»:=A) (V:=F) i (t.1,t.2.val) ![e j,e k])
  simp only [h0,h2,inner_neg_right,real_inner_smul_right,
    Finset.sum_neg_distrib,← Finset.mul_sum]
  rfl

/-- Physical source pairing uses the original quotient density once. -/
theorem originalPhysicalSource_pairing
    (i : (A).Chart) (v : E4) (hv : v ∈ (A).domain i)
    (T W : NativeOrdered 4 1 (F i)) :
    inner ℝ (originalPhysicalSource x d n S hS hAb pos anchor hn Q hReduction i v T)
      (originalPhysicalSource x d n S hS hAb pos anchor hn Q hReduction i v W) =
    Analytic.W04.originalDensity x d n S anchor hn Q i v *
      inner ℝ (actualSourceFrame Q.D8.metric B i v T) (actualSourceFrame Q.D8.metric B i v W) := by
  change inner ℝ
    (originalHalfDensity x d n S anchor hn Q i v • actualSourceFrame Q.D8.metric B i v T)
    (originalHalfDensity x d n S anchor hn Q i v • actualSourceFrame Q.D8.metric B i v W) = _
  rw [real_inner_smul_left,real_inner_smul_right,← mul_assoc,← pow_two,
    originalHalfDensity_sq x d n S anchor hn Q i v hv]

/-- Physical genuine target pairing uses that same density once. -/
theorem originalPhysicalTarget_pairing
    (i : (A).Chart) (v : E4) (hv : v ∈ (A).domain i)
    (t w : P030PointwiseTarget.Exterior A F H Q.D8.metric B i v hv) :
    inner ℝ (originalPhysicalTarget x d n S hS hAb pos anchor hn Q hReduction i v (t.1,t.2.val))
      (originalPhysicalTarget x d n S hS hAb pos anchor hn Q hReduction i v (w.1,w.2.val)) =
    Analytic.W04.originalDensity x d n S anchor hn Q i v * inner ℝ t w := by
  change inner ℝ
    (originalHalfDensity x d n S anchor hn Q i v •
      originalTargetReadout x d n S hS hAb pos anchor hn Q hReduction i v (t.1,t.2.val))
    (originalHalfDensity x d n S anchor hn Q i v •
      originalTargetReadout x d n S hS hAb pos anchor hn Q hReduction i v (w.1,w.2.val)) = _
  rw [← originalTargetFrame_readout x d n S hS hAb pos anchor hn Q hReduction i ⟨v,hv⟩ t,
    ← originalTargetFrame_readout x d n S hS hAb pos anchor hn Q hReduction i ⟨v,hv⟩ w,
    real_inner_smul_left,real_inner_smul_right,← mul_assoc,← pow_two,
    originalHalfDensity_sq x d n S anchor hn Q i v hv]
  congr 1
  exact (originalTargetIsometry x d n S hS hAb pos anchor hn Q hReduction i ⟨v,hv⟩).inner_map_map t w

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P038Geometry
