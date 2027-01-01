import P030ExactOutgoingPhysicalRay
import P026GG29CapReadout
import P026GG29OrdinaryTensorReadout
import P026WholeOriginal
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-! CP034 A. Source only: actual signed outgoing native Jacobian, its
factorization through the genuine GG29 ordinary dictionary, and literal
original cyclic associated-quotient readback. No Lean verification implied. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000
open Set Function Manifold MeasureTheory Filter
open scoped Topology Manifold ContDiff

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P030ExactHodge
open P026OriginalContext Geometry.GG02 Geometry.GG02.Outgoing809 Geometry.GP01
open Geometry.GG02.NormalizedFamily809 Geometry.GG02.OutgoingFields809
open Geometry.GG02.OriginalWeight809 Geometry.GG02.Reentry983 Geometry.GG02.Reentry1002
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects ASDAdjoint ASDGeometry
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Geometry.SeifertRadialPushIn (ClosedBall4)
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
open KnotHolonomy.ContractRevision20261110 SourceActualTwoCapGluing001
open SourceActualTwoCapComplement SourceActualTwoCapDivisor001
open SourceActualCapOrdinaryMetric001 GG08Reentry1041
open P026GG29Ordinary GG28Construction GG29Construction P026GG28CapAssociated
open P026GG28CyclicAssociated Geometry.GG26CanonicalFibre
open ASDNormalConventions ASDCharacteristicNumbers

universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hn : 0 < n) (anchor : Circle)

local instance p030OutgoingActualTensorSlotsInst1 : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
local instance p030OutgoingActualTensorSlotsInst2 : MeasurableSpace (ActualTwoCapAttachment x d S.completion) := borel _
local instance p030OutgoingActualTensorSlotsInst3 : BorelSpace (ActualTwoCapAttachment x d S.completion) := ⟨rfl⟩

variable (Q : C0 x d n S hn anchor)

section Base
variable (P : Patch Q.D7) (q : actual962FullPiece x d n)
  (hq : Q.D7.charts.finite.index P.index = .inl q)
  (z : E4) (hzP : z ∈ P.map.source)

include hzP in
private theorem outgoingPatchRegular :
    Q.D7.native.projection P.index z ∉ actualTwoCapDivisor x d S.completion := by
  rw [← P.projection z hzP]
  exact (P.map z).property

include hq hzP in
private theorem outgoingPatchDifferentiable :
    DifferentiableAt ℝ (outgoingCapAmbient x d n S hn q) z :=
  (outgoingExactPhysicalRay x d n S hn anchor Q P.index q hq z (P.source_subset hzP)
    (outgoingPatchRegular x d n S hn anchor Q P z hzP)).1

include hq hzP in
theorem outgoingPatchNativeDetNeg :
    (fderiv ℝ (outgoingCapAmbient x d n S hn q) z).toLinearMap.det < 0 := by
  have hvol := (outgoingExactPhysicalRay x d n S hn anchor Q P.index q hq z
    (P.source_subset hzP) (outgoingPatchRegular x d n S hn anchor Q P z hzP)).2
  change 0 < ((-1 : ℝ) • physicalFourVolume)
    (fun k => (fderiv ℝ (outgoingCapAmbient x d n S hn q) z) (incoming909PhysicalBasis k)) at hvol
  rw [ContinuousAlternatingMap.smul_apply, smul_eq_mul, neg_one_mul,
    incoming909_frame_jacobian] at hvol
  exact neg_pos.mp hvol

/-- The genuine original native-to-ambient outgoing tangent map. -/
def outgoingPatchNativeJacobian : E4 ≃L[ℝ] E4 := by
  letI : T2Space E4 := (inferInstance : T2Space (EuclideanSpace ℝ (Fin 4)))
  let J := fderiv ℝ (outgoingCapAmbient x d n S hn q) z
  have hJ : J.det ≠ 0 :=
    ne_of_lt (outgoingPatchNativeDetNeg x d n S hn anchor Q P q hq z hzP)
  exact J.toContinuousLinearEquivOfDetNeZero hJ

theorem outgoingPatchNativeJacobian_coe :
    (outgoingPatchNativeJacobian x d n S hn anchor Q P q hq z hzP).toContinuousLinearMap =
      fderiv ℝ (outgoingCapAmbient x d n S hn q) z := by
  unfold outgoingPatchNativeJacobian
  exact ContinuousLinearMap.coe_toContinuousLinearEquivOfDetNeZero _ _

/-- From the actual ordinary tangent (not the selected tangent) to the same
physical ambient frame. The first factor is the actual inverse dictionary. -/
def outgoingPostedCoordinates : E4 ≃L[ℝ] E4 :=
  (coordinateDerivative P (P.map z) (P.map.map_source hzP)).trans
    (outgoingPatchNativeJacobian x d n S hn anchor Q P q hq z hzP)

theorem outgoingPostedCoordinates_is_mfderiv :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    (outgoingPostedCoordinates x d n S hn anchor Q P q hq z hzP).toContinuousLinearMap =
      mfderiv (𝓡 4) (𝓡 4)
        (fun y : ActualTwoCapComplement x d S.completion =>
          outgoingCapAmbient x d n S hn q (P.map.symm y)) (P.map z) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  let y := P.map z
  let J := fderiv ℝ (outgoingCapAmbient x d n S hn q) z
  have hy : y ∈ P.map.target := P.map.map_source hzP
  have hleft : P.map.symm y = z := P.map.left_inv hzP
  have hd := outgoingPatchDifferentiable x d n S hn anchor Q P q hq z hzP
  have hf : HasMFDerivAt (𝓡 4) (𝓡 4) (outgoingCapAmbient x d n S hn q)
      (P.map.symm y) J := by
    rw [hleft]
    exact hd.hasFDerivAt.hasMFDerivAt
  have hg := (P.map.symm.mdifferentiableAt (by simp) hy).hasMFDerivAt
  have h := (hf.comp y hg).mfderiv
  change (outgoingPatchNativeJacobian x d n S hn anchor Q P q hq z hzP).toContinuousLinearMap.comp
    (mfderiv (𝓡 4) (𝓡 4) P.map.symm y) = _
  rw [outgoingPatchNativeJacobian_coe]
  exact h.symm

theorem outgoingPostedCoordinates_true_slot (w : E4) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    outgoingPostedCoordinates x d n S hn anchor Q P q hq z hzP
      (mfderiv (𝓡 4) (𝓡 4) P.map z w) =
        outgoingPatchNativeJacobian x d n S hn anchor Q P q hq z hzP w := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  let A := outgoingPatchNativeJacobian x d n S hn anchor Q P q hq z hzP
  change A (mfderiv (𝓡 4) (𝓡 4) P.map.symm (P.map z)
    (mfderiv (𝓡 4) (𝓡 4) P.map z w)) = A w
  apply congrArg (fun v : E4 => A v)
  exact congrArg (fun L : E4 →L[ℝ] E4 => L w) (coordinateDerivative_left P z hzP)
include hq hzP in
/-- The posted map in the derivative theorem is the literal old outgoing
ball-valued dictionary, after inclusion into its Euclidean model. The
germ is supplied by CP881 on this same P, independently of any choice
of CP033 lift. -/
theorem outgoingPostedCoordinates_original_germ :
    ∃ l : E4 → outgoingComplementOpen x d,
      (P.map : E4 → ActualTwoCapComplement x d S.completion) =ᶠ[𝓝 z]
        outgoingComplementInclusion x d S.completion ∘ l ∧
      (fun y : ActualTwoCapComplement x d S.completion =>
        (actualOutgoingClosedBallPoint x d (l (P.map.symm y))).val) =ᶠ[𝓝 (P.map z)]
      (fun y : ActualTwoCapComplement x d S.completion =>
        outgoingCapAmbient x d n S hn q (P.map.symm y)) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  have hsz : z ∈ Q.D7.native.domain P.index := P.source_subset hzP
  have hrz := outgoingPatchRegular x d n S hn anchor Q P z hzP
  have hd : z ∈ (outgoing809NormalizedChart x d n S hn q).domain := by
    rw [GG07Data.literal_domain] at hsz
    change z ∈ (normalized809Family x d n S hn Q.D7.charts.beta
      (Q.D7.charts.finite.index P.index)).domain at hsz
    simpa only [hq, normalized809Family] using hsz
  have hp (t : E4) : Q.D7.native.projection P.index t =
      (outgoing809NormalizedChart x d n S hn q).projection t := by
    rw [GG07Data.literal_projection]
    change (normalized809Family x d n S hn Q.D7.charts.beta
      (Q.D7.charts.finite.index P.index)).projection t = _
    simp only [hq, normalized809Family]
  have hreg : (outgoing809NormalizedChart x d n S hn q).projection z ∉
      actualTwoCapDivisor x d S.completion := by
    simpa only [hp z] using hrz
  have hpost (t : E4) (ht : t ∈ P.map.source)
      (_ : t ∈ (outgoing809NormalizedChart x d n S hn q).domain) :
      (P.map t).val = (outgoing809NormalizedChart x d n S hn q).projection t :=
    (P.projection t ht).trans (hp t)
  obtain ⟨l, U, hUo, hzU, _hl, hball, hregular⟩ :=
    outgoing1041_dictionary_lift x d n S hn q z hd hreg P.map hzP hpost
  have hR : (P.map : E4 → ActualTwoCapComplement x d S.completion) =ᶠ[𝓝 z]
      outgoingComplementInclusion x d S.completion ∘ l := by
    filter_upwards [hUo.mem_nhds hzU] with t ht
    exact hregular t ht
  let a := actual950OutgoingWeight x d n hn q (outgoing809SignData x d n S hn q).center
  let r := (retained950NativeGauge a).symm
  have hval : (fun t => (actualOutgoingClosedBallPoint x d (l t)).val) =ᶠ[𝓝 z]
      outgoingCapAmbient x d n S hn q := by
    filter_upwards [hUo.mem_nhds hzU] with t ht
    change (actualOutgoingClosedBallPoint x d (l t)).val =
      (capBranchedProjection x d n (actual962Chart x d n hn q (r t))).val
    exact congrArg (fun b : ClosedBall4 => b.val) (hball t ht)
  have ht : Tendsto P.map.symm (𝓝 (P.map z)) (𝓝 z) := by
    have hc := P.map.symm.toOpenPartialHomeomorph.continuousAt (P.map.map_source hzP)
    change Tendsto (P.map.symm : ActualTwoCapComplement x d S.completion → E4)
      (𝓝 (P.map z)) (𝓝 (P.map.symm (P.map z))) at hc
    exact Eq.mp (congrArg (fun w : E4 => Tendsto
      (P.map.symm : ActualTwoCapComplement x d S.completion → E4)
      (𝓝 (P.map z)) (𝓝 w)) (P.map.left_inv hzP)) hc
  exact ⟨l, hR, hval.comp_tendsto ht⟩

end Base

section Tensor
variable (hS : S.GeometryConditions)
  (hAb : EndpointIndexContracts.AbelianBoundary S) (pos : PositiveNormalConvention S)
  (hR : ReductionEndCondition S.bundle S.normalReduction)
  (P : Patch Q.D7) (q : actual962FullPiece x d n)
  (hq : Q.D7.charts.finite.index P.index = .inl q)
  (z : E4) (hzP : z ∈ P.map.source)

local notation "D29" => (P026Original.ofOriginal x d n S hS hAb pos anchor hn Q hR).D29
local notation "Vsel" => selectedFibre x d n S hS hAb anchor hn Q.D7 P.index
local notation "Vord" => (D29).ordinaryBundle.Fiber (P.map z)
local notation "J" => outgoingPatchNativeJacobian x d n S hn anchor Q P q hq z hzP
local notation "A" => outgoingPostedCoordinates x d n S hn anchor Q P q hq z hzP

/-- Use the actual original two-stage GG29 readout, not an arbitrary
target tensor chosen merely to satisfy a compatibility hypothesis. -/
def outgoingPostedTwoForm (U : NativeAlternating 4 2 Vsel) :
    NativeAlternating 4 2 Vord :=
  alternatingTransport 2 A (ContinuousLinearEquiv.refl ℝ Vord)
    (alternatingReadout (D29).ordinary.family hS hAb anchor 2 P (P.map z)
      (P.map.map_source hzP) U)

theorem outgoingPostedTwoForm_true_slots (U : NativeAlternating 4 2 Vsel)
    (v : Fin 2 → E4) :
    outgoingPostedTwoForm x d n S hn anchor Q hS hAb pos hR P q hq z hzP U
      (fun j => J (v j)) = (D29).ordinaryFibreReadout P (P.map z) (U v) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  change alternatingReadout (D29).ordinary.family hS hAb anchor 2 P
    (P.map z) (P.map.map_source hzP) U (fun j => (A).symm (J (v j))) = _
  have hs : (fun j => (A).symm (J (v j))) =
      fun j => mfderiv (𝓡 4) (𝓡 4) P.map z (v j) := by
    funext j
    have hj := outgoingPostedCoordinates_true_slot x d n S hn anchor Q P q hq z hzP (v j)
    change A (mfderiv (𝓡 4) (𝓡 4) P.map z (v j)) = J (v j) at hj
    rw [← hj, ContinuousLinearEquiv.symm_apply_apply]
  exact (congrArg (fun w : Fin 2 → E4 =>
    alternatingReadout (D29).ordinary.family hS hAb anchor 2 P
      (P.map z) (P.map.map_source hzP) U w) hs).trans
    (alternatingReadout_true_slots (D29).ordinary.family hS hAb anchor 2 P z hzP U v)

/-- The target values read in the literal original cyclic quotient. The
codomain above remains the genuine normed GG29 fibre. This statement does
not give that old quotient subtype a pre-existing CLM instance. -/
theorem outgoingPostedTwoForm_original_quotient (U : NativeAlternating 4 2 Vsel)
    (v : Fin 2 → E4) :
    letI : NeZero n := ⟨Nat.ne_of_gt hn⟩
    let D20 := originalD20 x d n S anchor
    let y := P.map z
    let hy := P.map.map_source hzP
    (P026GG29CapReadout.outgoingReadout D29 pos D20 P q hq y hy
      (outgoingPostedTwoForm x d n S hn anchor Q hS hAb pos hR P q hq z hzP U
        (fun j => J (v j)))).val =
      represented (outgoingAction x d n hn) (originalRho hS hAb pos anchor D20)
        (P026GG28CapGlobalOutgoing.physicalLift x d n S hn q z)
        (initialFrame S hS hAb anchor
          (selectedCoordinates x d n S hS hAb anchor hn Q.D7 P.index (U v))) := by
  letI : NeZero n := ⟨Nat.ne_of_gt hn⟩
  let D20 := originalD20 x d n S anchor
  let y := P.map z
  let hy := P.map.map_source hzP
  dsimp only
  rw [outgoingPostedTwoForm_true_slots]
  have h := P026GG29CapReadout.outgoingReadout_original D29 pos D20 P q hq y hy (U v)
  rw [show P.map.symm y = z from P.map.left_inv hzP] at h
  exact h
end Tensor
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P030ExactHodge
