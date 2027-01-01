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

namespace KnotHolonomy.ProofExecution20261113.OriginalSmoothNativeTwoFormSuppliesAPureNeutralTarget

universe u

private theorem lift_form {X : Type} [TopologicalSpace X] [CompactSpace X]
    {A : NativeAtlasData X} {V : A.Chart → Type u}
    [∀ i, NormedAddCommGroup (V i)] [∀ i, InnerProductSpace ℝ (V i)]
    (B : NativeAdjointData A V) (R : NativeAlternatingTensorData A V (neutral B) 2)
    (H : NativeHodgeTwoData A V) (hH : NativeHodgeTwoLaws A V (neutral B) R H)
    (a : InvariantForm A 2) (c : EuclideanSpace ℝ (Fin 3)) :
    ∃ t : ActualNativeCores.SelfDual A V (neutral B) R H,
      ∀ (i : A.Chart) (z : A.Model), z ∈ A.domain i →
        ∃ b : NativeAlternating A.dimension 2 (V i),
          (∀ v, Geometry.GG37.nativeColour A V B i (b v) = (a.coefficient i z v).re • c) ∧
          t.val.val i z = (2⁻¹ : ℝ) • (b + H.star i z b) := by
  let C := Geometry.GG37.nativeColour A V B
  let J := fun i => ContinuousLinearMap.compContinuousAlternatingMapCLM ℝ A.Model ℂ (V i)
    (Fin 2) (Complex.reCLM.smulRight ((C i).symm c))
  let f := fun i z => J i (a.coefficient i z)
  have hf (i : A.Chart) (z : A.Model) (v : Fin 2 → A.Model) :
      C i (f i z v) = (a.coefficient i z v).re • c := by
    change C i ((a.coefficient i z v).re • (C i).symm c) = _
    rw [map_smul, LinearIsometryEquiv.apply_symm_apply]
  have hd (i : A.Chart) (k : ZMod (A.order i)) (z : A.Model) (hz : z ∈ A.domain i) :
      f i (A.deck i k z) = R.deck i k z (f i z) := by
    apply ContinuousAlternatingMap.ext
    intro v
    apply (C i).injective
    rw [R.deck_apply i k z hz]
    let w := fun j => (A.deckDerivative i k z).symm (v j)
    change C i (f i (A.deck i k z) v) = C i (f i z w)
    rw [hf, hf, ← a.deck_invariant i k z hz]
    change _ = (a.coefficient i (A.deck i k z) (fun j => A.deckDerivative i k z (w j))).re • c
    rw [show (fun j => A.deckDerivative i k z (w j)) = v from
      funext fun j => (A.deckDerivative i k z).apply_symm_apply (v j)]
  have ho (e : A.Arrow) (z : A.Model) (hz : z ∈ A.arrowDomain e) :
      f (A.targetChart e) (A.arrow e z) = R.overlap e z (f (A.sourceChart e) z) := by
    apply ContinuousAlternatingMap.ext
    intro v
    apply (C (A.targetChart e)).injective
    rw [R.overlap_apply e z hz]
    let w := fun j => (A.derivative e z).symm (v j)
    change C (A.targetChart e) (f _ _ v) =
      C (A.targetChart e) (transfer B _ _ (f (A.sourceChart e) z w))
    rw [colour_read, hf, hf, ← a.arrow_invariant e z hz]
    change _ = (a.coefficient (A.targetChart e) (A.arrow e z)
      (fun j => A.derivative e z (w j))).re • c
    rw [show (fun j => A.derivative e z (w j)) = v from
      funext fun j => (A.derivative e z).apply_symm_apply (v j)]
  let g := fun i => (A.domain i).indicator
    (fun z => (2⁻¹ : ℝ) • (f i z + H.star i z (f i z)))
  have hg (i : A.Chart) (z : A.Model) (hz : z ∈ A.domain i) :
      g i z = (2⁻¹ : ℝ) • (f i z + H.star i z (f i z)) := indicator_of_mem hz _
  have hcore : g ∈ NativeCompactCore.Core A (fun i => NativeAlternating A.dimension 2 (V i))
      R.toNativeLinearTransport := by
    refine ⟨?_, ⟨?_, ?_⟩, ⟨univ, isCompact_univ, ?_⟩, ?_⟩
    · intro i
      have hs : ContDiffOn ℝ ∞ (f i) (A.domain i) := (J i).contDiff.comp_contDiffOn (a.smooth i)
      have hr : ContDiffOn ℝ ∞ (fun _ : A.Model => (2⁻¹ : ℝ)) (A.domain i) := contDiffOn_const
      exact (hr.smul (hs.add ((H.smooth i).clm_apply hs))).congr (hg i)
    · intro i k z hz
      change g i (A.deck i k z) = R.deck i k z (g i z)
      rw [hg i _ (A.deck_mem i k z hz), hg i z hz, hd i k z hz, hH.deck i k z hz,
        map_smul, map_add]
    · intro e z hz
      change g (A.targetChart e) (A.arrow e z) = R.overlap e z (g (A.sourceChart e) z)
      rw [hg _ _ (A.arrow_mem e z hz), hg _ z (A.arrowDomain_subset e hz), ho e z hz,
        hH.overlap e z hz, map_smul, map_add]
    · intro i z _ hz
      exact (hz (mem_univ _)).elim
    · intro i z hz
      exact indicator_of_notMem hz _
  refine ⟨⟨⟨g, hcore⟩, ?_⟩, fun i z hz => ⟨f i z, hf i z, hg i z hz⟩⟩
  intro i z hz
  change H.star i z (g i z) = g i z
  rw [hg i z hz, map_smul, map_add, H.involution i z hz, add_comm]

theorem smooth_native_two_form_supplies_a_pure_neutral_target :
  ∀ (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) [NeZero n]
    (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
    (hAb : EndpointIndexContracts.AbelianBoundary S) (pos : PositiveNormalConvention S)
    (anchor : Circle) (hn : 0 < n) (w : Paired x d n S hn anchor)
    (hR : ReductionEndCondition S.bundle S.normalReduction)
    {reducible : Bool → Prop}
    (hphi : KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions S reducible)
    (mu : Bool → ℝ),
    let CC := clearChannel x d n S hS hAb pos anchor hn w hR hphi mu
    ∀ (a : InvariantForm CC.atlas 2) (c : EuclideanSpace ℝ (Fin 3)),
      ∃ t : CC.TargetCore, t.1 = 0 ∧
        ∀ (i : CC.atlas.Chart) (z : CC.atlas.Model), z ∈ CC.atlas.domain i →
          ∃ b : NativeAlternating CC.atlas.dimension 2 (CC.colour i),
            (∀ v, Geometry.GG37.nativeColour CC.atlas CC.colour CC.adjoint i (b v) =
              (a.coefficient i z v).re • c) ∧
            t.2.val.val i z = (2⁻¹ : ℝ) • (b + CC.hodge.star i z b) := by
  intro x d n _ S hS hAb pos anchor hn w hR reducible hphi mu CC a c
  let _ : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
    Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
  let _ : CompactSpace (ActualTwoCapAttachment x d S.completion) := actualTwoCapAttachment_compactSpace x d S.completion
  let B := (P026Original.ofOriginal x d n S hS hAb pos anchor hn w.Q hR).D28.native
  obtain ⟨t, ht⟩ := lift_form B _ _ (clearStar x d n S hS hAb pos anchor hn w hR) a c
  exact ⟨(0, t), rfl, ht⟩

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
    ∀ (a : InvariantForm CC.atlas 2) (c : EuclideanSpace ℝ (Fin 3)),
      ∃ t : CC.TargetCore, t.1 = 0 ∧
        ∀ (i : CC.atlas.Chart) (z : CC.atlas.Model), z ∈ CC.atlas.domain i →
          ∃ b : NativeAlternating CC.atlas.dimension 2 (CC.colour i),
            (∀ v, Geometry.GG37.nativeColour CC.atlas CC.colour CC.adjoint i (b v) =
              (a.coefficient i z v).re • c) ∧
            t.2.val.val i z = (2⁻¹ : ℝ) • (b + CC.hodge.star i z b) := smooth_native_two_form_supplies_a_pure_neutral_target.{u}

end KnotHolonomy.ProofExecution20261113.OriginalSmoothNativeTwoFormSuppliesAPureNeutralTarget
