import GeometryTargetRegularity

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
open Set Function
open scoped ContDiff Topology BigOperators Matrix
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P038Geometry
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
open KnotHolonomy.ContractRevision20261110.SourceActualTwoCapGluing001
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

theorem originalExterior_norm_six_smoothFrame (i : (A).Chart) (z : (A).domain i)
    (p : NativeChartLocalization.genuineTargetFibre H Q.D8.metric B i z) :
    ‖p‖ ^ 2 = ‖p.1‖ ^ 2 + ∑ k : Fin 6,
      ‖actualTwoFormFrameCoefficient p.2.val (actualTangentBasis Q.D8.metric i z) k‖ ^ 2 := by
  have hb : (fun j => actualTangentBasis Q.D8.metric i z j) =
      actualTangentFrame Q.D8.metric i z := by
    funext j
    erw [actualTangentBasis_on Q.D8.metric i z z.property,
      metricUnitBasis_apply, actualTangentFrame_on Q.D8.metric i z z.property]
  have hN := Geometry.GG37.actualGenuineMetric_norm_sq A F H Q.D8.metric B i z z.property p.2
  change ‖p.2‖ ^ 2 = NativeFiniteJets.orderedCoefficientEnergy
    (Geometry.GG37.nativeMetricFrame A Q.D8.metric i z) p.2.val.toContinuousMultilinearMap at hN
  have hm := actualTangentFrame_energy Q.D8.metric i z z.property p.2.val.toContinuousMultilinearMap
  have hslots := P030PointwiseTarget.function_slots_eq_double A F i
    (actualTangentFrame Q.D8.metric i z) p.2.val
  have hsix := actualTwoForm_ordered_norm_sq p.2.val (actualTangentFrame Q.D8.metric i z)
  have htwo : ‖p.2‖ ^ 2 = 2 * ∑ k : Fin 6,
      ‖actualTwoFormFrameCoefficient p.2.val (actualTangentBasis Q.D8.metric i z) k‖ ^ 2 := by
    erw [hN, ← hm]
    change (∑ s : Fin 2 → Fin 4, ‖p.2.val (fun j => actualTangentFrame Q.D8.metric i z (s j))‖ ^ 2) = _
    erw [hslots, hsix]
    congr 1
    apply Finset.sum_congr rfl
    intro k _
    erw [show (actualTangentBasis Q.D8.metric i z : Fin 4 → E4) =
      actualTangentFrame Q.D8.metric i z from hb]
  have hex := KnotHolonomy.ContractRevision20261114.NormalizedTarget058.exterior_norm_sq
    (F i) (OriginalSD x d n S hS hAb pos anchor hn Q hReduction i z.val z.property) p
  erw [hex, htwo]
  ring

theorem originalTargetFrame_norm_sq (i : (A).Chart) (z : (A).domain i)
    (p : NativeChartLocalization.genuineTargetFibre H Q.D8.metric B i z) :
    ‖originalTargetFrame x d n S hS hAb pos anchor hn Q hReduction i z p‖ ^ 2 = ‖p‖ ^ 2 := by
  letI : FiniteDimensional ℝ (F i) := FiniteDimensional.of_injective
    (Geometry.GG37.nativeColour A F B i).toLinearMap (Geometry.GG37.nativeColour A F B i).injective
  let c := actualTwoFormFrameCoefficient p.2.val (actualTangentBasis Q.D8.metric i z)
  have hc : actualTwoFormCoefficientHodge c = c := by
    erw [← originalHodge_smoothFrame x d n S hS hAb anchor hn Q i z.val z.property]
    have hp := p.2.property
    change (H).star i z p.2.val = p.2.val at hp
    erw [hp]
  have hcsum : (∑ k : Fin 6, ‖c k‖ ^ 2) = 2 * ∑ j : Fin 3, ‖firstThree c j‖ ^ 2 := by
    calc
      _ = ∑ k : Fin 6, ‖plusCoefficients (firstThree c) k‖ ^ 2 :=
        congrArg (fun f : Fin 6 → F i => ∑ k, ‖f k‖ ^ 2) (plusCoefficients_firstThree c hc).symm
      _ = _ := plusCoefficients_norm_sq (firstThree c)
  change ‖normalizedTargetComponents (Geometry.GG37.nativeColour A F B i) (p.1,firstThree c)‖ ^ 2 = _
  erw [normalizedTargetComponents_norm_sq,
    originalExterior_norm_six_smoothFrame x d n S hS hAb pos anchor hn Q hReduction i z p]
  exact congrArg (fun t : ℝ => ‖p.1‖ ^ 2 + t) hcsum.symm

/-- An actual isometry of the genuine half-ordered target, not a rank-only proxy. -/
def originalTargetIsometry (i : (A).Chart) (z : (A).domain i) :
    NativeChartLocalization.genuineTargetFibre H Q.D8.metric B i z ≃ₗᵢ[ℝ]
      EuclideanSpace ℝ (Fin 12) :=
  { (originalTargetFrame x d n S hS hAb pos anchor hn Q hReduction i z).toLinearEquiv with
    norm_map' := fun p => (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      (originalTargetFrame_norm_sq x d n S hS hAb pos anchor hn Q hReduction i z p) }

theorem originalTargetFrame_pairing (i : (A).Chart) (z : (A).domain i)
    (p q : NativeChartLocalization.genuineTargetFibre H Q.D8.metric B i z) :
    inner ℝ (originalTargetFrame x d n S hS hAb pos anchor hn Q hReduction i z p)
      (originalTargetFrame x d n S hS hAb pos anchor hn Q hReduction i z q) = inner ℝ p q :=
  (originalTargetIsometry x d n S hS hAb pos anchor hn Q hReduction i z).inner_map_map p q

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P038Geometry
