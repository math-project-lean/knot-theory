import KnotHolonomy.ContractRevision20261030.ActualTranslatedOrdinaryPatchEstimate
import KnotHolonomy.ContractRevision20261030.ActualOrdinaryFrozenInverseBessel
import KnotHolonomy.ContractRevision20261030.ActualTranslatedOrdinaryCovariantJetEnergy
import KnotHolonomy.ContractRevision20261030.ActualReferencePairHighEnergy

set_option maxHeartbeats 8000000

/-!
SOURCE_ONLY until exact full native validation and recursive axiom audit.

The actual ordinary packet, SAME smooth pair representative, and SAME
genuine target produce the cutoff readout internally. Its fixed inverse
frame feeds the actual translated physical covariant-jet bound. There
is no independent high-jet, weak equation, arbitrary Bessel witness, or
smooth target representative supplied as a new public assumption.

Only original S.measure and the original E21 weightedJet(T,j) occur in
the physical conclusion. The RHS is the literal translated outer-patch
restriction of the SAME pair zero jet plus genuine target jet density.
It is enlarged to the actual expanded slab only by the original set
inclusion. A separate finite C for each j is chosen before every shift,
D0,x,y,T. The anchor is fixed first; no all-anchor bound is required.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory Filter
open scoped Topology ContDiff Manifold BigOperators ENNReal BesselPotentialSpace

namespace KnotHolonomy.ContractRevision20261030.ActualOrdinaryPacketPhysicalEnergy
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint
open KnotHolonomy.FullContracts20261013.CovariantSobolev (SmoothTensor)
open KnotHolonomy.ContractRevision20261020
open PositiveWeightSupply NativeEndReferenceCalculus NativeEndPhysicalInverse
open NativeEndTranslationSlabs NativeTimeSlabCover
open KnotHolonomy.ContractRevision20261021.ASDDomains
open KnotHolonomy.ContractRevision20261021.FaithfulCompletion
open KnotHolonomy.ContractRevision20261030
open ActualRegularBackgroundDifference ActualOriginalLowerClosure ActualReferencePairClosure
open ActualGenuineTargetRangeApproximation ActualBaselineFixedLocalPatches
open ActualOrdinaryEndGeometry ActualTranslatedOrdinaryTensorReadout
open ActualTranslatedOrdinaryPatchEstimate ActualOrdinaryFrozenInverseBessel
open ActualTranslatedOrdinaryCovariantJetEnergy ActualTranslatedTargetForcingEnergy
open ActualReferencePairHighEnergy

private theorem fourRowsBessel_change_grade {s t : ℝ} (he : s = t)
    (R : Fin 4 → Fin coefficientDimension → H^{s}(Model 4,ℂ)) :
    ∃ R' : Fin 4 → Fin coefficientDimension → H^{t}(Model 4,ℂ),
      (∀ j out, (R' j out).toDistr = (R j out).toDistr) ∧
      ‖R'‖ₑ^(2 : ℕ) = ‖R‖ₑ^(2 : ℕ) := by
  subst t
  exact ⟨R,fun _ _ => rfl,rfl⟩

universe u
variable {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} disk nu omega) (hS : S.GeometryConditions)
local instance : MeasurableSpace (ASDGeometry.Complement S.completion) :=
  borel (ASDGeometry.Complement S.completion)
local instance : BorelSpace (ASDGeometry.Complement S.completion) := ⟨rfl⟩
local instance : FiberBundle AdjointModel (Fiber S.bundle) := S.adjoint.fiberBundle
local instance : VectorBundle ℝ AdjointModel (Fiber S.bundle) := S.adjoint.vectorBundle
local instance : ContMDiffVectorBundle ∞ AdjointModel (Fiber S.bundle) (𝓡 4) := S.adjoint.smoothBundle
variable {delta : Bool → ℝ}
  (hphi : KnotHolonomy.ContractRevision20261020.ASDDomains.RegularEndRescalingCondition
    S.bundle S.atlas (fun _ => True) delta S.weight)

private theorem translated_ambient_subset_inner
    (side : Bool) (anchor : endSource (G := S.completion) side) (ell : ℕ)
    (p : ActualOrdinaryBaselinePatch S hphi side ell) (c : ℝ) (hc : 0 ≤ c) :
    nativePhysicalEndTranslation S.completion side anchor c hc ''
      ((Subtype.val : ASDGeometry.Complement S.completion → Completion.Ambient disk) ⁻¹' p.ambient) ⊆
      actualTranslatedOrdinaryBase S side anchor c hc p.point '' p.cutoffs.inner := by
  rintro q ⟨r,hr,rfl⟩
  obtain ⟨z,hz,hzr⟩ := p.ambient_subset hr
  refine ⟨z,interior_subset hz,?_⟩
  exact congrArg (nativePhysicalEndTranslation S.completion side anchor c hc) (Subtype.ext hzr)

private theorem translated_outer_subset_baseline_translation
    (side : Bool) (anchor : endSource (G := S.completion) side) (ell : ℕ)
    (p : ActualOrdinaryBaselinePatch S hphi side ell) (c : ℝ) (hc : 0 ≤ c) :
    actualOrdinaryPacketTranslatedPhysicalPatch S hphi side anchor ell p c hc ⊆
      nativePhysicalEndTranslation S.completion side anchor c hc ''
        ((Subtype.val : ASDGeometry.Complement S.completion → Completion.Ambient disk) ⁻¹'
          actualBaselineTailOpen S side) := by
  rintro q ⟨z,hz,rfl⟩
  exact ⟨(extChartAt (𝓡 4) p.point).symm z,(p.cutoffs.outer_subset hz).2,rfl⟩

include hS in
/-- One actual ordinary packet supplies the SAME physical j-th jet.
Genuine y and the smooth representative are the existing intermediate
objects used by high-completion admission; no independent PDE or
higher-jet premise is passed to this theorem. -/
theorem actualOrdinaryPacket_physicalJet_energy_uniform
    (side : Bool) (anchor : endSource (G := S.completion) side)
    (ell : ℕ) (hell : ell ≤ S.order-1)
    (p : ActualOrdinaryBaselinePatch S hphi side ell) (j : ℕ) (hj : j ≤ ell+1) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ (c : ℝ) (hc : 0 ≤ c)
      (D0 : actualGraphSource S →L[ℝ] actualGraphTarget S)
      (hD0 : actualGraphRealizes S (fun _ => 0) D0)
      (x : actualReferencePairSpace S D0) (y : actualGraphTarget S),
      y ∈ actualGenuineHighTargetCore S →
      actualReferencePairOutput S D0 x = actualHighToBaseTarget S y →
      ∀ (T : CovariantTensor S.bundle 1) (hT : SmoothTensor AdjointModel T),
        PhysicalRealization S.bundle S.adjoint S.atlas S.metricData.metric S.measure
          S.reference.val.val S.nativeAdjoint 1 0 (fun _ => 1) (actualReferencePairValue S D0 x) T →
        (∫⁻ q in nativePhysicalEndTranslation S.completion side anchor c hc ''
          ((Subtype.val : ASDGeometry.Complement S.completion → Completion.Ambient disk) ⁻¹' p.ambient),
          ‖KnotHolonomy.ContractRevision20261021.CovariantSobolev.weightedJet
            AdjointModel S.metricData.metric S.nativeAdjoint.val coefficientBasis
            (fun _ => 1) T j q‖ₑ^(2 : ℕ) ∂S.measure) ≤
          C*∫⁻ q in actualOrdinaryPacketTranslatedPhysicalPatch S hphi side anchor ell p c hc,
            actualReferencePairHighEnergyDensity S ell hell D0 x y q ∂S.measure := by
  classical
  have hUO : p.cutoffs.gainDomain ⊆ actualOrdinaryBaselineDomain S side p.point :=
    p.cutoffs.gain_subset.trans p.cutoffs.valueDomain_subset
  have hUChart := hUO.trans inter_subset_left
  have hUEnd : ∀ z ∈ p.cutoffs.gainDomain,
      ((extChartAt (𝓡 4) p.point).symm z).val ∈ actualEndOpen S.completion side := by
    intro z hz
    exact (hUO hz).2.1
  have hUTime : ∀ z ∈ p.cutoffs.gainDomain,
      1 < actualAttachedTime disk ((extChartAt (𝓡 4) p.point).symm z).val := by
    intro z hz
    exact (hUO hz).2.2.1
  have hz0 : extChartAt (𝓡 4) p.point p.point ∈ (extChartAt (𝓡 4) p.point).target :=
    (hUChart p.cutoffs.center_gain).1
  have hJet := actualTranslatedOrdinaryPhysicalJet_single_cutoff_energy_bound
    S hS side anchor p.point p.cutoffs.gainDomain p.cutoffs.gain_open hUChart hUEnd hUTime
    p.cutoffs.inner p.cutoffs.inner_compact p.cutoffs.inner_subset_gain
    p.cutoffs.psi p.cutoffs.psi_one_nhds 1 (ell+1) j hj
  obtain ⟨CJ,hCJ,hphysicalJet⟩ := hJet
  obtain ⟨CX,hCX,hLocal⟩ := actualTranslatedOrdinaryPacket_localized_bound
    S hS hphi side anchor ell hell p
  let M := actualOrdinaryFrozenInverseArrayMap S p.point (extChartAt (𝓡 4) p.point p.point)
    (H^{((ell+1 : ℕ) : ℝ)}(Model 4,ℂ))
  let C : ℝ≥0∞ := CJ*‖M‖ₑ^2*CX
  have hC : C < ⊤ := ENNReal.mul_lt_top
    (ENNReal.mul_lt_top hCJ (ENNReal.pow_lt_top enorm_lt_top)) hCX
  refine ⟨C,hC,?_⟩
  intro c hc D0 hD0 x y hy hout T hT hphysical
  obtain ⟨a,_hvalue,hR,hRbound⟩ := hLocal c hc D0 hD0 x y hy hout T hT hphysical
  let R : Fin 4 → Fin coefficientDimension → H^{(ell : ℝ)+1}(Model 4,ℂ) := p.readout a
  have htransport := @fourRowsBessel_change_grade ((ell : ℝ)+1) (((ell+1 : ℕ) : ℝ))
    (by norm_num) R
  let R' := htransport.choose
  have hInv := actualOrdinaryFrozenInverseBessel_same_cutoff S side anchor c hc p.point
    (extChartAt (𝓡 4) p.point p.point) hz0 (ell+1) T p.cutoffs.psi.fn R' (fun j out => by
      obtain ⟨hLp,hD⟩ := hR j out
      exact ⟨hLp,(htransport.choose_spec.1 j out).trans hD⟩)
  have hb := hInv.1
  have hbn := hInv.2
  let b := M R'
  let E := ∫⁻ q in actualOrdinaryPacketTranslatedPhysicalPatch S hphi side anchor ell p c hc,
    actualReferencePairHighEnergyDensity S ell hell D0 x y q ∂S.measure
  have hRE : ‖R'‖ₑ^2 ≤ CX*E :=
    htransport.choose_spec.2.trans_le (hRbound.trans (mul_le_mul le_rfl
      (le_lintegral_add (fun q => ‖(actualReferencePairValue S D0 x).val 0 q‖ₑ^2)
        (actualTranslatedHighTargetJetEnergy S ell hell y)) bot_le bot_le))
  have hbE : ‖b‖ₑ^2 ≤ (‖M‖ₑ^2*CX)*E :=
    hbn.trans ((mul_le_mul le_rfl hRE bot_le bot_le).trans_eq (mul_assoc _ _ _).symm)
  calc
    _ ≤ ∫⁻ q in actualTranslatedOrdinaryBase S side anchor c hc p.point '' p.cutoffs.inner,
        ‖KnotHolonomy.ContractRevision20261021.CovariantSobolev.weightedJet
          AdjointModel S.metricData.metric S.nativeAdjoint.val coefficientBasis
          (fun _ => 1) T j q‖ₑ^2 ∂S.measure :=
      lintegral_mono_set (translated_ambient_subset_inner S hphi side anchor ell p c hc)
    _ ≤ CJ*‖b‖ₑ^2 := hphysicalJet c hc T hT b hb
    _ ≤ CJ*((‖M‖ₑ^2*CX)*E) := mul_le_mul le_rfl hbE bot_le bot_le
    _ = C*E := by dsimp only [C]; simp only [mul_assoc]

include hS in
/-- The per-j actual ordinary supplier required by the finite baseline
cover. The fixed constant precedes n,D0,x,y,T, and the RHS is exactly
the shared expanded-slab density. No whole-space norm is repeated. -/
theorem actualOrdinaryPacket_expanded_slab_energy
    (side : Bool) (anchor : endSource (G := S.completion) side)
    (ell : ℕ) (hell : ell ≤ S.order-1)
    (p : ActualOrdinaryBaselinePatch S hphi side ell) (j : ℕ) (hj : j ≤ ell+1) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ (n : ℕ) (hn : 2 ≤ n)
      (D0 : actualGraphSource S →L[ℝ] actualGraphTarget S)
      (hD0 : actualGraphRealizes S (fun _ => 0) D0)
      (x : actualReferencePairSpace S D0) (y : actualGraphTarget S),
      y ∈ actualGenuineHighTargetCore S →
      actualReferencePairOutput S D0 x = actualHighToBaseTarget S y →
      ∀ (T : CovariantTensor S.bundle 1) (hT : SmoothTensor AdjointModel T),
        PhysicalRealization S.bundle S.adjoint S.atlas S.metricData.metric S.measure
          S.reference.val.val S.nativeAdjoint 1 0 (fun _ => 1) (actualReferencePairValue S D0 x) T →
        (∫⁻ q in nativePhysicalEndTranslation S.completion side anchor ((n : ℝ)-2)
          (nativeTailTranslationAmount_nonneg n hn) ''
          ((Subtype.val : ASDGeometry.Complement S.completion → Completion.Ambient disk) ⁻¹' p.ambient),
          ‖KnotHolonomy.ContractRevision20261021.CovariantSobolev.weightedJet
            AdjointModel S.metricData.metric S.nativeAdjoint.val coefficientBasis
            (fun _ => 1) T j q‖ₑ^(2 : ℕ) ∂S.measure) ≤
          C*∫⁻ q in actualExpandedTimeSlab S.completion n,
            actualReferencePairHighEnergyDensity S ell hell D0 x y q ∂S.measure := by
  obtain ⟨C,hC,hbound⟩ := actualOrdinaryPacket_physicalJet_energy_uniform
    S hS hphi side anchor ell hell p j hj
  refine ⟨C,hC,?_⟩
  intro n hn D0 hD0 x y hy hout T hT hphysical
  apply (hbound ((n : ℝ)-2) (nativeTailTranslationAmount_nonneg n hn)
    D0 hD0 x y hy hout T hT hphysical).trans
  exact mul_le_mul le_rfl (lintegral_mono_set
    ((translated_outer_subset_baseline_translation S hphi side anchor ell p
      ((n : ℝ)-2) (nativeTailTranslationAmount_nonneg n hn)).trans
        (actualBaselineTailOpen_translation_subset_expanded S side anchor n hn))) bot_le bot_le

#print axioms actualOrdinaryPacket_physicalJet_energy_uniform
#print axioms actualOrdinaryPacket_expanded_slab_energy
end KnotHolonomy.ContractRevision20261030.ActualOrdinaryPacketPhysicalEnergy
end
