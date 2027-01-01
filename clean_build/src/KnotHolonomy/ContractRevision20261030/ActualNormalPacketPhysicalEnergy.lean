import KnotHolonomy.ContractRevision20261030.ActualTranslatedNormalPatchEstimate
import KnotHolonomy.ContractRevision20261030.ActualNormalFrozenInverseBessel
import KnotHolonomy.ContractRevision20261030.ActualTranslatedOffAxisJetEnergy
import KnotHolonomy.ContractRevision20261030.ActualReferencePairHighEnergy

set_option maxHeartbeats 8000000

/-!
SOURCE_ONLY until complete native validation and recursive axiom audit.

Compose the SAME normal packet readout, its actual frozen inverse frame,
and the weaker off-axis physical jet estimate. Smoothness and physical
realization belong to the SAME original T supplied by CanonicalSmooth.
The retained local Bessel witness is never replaced; no high jet of the
low pair is an input. The only density on every translated outer patch
is ActualReferencePairHighEnergyDensity. Its restriction is enlarged to
the original expanded time slab only after the actual set inclusion.
The anchor is fixed before constants; shifts and all data come later.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory Filter
open scoped Topology ContDiff Manifold BigOperators ENNReal BesselPotentialSpace

namespace KnotHolonomy.ContractRevision20261030.ActualNormalPacketPhysicalEnergy
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint CovariantSobolev
open KnotHolonomy.ContractRevision20261020
open PositiveWeightSupply NativeEndReferenceCalculus NativeEndPhysicalInverse
open NativeEndTranslationSlabs NativeTimeSlabCover NativeTranslatedCoverGradient
open NativeTranslatedCoverPatch NativeTranslatedNormalMeasure NativeTranslatedPhysicalChart
open NativeNormalComplementChart NativeNormalCoverPhysicalIntegration
open KnotHolonomy.ContractRevision20261021.ASDDomains
open KnotHolonomy.ContractRevision20261021.FaithfulCompletion
open KnotHolonomy.ContractRevision20261029
open ActualNormalJetGraphEstimate ActualNormalCoulombValueL2 ActualNormalFrozenScalarUnits
open ActualTranslatedNormalJetEnergy
open KnotHolonomy.ContractRevision20261030
open ActualRegularBackgroundDifference ActualOriginalLowerClosure ActualReferencePairClosure
open ActualLocalCoulombWeakSystem ActualBaselineFixedLocalPatches
open ActualTranslatedCanonicalH0Tests ActualTranslatedCanonicalRestrictedEnergy
open ActualTranslatedNormalPatchEstimate ActualNormalFrozenInverseBessel
open ActualTranslatedTargetForcingEnergy
open ActualNormalCovariantSobolevOperator ActualTranslatedOffAxisJetEnergy
open ActualReferencePairHighEnergy

private theorem fourRowsBessel_change_grade {s t : ℝ} (he : s = t)
    (R : Fin 4 → Fin coefficientDimension → H^{s}(Model 4,ℂ)) :
    ∃ R' : Fin 4 → Fin coefficientDimension → H^{t}(Model 4,ℂ),
      (∀ j out, (R' j out).toDistr = (R j out).toDistr) ∧
      ‖R'‖ₑ^(2 : ℕ) = ‖R‖ₑ^(2 : ℕ) := by
  subst t
  exact ⟨R,fun _ _ => rfl,rfl⟩

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)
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
    (side : Bool) (anchor : endSource (G := S.completion) side)
    (q0 : ASDGeometry.Complement S.completion) (ell : ℕ)
    (p : ActualNormalBaselinePatch S hS hphi side ell) (c : ℝ) (hc : 0 ≤ c) :
    nativePhysicalEndTranslation S.completion side anchor c hc ''
      ((Subtype.val : ASDGeometry.Complement S.completion → Completion.Ambient d) ⁻¹' p.ambient) ⊆
    nativeTranslatedNormalChart S.completion S.metricData side anchor c hc q0 p.surface ''
      nativeTranslatedCoverPatchSource S q0 p.surface p.cutoffs.inner := by
  rintro q ⟨r,hr,rfl⟩
  obtain ⟨z,hz,hzr⟩ := p.ambient_subset hr
  have hzOff : z ∈ OffAxisSource (G := S.completion) nu (S.atlas.charts p.surface).chart := by
    refine ⟨(p.cutoffs.inner_subset hz).1,?_⟩
    rw [hzr]
    exact r.property
  let zz : OffAxisSource (G := S.completion) nu (S.atlas.charts p.surface).chart := ⟨z,hzOff⟩
  have hw : ASDGeometry.normalUniformizingCoordinates nu z ∈
      (actualNormalComplementChart S.completion (S.metricData.normalCharts p.surface) q0).source := by
    rw [← hS.atlasReduction.1 p.surface]
    exact (Set.ext_iff.mp (actualNormalCover_source_preimage S.completion nu
      (S.atlas.charts p.surface).chart q0) z).mpr hzOff
  refine ⟨ASDGeometry.normalUniformizingCoordinates nu z,
    ⟨mem_image_of_mem _ (interior_subset hz),hw⟩,?_⟩
  change nativePhysicalEndTranslation S.completion side anchor c hc
    (actualNormalComplementChart S.completion (S.metricData.normalCharts p.surface) q0
      (ASDGeometry.normalUniformizingCoordinates nu z)) = _
  rw [← hS.atlasReduction.1 p.surface,
    actualNormalCover_chart_point S.completion nu (S.atlas.charts p.surface).chart q0 zz]
  exact congrArg (nativePhysicalEndTranslation S.completion side anchor c hc) (Subtype.ext hzr)

private theorem translated_outer_subset_baseline_translation
    (side : Bool) (anchor : endSource (G := S.completion) side)
    (q0 : ASDGeometry.Complement S.completion) (ell : ℕ)
    (p : ActualNormalBaselinePatch S hS hphi side ell) (c : ℝ) (hc : 0 ≤ c) :
    actualNormalPacketTranslatedPhysicalPatch S hS hphi side anchor q0 ell p c hc ⊆
    nativePhysicalEndTranslation S.completion side anchor c hc ''
      ((Subtype.val : ASDGeometry.Complement S.completion → Completion.Ambient d) ⁻¹'
        actualBaselineTailOpen S side) := by
  rintro q ⟨z,hz,rfl⟩
  obtain ⟨w,hw,hwz⟩ := nativeTranslatedCoverPatchSource_has_cover S hS q0 p.surface
    p.cutoffs.outer z hz
  let r := actualNormalComplementChart S.completion (S.metricData.normalCharts p.surface) q0 z
  have hr : r.val ∈ actualBaselineTailOpen S side := by
    dsimp only [r]
    rw [← hS.atlasReduction.1 p.surface,← hwz,
      actualNormalCover_chart_point S.completion nu (S.atlas.charts p.surface).chart q0 w]
    exact (p.cutoffs.outer_subset hw).2
  exact ⟨r,hr,rfl⟩

private theorem physical_jet_energy_measurable
    (T : CovariantTensor S.bundle 1) (hT : SmoothTensor AdjointModel T) (j : ℕ) :
    Measurable (fun q =>
      ‖KnotHolonomy.ContractRevision20261021.CovariantSobolev.weightedJet
        AdjointModel S.metricData.metric S.nativeAdjoint.val coefficientBasis
        (fun _ => 1) T j q‖ₑ^(2 : ℕ)) := by
  have he : (fun q =>
      ‖KnotHolonomy.ContractRevision20261021.CovariantSobolev.weightedJet
        AdjointModel S.metricData.metric S.nativeAdjoint.val coefficientBasis
        (fun _ => 1) T j q‖ₑ^(2 : ℕ)) =
      (fun q => ‖KnotHolonomy.FullContracts20261013.CovariantSobolev.weightedJet
        AdjointModel S.metricData.metric S.nativeAdjoint.val coefficientBasis
        (fun _ => 1) T j q‖ₑ^(2 : ℕ)) := by
    funext q
    have hn := KnotHolonomy.ContractRevision20261021.CovariantSobolev.weightedJet_norm_eq_original
      AdjointModel S.metricData.metric S.nativeAdjoint.val coefficientBasis
      S.nativeAdjoint.property.1 (fun _ => 1) T hT j q
    simpa only [← ofReal_norm] using congrArg (fun r : ℝ => ENNReal.ofReal r^(2 : ℕ)) hn
  rw [he]
  exact actualOriginalSmoothJet_energy_measurable S T hT j

/-- The actual normal branch now supplies every physical jet through
ell+1 on its translated ambient packet. All local witnesses are built
from Bx=Jy and the actual packet, never passed as a new public premise. -/
theorem actualNormalPacket_physicalFiniteJet_energy_uniform
    (side : Bool) (anchor : endSource (G := S.completion) side)
    (q0 : ASDGeometry.Complement S.completion) (ell : ℕ) (hell : ell ≤ S.order-1)
    (p : ActualNormalBaselinePatch S hS hphi side ell) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ (c : ℝ) (hc : 0 ≤ c)
      (D0 : actualGraphSource S →L[ℝ] actualGraphTarget S)
      (hD0 : actualGraphRealizes S (fun _ => 0) D0)
      (x : actualReferencePairSpace S D0) (y : actualGraphTarget S),
      actualReferencePairOutput S D0 x = actualHighToBaseTarget S y →
      ∀ (T : CovariantTensor S.bundle 1) (hT : SmoothTensor AdjointModel T),
        PhysicalRealization S.bundle S.adjoint S.atlas S.metricData.metric S.measure
          S.reference.val.val S.nativeAdjoint 1 0 (fun _ => 1) (actualReferencePairValue S D0 x) T →
        (∫⁻ q in nativePhysicalEndTranslation S.completion side anchor c hc ''
          ((Subtype.val : ASDGeometry.Complement S.completion → Completion.Ambient d) ⁻¹' p.ambient),
          ∑ j : Fin (ell+2),
            ‖KnotHolonomy.ContractRevision20261021.CovariantSobolev.weightedJet
              AdjointModel S.metricData.metric S.nativeAdjoint.val coefficientBasis
              (fun _ => 1) T j.val q‖ₑ^(2 : ℕ) ∂S.measure) ≤
          C * ∫⁻ q in actualNormalPacketTranslatedPhysicalPatch S hS hphi side anchor q0 ell p c hc,
            actualReferencePairHighEnergyDensity S ell hell D0 x y q ∂S.measure := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  classical
  have hQSource := p.cutoffs.outer_subset.trans inter_subset_left
  have hQEnd : ∀ z : OffAxisSource (G := S.completion) nu (S.atlas.charts p.surface).chart,
      z.val ∈ p.cutoffs.outer → (coverPoint nu (S.atlas.charts p.surface).chart z).val ∈
        actualEndOpen S.completion side := by
    intro z hz
    exact (p.cutoffs.outer_subset hz).2.1
  have hQTime : ∀ z : OffAxisSource (G := S.completion) nu (S.atlas.charts p.surface).chart,
      z.val ∈ p.cutoffs.outer → 1 < actualAttachedTime d
        (coverPoint nu (S.atlas.charts p.surface).chart z).val := by
    intro z hz
    exact (p.cutoffs.outer_subset hz).2.2.1
  have hUQ : p.cutoffs.gainDomain ⊆ p.cutoffs.outer :=
    p.cutoffs.gain_subset.trans
      (interior_subset.trans (p.cutoffs.value_subset_outer.trans interior_subset))
  have hJ := fun j : Fin (ell+2) =>
    actualTranslatedCanonicalPhysicalJet_offAxis_cutoff_energy_uniform S hS p.surface
      p.cutoffs.outer p.cutoffs.outer_compact hQSource
      p.cutoffs.gainDomain p.cutoffs.gain_open hUQ
      p.cutoffs.inner p.cutoffs.inner_compact p.cutoffs.inner_subset_gain p.inner_saturated
      p.cutoffs.psi p.cutoffs.psi_one_nhds 1 (ell+1) j.val (by omega)
  choose Cj hCj hJet using hJ
  obtain ⟨CX,hCX,hLocal⟩ := actualTranslatedNormalPacket_localized_bound
    S hS hphi side anchor q0 ell hell p
  let M := actualNormalFrozenInverseArrayMap S p.surface p.center
    (H^{((ell+1 : ℕ) : ℝ)}(Model 4,ℂ))
  let C : ℝ≥0∞ := (∑ j, Cj j)*‖M‖ₑ^2*CX
  have hC : C < ⊤ := ENNReal.mul_lt_top
    (ENNReal.mul_lt_top (ENNReal.sum_lt_top.mpr (fun j _ => hCj j))
      (ENNReal.pow_lt_top enorm_lt_top)) hCX
  refine ⟨C,hC,?_⟩
  intro c hc D0 hD0 x y hout T hT hphysical
  obtain ⟨a,_hav,_haF,hR,hRbound⟩ := hLocal c hc D0 hD0 x y hout
  let f := actualTranslatedCanonicalH0Tensor S hS side anchor q0 p.surface c hc 1
    (actualReferencePairValue S D0 x)
  let R : Fin 4 → Fin coefficientDimension → H^{(ell : ℝ)+1}(Model 4,ℂ) := p.readout a
  have htransport := @fourRowsBessel_change_grade ((ell : ℝ)+1) (((ell+1 : ℕ) : ℝ))
    (by norm_num) R
  let R' := htransport.choose
  have hInv := actualNormalFrozenInverseBessel_same_cutoff S p.surface p.center p.center_source
    (ell+1) f p.cutoffs.psi.fn R' (fun j out => by
      obtain ⟨hLp,hD⟩ := hR j out
      exact ⟨hLp,(htransport.choose_spec.1 j out).trans hD⟩)
  have hb := hInv.1
  have hbn := hInv.2
  let b := M R'
  let E := ∫⁻ q in actualNormalPacketTranslatedPhysicalPatch S hS hphi side anchor q0 ell p c hc,
    actualReferencePairHighEnergyDensity S ell hell D0 x y q ∂S.measure
  have hRE : ‖R'‖ₑ^2 ≤ CX*E :=
    htransport.choose_spec.2.trans_le (hRbound.trans (mul_le_mul le_rfl
      (le_lintegral_add (fun q => ‖(actualReferencePairValue S D0 x).val 0 q‖ₑ^2)
        (actualTranslatedHighTargetJetEnergy S ell hell y)) bot_le bot_le))
  have hbE : ‖b‖ₑ^2 ≤ (‖M‖ₑ^2*CX)*E := by
    exact hbn.trans ((mul_le_mul le_rfl hRE bot_le bot_le).trans_eq (mul_assoc _ _ _).symm)
  let V := nativePhysicalEndTranslation S.completion side anchor c hc ''
    ((Subtype.val : ASDGeometry.Complement S.completion → Completion.Ambient d) ⁻¹' p.ambient)
  have hEach (j : Fin (ell+2)) :
      (∫⁻ q in V,
        ‖KnotHolonomy.ContractRevision20261021.CovariantSobolev.weightedJet
          AdjointModel S.metricData.metric S.nativeAdjoint.val coefficientBasis
          (fun _ => 1) T j.val q‖ₑ^2 ∂S.measure) ≤ Cj j*‖b‖ₑ^2 :=
    (lintegral_mono_set (translated_ambient_subset_inner S hS hphi side anchor q0 ell p c hc)).trans
      (hJet j side anchor q0 hQEnd hQTime c hc (actualReferencePairValue S D0 x)
        T hT hphysical b hb)
  calc
    _ = ∑ j : Fin (ell+2), ∫⁻ q in V,
        ‖KnotHolonomy.ContractRevision20261021.CovariantSobolev.weightedJet
          AdjointModel S.metricData.metric S.nativeAdjoint.val coefficientBasis
          (fun _ => 1) T j.val q‖ₑ^2 ∂S.measure :=
      lintegral_finsetSum Finset.univ (fun j _ => physical_jet_energy_measurable S T hT j.val)
    _ ≤ ∑ j : Fin (ell+2), Cj j*‖b‖ₑ^2 := Finset.sum_le_sum (fun j _ => hEach j)
    _ = (∑ j, Cj j)*‖b‖ₑ^2 := (Finset.sum_mul _ _ _).symm
    _ ≤ (∑ j, Cj j)*((‖M‖ₑ^2*CX)*E) := mul_le_mul le_rfl hbE bot_le bot_le
    _ = C*E := by dsimp only [C]; simp only [mul_assoc]

/-- Same normal packet at n-2, bounded by the SAME expanded slab density.
The actual set inclusion supplies the only enlargement of the RHS. -/
theorem actualNormalPacket_expanded_slab_energy
    (side : Bool) (anchor : endSource (G := S.completion) side)
    (q0 : ASDGeometry.Complement S.completion) (ell : ℕ) (hell : ell ≤ S.order-1)
    (p : ActualNormalBaselinePatch S hS hphi side ell) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ (n : ℕ) (hn : 2 ≤ n)
      (D0 : actualGraphSource S →L[ℝ] actualGraphTarget S)
      (hD0 : actualGraphRealizes S (fun _ => 0) D0)
      (x : actualReferencePairSpace S D0) (y : actualGraphTarget S),
      actualReferencePairOutput S D0 x = actualHighToBaseTarget S y →
      ∀ (T : CovariantTensor S.bundle 1) (hT : SmoothTensor AdjointModel T),
        PhysicalRealization S.bundle S.adjoint S.atlas S.metricData.metric S.measure
          S.reference.val.val S.nativeAdjoint 1 0 (fun _ => 1) (actualReferencePairValue S D0 x) T →
        (∫⁻ q in nativePhysicalEndTranslation S.completion side anchor ((n : ℝ)-2)
          (nativeTailTranslationAmount_nonneg n hn) ''
          ((Subtype.val : ASDGeometry.Complement S.completion → Completion.Ambient d) ⁻¹' p.ambient),
          ∑ j : Fin (ell+2),
            ‖KnotHolonomy.ContractRevision20261021.CovariantSobolev.weightedJet
              AdjointModel S.metricData.metric S.nativeAdjoint.val coefficientBasis
              (fun _ => 1) T j.val q‖ₑ^2 ∂S.measure) ≤
          C * ∫⁻ q in actualExpandedTimeSlab S.completion n,
            actualReferencePairHighEnergyDensity S ell hell D0 x y q ∂S.measure := by
  obtain ⟨C,hC,hbound⟩ := actualNormalPacket_physicalFiniteJet_energy_uniform
    S hS hphi side anchor q0 ell hell p
  refine ⟨C,hC,?_⟩
  intro n hn D0 hD0 x y hout T hT hphysical
  apply (hbound ((n : ℝ)-2) (nativeTailTranslationAmount_nonneg n hn)
    D0 hD0 x y hout T hT hphysical).trans
  exact mul_le_mul le_rfl (lintegral_mono_set
    ((translated_outer_subset_baseline_translation S hS hphi side anchor q0 ell p
      ((n : ℝ)-2) (nativeTailTranslationAmount_nonneg n hn)).trans
        (actualBaselineTailOpen_translation_subset_expanded S side anchor n hn))) bot_le bot_le

#print axioms actualNormalPacket_physicalFiniteJet_energy_uniform
#print axioms actualNormalPacket_expanded_slab_energy
end KnotHolonomy.ContractRevision20261030.ActualNormalPacketPhysicalEnergy
end
