import KnotHolonomy.ContractRevision20261030.ActualCompactBodyHighRhsPatches
import KnotHolonomy.ContractRevision20261030.ActualOrdinaryCovariantSobolevEnergy
import KnotHolonomy.ContractRevision20261030.ActualFixedNormalCovariantSobolevEnergy

set_option maxHeartbeats 8000000

/-!
SOURCE_ONLY: no elaboration, native build, or axiom audit has been run.

The actual compact body uses only finitely many original ordinary and
full-normal patches.  The packet readout is identified with the SAME
physical tensor by the original H0 realization, and the full-normal lift
is obtained from that tensor's original OrbifoldSmoothTensor witness.
There is no arbitrary readout, jet bound, or same-distribution premise in
either public conclusion.  Normal saturation keeps every cover sheet.

The final constant follows the fixed D0/hD0 and precedes x,y,T.  Only this
finite body uses the global (pair norm + genuine target norm)^2.  This file
does not apply an end-translation theorem at c=0 and imposes no t>1
condition on the body.  The imported quantitative jet consumers and
compact-body packet producer remain SOURCE_ONLY until their own gates
pass; the existing physical H0/cover identities are already adopted.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold Filter MeasureTheory TemperedDistribution
open scoped Topology ContDiff Manifold BigOperators ENNReal BesselPotentialSpace

namespace KnotHolonomy.ContractRevision20261030.ActualCompactBodyPhysicalJetEnergy
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint CovariantSobolev
open KnotHolonomy.ContractRevision20261020
open PositiveWeightSupply NativeCovariantCalculus NativeModelScalarCoordinates
open NativeCanonicalNormalTensor NativeNormalComplementChart NativeNormalCoverPhysicalIntegration
open NativeNormalCoverAlmostEverywhere NativeNormalCoverCompactLp
open KnotHolonomy.ContractRevision20261021.ASDDomains
open KnotHolonomy.ContractRevision20261021.CovariantWeakSobolev
open KnotHolonomy.ContractRevision20261021.OriginalCanonicalCoverLp
open KnotHolonomy.ContractRevision20261029
open ActualCanonicalChartLinear ActualCanonicalChartCutoff ActualCanonicalCoverLinear
open ActualCanonicalCoverCutoff ActualNormalJetGraphEstimate ActualTranslatedNormalJetEnergy
open ActualRegularBackgroundDifference ActualOriginalLowerClosure ActualReferencePairClosure
open ActualReferenceHighRhsLocalBounds ActualCompactBodyHighRhsPatches
open ActualCanonicalH0PhysicalReadout ActualCanonicalH0CoverPhysical
open ActualOrdinaryCovariantSobolevEnergy ActualFixedNormalCovariantSobolevEnergy

private theorem finite_sum_lt_top {I : Type*} [Fintype I]
    (a : I → ℝ≥0∞) (ha : ∀ i, a i < ⊤) : (∑ i, a i) < ⊤ := by
  classical
  have hs (s : Finset I) : (∑ i ∈ s, a i) < ⊤ := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      simpa only [Finset.sum_insert hi] using ENNReal.add_lt_top.mpr ⟨ha i,ih⟩
  exact hs Finset.univ

private theorem finite_weighted_sum_le {I : Type*} [Fintype I]
    (a b : I → ℝ≥0∞) :
    (∑ i, a i*b i) ≤ (∑ i, a i)*(∑ i, b i) := by
  classical
  calc
    _ ≤ ∑ i, (∑ k, a k)*b i := Finset.sum_le_sum fun i _ =>
      _root_.mul_le_mul_left (Finset.single_le_sum (fun _ _ => bot_le) (Finset.mem_univ i)) _
    _ = _ := (Finset.mul_sum _ _ _).symm

private theorem besselArray_change_grade {s t : ℝ} (he : s = t)
    (b : (Fin 1 → Fin 4) → Fin coefficientDimension → H^{s}(Model 4,ℂ)) :
    ∃ b' : (Fin 1 → Fin 4) → Fin coefficientDimension → H^{t}(Model 4,ℂ),
      (∀ index out, (b' index out).toDistr = (b index out).toDistr) ∧
      ‖b'‖ₑ^(2 : ℕ) = ‖b‖ₑ^(2 : ℕ) := by
  subst t
  exact ⟨b,fun _ _ => rfl,rfl⟩

private theorem finite_enorm_sq_le_of_norm_sq {I E : Type*} [Fintype I]
    [NormedAddCommGroup E] (f : I → E) (D B : ℝ) (hD : 0 ≤ D)
    (h : (∑ i, ‖f i‖^2) ≤ D*B) :
    (∑ i, ‖f i‖ₑ^2) ≤ ENNReal.ofReal D*ENNReal.ofReal B := by
  classical
  have he := ENNReal.ofReal_le_ofReal h
  rw [ENNReal.ofReal_mul hD,
    ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _)] at he
  simpa only [ENNReal.ofReal_pow (norm_nonneg _) 2,ofReal_norm] using he

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)
local instance : MeasurableSpace (ASDGeometry.Complement S.completion) :=
  borel (ASDGeometry.Complement S.completion)
local instance : BorelSpace (ASDGeometry.Complement S.completion) := ⟨rfl⟩
local instance : FiberBundle AdjointModel (Fiber S.bundle) := S.adjoint.fiberBundle
local instance : VectorBundle ℝ AdjointModel (Fiber S.bundle) := S.adjoint.vectorBundle
local instance : ContMDiffVectorBundle ∞ AdjointModel (Fiber S.bundle) (𝓡 4) := S.adjoint.smoothBundle

private theorem ordinary_readout_same_physical {ell : ℕ}
    (a : ActualCompactOrdinaryHighPatch S hS ell)
    (D0 : actualGraphSource S →L[ℝ] actualGraphTarget S)
    (hD0 : actualGraphRealizes S (fun _ => 0) D0)
    (v : actualReferenceHighRhsSpace S D0)
    (T : CovariantTensor S.bundle 1)
    (hphysical : PhysicalRealization S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint 1 0 (fun _ => 1)
      (actualReferencePairValue S D0 v.val.1) T)
    (index : Fin 1 → Fin 4) (out : Fin coefficientDimension) :
    ∃ hLp : MemLp (fun z => a.cutoff.fn z*
      tensorCoefficient AdjointModel coefficientBasis T a.point index out z) 2 volume,
      (a.readout D0 hD0 v index out).toDistr = nativeRealL2Distribution _ hLp := by
  let v0 := actualReferencePairValue S D0 v.val.1
  have hcanonical := actualChartCutoffReal_memLp S hS a.point 1 0 0 index out
    a.cutoff.fn a.cutoff.smooth a.cutoff.compact
    (a.cutoff.subset.trans a.domain_subset) v0
  have he := actualCanonicalH0_chart_eq_physical_ae S hS 1 v0 T hphysical a.point index out
  have hsame : actualChartCutoffReal S hS a.point 1 0 0 index out a.cutoff.fn v0 =ᵐ[volume]
      (fun z => a.cutoff.fn z*tensorCoefficient AdjointModel coefficientBasis T a.point index out z) := by
    filter_upwards [he] with z hz
    by_cases hzin : z ∈ tsupport a.cutoff.fn
    · change a.cutoff.fn z*_ = a.cutoff.fn z*_
      rw [hz (a.domain_subset (a.cutoff.subset hzin))]
    · simp only [actualChartCutoffReal,image_eq_zero_of_notMem_tsupport hzin,zero_mul]
  have hphysicalLp := (memLp_congr_ae hsame).mp hcanonical
  refine ⟨hphysicalLp,(a.readout_same D0 hD0 v index out).trans ?_⟩
  change nativeRealL2Distribution _ hcanonical = nativeRealL2Distribution _ hphysicalLp
  exact nativeRealL2Distribution_ae_congr _ _ hcanonical hphysicalLp hsame

private theorem normal_readout_same_physical {ell : ℕ}
    (a : ActualCompactNormalHighPatch S hS ell)
    (D0 : actualGraphSource S →L[ℝ] actualGraphTarget S)
    (hD0 : actualGraphRealizes S (fun _ => 0) D0)
    (v : actualReferenceHighRhsSpace S D0)
    (T : CovariantTensor S.bundle 1)
    (hphysical : PhysicalRealization S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint 1 0 (fun _ => 1)
      (actualReferencePairValue S D0 v.val.1) T)
    (f : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin 1 => Model 4) AdjointModel)
    (heq : ∀ (z : OffAxisSource (G := S.completion) nu (S.atlas.charts a.surface).chart)
      (w : Fin 1 → Model 4), f z.val w = (S.atlas.charts a.surface).fiberIsometry z
        (T (coverPoint nu (S.atlas.charts a.surface).chart z)
          (fun i => coverTangent nu (S.atlas.charts a.surface).chart z (w i))))
    (index : Fin 1 → Fin 4) (out : Fin coefficientDimension) :
    ∃ hLp : MemLp (fun z => a.cutoff.fn z*
      nativeModelScalarTensorCoefficient coefficientBasis f index out z) 2 volume,
      (a.readout D0 hD0 v index out).toDistr = nativeRealL2Distribution _ hLp := by
  let v0 := actualReferencePairValue S D0 v.val.1
  have hcanonical := actualCoverCutoffReal_memLp S hS a.anchor a.surface 1 0 0 index out
    a.cutoff.fn a.cutoff.smooth a.cutoff.compact
    (a.cutoff.subset.trans a.domain_subset) v0
  have he := actualCanonicalH0_cover_eq_physical_ae S hS a.anchor a.surface
    (tsupport a.cutoff.fn) a.cutoff.compact (a.cutoff.subset.trans a.domain_subset)
    1 v0 T hphysical
  have he' := (ae_restrict_iff' a.cutoff.compact.measurableSet).mp he
  have hsame : actualCoverCutoffReal S hS a.surface 1 0 0 index out a.cutoff.fn v0 =ᵐ[volume]
      (fun z => a.cutoff.fn z*nativeModelScalarTensorCoefficient coefficientBasis f index out z) := by
    filter_upwards [he',actualNormalProjection_ne_zero_ae] with z hz hn
    by_cases hzin : z ∈ tsupport a.cutoff.fn
    · let zz : OffAxisSource (G := S.completion) nu (S.atlas.charts a.surface).chart :=
        ⟨z,actualOffAxisSource_mem_of_normalProjection_ne_zero S.completion nu
          (S.atlas.charts a.surface).chart z (a.domain_subset (a.cutoff.subset hzin)) hn⟩
      have htf : canonicalCoverTensor S hS a.surface 1 0 v0 0 z = f z := by
        apply ContinuousMultilinearMap.ext
        intro w
        exact (congrArg (fun A => A w) (hz hzin)).trans
          ((nativeNormalTensorPullback_offAxis S a.surface T zz w).trans (heq zz w).symm)
      change a.cutoff.fn z*nativeModelScalarTensorProjection coefficientBasis index out
        (canonicalCoverTensor S hS a.surface 1 0 v0 0 z) =
          a.cutoff.fn z*nativeModelScalarTensorProjection coefficientBasis index out (f z)
      rw [htf]
    · simp only [actualCoverCutoffReal,image_eq_zero_of_notMem_tsupport hzin,zero_mul]
  have hphysicalLp := (memLp_congr_ae hsame).mp hcanonical
  refine ⟨hphysicalLp,(a.readout_same D0 hD0 v index out).trans ?_⟩
  change nativeRealL2Distribution _ hcanonical = nativeRealL2Distribution _ hphysicalLp
  exact nativeRealL2Distribution_ae_congr _ _ hcanonical hphysicalLp hsame

private theorem ordinary_ambient_subset_physical_patch {ell : ℕ}
    (a : ActualCompactOrdinaryHighPatch S hS ell) :
    (Subtype.val : ASDGeometry.Complement S.completion → Completion.Ambient d) ⁻¹' a.ambient ⊆
      (extChartAt (𝓡 4) a.point).symm '' a.inner := by
  rintro q hq
  obtain ⟨z,hz,hzq⟩ := a.ambient_subset hq
  exact ⟨z,interior_subset hz,Subtype.ext hzq⟩

private theorem normal_ambient_subset_physical_patch {ell : ℕ}
    (a : ActualCompactNormalHighPatch S hS ell) :
    (Subtype.val : ASDGeometry.Complement S.completion → Completion.Ambient d) ⁻¹' a.ambient ⊆
      actualNormalComplementChart S.completion (S.atlas.charts a.surface).chart a.anchor ''
        actualCompactNormalCoordinates S.completion nu (S.atlas.charts a.surface).chart a.anchor a.inner := by
  rintro q hq
  obtain ⟨z,hz,hzq⟩ := a.ambient_subset hq
  have hzE : z ∈ a.inner := interior_subset hz
  have hzOff : z ∈ OffAxisSource (G := S.completion) nu (S.atlas.charts a.surface).chart := by
    refine ⟨a.domain_subset (a.inner_subset hzE),?_⟩
    rw [hzq]
    exact q.property
  let zz : OffAxisSource (G := S.completion) nu (S.atlas.charts a.surface).chart := ⟨z,hzOff⟩
  have hw : ASDGeometry.normalUniformizingCoordinates nu z ∈
      (actualNormalComplementChart S.completion (S.atlas.charts a.surface).chart a.anchor).source := by
    exact (Set.ext_iff.mp (actualNormalCover_source_preimage S.completion nu
      (S.atlas.charts a.surface).chart a.anchor) z).mpr hzOff
  refine ⟨ASDGeometry.normalUniformizingCoordinates nu z,⟨⟨z,hzE,rfl⟩,hw⟩,?_⟩
  exact (actualNormalCover_chart_point S.completion nu (S.atlas.charts a.surface).chart a.anchor zz).trans
    (Subtype.ext hzq)

include hS in
/-- One actual compact-body packet.  Its own chosen Bessel readout is
used, and the same physical realization supplies its distribution.
The patch constant precedes D0,x,y,T and the original orbifold witness. -/
theorem actualCompactBodyPatch_physicalJet_energy_bound
    (ell : ℕ) (a : ActualCompactBodyHighPatch S hS ell) (j : ℕ) (hj : j ≤ ell+1) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧
      ∀ (D0 : actualGraphSource S →L[ℝ] actualGraphTarget S)
        (hD0 : actualGraphRealizes S (fun _ => 0) D0)
        (x : actualReferencePairSpace S D0) (y : actualGraphTarget S)
        (hout : actualReferencePairOutput S D0 x = actualHighToBaseTarget S y)
        (T : CovariantTensor S.bundle 1) (hT : SmoothTensor AdjointModel T)
        (hOrb : OrbifoldSmoothTensor S.bundle S.atlas 1 T),
        PhysicalRealization S.bundle S.adjoint S.atlas S.metricData.metric S.measure
          S.reference.val.val S.nativeAdjoint 1 0 (fun _ => 1) (actualReferencePairValue S D0 x) T →
        (∫⁻ q in (Subtype.val : ASDGeometry.Complement S.completion → Completion.Ambient d) ⁻¹' a.ambient,
          ‖KnotHolonomy.ContractRevision20261021.CovariantSobolev.weightedJet
            AdjointModel S.metricData.metric S.nativeAdjoint.val coefficientBasis
            (fun _ => 1) T j q‖ₑ^(2 : ℕ) ∂S.measure) ≤
          C*‖a.readout D0 hD0 (actualHighRhsElement S D0 x y hout)‖ₑ^(2 : ℕ) := by
  classical
  cases a with
  | inl a =>
    have he := actualFixedNormalPhysicalJet_single_cutoff_energy_bound S hS a.anchor a.surface
      a.domain a.domain_open a.domain_subset a.inner a.inner_compact a.inner_subset
      a.inner_saturated a.cutoff a.cutoff_one_nhds 1 (ell+1) j hj
    obtain ⟨C,hC,hbound⟩ := he
    refine ⟨C,hC,?_⟩
    intro D0 hD0 x y hout T hT hOrb hphysical
    obtain ⟨f,hf,heq,_hdeck⟩ := hOrb a.surface
    let v := actualHighRhsElement S D0 x y hout
    let R : (Fin 1 → Fin 4) → Fin coefficientDimension → H^{(ell : ℝ)+1}(Model 4,ℂ) :=
      a.readout D0 hD0 v
    have htransport := @besselArray_change_grade ((ell : ℝ)+1) (((ell+1 : ℕ) : ℝ))
      (by norm_num) R
    let b := htransport.choose
    have hb := htransport.choose_spec.1
    have hbnorm := htransport.choose_spec.2
    have hlocal := hbound T hT f hf heq b (fun index out => by
      obtain ⟨hLp,hD⟩ := normal_readout_same_physical S hS a D0 hD0 v T hphysical f heq index out
      exact ⟨hLp,(hb index out).trans hD⟩)
    exact (lintegral_mono_set (normal_ambient_subset_physical_patch S hS a)).trans
      (hlocal.trans_eq (congrArg (fun r : ℝ≥0∞ => C*r) hbnorm))
  | inr a =>
    have he := actualOrdinaryPhysicalJet_single_cutoff_energy_bound S hS a.point
      a.domain a.domain_open a.domain_subset a.inner a.inner_compact a.inner_subset
      a.cutoff a.cutoff_one_nhds 1 (ell+1) j hj
    obtain ⟨C,hC,hbound⟩ := he
    refine ⟨C,hC,?_⟩
    intro D0 hD0 x y hout T hT _hOrb hphysical
    let v := actualHighRhsElement S D0 x y hout
    let R : (Fin 1 → Fin 4) → Fin coefficientDimension → H^{(ell : ℝ)+1}(Model 4,ℂ) :=
      a.readout D0 hD0 v
    have htransport := @besselArray_change_grade ((ell : ℝ)+1) (((ell+1 : ℕ) : ℝ))
      (by norm_num) R
    let b := htransport.choose
    have hb := htransport.choose_spec.1
    have hbnorm := htransport.choose_spec.2
    have hlocal := hbound T hT b (fun index out => by
      obtain ⟨hLp,hD⟩ := ordinary_readout_same_physical S hS a D0 hD0 v T hphysical index out
      exact ⟨hLp,(hb index out).trans hD⟩)
    exact (lintegral_mono_set (ordinary_ambient_subset_physical_patch S hS a)).trans
      (hlocal.trans_eq (congrArg (fun r : ℝ≥0∞ => C*r) hbnorm))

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

variable {reducible : Bool → Prop} {delta : Bool → ℝ}
  (hphi : KnotHolonomy.ContractRevision20261020.ASDDomains.RegularEndRescalingCondition
    S.bundle S.atlas reducible delta S.weight)

include hS hphi in
/-- The SAME original E21 physical finite-jet density on the full ambient
time<=4 body.  The constant follows fixed D0/hD0 and precedes all fields.
No jet-integrability assumption, compact support, tail condition, or
translation at zero is introduced. -/
theorem actualCompactBody_physicalFiniteJet_energy_bound
    (ell : ℕ) (hell : ell ≤ S.order-1)
    (D0 : actualGraphSource S →L[ℝ] actualGraphTarget S)
    (hD0 : actualGraphRealizes S (fun _ => 0) D0) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧
      ∀ (x : actualReferencePairSpace S D0) (y : actualGraphTarget S)
        (hout : actualReferencePairOutput S D0 x = actualHighToBaseTarget S y)
        (T : CovariantTensor S.bundle 1) (hT : SmoothTensor AdjointModel T)
        (hOrb : OrbifoldSmoothTensor S.bundle S.atlas 1 T),
        PhysicalRealization S.bundle S.adjoint S.atlas S.metricData.metric S.measure
          S.reference.val.val S.nativeAdjoint 1 0 (fun _ => 1) (actualReferencePairValue S D0 x) T →
        (∫⁻ q in {q : ASDGeometry.Complement S.completion | actualAttachedTime d q.val ≤ (4 : ℝ)},
          ∑ j : Fin (ell+2),
            ‖KnotHolonomy.ContractRevision20261021.CovariantSobolev.weightedJet
              AdjointModel S.metricData.metric S.nativeAdjoint.val coefficientBasis
              (fun _ => 1) T j.val q‖ₑ^(2 : ℕ) ∂S.measure) ≤
          C*ENNReal.ofReal ((‖x‖+‖y‖)^2) := by
  classical
  obtain ⟨t,a,hcover,hnorm⟩ := actualCompactBodyHighRhs_finite_patches S hS hphi ell hell
  choose C hC hbound using fun (i : t) (j : Fin (ell+2)) =>
    actualCompactBodyPatch_physicalJet_energy_bound S hS ell (a i) j.val (by omega)
  obtain ⟨D,hD,hreadout⟩ := hnorm D0 hD0
  let A : t → ℝ≥0∞ := fun i => ∑ j : Fin (ell+2), C i j
  let B : ℝ≥0∞ := ∑ i : t, A i
  have hA (i : t) : A i < ⊤ := finite_sum_lt_top (C i) (hC i)
  have hB : B < ⊤ := finite_sum_lt_top A hA
  refine ⟨B*ENNReal.ofReal D,ENNReal.mul_lt_top hB ENNReal.ofReal_lt_top,?_⟩
  intro x y hout T hT hOrb hphysical
  let v := actualHighRhsElement S D0 x y hout
  let R : t → ActualCompactBodyHighReadout ell := fun i => (a i).readout D0 hD0 v
  let E : ℕ → ASDGeometry.Complement S.completion → ℝ≥0∞ := fun j q =>
    ‖KnotHolonomy.ContractRevision20261021.CovariantSobolev.weightedJet
      AdjointModel S.metricData.metric S.nativeAdjoint.val coefficientBasis
      (fun _ => 1) T j q‖ₑ^(2 : ℕ)
  let F : ASDGeometry.Complement S.completion → ℝ≥0∞ := fun q => ∑ j : Fin (ell+2), E j.val q
  let P : t → Set (ASDGeometry.Complement S.completion) := fun i =>
    (Subtype.val : ASDGeometry.Complement S.completion → Completion.Ambient d) ⁻¹' (a i).ambient
  let readoutEnergy : t → ℝ≥0∞ := fun i => ‖R i‖ₑ^2
  have hsub : {q : ASDGeometry.Complement S.completion | actualAttachedTime d q.val ≤ (4 : ℝ)} ⊆
      ⋃ i : t, P i := by
    intro q hq
    obtain ⟨i,hi⟩ := hcover q.val hq
    exact Set.mem_iUnion.mpr ⟨i,hi⟩
  have hlocal (i : t) : (∫⁻ q in P i, F q ∂S.measure) ≤
      A i*readoutEnergy i := by
    have hsumIntegral : (∫⁻ q in P i, F q ∂S.measure) =
        ∑ j : Fin (ell+2), ∫⁻ q in P i, E j.val q ∂S.measure :=
      lintegral_finsetSum' (μ := S.measure.restrict (P i)) Finset.univ
        (fun j _ => (physical_jet_energy_measurable S T hT j.val).aemeasurable)
    have hjBound (j : Fin (ell+2)) : (∫⁻ q in P i, E j.val q ∂S.measure) ≤
        C i j*readoutEnergy i := hbound i j D0 hD0 x y hout T hT hOrb hphysical
    calc
      _ = ∑ j : Fin (ell+2), ∫⁻ q in P i, E j.val q ∂S.measure := hsumIntegral
      _ ≤ ∑ j : Fin (ell+2), C i j*readoutEnergy i :=
        Finset.sum_le_sum fun j _ => hjBound j
      _ = _ := by rw [← Finset.sum_mul]
  have hnormE : (∑ i : t, readoutEnergy i) ≤
      ENNReal.ofReal D*ENNReal.ofReal ((‖x‖+‖y‖)^2) := by
    have hr : (∑ i : t, ‖R i‖^2) ≤ D*((‖x‖+‖y‖)^2) := hreadout x y hout
    exact finite_enorm_sq_le_of_norm_sq R D ((‖x‖+‖y‖)^2) hD hr
  calc
    _ ≤ ∫⁻ q in ⋃ i : t, P i, F q ∂S.measure := lintegral_mono_set hsub
    _ ≤ ∑ i : t, ∫⁻ q in P i, F q ∂S.measure := by
      simpa only [tsum_fintype] using (lintegral_iUnion_le P F (μ := S.measure))
    _ ≤ ∑ i : t, A i*readoutEnergy i :=
      Finset.sum_le_sum fun i _ => hlocal i
    _ ≤ B*(∑ i : t, readoutEnergy i) := finite_weighted_sum_le A readoutEnergy
    _ ≤ B*(ENNReal.ofReal D*ENNReal.ofReal ((‖x‖+‖y‖)^2)) :=
      _root_.mul_le_mul_right hnormE B
    _ = (B*ENNReal.ofReal D)*ENNReal.ofReal ((‖x‖+‖y‖)^2) := (mul_assoc _ _ _).symm

#print axioms actualCompactBodyPatch_physicalJet_energy_bound
#print axioms actualCompactBody_physicalFiniteJet_energy_bound
end KnotHolonomy.ContractRevision20261030.ActualCompactBodyPhysicalJetEnergy
end
