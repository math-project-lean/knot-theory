import KnotHolonomy.ContractRevision20261125.P003.P033I10NativeCoverDensityActual
import KnotHolonomy.ContractRevision20261125.P003.P033I10NativeCoverLocalBranchActual

/-! Normalization of the actual four-dimensional Gram density with all
original native sheets and the literal original normal-chart axis. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3500000
open Set Function MeasureTheory Manifold
open scoped ENNReal Topology Manifold ContDiff BigOperators
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.P002I02
open KnotHolonomy.Dots.Development.SingularAnalysis
open KnotHolonomy.ContractRevision20261125.P003.P033I10NativeCoverDensity
open KnotHolonomy.ContractRevision20261125.P003.P033I10NativeCoverDensityActual
open KnotHolonomy.ContractRevision20261125.P003.P033I10NativeDeckCoverSheets
open KnotHolonomy.ContractRevision20261125.P003.P033I10NativeCoverLocalBranchActual

namespace KnotHolonomy.ContractRevision20261125.P003.P033I10NativeNormalizedCover
universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}

def originalNormalNormalizedCoverMeasure (S : ASDSetup.Raw.{u} d nu omega)
    (p : Completion.Surface d) : Measure (Model 4) :=
  ((nu : ℝ≥0∞)⁻¹) •
    (((volume : Measure (Model 4)).withDensity (fun z =>
      ENNReal.ofReal (originalFullCoverGramDensity S p z))).restrict
        (ASDGeometry.uniformizingSource S.completion nu (S.metricData.normalCharts p)))

private theorem native_uniformizer_normal_zero_iff (nu : ℕ) (z : Model 4) :
    ASDGeometry.normalProjection (ASDGeometry.normalUniformizingCoordinates nu z) = 0 ↔
      ASDGeometry.normalProjection z = 0 := by
  have h := congrArg Prod.snd (originalNormalSplit_uniformizingCoordinates nu z)
  rw [originalNormalSplit_apply] at h
  change ASDGeometry.normalProjection (ASDGeometry.normalUniformizingCoordinates nu z) =
    NormalCone.coverMap nu (ASDGeometry.normalProjection z) at h
  rw [h]
  rw [← norm_eq_zero, NormalCone.coverMap_norm, norm_eq_zero]

private theorem native_normal_zero_iff_axis (z : Model 4) :
    ASDGeometry.normalProjection z = 0 ↔ z 2 = 0 ∧ z 3 = 0 := by
  constructor
  · intro h
    constructor
    · simpa [ASDGeometry.normalProjection, EuclideanSpace.inner_single_left] using
        congrArg (fun w : Model 2 => w 0) h
    · simpa [ASDGeometry.normalProjection, EuclideanSpace.inner_single_left] using
        congrArg (fun w : Model 2 => w 1) h
  · rintro ⟨h2,h3⟩
    apply PiLp.ext
    intro i
    fin_cases i <;> simp [ASDGeometry.normalProjection, EuclideanSpace.inner_single_left,h2,h3]

private def native_deck_branch (nu : ℕ) (l : OpenPartialHomeomorph (Model 4) (Model 4)) (k : ZMod nu) :
    OpenPartialHomeomorph (Model 4) (Model 4) :=
  ((originalNativeDeckLinear nu k).symm.toHomeomorph.toOpenPartialHomeomorph).trans l

private theorem native_deck_branch_source (nu : ℕ)
    (l : OpenPartialHomeomorph (Model 4) (Model 4)) (k : ZMod nu) :
    (native_deck_branch nu l k).source = (originalNativeDeckLinear nu k) '' l.source := by
  let D := originalNativeDeckLinear nu k
  ext z
  change z ∈ (D.symm.toHomeomorph.toOpenPartialHomeomorph.trans l).source ↔ z ∈ D '' l.source
  rw [OpenPartialHomeomorph.trans_source]
  simp only [Homeomorph.toOpenPartialHomeomorph_source, Set.univ_inter,
    Homeomorph.toOpenPartialHomeomorph_apply]
  change D.symm z ∈ l.source ↔ z ∈ D '' l.source
  constructor
  · intro hz
    exact ⟨D.symm z, hz, D.apply_symm_apply z⟩
  · rintro ⟨w,hw,rfl⟩
    rwa [D.symm_apply_apply]

private theorem native_deck_branch_target (nu : ℕ)
    (l : OpenPartialHomeomorph (Model 4) (Model 4)) (k : ZMod nu) :
    (native_deck_branch nu l k).target = l.target := by
  unfold native_deck_branch
  rw [OpenPartialHomeomorph.trans_target]
  simp

private theorem native_deck_branch_eq (nu : ℕ)
    (l : OpenPartialHomeomorph (Model 4) (Model 4)) (k : ZMod nu)
    (he : EqOn l (ASDGeometry.normalUniformizingCoordinates nu) l.source) :
    EqOn (native_deck_branch nu l k) (ASDGeometry.normalUniformizingCoordinates nu)
      (native_deck_branch nu l k).source := by
  intro z hz
  rw [native_deck_branch_source] at hz
  obtain ⟨w,hw,rfl⟩ := hz
  let D := originalNativeDeckLinear nu k
  change l (D.symm (D w)) = ASDGeometry.normalUniformizingCoordinates nu (D w)
  rw [D.symm_apply_apply, he hw, originalNativeDeckLinear_uniformizingCoordinates]

private theorem native_deck_branch_away (nu : ℕ)
    (l : OpenPartialHomeomorph (Model 4) (Model 4)) (k : ZMod nu)
    (he : EqOn l (ASDGeometry.normalUniformizingCoordinates nu) l.source)
    (ha : ∀ z ∈ l.source, ASDGeometry.normalProjection z ≠ 0) :
    ∀ z ∈ (native_deck_branch nu l k).source, ASDGeometry.normalProjection z ≠ 0 := by
  intro z hz h0
  rw [native_deck_branch_source] at hz
  obtain ⟨w,hw,rfl⟩ := hz
  apply ha w hw
  apply (native_uniformizer_normal_zero_iff nu w).mp
  rw [← originalNativeDeckLinear_uniformizingCoordinates nu k w]
  exact (native_uniformizer_normal_zero_iff nu _).mpr h0

private theorem normalized_restrict_actual_branch
    (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)
    (p : Completion.Surface d) (l : OpenPartialHomeomorph (Model 4) (Model 4))
    (he : EqOn l (ASDGeometry.normalUniformizingCoordinates nu) l.source)
    (hAway : ∀ z ∈ l.source, ASDGeometry.normalProjection z ≠ 0)
    (hTarget : l.target ⊆ (S.metricData.normalCharts p).chart.source) :
    (Measure.map (ASDGeometry.normalUniformizingCoordinates nu)
      (originalNormalNormalizedCoverMeasure S p)).restrict l.target =
      (originalNormalCoordinateMeasure S p).restrict l.target := by
  classical
  let U := ASDGeometry.normalUniformizingCoordinates nu
  let η := (volume : Measure (Model 4)).withDensity
    (fun z => ENNReal.ofReal (originalFullCoverGramDensity S p z))
  let V := ASDGeometry.uniformizingSource S.completion nu (S.metricData.normalCharts p)
  let P := originalNormalCoordinateMeasure S p
  let Sht := fun k : ZMod nu => (originalNativeDeckLinear nu k) '' l.source
  have hnu : 0 < nu := hS.metric.1
  letI : NeZero nu := ⟨Nat.ne_of_gt hnu⟩
  have hU : Measurable U := (ASDGeometry.normalUniformizingCoordinates_continuous nu).measurable
  have ⟨hDisj, hOpen, hPart⟩ := originalNativeCoverSheets_partition nu hnu l he hAway
  change (⋃ k, Sht k) = U ⁻¹' l.target at hPart
  have hV : U ⁻¹' l.target ⊆ V := by
    intro z hz
    exact hTarget hz
  apply Measure.ext
  intro T hT
  have hTL : MeasurableSet (T ∩ l.target) := hT.inter l.open_target.measurableSet
  rw [Measure.restrict_apply hT, Measure.restrict_apply hT, Measure.map_apply hU hTL]
  change (((nu : ℝ≥0∞)⁻¹) • η.restrict V) (U ⁻¹' (T ∩ l.target)) = P (T ∩ l.target)
  rw [Measure.smul_apply, Measure.restrict_apply (hU hTL), Set.inter_eq_left.mpr (by
    intro z hz
    exact hV hz.2)]
  have hPieces : U ⁻¹' (T ∩ l.target) = ⋃ k, (U ⁻¹' T ∩ Sht k) := by
    rw [Set.preimage_inter, ← hPart, Set.inter_iUnion]
  rw [hPieces, measure_iUnion]
  · have hSheet (k : ZMod nu) : η (U ⁻¹' T ∩ Sht k) = P (T ∩ l.target) := by
      let l' := native_deck_branch nu l k
      have h' := originalNormalCoordinateMeasure_oneSheet S hS p l'
        (native_deck_branch_eq nu l k he) (native_deck_branch_away nu l k he hAway)
        (by rw [show l'.target = l.target from native_deck_branch_target nu l k]; exact hTarget)
      change Measure.map l' (η.restrict l'.source) = P.restrict l'.target at h'
      have ha : (l' : Model 4 → Model 4) =ᵐ[η.restrict l'.source] U := by
        filter_upwards [ae_restrict_mem l'.open_source.measurableSet] with z hz
        exact native_deck_branch_eq nu l k he hz
      rw [Measure.map_congr ha, native_deck_branch_source, native_deck_branch_target] at h'
      have hv := congrArg (fun μ : Measure (Model 4) => μ T) h'
      rw [Measure.map_apply hU hT, Measure.restrict_apply (hU hT), Measure.restrict_apply hT] at hv
      exact hv
    simp_rw [hSheet]
    have hc : (∑' _ : ZMod nu, P (T ∩ l.target)) = (nu : ℝ≥0∞) * P (T ∩ l.target) := by
      simp [tsum_fintype, Finset.sum_const, nsmul_eq_mul, ZMod.card]
    rw [hc, smul_eq_mul, ← mul_assoc,
      ENNReal.inv_mul_cancel (by exact_mod_cast (Nat.ne_of_gt hnu)) (by simp), one_mul]
  · intro i j hij
    exact (hDisj hij).mono inter_subset_right inter_subset_right
  · intro i
    exact (hU hT).inter (hOpen i).measurableSet

theorem originalNormalNormalizedCoverMeasure_map
    (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)
    (p : Completion.Surface d) :
    Measure.map (ASDGeometry.normalUniformizingCoordinates nu)
      (originalNormalNormalizedCoverMeasure S p) = originalNormalCoordinateMeasure S p := by
  classical
  let U := ASDGeometry.normalUniformizingCoordinates nu
  let C := (S.metricData.normalCharts p).chart.source
  let V := ASDGeometry.uniformizingSource S.completion nu (S.metricData.normalCharts p)
  let η := (volume : Measure (Model 4)).withDensity
    (fun z => ENNReal.ofReal (originalFullCoverGramDensity S p z))
  let μ := originalNormalNormalizedCoverMeasure S p
  let ν := Measure.map U μ
  let P := originalNormalCoordinateMeasure S p
  let Axis := {z : Model 4 | z 2 = 0 ∧ z 3 = 0}
  let Away := {z : Model 4 | ASDGeometry.normalProjection z ≠ 0}
  have hU : Measurable U := (ASDGeometry.normalUniformizingCoordinates_continuous nu).measurable
  have hC : MeasurableSet C := (S.metricData.normalCharts p).chart.open_source.measurableSet
  have hV : MeasurableSet V := hU hC
  have hAway : MeasurableSet Away := ((isOpen_ne : IsOpen {z : Model 2 | z ≠ 0}).preimage
    ASDGeometry.normalProjection.continuous).measurableSet
  have haxis : MeasurableSet Axis := by
    exact ((isClosed_eq (PiLp.continuous_apply 2 (fun _ : Fin 4 => ℝ) 2) continuous_const).inter
      (isClosed_eq (PiLp.continuous_apply 2 (fun _ : Fin 4 => ℝ) 3) continuous_const)).measurableSet
  have hηAxis : η Axis = 0 := withDensity_absolutelyContinuous _ _ originalCoordinateAxis_volume_zero
  have hμAxis : μ Axis = 0 := by
    change (((nu : ℝ≥0∞)⁻¹) • η.restrict V) Axis = 0
    rw [Measure.smul_apply, Measure.restrict_apply haxis,
      measure_mono_null inter_subset_left hηAxis, smul_zero]
  have hμV : ∀ᵐ z ∂μ, z ∈ V := by
    apply ae_iff.mpr
    change (((nu : ℝ≥0∞)⁻¹) • η.restrict V) Vᶜ = 0
    rw [Measure.smul_apply, Measure.restrict_apply hV.compl, Set.compl_inter_self, measure_empty, smul_zero]
  have hμAway : ∀ᵐ z ∂μ, z ∈ Away := by
    apply ae_iff.mpr
    have hbad : {z | z ∉ Away} = Axis := by
      ext z
      change ¬ (ASDGeometry.normalProjection z ≠ 0) ↔ z 2 = 0 ∧ z 3 = 0
      rw [not_not, native_normal_zero_iff_axis]
    rw [hbad]
    exact hμAxis
  have hνC : ∀ᵐ z ∂ν, z ∈ C :=
    (ae_map_iff hU.aemeasurable hC).mpr hμV
  have hνAway : ∀ᵐ z ∂ν, z ∈ Away := by
    apply (ae_map_iff hU.aemeasurable hAway).mpr
    filter_upwards [hμAway] with z hz
    exact (native_uniformizer_normal_zero_iff nu z).not.mpr hz
  have hPC : ∀ᵐ z ∂P, z ∈ C := originalNormalCoordinateMeasure_ae_source S p
  have hPAway : ∀ᵐ z ∂P, z ∈ Away := by
    apply ae_iff.mpr
    have hbad : {z | z ∉ Away} = Axis := by
      ext z
      change ¬ (ASDGeometry.normalProjection z ≠ 0) ↔ z 2 = 0 ∧ z 3 = 0
      rw [not_not, native_normal_zero_iff_axis]
    rw [hbad]
    exact originalNormalCoordinateMeasure_axis_zero S p
  let I := {l : OpenPartialHomeomorph (Model 4) (Model 4) //
    EqOn l U l.source ∧ (∀ z ∈ l.source, ASDGeometry.normalProjection z ≠ 0) ∧ l.target ⊆ C}
  let O := fun i : I => i.val.target
  have hCover : C ∩ Away ⊆ ⋃ i, O i := by
    intro y hy
    obtain ⟨x,hx⟩ := originalUniformizingCoordinates_surjective hS.metric.1 y
    have hxC : U x ∈ C := by rw [show U x = y from hx]; exact hy.1
    have hx0 : ASDGeometry.normalProjection x ≠ 0 := by
      intro hz
      apply hy.2
      rw [← hx]
      exact (native_uniformizer_normal_zero_iff nu x).mpr hz
    obtain ⟨l, hxS, he, hOff, hSub⟩ := originalMetricNormalCover_exists_localBranch S hS p x hxC hx0
    have hyT : y ∈ l.target := by
      have heq : l x = y := (he hxS).trans hx
      rw [← heq]
      exact l.map_source hxS
    exact Set.mem_iUnion.mpr ⟨⟨l, he, hOff, hSub⟩, hyT⟩
  have hνO : ∀ᵐ z ∂ν, z ∈ ⋃ i, O i := by
    filter_upwards [hνC, hνAway] with z hz hza
    exact hCover ⟨hz,hza⟩
  have hPO : ∀ᵐ z ∂P, z ∈ ⋃ i, O i := by
    filter_upwards [hPC, hPAway] with z hz hza
    exact hCover ⟨hz,hza⟩
  exact coordinateMeasure_eq_of_ae_open_cover ν P O (fun i => i.val.open_target) hνO hPO
    (fun i => normalized_restrict_actual_branch S hS p i.val i.property.1 i.property.2.1 i.property.2.2)

#check originalNormalNormalizedCoverMeasure
#check originalNormalNormalizedCoverMeasure_map
#print axioms originalNormalNormalizedCoverMeasure
#print axioms originalNormalNormalizedCoverMeasure_map

end KnotHolonomy.ContractRevision20261125.P003.P033I10NativeNormalizedCover
