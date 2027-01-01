import KnotHolonomy.P002I02.OriginalNativeArrows
import KnotHolonomy.ContractRevision20261125.P003.P033I10NativeNormalizedCoverActual

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3300000
set_option synthInstance.maxHeartbeats 80000
open Set Function Filter MeasureTheory Manifold
open scoped Topology ENNReal ContDiff BigOperators Manifold
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 KnotHolonomy.P002I02
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.ContractRevision20261125.P003.P033I10NativeCoverDensity
open KnotHolonomy.ContractRevision20261125.P003.P033I10NativeNormalizedCover
open KnotHolonomy.ContractRevision20261125.P003.P033I10NativeNormalizedCoverActual

namespace KnotHolonomy.ContractRevision20261125.P003.P033OriginalNormalDeckCompactMeasure

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}

attribute [local instance] originalAmbientMeasurableSpace originalAmbientBorelSpace

abbrev originalNormalDeckCompactSaturation
    (S : ASDSetup.Raw.{u} d nu omega) (p : Completion.Surface d)
    (Q : Set (NativeE 4)) : Set (NativeE 4) :=
  ⋃ g : ZMod (originalNativeOrder S (Sum.inl p)),
    originalNativeDeck S (Sum.inl p) g '' Q

theorem originalNormalDeckCompactSaturation_properties
    (S : ASDSetup.Raw.{u} d nu omega) (p : Completion.Surface d)
    (Q : Set (NativeE 4)) (hQ : IsCompact Q)
    (hQU : Q ⊆ (originalNativeAtlas S).domain (Sum.inl p)) :
    let i : (originalNativeAtlas S).Chart := Sum.inl p
    let U := (originalNativeAtlas S).domain i
    let π := (originalNativeAtlas S).projection i
    let sat := originalNormalDeckCompactSaturation S p Q
    IsCompact sat ∧ Q ⊆ sat ∧ sat ⊆ U ∧ π '' sat = π '' Q ∧
      π ⁻¹' (π '' Q) ∩ U = sat := by
  classical
  intro i U π sat
  letI : NeZero (originalNativeOrder S i) := ⟨(originalNativeOrder_pos S i).ne'⟩
  have hm (x : NativeE 4) : x ∈ sat ↔
      ∃ g : ZMod (originalNativeOrder S i), ∃ z ∈ Q, originalNativeDeck S i g z = x := by
    change x ∈ (⋃ g : ZMod (originalNativeOrder S i), originalNativeDeck S i g '' Q) ↔ _
    simp only [Set.mem_iUnion, Set.mem_image]
  have hc : IsCompact sat := by
    change IsCompact (⋃ g : ZMod (originalNativeOrder S i), originalNativeDeck S i g '' Q)
    exact isCompact_iUnion (fun g => hQ.image (originalNativeDeck S i g).continuous)
  have hQsat : Q ⊆ sat := fun x hx =>
    (hm x).mpr ⟨0,x,hx,originalNativeDeck_zero S i x⟩
  have hsatU : sat ⊆ U := by
    intro x hx
    obtain ⟨g,z,hz,rfl⟩ := (hm x).mp hx
    exact originalNativeDeck_mem S i g z (hQU hz)
  have hImage : π '' sat = π '' Q := by
    apply le_antisymm _ (Set.image_mono hQsat)
    rintro y ⟨x,hx,rfl⟩
    obtain ⟨g,z,hz,rfl⟩ := (hm x).mp hx
    exact ⟨z,hz,(originalNativeDeck_projection S i g z).symm⟩
  refine ⟨hc,hQsat,hsatU,hImage,?_⟩
  ext x
  constructor
  · rintro ⟨⟨z,hz,hπ⟩,hxU⟩
    obtain ⟨g,hgz⟩ := (originalNativeProjection_fibres S i z x (hQU hz) hxU).mp hπ
    exact (hm x).mpr ⟨g,z,hz,hgz⟩
  · intro hx
    refine ⟨?_,hsatU hx⟩
    change π x ∈ π '' Q
    rw [← hImage]
    exact ⟨x,hx,rfl⟩


theorem originalNormalDeckCompactSaturation_map_actual
    (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)
    (p : Completion.Surface d)
    (Q : Set (NativeE 4)) (hQ : IsCompact Q)
    (hQU : Q ⊆ (originalNativeAtlas S).domain (Sum.inl p)) :
    let i : (originalNativeAtlas S).Chart := Sum.inl p
    let π := (originalNativeAtlas S).projection i
    Measure.map π
      ((originalNormalNormalizedCoverMeasure S p).restrict (originalNormalDeckCompactSaturation S p Q)) =
      (originalFullMeasure S).restrict (π '' Q) := by
  intro i πA
  let π : NativeE 4 → Completion.Ambient d := πA
  letI : T2Space (Completion.Ambient d) := S.completion.ambientT2
  let U : Set (NativeE 4) := (originalNativeAtlas S).domain i
  let sat := originalNormalDeckCompactSaturation S p Q
  let P := π '' Q
  let μ : Measure (NativeE 4) := originalNormalNormalizedCoverMeasure S p
  let J : Measure (NativeE 4) := ((nu : ℝ≥0∞)⁻¹) •
    (volume : Measure (NativeE 4)).withDensity
      (fun z => ENNReal.ofReal (originalFullCoverGramDensity S p z))
  obtain ⟨hSatK,hQsat,hSatU,hImage,hFibres⟩ := originalNormalDeckCompactSaturation_properties S p Q hQ hQU
  have hU : MeasurableSet U := ((originalNativeAtlas S).domain_open i).measurableSet
  have hSat : MeasurableSet sat := hSatK.isClosed.measurableSet
  have hPi : ContinuousOn π U := (originalNativeAtlas S).projection_continuous i
  have hP : MeasurableSet P := (hQ.image_of_continuousOn (hPi.mono hQU)).isClosed.measurableSet
  have hChart := hS.atlasReduction.1 p
  have hUE : U = ASDGeometry.uniformizingSource S.completion nu (S.metricData.normalCharts p) := by
    change ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts p).chart = _
    rw [hChart]
  have hμ : μ = J.restrict U := by
    dsimp only [μ,J]
    rw [hUE,Measure.restrict_smul] <;> rfl
  have hπ : AEMeasurable π μ := by
    rw [hμ]
    exact hPi.aemeasurable hU
  have hπSat : AEMeasurable π (μ.restrict sat) := hπ.mono_measure Measure.restrict_le_self
  have hSatFibres : π ⁻¹' P ∩ U = sat := hFibres
  have hMap : Measure.map π (μ.restrict sat) = (Measure.map π μ).restrict P := by
    ext1 T hT
    have hSets : (π ⁻¹' T ∩ sat) ∩ U = π ⁻¹' (T ∩ P) ∩ U := by
      simp only [← hSatFibres,Set.preimage_inter,Set.inter_assoc,Set.inter_self]
    calc
      (Measure.map π (μ.restrict sat)) T = J ((π ⁻¹' T ∩ sat) ∩ U) := by
        rw [Measure.map_apply_of_aemeasurable hπSat hT,
          Measure.restrict_apply' hSat,hμ,Measure.restrict_apply' hU] <;> rfl
      _ = J (π ⁻¹' (T ∩ P) ∩ U) := congrArg J hSets
      _ = ((Measure.map π μ).restrict P) T := by
        rw [Measure.restrict_apply hT,Measure.map_apply_of_aemeasurable hπ (hT.inter hP),
          hμ,Measure.restrict_apply' hU] <;> rfl
  let T₀ := (S.metricData.normalCharts p).chart.target
  have hfull : Measure.map π μ = (originalFullMeasure S).restrict T₀ :=
    originalNativeUniformizer_normalizedMeasure_actual S hS p
  have hPsub : P ⊆ T₀ := by
    rintro y ⟨z,hz,rfl⟩
    have hzU : z ∈ U := hQU hz
    rw [hUE] at hzU
    change ASDGeometry.uniformizingMap S.completion nu (S.atlas.charts p).chart z ∈ T₀
    rw [hChart]
    exact (S.metricData.normalCharts p).chart.map_source hzU
  change Measure.map π (μ.restrict sat) = (originalFullMeasure S).restrict P
  rw [hMap,hfull]
  ext1 T hT
  calc
    (((originalFullMeasure S).restrict T₀).restrict P) T =
        (originalFullMeasure S) ((T ∩ P) ∩ T₀) := by
      rw [Measure.restrict_apply hT,Measure.restrict_apply (hT.inter hP)]
    _ = (originalFullMeasure S) (T ∩ P) := by
      rw [Set.inter_eq_left.mpr (Set.inter_subset_right.trans hPsub)]
    _ = ((originalFullMeasure S).restrict P) T := (Measure.restrict_apply hT).symm


end KnotHolonomy.ContractRevision20261125.P003.P033OriginalNormalDeckCompactMeasure

#check KnotHolonomy.ContractRevision20261125.P003.P033OriginalNormalDeckCompactMeasure.originalNormalDeckCompactSaturation
#print axioms KnotHolonomy.ContractRevision20261125.P003.P033OriginalNormalDeckCompactMeasure.originalNormalDeckCompactSaturation
#check KnotHolonomy.ContractRevision20261125.P003.P033OriginalNormalDeckCompactMeasure.originalNormalDeckCompactSaturation_map_actual
#print axioms KnotHolonomy.ContractRevision20261125.P003.P033OriginalNormalDeckCompactMeasure.originalNormalDeckCompactSaturation_map_actual
#check KnotHolonomy.ContractRevision20261125.P003.P033OriginalNormalDeckCompactMeasure.originalNormalDeckCompactSaturation_properties
#print axioms KnotHolonomy.ContractRevision20261125.P003.P033OriginalNormalDeckCompactMeasure.originalNormalDeckCompactSaturation_properties
