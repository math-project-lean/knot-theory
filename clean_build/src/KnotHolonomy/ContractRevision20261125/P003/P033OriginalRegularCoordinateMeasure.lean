import KnotHolonomy.P002I02.OriginalRegularMetric
import KnotHolonomy.ContractRevision20261109.SourcePositiveMetricGram

/-! One literal original regular preferred-frame chart and its actual cutoff measure, not a finite atlas. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
open Set Function Filter Bundle Manifold MeasureTheory
open scoped Topology Manifold ContDiff ENNReal
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 KnotHolonomy.P002I02

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
variable (S : ASDSetup.Raw.{u} d nu omega)

local instance originalAmbientMeasurableSpace : MeasurableSpace (Completion.Ambient d) := borel _
local instance originalAmbientBorelSpace : BorelSpace (Completion.Ambient d) := ⟨rfl⟩
local instance originalComplementMeasurableSpace (G : Completion.Geometry d) :
    MeasurableSpace (ASDGeometry.Complement G) := borel _
local instance originalComplementBorelSpace (G : Completion.Geometry d) :
    BorelSpace (ASDGeometry.Complement G) := ⟨rfl⟩

open KnotHolonomy.ContractRevision20261109.SourcePositiveMetricGram

namespace KnotHolonomy.ContractRevision20261125.P003.P033OriginalRegularCoordinateMeasure

abbrev originalRegularCoordinateMeasure
    (S : ASDSetup.Raw.{u} d nu omega) (a : ASDGeometry.Complement S.completion) :
    Measure (Model 4) :=
  (((volume : Measure (Model 4)).withDensity
    (fun z => ENNReal.ofReal (originalChartDensity S a z))).restrict (originalRegularDomain S a))

private theorem preimage_inter_measurable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y]
    {D : Set X} (hD : MeasurableSet D) {q : X → Y} (hq : ContinuousOn q D)
    {t : Set Y} (ht : MeasurableSet t) : MeasurableSet (q ⁻¹' t ∩ D) := by
  have hqD : Measurable (fun z : D => q z.val) :=
    (continuousOn_iff_continuous_domRestrict.mp hq).measurable
  have h := (MeasurableEmbedding.subtype_coe hD).measurableSet_image' (hqD ht)
  convert h using 1
  ext z
  constructor
  · intro hz
    exact ⟨⟨z,hz.2⟩, hz.1, rfl⟩
  · rintro ⟨w, hw, rfl⟩
    exact ⟨hw,w.property⟩

theorem originalRegularCoordinateMeasure_map_actual
    (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)
    (a : ASDGeometry.Complement S.completion) :
    Measure.map (originalRegularProjection S a) (originalRegularCoordinateMeasure S a) =
      (originalFullMeasure S).restrict (originalRegularProjection S a '' originalRegularDomain S a) := by
  let D := originalRegularDomain S a
  let q := originalRegularProjection S a
  let P := q '' D
  let J : Measure (Model 4) := (volume : Measure (Model 4)).withDensity
    (fun z => ENNReal.ofReal (originalChartDensity S a z))
  let e := extChartAt (𝓡 4) a
  have hD : MeasurableSet D := (originalRegularDomain_open S a).measurableSet
  have hsrc : MeasurableSet e.source := (isOpen_extChartAt_source (I := 𝓡 4) a).measurableSet
  have hDT : D ⊆ e.target := by
    intro z hz
    have hzt : z ∈ (chartAt (Model 4) a).target := hz.1
    simpa only [e, mfld_simps] using hzt
  have hq : AEMeasurable q (J.restrict D) := (originalRegularProjection_continuous S a).aemeasurable hD
  have he : AEMeasurable e (S.measure.restrict e.source) :=
    (continuousOn_extChartAt (I := 𝓡 4) a).aemeasurable hsrc
  have hi (z : Model 4) : originalInclusion S (e.symm z) = q z := by
    simp only [q, e, originalInclusion, originalRegularProjection, originalRegularPoint, mfld_simps]
  have hvol : Measure.map e (S.measure.restrict e.source) = J.restrict e.target := hS.volume a
  change Measure.map q (J.restrict D) = (originalFullMeasure S).restrict P
  ext1 t ht
  let E := q ⁻¹' t ∩ D
  have hE : MeasurableSet E :=
    preimage_inter_measurable hD (originalRegularProjection_continuous S a) ht
  have hET : E ⊆ e.target := fun _ h => hDT h.2
  have hs : e ⁻¹' E ∩ e.source = originalInclusion S ⁻¹' (t ∩ P) := by
    ext p
    change (e p ∈ E ∧ p ∈ e.source) ↔ (originalInclusion S p ∈ t ∧ originalInclusion S p ∈ P)
    constructor
    · rintro ⟨hpE, hpS⟩
      have hqep : q (e p) = originalInclusion S p := by rw [← hi, e.left_inv hpS]
      exact ⟨hqep ▸ hpE.1, ⟨e p, hpE.2, hqep⟩⟩
    · rintro ⟨hpT, z, hzD, hzq⟩
      have hpz : e.symm z = p := Subtype.ext ((hi z).trans hzq)
      have hpS : p ∈ e.source := hpz ▸ e.map_target (hDT hzD)
      have hpez : e p = z := by rw [← hpz, e.right_inv (hDT hzD)]
      refine ⟨?_, hpS⟩
      rw [hpez]
      have hqt : q z ∈ t := by rwa [hzq]
      exact ⟨hqt, hzD⟩
  calc
    (Measure.map q (J.restrict D)) t = J E := by
      rw [Measure.map_apply_of_aemeasurable hq ht, Measure.restrict_apply' hD]
    _ = (J.restrict e.target) E := by
      rw [Measure.restrict_apply hE, Set.inter_eq_left.mpr hET]
    _ = (Measure.map e (S.measure.restrict e.source)) E := by rw [hvol]
    _ = S.measure (originalInclusion S ⁻¹' (t ∩ P)) := by
      rw [Measure.map_apply_of_aemeasurable he hE, Measure.restrict_apply' hsrc, hs]
    _ = ((originalFullMeasure S).restrict P) t := by
      rw [Measure.restrict_apply ht, originalFullMeasure_apply]



theorem originalRegularCompactCoordinateMeasure_map_actual
    (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)
    (a : ASDGeometry.Complement S.completion)
    (Q : Set (Model 4)) (hQ : IsCompact Q) (hQU : Q ⊆ originalRegularDomain S a) :
    Measure.map (originalRegularProjection S a) ((originalRegularCoordinateMeasure S a).restrict Q) =
      (originalFullMeasure S).restrict (originalRegularProjection S a '' Q) := by
  letI : T2Space (Completion.Ambient d) := S.completion.ambientT2
  let U := originalRegularDomain S a
  let q := originalRegularProjection S a
  let P := q '' Q
  let J : Measure (Model 4) := (volume : Measure (Model 4)).withDensity
    (fun z => ENNReal.ofReal (originalChartDensity S a z))
  let muReg : Measure (Model 4) := J.restrict U
  have hUm : MeasurableSet U := (originalRegularDomain_open S a).measurableSet
  have hQm : MeasurableSet Q := hQ.isClosed.measurableSet
  have hcont : ContinuousOn q U := originalRegularProjection_continuous S a
  have hPm : MeasurableSet P := (hQ.image_of_continuousOn (hcont.mono hQU)).isClosed.measurableSet
  have hq : AEMeasurable q muReg := hcont.aemeasurable hUm
  have hqQ : AEMeasurable q (muReg.restrict Q) := hq.mono_measure Measure.restrict_le_self
  have hinj : Set.InjOn q U := originalRegularProjection_injective S a
  change Measure.map q (muReg.restrict Q) = (originalFullMeasure S).restrict P
  have hm : Measure.map q (muReg.restrict Q) = (Measure.map q muReg).restrict P := by
    ext1 T hT
    have hsets : (q ⁻¹' T ∩ Q) ∩ U = q ⁻¹' (T ∩ P) ∩ U := by
      ext x
      constructor
      · rintro ⟨⟨hxT,hxQ⟩,hxU⟩
        exact ⟨⟨hxT,⟨x,hxQ,rfl⟩⟩,hxU⟩
      · rintro ⟨⟨hxT,⟨y,hyQ,hyq⟩⟩,hxU⟩
        have hyx : y = x := hinj (hQU hyQ) hxU hyq
        exact ⟨⟨hxT,hyx ▸ hyQ⟩,hxU⟩
    calc
      (Measure.map q (muReg.restrict Q)) T = J ((q ⁻¹' T ∩ Q) ∩ U) := by
        rw [Measure.map_apply_of_aemeasurable hqQ hT,Measure.restrict_apply' hQm]
        change (J.restrict U) (q ⁻¹' T ∩ Q) = _
        rw [Measure.restrict_apply' hUm]
      _ = J (q ⁻¹' (T ∩ P) ∩ U) := congrArg J hsets
      _ = ((Measure.map q muReg).restrict P) T := by
        rw [Measure.restrict_apply hT,Measure.map_apply_of_aemeasurable hq (hT.inter hPm)]
        change _ = (J.restrict U) (q ⁻¹' (T ∩ P))
        rw [Measure.restrict_apply' hUm]
  rw [hm]
  have hr : Measure.map q muReg = (originalFullMeasure S).restrict (q '' U) :=
    originalRegularCoordinateMeasure_map_actual S hS a
  rw [hr]
  have hPsub : P ⊆ q '' U := Set.image_mono hQU
  ext1 T hT
  calc
    (((originalFullMeasure S).restrict (q '' U)).restrict P) T =
        (originalFullMeasure S) ((T ∩ P) ∩ q '' U) := by
      rw [Measure.restrict_apply hT,Measure.restrict_apply (hT.inter hPm)]
    _ = (originalFullMeasure S) (T ∩ P) := by
      rw [Set.inter_eq_left.mpr (Set.inter_subset_right.trans hPsub)]
    _ = ((originalFullMeasure S).restrict P) T := (Measure.restrict_apply hT).symm


theorem originalRegularCompactMeasure_bounds
    (S : ASDSetup.Raw.{u} d nu omega)
    (a : ASDGeometry.Complement S.completion)
    (Q : Set (Model 4)) (hQ : IsCompact Q) (hQU : Q ⊆ originalRegularDomain S a) :
    ∃ (lo hi : ℝ≥0∞), lo ≠ 0 ∧ lo ≠ ⊤ ∧ hi ≠ ⊤ ∧
      lo • ((volume : Measure (Model 4)).restrict Q) ≤ (originalRegularCoordinateMeasure S a).restrict Q ∧
      (originalRegularCoordinateMeasure S a).restrict Q ≤ hi • ((volume : Measure (Model 4)).restrict Q) := by
  let ρ : Model 4 → ℝ := originalChartDensity S a
  let U := originalRegularDomain S a
  have hUm : MeasurableSet U := (originalRegularDomain_open S a).measurableSet
  have hQm : MeasurableSet Q := hQ.isClosed.measurableSet
  have hUt : U ⊆ (extChartAt (𝓡 4) a).target := by
    intro z hz
    have hzt : z ∈ (chartAt (Model 4) a).target := hz.1
    simpa only [mfld_simps] using hzt
  have hρ : ContinuousOn ρ Q := (originalChartDensity_continuousOn S a).mono (hQU.trans hUt)
  have hpρ (z : Model 4) (hz : z ∈ Q) : 0 < ρ z := by
    have he : (fun i j : Fin 4 => originalPreferredChartTensor S a z
          (EuclideanSpace.basisFun (Fin 4) ℝ i) (EuclideanSpace.basisFun (Fin 4) ℝ j)) =
        ASDGeometry.chartMetricGram S.completion S.metricData.metric a z :=
      funext fun i => funext fun j => originalPreferredChartTensor_basis S a z i j
    have hd : ρ z = metricDensity (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
        (originalPreferredChartTensor S a z) :=
      congrArg (fun H : Matrix (Fin 4) (Fin 4) ℝ => Real.sqrt H.det) he.symm
    rw [hd]
    exact metricDensity_pos _ _
      (originalPreferredChartTensor_symmetric S a z)
      (originalPreferredChartTensor_positive_regular S a z (hQU hz))
  have hInv : ContinuousOn (fun z : Model 4 => (ρ z)⁻¹) Q :=
    hρ.inv₀ (fun z hz => (hpρ z hz).ne')
  obtain ⟨A,hA⟩ := hQ.exists_bound_of_continuousOn hInv
  obtain ⟨B,hB⟩ := hQ.exists_bound_of_continuousOn hρ
  let a₀ : ℝ := (1 + max 0 A)⁻¹
  let b₀ : ℝ := 1 + max 0 B
  have ha' : 0 < 1 + max 0 A := by have := le_max_left 0 A; linarith
  have ha : 0 < a₀ := inv_pos.mpr ha'
  have hzA (z : Model 4) (hz : z ∈ Q) : a₀ ≤ ρ z := by
    have hnorm : |(ρ z)⁻¹| ≤ A := by simpa only [Real.norm_eq_abs] using hA z hz
    have hi : (ρ z)⁻¹ ≤ 1 + max 0 A :=
      (le_abs_self _).trans (hnorm.trans ((le_max_right 0 A).trans (by linarith)))
    have hp' : 0 < (ρ z)⁻¹ := inv_pos.mpr (hpρ z hz)
    simpa only [inv_inv] using (inv_le_inv₀ ha' hp').mpr hi
  have hzB (z : Model 4) (hz : z ∈ Q) : ρ z ≤ b₀ := by
    have hnorm : |ρ z| ≤ B := by simpa only [Real.norm_eq_abs] using hB z hz
    exact (le_abs_self _).trans (hnorm.trans ((le_max_right 0 B).trans (by dsimp [b₀]; linarith)))
  let lo := ENNReal.ofReal a₀
  let hi := ENNReal.ofReal b₀
  refine ⟨lo,hi,(ENNReal.ofReal_pos.mpr ha).ne',ENNReal.ofReal_ne_top,ENNReal.ofReal_ne_top,?_⟩
  have hmeasure (T : Set (Model 4)) (hT : MeasurableSet T) :
      (originalRegularCoordinateMeasure S a).restrict Q T =
        ∫⁻ z in T ∩ Q, ENNReal.ofReal (ρ z) := by
    have hTQ := hT.inter hQm
    have he : (T ∩ Q) ∩ U = T ∩ Q := Set.inter_eq_left.mpr (Set.inter_subset_right.trans hQU)
    change (((volume : Measure (Model 4)).withDensity
      (fun z => ENNReal.ofReal (ρ z))).restrict U).restrict Q T = _
    rw [Measure.restrict_apply hT,Measure.restrict_apply hTQ,withDensity_apply _ (hTQ.inter hUm),he]
  constructor
  · apply Measure.le_iff.mpr
    intro T hT
    have hTQ := hT.inter hQm
    rw [Measure.smul_apply,Measure.restrict_apply hT,hmeasure T hT]
    change ENNReal.ofReal a₀ * (volume : Measure (Model 4)) (T ∩ Q) ≤ _
    calc
      _ = ∫⁻ _ in T ∩ Q, ENNReal.ofReal a₀ := by rw [lintegral_const,Measure.restrict_apply_univ]
      _ ≤ _ := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem (μ := (volume : Measure (Model 4))) hTQ] with z hz
        exact ENNReal.ofReal_le_ofReal (hzA z hz.2)
  · apply Measure.le_iff.mpr
    intro T hT
    have hTQ := hT.inter hQm
    rw [hmeasure T hT,Measure.smul_apply,Measure.restrict_apply hT]
    change _ ≤ ENNReal.ofReal b₀ * (volume : Measure (Model 4)) (T ∩ Q)
    calc
      _ ≤ ∫⁻ z in T ∩ Q, ENNReal.ofReal b₀ := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem (μ := (volume : Measure (Model 4))) hTQ] with z hz
        exact ENNReal.ofReal_le_ofReal (hzB z hz.2)
      _ = _ := by rw [lintegral_const,Measure.restrict_apply_univ]


end KnotHolonomy.ContractRevision20261125.P003.P033OriginalRegularCoordinateMeasure

#check KnotHolonomy.ContractRevision20261125.P003.P033OriginalRegularCoordinateMeasure.originalRegularCompactCoordinateMeasure_map_actual
#print axioms KnotHolonomy.ContractRevision20261125.P003.P033OriginalRegularCoordinateMeasure.originalRegularCompactCoordinateMeasure_map_actual
#check KnotHolonomy.ContractRevision20261125.P003.P033OriginalRegularCoordinateMeasure.originalRegularCompactMeasure_bounds
#print axioms KnotHolonomy.ContractRevision20261125.P003.P033OriginalRegularCoordinateMeasure.originalRegularCompactMeasure_bounds
#check KnotHolonomy.ContractRevision20261125.P003.P033OriginalRegularCoordinateMeasure.originalRegularCoordinateMeasure
#print axioms KnotHolonomy.ContractRevision20261125.P003.P033OriginalRegularCoordinateMeasure.originalRegularCoordinateMeasure
#check KnotHolonomy.ContractRevision20261125.P003.P033OriginalRegularCoordinateMeasure.originalRegularCoordinateMeasure_map_actual
#print axioms KnotHolonomy.ContractRevision20261125.P003.P033OriginalRegularCoordinateMeasure.originalRegularCoordinateMeasure_map_actual
