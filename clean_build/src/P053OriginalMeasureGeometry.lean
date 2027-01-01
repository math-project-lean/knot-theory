import Lean.Elab.Command
import P053RetainedRegularMeasure
import P015OriginalCollarMeasure
import P053RetainedNativeMeasure
import KnotHolonomy.ContractRevision20261125.P003.BoundaryActualFullLift
import P053OpenSubtypeDiffeomorph

/- Consolidated original draft: P053OriginalParameterMeasure.lean; source SHA-256 9ef22a7c31d86c406d7601efeb8b083d55fae2067aa1bf02552cfa266a14b9ae.
Public namespaces and proof bodies are retained; strict checking remains pending. -/

/-! The actual original volume law in an arbitrary genuine local parameter.
The preferred-chart measure is derived from hS.volume; it is not supplied
as another measure or density hypothesis. This module is the measure layer
for the original arbitrary-time end maps. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 240000
set_option synthInstance.maxHeartbeats 40000
set_option maxRecDepth 4096
open Set Function MeasureTheory Manifold
open scoped Topology Manifold ContDiff ENNReal
namespace P053.OriginalParameterMeasure
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.P002I02
open KnotHolonomy.ContractRevision20261109
open SourceChartMetricDensity SourceCornerChartMeasure SourcePositiveMetricGram
open KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG41CollarMeasure

universe u
variable {K : Representative} {d : ImmersedDisk K} {n : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d n omega) (hS : S.GeometryConditions)
attribute [local instance] originalAmbientMeasurableSpace originalAmbientBorelSpace
  originalComplementMeasurableSpace originalComplementBorelSpace

local notation "b" => (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis

theorem preferred_density (a : ASDGeometry.Complement S.completion) (z : Model 4) :
    chartMetricDensity (𝓡 4) b S.metricData.metric.tensor a z =
      originalChartDensity S a z := by
  change Real.sqrt (metricGram b
    (metricChartTensor (𝓡 4) S.metricData.metric.tensor a z)).det =
      Real.sqrt (ASDGeometry.chartMetricGram S.completion S.metricData.metric a z).det
  rfl

include hS in
theorem preferred_chart_measure (a : ASDGeometry.Complement S.completion) :
    S.measure.restrict (chartAt (Model 4) a).source =
      cornerChartMeasure (𝓡 4) volume b S.metricData.metric.tensor a := by
  let e : OpenPartialHomeomorph (ASDGeometry.Complement S.completion) (Model 4) :=
    chartAt (Model 4) a
  have hv : Measure.map e (S.measure.restrict e.source) =
      ((volume : Measure (Model 4)).withDensity
        (fun z => ENNReal.ofReal (originalChartDensity S a z))).restrict e.target := by
    have hext : (extChartAt (𝓡 4) a).target = e.target := by
      simp [extChartAt_target,e]
    simpa only [extChartAt_coe,extChartAt_source,modelWithCornersSelf_coe,
      Function.id_comp,hext,e,originalChartDensity] using hS.volume a
  have hi := P053.PartialChartMeasure.inverse_map_restrict e S.measure
    e.target e.open_target Subset.rfl
  have heimg : e.symm '' e.target = e.source := e.symm.image_source_eq_target
  rw [hv,Measure.restrict_restrict_of_subset (Subset.rfl : e.target ⊆ e.target),heimg] at hi
  rw [← hi]
  unfold cornerChartMeasure cornerChartPoint cornerChartTarget cornerChartDensity
  simp only [modelWithCornersSelf_coe,modelWithCornersSelf_coe_symm,
    Function.id_comp,Function.comp_id,Set.image_id]
  rw [restrict_withDensity e.open_target.measurableSet]
  congr 1

include hS in
/-- Exact original S.measure, with its own metric and its own volume law. -/
theorem parameter_image (a : ASDGeometry.Complement S.completion)
    (f : Model 4 → ASDGeometry.Complement S.completion)
    (Q : Set (Model 4)) (hQ : MeasurableSet Q)
    (hsource : ∀ z ∈ Q, f z ∈ (chartAt (Model 4) a).source)
    (hinj : InjOn f Q)
    (hf : ∀ z ∈ Q, ContMDiffAt (𝓡 4) (𝓡 4) ∞ f z) :
    S.measure (f '' Q) =
      ∫⁻ z in Q, ENNReal.ofReal
        (metricDensity b (actualParameterTensor S.metricData.metric.tensor f z)) :=
  actualMetricMeasure_parameter_image volume b S.metricData.metric.tensor
    S.measure a (preferred_chart_measure S hS a) f Q hQ hsource hinj hf

include hS in
/-- The same parameter image in the completed ambient space uses the
literal original full measure, without selecting an extension. -/
theorem full_parameter_image (a : ASDGeometry.Complement S.completion)
    (f : Model 4 → ASDGeometry.Complement S.completion)
    (Q : Set (Model 4)) (hQ : MeasurableSet Q)
    (hsource : ∀ z ∈ Q, f z ∈ (chartAt (Model 4) a).source)
    (hinj : InjOn f Q)
    (hf : ∀ z ∈ Q, ContMDiffAt (𝓡 4) (𝓡 4) ∞ f z) :
    originalFullMeasure S ((originalInclusion S ∘ f) '' Q) =
      ∫⁻ z in Q, ENNReal.ofReal
        (metricDensity b (actualParameterTensor S.metricData.metric.tensor f z)) := by
  calc
    originalFullMeasure S ((originalInclusion S ∘ f) '' Q) =
        originalFullMeasure S (originalInclusion S '' (f '' Q)) :=
      congrArg (originalFullMeasure S) (Set.image_image (originalInclusion S) f Q).symm
    _ = S.measure (f '' Q) := originalFullMeasure_image S (f '' Q)
    _ = _ := parameter_image S hS a f Q hQ hsource hinj hf

/-- The original singular axis contributes zero to this exact measure. -/
theorem full_axis_zero :
    originalFullMeasure S (Set.range (Completion.surfaceMap d)) = 0 :=
  originalFullMeasure_axis_zero S

#print axioms preferred_density
#print axioms preferred_chart_measure
#print axioms parameter_image
#print axioms full_parameter_image
#print axioms full_axis_zero
end P053.OriginalParameterMeasure

end -- original top-level noncomputable section

noncomputable section
namespace P053.OriginalDeepEndClock
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013
open scoped Manifold ContDiff

def positiveClockInclusion :=
  P053.OpenSubtypeDiffeomorph.inclusion 𝓘(ℝ,ℝ) Completion.positiveTimeOpen
    ⟨⟨1,by change (0 : ℝ) < 1; exact zero_lt_one⟩⟩

def positiveClock (t : ℝ) : Completion.PositiveTime := positiveClockInclusion.symm t

theorem positiveClock_read (t : ℝ) (ht : 0 < t) : (positiveClock t).val = t := by
  have hm : t ∈ positiveClockInclusion.target := by
    rw [positiveClockInclusion,P053.OpenSubtypeDiffeomorph.inclusion_target]
    exact ht
  exact positiveClockInclusion.right_inv hm

/-- A total presentation of the actual original end map. Every later
measure is restricted to the proved time > 1 source, where the clock is
literally the original raw real coordinate. -/
def rawEndMap {K : Representative} (d : ImmersedDisk K) (side : Bool)
    (p : UnitS3 × ℝ) : Completion.Ambient d :=
  ASDGeometry.openEndMap (d := d) side (p.1,positiveClock p.2)

#print axioms positiveClock_read
#print axioms rawEndMap
end P053.OriginalDeepEndClock
end

/- Consolidated original draft: P053OriginalSaturatedChartMeasure.lean; source SHA-256 4d4cda4b3c96fc9f06309adb664c45fe94ca2d9fae4ddc77c778e73d303165c9.
Public namespaces and proof bodies are retained; strict checking remains pending. -/

/-! Restriction of the unchanged original native measure to actual saturated
open sets. The P003 full lift supplies its own saturation from its proved
rotation and deck laws, including the singular axis. The original chart
order appears once in the unchanged density. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 260000
set_option synthInstance.maxHeartbeats 40000
set_option maxRecDepth 4096
open Set Function MeasureTheory Manifold
open scoped Topology Manifold ENNReal ContDiff
namespace P053.OriginalSaturatedChartMeasure
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.P002I02
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.ContractRevision20261125.P003
open BoundaryActualFullLift BoundaryNativeEndFullChart BoundaryFullNativeCover
open BoundaryNativeRotationDomain
open BoundaryActualNormalIsometry

universe u
variable {K : Representative} {d : ImmersedDisk K} {n : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d n omega) (hS : S.GeometryConditions)
attribute [local instance] originalAmbientMeasurableSpace originalAmbientBorelSpace
  originalComplementMeasurableSpace originalComplementBorelSpace

theorem saturated_preimage_image (i : OriginalNativeChart S)
    (U : Set (Model 4)) (hU : U ⊆ originalNativeDomain S i)
    (hdeck : ∀ g : ZMod (originalNativeOrder S i),
      ∀ z ∈ U, originalNativeDeck S i g z ∈ U) :
    originalNativeProjection S i ⁻¹' (originalNativeProjection S i '' U) ∩
      originalNativeDomain S i = U := by
  ext z
  constructor
  · rintro ⟨⟨w,hw,hp⟩,hz⟩
    obtain ⟨g,hg⟩ := (originalNativeProjection_fibres S i w z (hU hw) hz).mp hp
    exact hg ▸ hdeck g w hw
  · intro hz
    exact ⟨⟨z,hz,rfl⟩,hU hz⟩

/-- A finite intersection of actual deck translates gives a saturated
open part of any chart window. Every fixed axis point of that window
remains in it. The construction never assumes an inverse root base law. -/
def saturatedCore (i : OriginalNativeChart S) (U : TopologicalSpace.Opens (Model 4)) :
    TopologicalSpace.Opens (Model 4) := by
  letI : NeZero (originalNativeOrder S i) := ⟨Nat.ne_of_gt (originalNativeOrder_pos S i)⟩
  exact ⟨⋂ g : ZMod (originalNativeOrder S i), originalNativeDeck S i g ⁻¹' (U : Set (Model 4)),
    isOpen_iInter_of_finite fun g => U.isOpen.preimage (originalNativeDeck S i g).continuous⟩

theorem saturatedCore_subset (i : OriginalNativeChart S)
    (U : TopologicalSpace.Opens (Model 4)) : (saturatedCore S i U : Set (Model 4)) ⊆ U := by
  intro z hz
  have h := mem_iInter.mp hz (0 : ZMod (originalNativeOrder S i))
  simpa only [mem_preimage,originalNativeDeck_zero] using h

theorem saturatedCore_deck (i : OriginalNativeChart S)
    (U : TopologicalSpace.Opens (Model 4)) (g : ZMod (originalNativeOrder S i))
    (z : Model 4) (hz : z ∈ saturatedCore S i U) :
    originalNativeDeck S i g z ∈ saturatedCore S i U := by
  apply mem_iInter.mpr
  intro k
  change originalNativeDeck S i k (originalNativeDeck S i g z) ∈ U
  rw [← originalNativeDeck_add]
  exact mem_iInter.mp hz (k+g)

theorem saturatedCore_contains_fixed (i : OriginalNativeChart S)
    (U : TopologicalSpace.Opens (Model 4)) (z : Model 4) (hz : z ∈ U)
    (hfixed : ∀ g : ZMod (originalNativeOrder S i), originalNativeDeck S i g z = z) :
    z ∈ saturatedCore S i U := by
  apply mem_iInter.mpr
  intro g
  change originalNativeDeck S i g z ∈ U
  rw [hfixed]
  exact hz

include hS in
/-- The actual original native chart law restricts to any proved saturated
open subset. No desired measure equality is a parameter. -/
theorem saturated_native_measure (i : OriginalNativeChart S)
    (U : Set (Model 4)) (hopen : IsOpen U) (hU : U ⊆ originalNativeDomain S i)
    (hdeck : ∀ g : ZMod (originalNativeOrder S i),
      ∀ z ∈ U, originalNativeDeck S i g z ∈ U) :
    Measure.map (originalNativeProjection S i)
      (((volume : Measure (Model 4)).restrict U).withDensity
        (fun z => ENNReal.ofReal ((originalNativeOrder S i : ℝ)⁻¹ *
          NativeChartWeakJets.nativeMetricDensity (originalNativeMetric S hS) i z))) =
      (originalFullMeasure S).restrict (originalNativeProjection S i '' U) := by
  let D := originalNativeDomain S i
  let π := originalNativeProjection S i
  let ρ := fun z => ENNReal.ofReal ((originalNativeOrder S i : ℝ)⁻¹ *
    NativeChartWeakJets.nativeMetricDensity (originalNativeMetric S hS) i z)
  let ν := ((volume : Measure (Model 4)).restrict D).withDensity ρ
  have hD : MeasurableSet D := (originalNativeDomain_open S i).measurableSet
  have hπ : AEMeasurable π ν :=
    ((originalNativeProjection_continuous S i).aemeasurable hD).mono_ac
      (withDensity_absolutelyContinuous _ _)
  have hI : MeasurableSet (π '' U) :=
    (originalNativeProjection_open S i U hopen hU).measurableSet
  have hpre : π ⁻¹' (π '' U) ∩ D = U :=
    saturated_preimage_image S i U hU hdeck
  have hrestrict : ν.restrict (π ⁻¹' (π '' U)) =
      ((volume : Measure (Model 4)).restrict U).withDensity ρ := by
    dsimp only [ν]
    rw [← restrict_withDensity hD,Measure.restrict_restrict' hD,hpre,
      restrict_withDensity hopen.measurableSet]
  have hbase : Measure.map π ν =
      (originalFullMeasure S).restrict (π '' D) :=
    P053.RetainedMeasure.originalNativeChart_measure S hS i
  change Measure.map π (((volume : Measure (Model 4)).restrict U).withDensity ρ) = _
  rw [← hrestrict,← Measure.restrict_map_of_aemeasurable hπ hI,hbase,
    Measure.restrict_restrict_of_subset (image_mono hU)]

include hS in
theorem saturatedCore_native_measure (i : OriginalNativeChart S)
    (U : TopologicalSpace.Opens (Model 4)) (hU : (U : Set (Model 4)) ⊆ originalNativeDomain S i) :
    Measure.map (originalNativeProjection S i)
      (((volume : Measure (Model 4)).restrict (saturatedCore S i U)).withDensity
        (fun z => ENNReal.ofReal ((originalNativeOrder S i : ℝ)⁻¹ *
          NativeChartWeakJets.nativeMetricDensity (originalNativeMetric S hS) i z))) =
      (originalFullMeasure S).restrict
        (originalNativeProjection S i '' (saturatedCore S i U : Set (Model 4))) :=
  saturated_native_measure S hS i (saturatedCore S i U) (saturatedCore S i U).isOpen
    ((saturatedCore_subset S i U).trans hU) (saturatedCore_deck S i U)

variable (c : Completion.Surface d) (side : Bool) (b : normalBase)
  (H : FullLift S.completion (S.atlas.charts c).chart side n b)

/-- Saturation is proved from the actual P003 deck equation, including its
possible orientation reversal. It is not assumed from a local inverse. -/
theorem fullLift_target_deck (g : ZMod n) (z : Model 4) (hz : z ∈ H.chart.target) :
    originalNativeDeckLinear n g z ∈ H.chart.target := by
  obtain ⟨k,rfl⟩ := ZMod.intCast_surjective g
  let l : ℤ := if H.reverse then -k else k
  have hl : (if H.reverse then -l else l) = k := by
    cases hrev : H.reverse <;> simp [l,hrev]
  have hp := H.chart.map_target hz
  have hd := H.deck l (H.chart.symm z) hp
  change H.chart (rotateNative (ASDAdjoint.deckCircle n l) (H.chart.symm z)) =
    ASDAdjoint.deckCoordinates n (if H.reverse then -l else l) (H.chart (H.chart.symm z)) at hd
  have hright : H.chart.toPartialEquiv (H.chart.symm.toPartialEquiv z) = z :=
    H.chart.right_inv hz
  rw [hright,hl] at hd
  rw [originalNativeDeckLinear_intCast,← hd]
  exact H.chart.map_source
    (H.source_rotation (H.chart.symm z) hp (ASDAdjoint.deckCircle n l))

theorem fullLift_axis_fixed (circle : Circle) (t : Completion.PositiveTime)
    (ht : ((circle,(0 : E2)),t) ∈ H.chart.source) (g : ZMod n) :
    originalNativeDeckLinear n g (H.chart ((circle,(0 : E2)),t)) =
      H.chart ((circle,(0 : E2)),t) := by
  obtain ⟨k,rfl⟩ := ZMod.intCast_surjective g
  let l : ℤ := if H.reverse then -k else k
  have hl : (if H.reverse then -l else l) = k := by
    cases hr : H.reverse <;> simp [l,hr]
  have hd := H.deck l ((circle,(0 : E2)),t) ht
  rw [hl,rotateNative_axis] at hd
  rw [originalNativeDeckLinear_intCast]
  exact hd.symm

include hS in
/-- Exact original full physical measure on the actual deep-end lift
footprint, with the original 1/n and with the axis retained. -/
theorem fullLift_native_measure :
    Measure.map (ASDGeometry.uniformizingMap S.completion n (S.atlas.charts c).chart)
      (((volume : Measure (Model 4)).restrict H.chart.target).withDensity
        (fun z => ENNReal.ofReal ((n : ℝ)⁻¹ *
          NativeChartWeakJets.nativeMetricDensity (originalNativeMetric S hS) (Sum.inl c) z))) =
      (originalFullMeasure S).restrict
        (ASDGeometry.uniformizingMap S.completion n (S.atlas.charts c).chart '' H.chart.target) :=
  saturated_native_measure S hS (Sum.inl c) H.chart.target H.chart.open_target
    H.target_uniform (fullLift_target_deck S c side b H)

#print axioms saturated_preimage_image
#print axioms saturatedCore
#print axioms saturatedCore_subset
#print axioms saturatedCore_deck
#print axioms saturatedCore_contains_fixed
#print axioms saturated_native_measure
#print axioms saturatedCore_native_measure
#print axioms fullLift_target_deck
#print axioms fullLift_axis_fixed
#print axioms fullLift_native_measure
end P053.OriginalSaturatedChartMeasure

end -- original top-level noncomputable section

/- Consolidated original draft: P053OriginalParameterTangent.lean; source SHA-256 e7f555d733d9d5e63bf3ebe84f0a0958f1fcd41fbadd178ddc149cf6a3e9e9f4.
Public namespaces and proof bodies are retained; strict checking remains pending. -/

/-! A commuting physical parameter square determines its actual native
tangent. This is a chain-rule theorem for the unchanged original point
map and open inclusion; no independent tangent or metric identification
is assumed. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 240000
set_option synthInstance.maxHeartbeats 40000
set_option maxRecDepth 4096
open Set Function Filter Manifold
open scoped Topology Manifold ContDiff
namespace P053.OriginalParameterTangent
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 KnotHolonomy.P002I02

universe u
variable {K : Representative} {d : ImmersedDisk K} {n : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d n omega)
  (i : OriginalNativeChart S) (F : Model 4 → Model 4)
  (f : Model 4 → ASDGeometry.Complement S.completion)
  (z : Model 4) (hF : DifferentiableAt ℝ F z)
  (hz : F z ∈ originalNativeOffAxisSet S i)
  (hread : (originalNativeProjection S i ∘ F) =ᶠ[𝓝 z] (originalInclusion S ∘ f))

include hread in
theorem point : originalNativePoint S i ⟨F z,hz⟩ = f z :=
  Subtype.ext hread.eq_of_nhds

include hF hread in
theorem tangent (v : Model 4) :
    originalNativeTangent S i ⟨F z,hz⟩ (fderiv ℝ F z v) =
      mfderiv 𝓘(ℝ,Model 4) (𝓡 4) f z
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm v) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  let e := originalInclusionPartialHomeomorph S (f z)
  let w : OriginalNativeOffAxis S i := ⟨F z,hz⟩
  have hp := (originalNativeProjection_contMDiffAt S i w).mdifferentiableAt (by simp)
  have hF' := hF.hasFDerivAt.hasMFDerivAt.mdifferentiableAt
  have ht : originalNativeProjection S i (F z) ∈ e.target := by
    rw [originalInclusionPartialHomeomorph_target]
    exact hz.2
  have hi := (originalInclusionPartialHomeomorph_symm_contMDiffAt S (f z)
    (originalNativeProjection S i (F z)) ht).mdifferentiableAt (by simp)
  have he : (e.symm ∘ (originalNativeProjection S i ∘ F)) =ᶠ[𝓝 z] f := by
    filter_upwards [hread] with y hy
    exact (congrArg e.symm hy).trans (e.left_inv (by trivial))
  have hd := he.mfderiv_eq (I := 𝓘(ℝ,Model 4)) (I' := 𝓡 4)
  rw [mfderiv_comp z hi (hp.comp z hF'),mfderiv_comp z hp hF'] at hd
  have hv := congrArg (fun L => L ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm v)) hd
  rw [mfderiv_eq_fderiv] at hv
  rw [originalNativeTangent_eq_projection,
    originalInclusionDerivativeInverse_eq S (f z) (originalNativePoint S i ⟨F z,hz⟩)]
  exact hv

variable (hS : S.GeometryConditions)

include hS hF hz hread in
theorem metric (v w : Model 4) :
    originalNativeMetricTensor S i (F z) (fderiv ℝ F z v) (fderiv ℝ F z w) =
      S.metricData.metric.tensor (f z)
        (mfderiv 𝓘(ℝ,Model 4) (𝓡 4) f z
          ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm v))
        (mfderiv 𝓘(ℝ,Model 4) (𝓡 4) f z
          ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm w)) := by
  rw [originalNativeMetricTensor_eq_original S hS i ⟨F z,hz⟩,
    tangent S i F f z hF hz hread v,tangent S i F f z hF hz hread w,
    point S i F f z hz hread]

#print axioms point
#print axioms tangent
#print axioms metric
end P053.OriginalParameterTangent

end -- original top-level noncomputable section
