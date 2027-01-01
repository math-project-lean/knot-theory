import P037IncomingSignedMeasure

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxHeartbeats 1800000
open Set Function Topology MeasureTheory Metric
open scoped Topology ENNReal

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P037IncomingMeasure
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceFiniteCoverQuotientMeasure
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment
open SourceActualIncomingUnknotCollar001 SourceActualIncomingAttachment001
open SourceActualIncomingPhysicalMeasure001 SourceActualIncomingBallNative001
open Geometry.GG41 Geometry.GG41Original Geometry.GG41IncomingMeasure
open Geometry.GG41IncomingCollarGlobal Geometry.GG41IncomingPhysicalMeasure Geometry.GG41CollarMeasure
open P037IncomingAuxiliary P037IncomingGeometry P037WindowMeasure
local instance : MeasurableSpace incomingCapBall := borel _
local instance : BorelSpace incomingCapBall := ⟨rfl⟩
local instance : MeasurableSpace UnitS3 := borel _
local instance : BorelSpace UnitS3 := ⟨rfl⟩

def signedClockLebesgue (β : ℝ) : Measure (Ioo (-β) β) :=
  Measure.comap Subtype.val (volume : Measure ℝ)

theorem signedClockLebesgue_finite (β : ℝ) : IsFiniteMeasure (signedClockLebesgue β) := by
  constructor
  rw [signedClockLebesgue,(MeasurableEmbedding.subtype_coe isOpen_Ioo.measurableSet).comap_apply]
  have hsub : Subtype.val '' (univ : Set (Ioo (-β) β)) ⊆ Ioo (-β) β := by
    rintro _ ⟨t,_,rfl⟩
    exact t.property
  apply lt_of_le_of_lt (measure_mono hsub)
  simp [Real.volume_Ioo]

theorem signedClock_product {Y : Type*} [MeasurableSpace Y]
    (lam : Measure Y) [IsFiniteMeasure lam] (β : ℝ) :
    Measure.comap (realMap (-β) β) (lam.prod (volume : Measure ℝ)) =
      lam.prod (signedClockLebesgue β) := by
  letI := signedClockLebesgue_finite β
  have ht := MeasurableEmbedding.subtype_coe (s := Ioo (-β) β) isOpen_Ioo.measurableSet
  have h := realMap_embedding (Y := Y) (-β) β
  apply h.map_injective
  rw [h.map_comap,realMap_range]
  change _ = Measure.map (Prod.map (id : Y → Y) (Subtype.val : Ioo (-β) β → ℝ))
    (lam.prod (signedClockLebesgue β))
  rw [←Measure.map_prod_map _ _ measurable_id ht.measurable,Measure.map_id,
    signedClockLebesgue,ht.map_comap,←Measure.prod_restrict,Measure.restrict_univ]
  rw [Subtype.range_coe]

universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (anchor : Circle)
  (B : GG41OriginalSelection x d n S hn anchor) (hS : S.GeometryConditions)
local notation "N" => ActualIncomingNativeCap x d
local notation "ST" => Ioo (-B.gamma) B.gamma
local notation "P" => signedParameter x d n hn S anchor B
local notation "proj" => physicalProjection x d n
local instance : MeasurableSpace N := borel _
local instance : BorelSpace N := ⟨rfl⟩

/-- The literal signed radial clock. The untruncated value retains the
original inward half of the collar and is preserved by the actual cover. -/
def signedRadiusClock (p : N) : ℝ :=
  2 * capAttachmentWidth x d * (‖radialHomeomorph x d p‖-1)

theorem signedRadiusClock_tail (q : ActualIncomingTail x d) :
    signedRadiusClock x d (tailPoint x d q)=q.2.val := by
  rw [signedRadiusClock,radialHomeomorph_tail,tailRadial_norm]
  dsimp [tailRadius]
  field_simp [(capAttachmentWidth_pos x d).ne']
  <;> ring

theorem signedRadiusClock_projection (p : N) :
    signedRadiusClock x d (proj p)=signedRadiusClock x d p := by
  rw [signedRadiusClock,signedRadiusClock,physicalProjection_radial,incomingNativeCover_norm]

theorem signedParameter_range_iff (p : N) :
    p ∈ range P ↔ signedRadiusClock x d p ∈ Ioo (-B.gamma) B.gamma := by
  constructor
  · rintro ⟨q,rfl⟩
    rw [signedParameter,signedRadiusClock_tail]
    exact q.2.property
  · intro hp
    have hr : (1/2:ℝ)<‖radialHomeomorph x d p‖ := by
      have hw := capAttachmentWidth_pos x d
      have hg : B.gamma < capAttachmentWidth x d := B.gamma_lt_width
      have hl := hp.1
      dsimp [signedRadiusClock] at hl
      nlinarith
    have hv : radialHomeomorph x d p ∈ outerRadialOpen := by
      change (1/2:ℝ)<dist (radialHomeomorph x d p) (0:E4)
      simpa only [dist_zero_right] using hr
    let q : ActualIncomingTail x d :=
      (tailRadialHomeomorph x d).symm ⟨radialHomeomorph x d p,hv⟩
    have hq : tailPoint x d q=p := by
      apply (radialHomeomorph x d).injective
      rw [radialHomeomorph_tail,←tailRadialHomeomorph_value]
      exact congrArg Subtype.val ((tailRadialHomeomorph x d).apply_symm_apply _)
    have hc : q.2.val=signedRadiusClock x d p := by
      rw [←hq,signedRadiusClock_tail]
    refine ⟨(q.1,⟨q.2.val,hc ▸ hp⟩),?_⟩
    exact hq

/-- Saturation includes every native sheet and every axis point in the signed
window. It follows from the true radial cover, without a chosen sheet. -/
theorem physicalSignedWindow_full_preimage : proj ⁻¹' range P=range P := by
  ext p
  change proj p ∈ range P ↔ p ∈ range P
  rw [signedParameter_range_iff,signedParameter_range_iff,signedRadiusClock_projection]

theorem physicalSignedParameter_commutes :
    proj ∘ P=P ∘ Prod.map (incomingNativeSphereMap n) (id : ST → ST) := by
  funext q
  exact physicalProjection_tail x d n
    (q.1,⟨q.2.val,(neg_le_neg B.gamma_lt_width.le).trans_lt q.2.property.1⟩)

/-- The actual normalized physical volume is exactly the original physical
boundary volume times Lebesgue time on the entire signed collar. -/
theorem physicalMeasure_signed_product :
    (physicalMeasure x d n hn S hS).restrict (range P) =
      Measure.map P ((incomingPhysicalBoundaryMeasure x d S hS hn).prod
        (signedClockLebesgue B.gamma)) := by
  let lam := incomingBoundaryMeasure x d S hS hn
  let ρ := signedClockLebesgue B.gamma
  let π := incomingNativeSphereMap n
  let c : ℝ≥0∞ := (n:ℝ≥0∞)⁻¹
  letI : IsFiniteMeasure lam := incomingBoundaryMeasure_finite x d S hS hn
  letI : IsFiniteMeasure ρ := signedClockLebesgue_finite B.gamma
  have hπ : Measurable π := (incomingNativeSphereMap n).continuous.measurable
  have hproj : Measurable proj := (physicalProjection_continuous x d n).measurable
  have hP : Measurable P := (signedParameter_openEmbedding x d n hn S anchor B).continuous.measurable
  have hW : MeasurableSet (range P) :=
    (signedParameter_openEmbedding x d n hn S anchor B).isOpen_range.measurableSet
  have hl : c • Measure.map (Prod.map π (id : ST → ST)) (lam.prod ρ) =
      (incomingPhysicalBoundaryMeasure x d S hS hn).prod ρ := by
    change _ = (c • Measure.map π lam).prod ρ
    rw [Measure.prod_smul_left,←Measure.map_prod_map _ _ hπ measurable_id,Measure.map_id]
  unfold physicalMeasure normalizedCoverMeasure
  rw [Measure.restrict_smul,Measure.restrict_map hproj hW,
    physicalSignedWindow_full_preimage x d n hn S anchor B,
    nativeMeasure_signed_product x d n hn S anchor B hS,
    signedClock_product lam B.gamma,Measure.map_map hproj hP,
    physicalSignedParameter_commutes x d n hn S anchor B,
    ←Measure.map_map hP (hπ.prodMap measurable_id),←Measure.map_smul _ hP.aemeasurable]
  change Measure.map P (c • Measure.map (Prod.map π (id : ST → ST)) (lam.prod ρ)) = _
  rw [hl]

#print axioms physicalSignedWindow_full_preimage
#print axioms physicalSignedParameter_commutes
#print axioms physicalMeasure_signed_product
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P037IncomingMeasure
