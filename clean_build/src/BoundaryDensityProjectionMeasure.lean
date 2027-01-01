import BoundaryDensityRegularMeasure

/-! Restriction and the literal physical boundary projection. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
open Set Function MeasureTheory Manifold
open scoped Topology ENNReal Manifold ContDiff
namespace P038.BoundaryDensity

 theorem partialMeasure_restrict_image
    {X Y : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    (e : OpenPartialHomeomorph X Y) (mu : Measure X) (nu : Measure Y)
    (hmap : Measure.map e (mu.restrict e.source) = nu.restrict e.target)
    (T : Set Y) (hT : MeasurableSet T) (hsub : T ⊆ e.target) :
    Measure.map e (mu.restrict (e.symm '' T)) = nu.restrict T := by
  have he : AEMeasurable (e : X → Y) (mu.restrict e.source) :=
    e.continuousOn.aemeasurable e.open_source.measurableSet
  have hset : e ⁻¹' T ∩ e.source = e.symm '' T := by
    ext x
    constructor
    · rintro ⟨hx,hxs⟩
      exact ⟨e x,hx,e.left_inv hxs⟩
    · rintro ⟨y,hy,rfl⟩
      refine ⟨?_,e.map_target (hsub hy)⟩
      change e (e.symm y) ∈ T
      rwa [e.right_inv (hsub hy)]
  have h := congrArg (fun m : Measure Y => m.restrict T) hmap
  rw [Measure.restrict_map_of_aemeasurable he hT,
    Measure.restrict_restrict' e.open_source.measurableSet,hset,
    Measure.restrict_restrict_of_subset hsub] at h
  exact h

open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.ContractRevision20261125.P003
open BoundaryI01Atlas
local notation "E3" => BoundaryI01Atlas.E3

theorem regularProjectionPartial_target (K : Representative) (p : Complement K) :
    (regularProjectionPartial K p).target = Subtype.val '' (regularChart K p).source := by
  change (regularProjectionPartial K p).toOpenPartialHomeomorph.target = _
  rw [← (regularProjectionPartial K p).toOpenPartialHomeomorph.image_source_eq_target]
  change regularProjection K p '' (regularProjectionPartial K p).source = _
  rw [regularProjectionPartial_source]
  change (Subtype.val ∘ (regularChart K p).symm) '' (regularChart K p).target = _
  rw [Set.image_comp]
  have hi : (regularChart K p).symm '' (regularChart K p).target = (regularChart K p).source :=
    (regularChart K p).symm.image_source_eq_target
  rw [hi]

theorem regularProjection_physicalMeasure (K : Representative) (nu : ℝ) (z₀ : Circle)
    (p : Complement K) :
    Measure.map (regularProjectionPartial K p)
      ((volume.withDensity (fun x => ENNReal.ofReal (regularDensity K nu p x))).restrict
        (regularProjectionPartial K p).source) =
      (physicalBoundaryMeasure K nu).restrict (regularProjectionPartial K p).target := by
  have he : MeasurableEmbedding (Subtype.val : Complement K → S3) :=
    MeasurableEmbedding.subtype_coe (complementOpen K).isOpen.measurableSet
  let eta := (volume.withDensity (fun x => ENNReal.ofReal (regularDensity K nu p x))).restrict
    (regularChart K p).target
  have hc : AEMeasurable ((regularChart K p).symm : E3 → Complement K) eta :=
    (regularChart K p).continuousOn_symm.aemeasurable (regularChart K p).open_target.measurableSet
  rw [regularProjectionPartial_source]
  change Measure.map (Subtype.val ∘ (regularChart K p).symm) eta = _
  rw [← AEMeasurable.map_map_of_aemeasurable he.measurable.aemeasurable hc]
  rw [regularProjection_originalMeasure K nu z₀]
  unfold physicalBoundaryMeasure
  rw [regularProjectionPartial_target, he.restrict_map, Set.preimage_image_eq _ he.injective]

#print axioms regularProjection_physicalMeasure
end P038.BoundaryDensity
