import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD06CT08RetainedActualSourceRetraction
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
open Set Function Manifold
open scoped unitInterval
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GP03
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects Completion
open KnotHolonomy.ContractRevision20261109 KnotHolonomy.ContractRevision20261110
open KnotHolonomy.ContractRevision20261020.PositiveWeightSupply
open SourceEndpointContracts SourceActualCapAttachment SourceTruncatedCollarGluing SourceActualTwoCapGluing001
open Geometry.GP02

private def scaleCT08EndClock (u : unitInterval) (t : EndTime) : EndTime :=
  ⟨u.val * t.val,mul_nonneg u.property.1 t.property⟩

private theorem scaleCT08EndClock_continuous :
    Continuous (fun p : EndTime × unitInterval => scaleCT08EndClock p.2 p.1) :=
  ((continuous_subtype_val.comp continuous_snd).mul
    (continuous_subtype_val.comp continuous_fst)).subtype_mk _

private def ct08EndClockPaths {M : Type} [TopologicalSpace M] (A : Set M) :
    M ⊕ (A × EndTime) → C(unitInterval,Attach M A) :=
  Sum.elim (fun p => ContinuousMap.const _ (core A p))
    (fun q => ⟨fun u => endMap A (q.1,scaleCT08EndClock u q.2),
      (continuous_quot_mk.comp continuous_inr).comp
        (continuous_const.prodMk (scaleCT08EndClock_continuous.comp
          (continuous_const.prodMk continuous_id)))⟩)

private theorem ct08EndClockPaths_continuous
    {M : Type} [TopologicalSpace M] (A : Set M) : Continuous (ct08EndClockPaths A) := by
  apply Continuous.sumElim
  · apply ContinuousMap.continuous_of_continuous_uncurry
    exact (core_continuous A).comp continuous_fst
  · apply ContinuousMap.continuous_of_continuous_uncurry
    exact (continuous_quot_mk.comp continuous_inr).comp
      (continuous_fst.fst.prodMk (scaleCT08EndClock_continuous.comp
        (continuous_fst.snd.prodMk continuous_snd)))

private theorem ct08EndClockPaths_respects
    {M : Type} [TopologicalSpace M] (A : Set M) {a b : M ⊕ (A × EndTime)}
    (e : Relation.EqvGen (seam A) a b) : ct08EndClockPaths A a = ct08EndClockPaths A b := by
  induction e with
  | rel a b ab =>
    obtain ⟨p,rfl,rfl⟩ := ab
    ext u
    have z : scaleCT08EndClock u endTimeZero = endTimeZero := Subtype.ext (mul_zero _)
    change core A p.val = endMap A (p,scaleCT08EndClock u endTimeZero)
    rw [z,← core_eq_end_zero]
  | refl a => rfl
  | symm a b e he => exact he.symm
  | trans a b c e₁ e₂ he₁ he₂ => exact he₁.trans he₂

private def ct08AttachScale {M : Type} [TopologicalSpace M] (A : Set M) :
    C(Attach M A × unitInterval,Attach M A) :=
  (⟨Quotient.lift (ct08EndClockPaths A) (fun _ _ e => ct08EndClockPaths_respects A e),
    (ct08EndClockPaths_continuous A).quotient_lift
      (fun _ _ e => ct08EndClockPaths_respects A e)⟩ : C(Attach M A,C(unitInterval,Attach M A))).uncurry

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (G : Geometry d.disk)

private theorem ct08Scale_stays_retained (q : originalSurfacePortion x d G) (u : unitInterval) :
    ct08AttachScale (SourceBoundary d.disk) (q.val,u) ∈ originalSurfacePortion x d G := by
  obtain ⟨r,rr⟩ := Quotient.exists_rep q.val
  rcases r with p|p
  · have pr : q.val = surfaceCore d.disk p := rr.symm
    rw [pr]
    exact actual_CT08_whole_original_core_retained x d G p
  · have pr : q.val = surfaceEnd d.disk p := rr.symm
    have hi : p.2.val < (1 + capAttachmentWidth x d) + 1 := by
      have h := q.property
      change actualAttachedTime d.disk (surfaceMap d.disk q.val) <
        (1 + capAttachmentWidth x d) + 1 at h
      rw [pr] at h
      exact h
    rw [pr]
    change u.val * p.2.val < (1 + capAttachmentWidth x d) + 1
    exact (mul_le_of_le_one_left p.2.property u.property.2).trans_lt hi

/-- Strong deformation of the literal retained Completion region to the
same original compact punctured source, simultaneously on both original
end cylinders and fixed on the whole original core. The proof descends
the continuous family in the compact-open path space. -/
def actual_CT08_retained_scale_deformation :
    C(originalSurfacePortion x d G × unitInterval,originalSurfacePortion x d G) :=
  ⟨fun p => ⟨ct08AttachScale (SourceBoundary d.disk) (p.1.val,p.2),
      ct08Scale_stays_retained x d G p.1 p.2⟩,
    ((ct08AttachScale (SourceBoundary d.disk)).continuous.comp
      ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)).subtype_mk _⟩

theorem actual_CT08_retained_scale_one (p : originalSurfacePortion x d G) :
    actual_CT08_retained_scale_deformation x d G (p,1) = p := by
  apply Subtype.ext
  obtain ⟨r,rr⟩ := Quotient.exists_rep p.val
  rcases r with a|a
  · change ct08AttachScale (SourceBoundary d.disk) (p.val,1) = p.val
    rw [show p.val = surfaceCore d.disk a from rr.symm]
    rfl
  · change ct08AttachScale (SourceBoundary d.disk) (p.val,1) = p.val
    rw [show p.val = surfaceEnd d.disk a from rr.symm]
    change surfaceEnd d.disk (a.1,scaleCT08EndClock 1 a.2) = surfaceEnd d.disk a
    have h : scaleCT08EndClock 1 a.2 = a.2 := Subtype.ext (one_mul _)
    rw [h]

theorem actual_CT08_retained_scale_zero (p : originalSurfacePortion x d G) :
    (actual_CT08_retained_scale_deformation x d G (p,0)).val =
      surfaceCore d.disk (actual_CT08_retained_source_retraction x d G p) := by
  change ct08AttachScale (SourceBoundary d.disk) (p.val,0) =
    surfaceCore d.disk (ct08CollapseCompletion x d p.val)
  obtain ⟨r,rr⟩ := Quotient.exists_rep p.val
  rcases r with a|a
  · rw [show p.val = surfaceCore d.disk a from rr.symm]
    rfl
  · rw [show p.val = surfaceEnd d.disk a from rr.symm]
    change surfaceEnd d.disk (a.1,scaleCT08EndClock 0 a.2) = surfaceCore d.disk a.1.val
    have h : scaleCT08EndClock 0 a.2 = endTimeZero := Subtype.ext (zero_mul _)
    rw [h]
    exact (core_eq_end_zero (SourceBoundary d.disk) a.1).symm

#print axioms actual_CT08_retained_scale_deformation
#print axioms actual_CT08_retained_scale_one
#print axioms actual_CT08_retained_scale_zero
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GP03
