import CT01CurrentAmbientOverlapProjectionV4
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
open Set Function Topology
open scoped unitInterval
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.CT01CurrentAmbientOverlapAffineSDRV4
open KnotHolonomy.FullContracts20261013 FloerObjects Completion
open KnotHolonomy.ContractRevision20261109 KnotHolonomy.ContractRevision20261110
open SourceEndpointContracts SourceActualCapAttachment SourceActualIncomingAttachment001
open SourceActualTwoCapGluing001 SourceOpenCollarGluing
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031045V2
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism (UnitS3)
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.CT01CurrentActualAmbientOpenCover
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.CT01CurrentLiteralQuotientCompactSeam
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.CT01CurrentFixedClockSeamHomeomorph
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.CT01CurrentLiteralAmbientOverlapV2
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.CT01CurrentAmbientOverlapProjectionV4
attribute [local instance] quotientTopology
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (G : Geometry d.disk)
local notation "e" => actualTwoCapOverlap x d G
local notation "X" => ActualTwoCapAttachment x d G


local notation "T" => capAttachmentTimeOpen x d
local notation "U" => Subtype (fun p : X => p ∈ ambientCapsOpen x d G ∧ p ∈ ambientRetainedOpen x d G)
local notation "S" => (UnitS3 ⊕ UnitS3)
local notation "K" => (fun t : T => (range (ct01CompactBothCapsInsertion x d G t) ∩
  range (ct01CompactRetainedInsertion x d G t)))


private def ct01AmbientAffineClock (t : T) : C(unitInterval × T,T) := by
  let v := fun s : unitInterval × T =>
    (1-s.1.val) * s.2.val + s.1.val * t.val
  have vt (s : unitInterval × T) : v s ∈ (T : Set ℝ) := by
    have cv : Convex ℝ (T : Set ℝ) := convex_Ioo _ _
    exact cv s.2.property t.property (by linarith [s.1.property.2]) s.1.property.1 (by ring)
  have c₁ : Continuous (fun s : unitInterval × T => s.1.val) :=
    continuous_subtype_val.comp continuous_fst
  have c₂ : Continuous (fun s : unitInterval × T => s.2.val) :=
    continuous_subtype_val.comp continuous_snd
  have cv : Continuous v := ((continuous_const.sub c₁).mul c₂).add (c₁.mul continuous_const)
  exact ⟨fun s => ⟨v s,vt s⟩,cv.subtype_mk _⟩

private theorem ct01AmbientAffineClock_zero (t s : T) :
    ct01AmbientAffineClock x d t (0,s) = s := by
  apply Subtype.ext
  change (1 - (0 : ℝ)) * s.val + 0 * t.val = s.val
  simp

private theorem ct01AmbientAffineClock_one (t s : T) :
    ct01AmbientAffineClock x d t (1,s) = t := by
  apply Subtype.ext
  change (1 - (1 : ℝ)) * s.val + 1 * t.val = t.val
  simp

private theorem ct01AmbientAffineClock_fixes (t : T) (u : unitInterval) :
    ct01AmbientAffineClock x d t (u,t) = t := by
  apply Subtype.ext
  change (1-u.val)*t.val + u.val*t.val = t.val
  ring

local notation "B" => (UnitS3 × T)
local notation "P" => actualTwoCapParameters x d
private def ct01AmbientSphereClockPath (t : T) : C(unitInterval × B,B) :=
  (ContinuousMap.fst.comp ContinuousMap.snd).prodMk
    ((ct01AmbientAffineClock x d t).comp
      (ContinuousMap.fst.prodMk (ContinuousMap.snd.comp ContinuousMap.snd)))

private def ct01AmbientNativePath (t : T) : C(unitInterval × P,P) :=
  let h := ct01AmbientSphereClockPath x d t
  let f : C((unitInterval × B) ⊕ (unitInterval × B),P) :=
    ⟨Sum.map h h, continuous_sum_dom.mpr
      ⟨continuous_inl.comp h.continuous,continuous_inr.comp h.continuous⟩⟩
  let J : unitInterval × P ≃ₜ (unitInterval × B) ⊕ (unitInterval × B) :=
    Homeomorph.prodSumDistrib
  f.comp ⟨J,J.continuous⟩

private theorem ct01AmbientNativePath_zero (t : T) (p : P) :
    ct01AmbientNativePath x d t (0,p) = p := by
  cases p with
  | inl p =>
    exact congrArg Sum.inl (Prod.ext rfl (ct01AmbientAffineClock_zero x d t p.2))
  | inr p =>
    exact congrArg Sum.inr (Prod.ext rfl (ct01AmbientAffineClock_zero x d t p.2))

private theorem ct01AmbientNativePath_one (t : T) (p : P) :
    ct01AmbientNativePath x d t (1,p) =
      Sum.map (fun θ => (θ,t)) (fun θ => (θ,t)) (Sum.map Prod.fst Prod.fst p) := by
  cases p with
  | inl p =>
    exact congrArg Sum.inl (Prod.ext rfl (ct01AmbientAffineClock_one x d t p.2))
  | inr p =>
    exact congrArg Sum.inr (Prod.ext rfl (ct01AmbientAffineClock_one x d t p.2))

private theorem ct01AmbientNativePath_fix (t : T) (u : unitInterval) (s : S) :
    ct01AmbientNativePath x d t (u,Sum.map (fun θ => (θ,t)) (fun θ => (θ,t)) s) =
      Sum.map (fun θ => (θ,t)) (fun θ => (θ,t)) s := by
  cases s with
  | inl s => exact congrArg Sum.inl (Prod.ext rfl (ct01AmbientAffineClock_fixes x d t u))
  | inr s => exact congrArg Sum.inr (Prod.ext rfl (ct01AmbientAffineClock_fixes x d t u))

/-- Only the actual radial clock is changed in the literal open overlap. -/
def ct01CurrentAmbientOverlapAffinePath (t : T) : C(unitInterval × U,U) :=
  let E := ct01_current_actual_ambient_overlap_homeomorph x d G
  let j : C(unitInterval × U,unitInterval × P) :=
    ContinuousMap.fst.prodMk ((⟨E.symm,E.symm.continuous⟩ : C(U,P)).comp ContinuousMap.snd)
  (⟨E,E.continuous⟩ : C(P,U)).comp ((ct01AmbientNativePath x d t).comp j)

/-- The strong retraction equations for the same literal compact CP1227
seam. Its inclusion and projection are the exact existing maps. -/
theorem ct01_current_ambient_overlap_affine_sdr (t : T) :
    let H := ct01CurrentAmbientOverlapAffinePath x d G t
    let i := ct01CurrentAmbientCompactSeamIntoOverlap x d G t
    let r := ct01CurrentAmbientOverlapCompactProjection x d G t
    Function.LeftInverse r i ∧ (∀ p,H (0,p) = p) ∧
      (∀ p,H (1,p) = i (r p)) ∧ (∀ u p,H (u,i p) = i p) := by
  let E := ct01_current_actual_ambient_overlap_homeomorph x d G
  let S₀ := ct01_actual_compact_seam_homeomorph x d G t
  refine ⟨ct01_current_ambient_compact_projection_left_inverse x d G t,?_,?_,?_⟩
  · intro p
    change E (ct01AmbientNativePath x d t (0,E.symm p)) = p
    rw [ct01AmbientNativePath_zero,E.apply_symm_apply]
  · intro p
    let z : S := Sum.map Prod.fst Prod.fst (E.symm p)
    change E (ct01AmbientNativePath x d t (1,E.symm p)) =
      E (Sum.map (fun θ => (θ,t)) (fun θ => (θ,t)) (S₀.symm (S₀ z)))
    rw [ct01AmbientNativePath_one,S₀.symm_apply_apply]
  · intro u p
    let a := Sum.map (fun θ => (θ,t)) (fun θ => (θ,t)) (S₀.symm p)
    change E (ct01AmbientNativePath x d t (u,E.symm (E a))) = E a
    rw [E.symm_apply_apply]
    exact congrArg E (ct01AmbientNativePath_fix x d t u (S₀.symm p))

#print axioms ct01_current_ambient_overlap_affine_sdr
end KnotHolonomy.ContractRevision20261117.SourceForward0306.CT01CurrentAmbientOverlapAffineSDRV4
