import P026FibreExtension

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function
open scoped Topology ContDiff

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P026DenseFrameGroupoid
universe u v
variable {X : Type u} {V : Type v} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Three actual frame readbacks at one physical point force the precise
composition order of the fibre maps. -/
theorem compose_from_frames (Fi Fj Fk EA EB EC : V ≃ₗᵢ[ℝ] V)
    (hA : ∀ v, EA (Fi v) = Fj v)
    (hB : ∀ v, EB (Fj v) = Fk v)
    (hC : ∀ v, EC (Fi v) = Fk v) : EC = EA.trans EB := by
  apply LinearIsometryEquiv.ext
  intro a
  have h := (hC (Fi.symm a)).trans ((hB (Fi.symm a)).symm)
  rw [LinearIsometryEquiv.apply_symm_apply, ← hA, LinearIsometryEquiv.apply_symm_apply] at h
  exact h

/-- No frame smoothness is assumed here. The constructed transition maps are
continuous, so their exact physical factorization determines every axis value. -/
theorem compose_on_closure (U R : Set X)
    (hclosure : U ⊆ closure (U ∩ R))
    (Fi Fj Fk EA EB EC : X → V ≃ₗᵢ[ℝ] V)
    (hEA : ContDiffOn ℝ ∞ (fun z => (EA z).toContinuousLinearEquiv.toContinuousLinearMap) U)
    (hEB : ContDiffOn ℝ ∞ (fun z => (EB z).toContinuousLinearEquiv.toContinuousLinearMap) U)
    (hEC : ContDiffOn ℝ ∞ (fun z => (EC z).toContinuousLinearEquiv.toContinuousLinearMap) U)
    (hA : ∀ z ∈ U ∩ R, ∀ v, EA z (Fi z v) = Fj z v)
    (hB : ∀ z ∈ U ∩ R, ∀ v, EB z (Fj z v) = Fk z v)
    (hC : ∀ z ∈ U ∩ R, ∀ v, EC z (Fi z v) = Fk z v)
    (z : X) (hz : z ∈ U) : EC z = (EA z).trans (EB z) := by
  apply LinearIsometryEquiv.ext
  intro a
  have he : EqOn (fun y => EC y a) (fun y => EB y (EA y a)) (U ∩ R) := by
    intro y hy
    exact congrArg (fun E : V ≃ₗᵢ[ℝ] V => E a)
      (compose_from_frames (Fi y) (Fj y) (Fk y) (EA y) (EB y) (EC y)
        (hA y hy) (hB y hy) (hC y hy))
  have hl : ContinuousOn (fun y => EC y a) U :=
    (hEC.clm_apply contDiffOn_const).continuousOn
  have hr : ContinuousOn (fun y => EB y (EA y a)) U :=
    (hEB.clm_apply (hEA.clm_apply contDiffOn_const)).continuousOn
  exact he.of_subset_closure hl hr inter_subset_left hclosure hz

theorem identity_from_frame (F E : V ≃ₗᵢ[ℝ] V)
    (h : ∀ v, E (F v) = F v) : E = LinearIsometryEquiv.refl ℝ V := by
  apply LinearIsometryEquiv.ext
  intro a
  change E a = a
  simpa only [LinearIsometryEquiv.apply_symm_apply] using h (F.symm a)

theorem identity_on_closure (U R : Set X) (hclosure : U ⊆ closure (U ∩ R))
    (F E : X → V ≃ₗᵢ[ℝ] V)
    (hE : ContDiffOn ℝ ∞ (fun z => (E z).toContinuousLinearEquiv.toContinuousLinearMap) U)
    (h : ∀ z ∈ U ∩ R, ∀ v, E z (F z v) = F z v)
    (z : X) (hz : z ∈ U) : E z = LinearIsometryEquiv.refl ℝ V := by
  apply LinearIsometryEquiv.ext
  intro a
  have he : EqOn (fun y => E y a) (fun _ => a) (U ∩ R) := by
    intro y hy
    exact congrArg (fun E : V ≃ₗᵢ[ℝ] V => E a) (identity_from_frame (F y) (E y) (h y hy))
  exact he.of_subset_closure (hE.clm_apply contDiffOn_const).continuousOn continuousOn_const
    inter_subset_left hclosure hz

theorem inverse_from_frames (Fi Fj EA EB : V ≃ₗᵢ[ℝ] V)
    (hA : ∀ v, EA (Fi v) = Fj v) (hB : ∀ v, EB (Fj v) = Fi v) : EB = EA.symm := by
  have hc := compose_from_frames Fi Fj Fi EA EB (LinearIsometryEquiv.refl ℝ V) hA hB (fun _ => rfl)
  apply LinearIsometryEquiv.ext
  intro a
  have h := congrArg (fun E : V ≃ₗᵢ[ℝ] V => E (EA.symm a)) hc
  change EA.symm a = EB (EA (EA.symm a)) at h
  rw [LinearIsometryEquiv.apply_symm_apply] at h
  exact h.symm

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P026DenseFrameGroupoid
