import KnotHolonomy.ContractRevision20261110.SourceActualIncomingCoverMultiplicity001
import KnotHolonomy.ContractRevision20261110.SourceActualIncomingCoverDerivative001
import Mathlib.Topology.Covering.Basic

/-!
The SAME incoming punctured ball is genuinely covered by the literal C_n.
Norm preservation proves properness on the entire fixed E4 model. The
actual derivative supplies the ordinary local inverse; the previously
constructed normal-fibre equivalence supplies the exact n sheets.
No finite-cover assumption is added to the SOURCE contract.

DRAFT_UNCOMPILED: direct-parent qualification and exact-owner audit pending.
-/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000
open Set Function Filter Topology Metric
open scoped Topology

namespace KnotHolonomy.ContractRevision20261110.SourceActualIncomingFiniteCover001
open KnotHolonomy.Dots.SharedGeometry
open SourceActualIncomingUnknotCollar001 SourceActualIncomingBallNative001
open SourceActualTwoCapComplement SourceActualIncomingNativeCapGauge001
open SourceActualIncomingCoverMultiplicity001 SourceActualIncomingCoverDerivative001

theorem incomingNativeCover_isClosedMap (n : ℕ) : IsClosedMap (incomingNativeCover n) := by
  intro C hC
  apply closure_subset_iff_isClosed.mp
  intro y hy
  let K : Set E4 := Metric.closedBall 0 (‖y‖ + 1) ∩ C
  have hK : IsCompact K := (isCompact_closedBall _ _).inter_right hC
  have hImage : IsClosed (incomingNativeCover n '' K) :=
    (hK.image (incomingNativeCover_continuous n)).isClosed
  have hyK : y ∈ closure (incomingNativeCover n '' K) := by
    rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨z, hz, hzy⟩ := Metric.mem_closure_iff.mp hy (min ε 1) (lt_min hε zero_lt_one)
    obtain ⟨v, hv, rfl⟩ := hz
    refine ⟨incomingNativeCover n v, ⟨v, ⟨?_, hv⟩, rfl⟩,
      lt_of_lt_of_le hzy (min_le_left _ _)⟩
    change dist v 0 ≤ ‖y‖ + 1
    rw [dist_zero_right, ←incomingNativeCover_norm n v]
    have h1 : dist (incomingNativeCover n v) y < 1 := by
      rw [dist_comm]
      exact lt_of_lt_of_le hzy (min_le_right _ _)
    have h2 := dist_triangle (incomingNativeCover n v) y 0
    rw [dist_zero_right, dist_zero_right] at h2
    linarith
  rw [hImage.closure_eq] at hyK
  exact image_mono (inter_subset_right : K ⊆ C) hyK

theorem incomingNativeCover_isCoveringMapOn (n : ℕ) (hn : 0 < n) :
    IsCoveringMapOn (incomingNativeCover n) {v : E4 | incomingNormalCoordinate v ≠ 0} := by
  intro y hy
  apply (incomingNativeCover_isClosedMap n).isEvenlyCovered_of_openPartialHomeomorph
    (incomingNativeCover_finite_fiber n hn y hy)
  intro v hv
  have heq : incomingNativeCover n v = y := hv
  have hv0 : incomingNormalCoordinate v ≠ 0 := by
    intro h
    apply hy
    rw [←heq]
    exact (incomingNativeCover_axis_iff n v).mpr h
  obtain ⟨e, he, hvE, _, _, _⟩ := incomingNativeCover_exists_localInverse n hn v hv0
  exact ⟨e, hvE, funext he⟩

def incomingNativePuncturedBall : Set E4 :=
  {v | ‖v‖ < 1 ∧ incomingNormalCoordinate v ≠ 0}

def incomingNativeCapValueHomeomorph : incomingComplementOpen ≃ₜ incomingNativePuncturedBall where
  toFun p := ⟨p.val.val, ⟨by
    simpa only [dist_zero_right] using (show dist p.val.val 0 < 1 from p.val.property),
    actualIncomingCapNormal_ne_zero p⟩⟩
  invFun v := ⟨⟨v.val, by
    change dist v.val 0 < 1
    simpa only [dist_zero_right] using v.property.1⟩,
    fun h => v.property.2 ((incomingNormalCoordinate_zero_iff v.val).mpr h)⟩
  left_inv p := rfl
  right_inv v := rfl
  continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := by
    apply Continuous.subtype_mk
    apply Continuous.subtype_mk
    exact continuous_subtype_val

theorem incomingNativeCover_preimage_puncturedBall (n : ℕ) :
    incomingNativeCover n ⁻¹' incomingNativePuncturedBall = incomingNativePuncturedBall := by
  ext v
  change (‖incomingNativeCover n v‖ < 1 ∧ incomingNormalCoordinate (incomingNativeCover n v) ≠ 0) ↔
    (‖v‖ < 1 ∧ incomingNormalCoordinate v ≠ 0)
  simp only [incomingNativeCover_norm, ne_eq, incomingNativeCover_axis_iff]

def incomingNativeCapPreimageHomeomorph (n : ℕ) :
    incomingComplementOpen ≃ₜ (incomingNativeCover n ⁻¹' incomingNativePuncturedBall) :=
  incomingNativeCapValueHomeomorph.trans
    (Homeomorph.setCongr (incomingNativeCover_preimage_puncturedBall n).symm)

theorem actualIncomingNativeCapProjection_isCoveringMap (n : ℕ) (hn : 0 < n) :
    IsCoveringMap (actualIncomingNativeCapProjection n) := by
  have h := ((incomingNativeCover_isCoveringMapOn n hn).mono
    (show incomingNativePuncturedBall ⊆ {v : E4 | incomingNormalCoordinate v ≠ 0} from
      fun _ hv => hv.2)).isCoveringMap_restrictPreimage
  have h' := (h.comp_homeomorph (incomingNativeCapPreimageHomeomorph n)).homeomorph_comp
    incomingNativeCapValueHomeomorph.symm
  have hfun :
      (incomingNativeCapValueHomeomorph.symm ∘
        incomingNativePuncturedBall.restrictPreimage (incomingNativeCover n) ∘
          incomingNativeCapPreimageHomeomorph n) =
        (actualIncomingNativeCapProjection n : incomingComplementOpen → incomingComplementOpen) := by
    funext p
    apply Subtype.ext
    apply Subtype.ext
    rfl
  rwa [hfun] at h'

/-- The precise finite-sheet input of the preserved local-volume theorem. -/
theorem actualIncomingNativeCapProjection_evenlyCovered_n (n : ℕ) (hn : 0 < n)
    (q : incomingComplementOpen) :
    ∃ (I : Type) (_ : TopologicalSpace I) (_ : Finite I),
      IsEvenlyCovered (actualIncomingNativeCapProjection n) q I ∧ Nat.card I = n := by
  let I : Type := ↥(actualIncomingNativeCapProjection n ⁻¹' {q})
  letI : Fintype I := (actualIncomingNativeCapProjection_finite_fiber n hn q).fintype
  exact ⟨I, inferInstance, inferInstance,
    actualIncomingNativeCapProjection_isCoveringMap n hn q,
    actualIncomingNativeCapProjection_fiber_card n hn q⟩

#print axioms incomingNativeCover_isClosedMap
#print axioms incomingNativeCover_isCoveringMapOn
#print axioms actualIncomingNativeCapProjection_isCoveringMap
#print axioms actualIncomingNativeCapProjection_evenlyCovered_n
end KnotHolonomy.ContractRevision20261110.SourceActualIncomingFiniteCover001
