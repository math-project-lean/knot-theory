import KnotHolonomy.ProofExecution20261113.OriginalSmoothCirclePhaseGivesTheActualOrbifoldTransition
import KnotHolonomy.Dots.Development.SingularAnalysis.CompatibleCoverPhase

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 159000
set_option synthInstance.maxHeartbeats 5000000
set_option synthInstance.maxSize 8100
set_option maxHeartbeats 42000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Set Function Filter Bundle Manifold
open scoped _root_.Topology Bundle Manifold ContDiff Matrix Matrix.Norms.Elementwise
open KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.ASDSectors
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.Dots.Development.SingularAnalysis
open ASDAdjoint AdjointUnitaryConjugation
open OriginalCirclePhaseTransportsTheActualAdjointFrames
open OriginalSmoothCirclePhaseGivesTheActualOrbifoldTransition

namespace KnotHolonomy.ProofExecution20261113.OriginalSmoothPhaseRatiosGiveBothActualOrbifoldTransitions

universe u

variable {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}

/-- Reverse the same local change. Its linear part is evaluated at the inverse
image, so both smoothness statements live on the original target. -/
private theorem reverseTransition
    (E : FramedSU2Bundle.{u} d G) {ν : ℕ} {omega : ℝ}
    (C C' : OrbifoldChart E ν omega) (P : OrbifoldTransition E C C')
    (hBack : ∀ (z : OffAxisSource (G := G) ν C.chart)
      (w : OffAxisSource (G := G) ν C'.chart),
      z.val ∈ P.change.source → w.val = P.change z.val →
      ∀ (hb : coverPoint ν C'.chart w = coverPoint ν C.chart z)
        (T : ASDAdjoint.Fiber E (coverPoint ν C'.chart w)),
        (P.linear z.val).symm (C'.fiberIsometry w T) =
          C.fiberIsometry z (hb ▸ T)) :
    ∃ Q : OrbifoldTransition E C' C,
      Q.change = P.change.symm ∧
      Q.linear = fun t => (P.linear (P.change.symm t)).symm := by
  have hMaps : MapsTo P.change.symm P.change.target P.change.source :=
    fun _ hy => P.change.map_target hy
  have hBase (y : Model 4) (hy : y ∈ P.change.target) :
      ASDGeometry.uniformizingMap G ν C.chart (P.change.symm y) =
        ASDGeometry.uniformizingMap G ν C'.chart y := by
    have hb := P.base_agreement _ (P.change.map_target hy)
    rw [P.change.right_inv hy] at hb
    exact hb.symm
  have hActual (w : OffAxisSource (G := G) ν C'.chart)
      (z : OffAxisSource (G := G) ν C.chart)
      (hw : w.val ∈ P.change.target) (hz : z.val = P.change.symm w.val)
      (hb : coverPoint ν C.chart z = coverPoint ν C'.chart w)
      (T : ASDAdjoint.Fiber E (coverPoint ν C'.chart w)) :
      (P.linear (P.change.symm w.val)).symm (C'.fiberIsometry w T) =
        C.fiberIsometry z (hb.symm ▸ T) := by
    have hs : z.val ∈ P.change.source := by
      rw [hz]
      exact P.change.map_target hw
    have he : w.val = P.change z.val := by
      rw [hz, P.change.right_inv hw]
    rw [← hz]
    exact hBack z w hs he hb.symm T
  let Q : OrbifoldTransition E C' C := {
    change := P.change.symm
    source_subset := P.target_subset
    target_subset := P.source_subset
    smooth := P.smooth_inverse
    smooth_inverse := P.smooth
    base_agreement := hBase
    linear := fun y => (P.linear (P.change.symm y)).symm
    linear_smooth := P.linear_inverse_smooth.comp P.smooth_inverse hMaps
    linear_inverse_smooth := P.linear_smooth.comp P.smooth_inverse hMaps
    actual_transition := hActual
  }
  exact ⟨Q, rfl, rfl⟩

/-- A single base equality controls both off-axis restrictions, including
points for which the change is only specified in target coordinates. -/
private theorem offAxisCorrespondence
    (E : FramedSU2Bundle.{u} d G) {ν : ℕ} {omega : ℝ}
    (C C' : OrbifoldChart E ν omega) (P : OrbifoldTransition E C C') :
    (∀ z ∈ P.change.source,
      P.change z ∈ OffAxisSource (G := G) ν C'.chart ↔
        z ∈ OffAxisSource (G := G) ν C.chart) ∧
    (∀ w ∈ P.change.target,
      P.change.symm w ∈ OffAxisSource (G := G) ν C.chart ↔
        w ∈ OffAxisSource (G := G) ν C'.chart) := by
  have hf (z : Model 4) (hz : z ∈ P.change.source) :
      P.change z ∈ OffAxisSource (G := G) ν C'.chart ↔
        z ∈ OffAxisSource (G := G) ν C.chart := by
    have ht := P.target_subset (P.change.map_source hz)
    have hs := P.source_subset hz
    have hb := P.base_agreement z hz
    constructor
    · intro h
      refine ⟨hs, ?_⟩
      rw [← hb]
      exact h.2
    · intro h
      refine ⟨ht, ?_⟩
      rw [hb]
      exact h.2
  refine ⟨hf, ?_⟩
  intro w hw
  have h := hf _ (P.change.map_target hw)
  rw [P.change.right_inv hw] at h
  exact h.symm

/-- Recover the two physical frame equations from the comparison evaluated
on model vectors. The equality between base points remains arbitrary. -/
private theorem readFrames
    (E : FramedSU2Bundle.{u} d G) (p q : ASDGeometry.Complement G)
    (hb : q = p)
    (F : E.Fiber p ≃ₗᵢ[ℂ] SU2Model) (H : E.Fiber q ≃ₗᵢ[ℂ] SU2Model)
    (A : SU2Model ≃ₗᵢ[ℂ] SU2Model)
    (hf : ∀ v : SU2Model, H (hb.symm ▸ F.symm v) = A v) :
    (∀ v : E.Fiber p, H (hb.symm ▸ v) = A (F v)) ∧
    (∀ v : E.Fiber q, F (hb ▸ v) = A.symm (H v)) ∧
    (∀ v : SU2Model, H.symm v = (hb.symm ▸ F.symm (A.symm v))) ∧
    (∀ v : SU2Model, F.symm v = (hb ▸ H.symm (A v))) := by
  subst p
  have h (v : E.Fiber q) : H v = A (F v) := by
    have e := hf (F v)
    change H (F.symm (F v)) = A (F v) at e
    rw [LinearIsometryEquiv.symm_apply_apply] at e
    exact e
  refine ⟨h, ?_, ?_, ?_⟩
  · intro v
    change F v = A.symm (H v)
    rw [h v, LinearIsometryEquiv.symm_apply_apply]
  · intro v
    change H.symm v = F.symm (A.symm v)
    apply H.injective
    rw [LinearIsometryEquiv.apply_symm_apply, h,
      LinearIsometryEquiv.apply_symm_apply, LinearIsometryEquiv.apply_symm_apply]
  · intro v
    change F.symm v = H.symm (A v)
    apply H.injective
    rw [LinearIsometryEquiv.apply_symm_apply]
    exact hf v

theorem smoothPhaseRatiosGiveBothActualOrbifoldTransitions :
∀ {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
    (E : FramedSU2Bundle.{u} d G) (q₀ : ASDGeometry.Complement G)
    (F₀ : E.Fiber q₀ ≃ₗᵢ[ℂ] SU2Model) (ell : ℕ)
    (U : Circle → SU2Model ≃ₗᵢ[ℂ] SU2Model),
    (∀ (c : Circle) (v : SU2Model),
      U c v 0 = (((c ^ ell)⁻¹ : Circle) : ℂ) * v 0 ∧
      U c v 1 = ((c ^ ell : Circle) : ℂ) * v 1) →
    (∀ (c : Circle) (v : SU2Model),
      (U c).symm v 0 = ((c ^ ell : Circle) : ℂ) * v 0 ∧
      (U c).symm v 1 = (((c ^ ell)⁻¹ : Circle) : ℂ) * v 1) →
    ∀ (ν : ℕ) (omega : ℝ) (C C' : OrbifoldChart E ν omega)
      (D : OpenPartialHomeomorph (Model 4) (Model 4)) (h : Model 4 → Circle),
    let θ := fun z : Model 4 => CompatibleCover.normalPhase (ASDGeometry.normalProjection z)
    D.source ⊆ ASDGeometry.uniformizingSource G ν C.chart →
    D.target ⊆ ASDGeometry.uniformizingSource G ν C'.chart →
    ContDiffOn ℝ ∞ D D.source →
    ContDiffOn ℝ ∞ D.symm D.target →
    (∀ z ∈ D.source,
      ASDGeometry.uniformizingMap G ν C'.chart (D z) =
        ASDGeometry.uniformizingMap G ν C.chart z) →
    ContDiffOn ℝ ∞ (fun z => (h z : ℂ)) D.source →
    (∀ (z : OffAxisSource (G := G) ν C.chart)
      (w : OffAxisSource (G := G) ν C'.chart),
      z.val ∈ D.source → w.val = D z.val → θ w.val / θ z.val = h z.val) →
    (∀ (z : OffAxisSource (G := G) ν C.chart)
      (w : OffAxisSource (G := G) ν C'.chart)
      (hb : coverPoint ν C'.chart w = coverPoint ν C.chart z)
      (v : SU2Model),
      C'.unitaryFrame w (hb.symm ▸ (C.unitaryFrame z).symm v) =
        U (θ w.val / θ z.val) v) →
    let L := fun c : Circle => (adjointConjugation E q₀ F₀).symm.trans
      (adjointConjugation E q₀ (F₀.trans (U c)))
    ∃ (P : OrbifoldTransition E C C') (Q : OrbifoldTransition E C' C),
      P.change = D ∧ Q.change = D.symm ∧
      P.linear = (fun z => L (h z)) ∧
      Q.linear = (fun w => (L (h (D.symm w))).symm) ∧
      (∀ z ∈ D.source, Q.change (P.change z) = z ∧
        Q.linear (P.change z) = (P.linear z).symm) ∧
      (∀ w ∈ D.target, P.change (Q.change w) = w ∧
        P.linear (Q.change w) = (Q.linear w).symm) ∧
      ContDiffOn ℝ ∞ (fun w => (h (D.symm w) : ℂ)) D.target ∧
      ContDiffOn ℝ ∞
        (fun z => (P.linear z).toContinuousLinearEquiv.toContinuousLinearMap) D.source ∧
      ContDiffOn ℝ ∞
        (fun z => (P.linear z).symm.toContinuousLinearEquiv.toContinuousLinearMap) D.source ∧
      ContDiffOn ℝ ∞
        (fun w => (Q.linear w).toContinuousLinearEquiv.toContinuousLinearMap) D.target ∧
      ContDiffOn ℝ ∞
        (fun w => (Q.linear w).symm.toContinuousLinearEquiv.toContinuousLinearMap) D.target ∧
      (∀ z ∈ D.source,
        D z ∈ OffAxisSource (G := G) ν C'.chart ↔
          z ∈ OffAxisSource (G := G) ν C.chart) ∧
      (∀ w ∈ D.target,
        D.symm w ∈ OffAxisSource (G := G) ν C.chart ↔
          w ∈ OffAxisSource (G := G) ν C'.chart) ∧
      (∀ (z : Model 4) (T : AdjointModel) (v : SU2Model),
        AdjointFiber.toEnd _ (P.linear z T) v =
          U (h z) (AdjointFiber.toEnd _ T ((U (h z)).symm v))) ∧
      (∀ (w : Model 4) (T : AdjointModel) (v : SU2Model),
        AdjointFiber.toEnd _ (Q.linear w T) v =
          (U (h (D.symm w))).symm (AdjointFiber.toEnd _ T (U (h (D.symm w)) v))) ∧
      ∀ (z : OffAxisSource (G := G) ν C.chart)
        (w : OffAxisSource (G := G) ν C'.chart),
        z.val ∈ D.source → w.val = D z.val →
        coverPoint ν C'.chart w = coverPoint ν C.chart z ∧
        θ w.val / θ z.val = h z.val ∧
        θ z.val / θ w.val = (h (D.symm w.val))⁻¹ ∧
        ∀ hb : coverPoint ν C'.chart w = coverPoint ν C.chart z,
          (∀ v : E.Fiber (coverPoint ν C.chart z),
            C'.unitaryFrame w (hb.symm ▸ v) = U (h z.val) (C.unitaryFrame z v)) ∧
          (∀ v : E.Fiber (coverPoint ν C'.chart w),
            C.unitaryFrame z (hb ▸ v) = (U (h z.val)).symm (C'.unitaryFrame w v)) ∧
          (∀ v : SU2Model,
            (C'.unitaryFrame w).symm v =
              (hb.symm ▸ (C.unitaryFrame z).symm ((U (h z.val)).symm v))) ∧
          (∀ v : SU2Model,
            (C.unitaryFrame z).symm v =
              (hb ▸ (C'.unitaryFrame w).symm (U (h z.val) v))) ∧
          (∀ T : ASDAdjoint.Fiber E (coverPoint ν C.chart z),
            P.linear z.val (C.fiberIsometry z T) = C'.fiberIsometry w (hb.symm ▸ T)) ∧
          (∀ T : ASDAdjoint.Fiber E (coverPoint ν C'.chart w),
            Q.linear w.val (C'.fiberIsometry w T) = C.fiberIsometry z (hb ▸ T)) ∧
          (∀ T : AdjointModel, P.linear z.val T =
            C'.fiberIsometry w (hb.symm ▸ (C.fiberIsometry z).symm T)) ∧
          (∀ T : AdjointModel, Q.linear w.val T =
            C.fiberIsometry z (hb ▸ (C'.fiberIsometry w).symm T)) := by
  intro K d G E q₀ F₀ ell U hU hV ν omega C C' D h θ hs ht hd hi hb hh hr hf L
  have hRead (z : OffAxisSource (G := G) ν C.chart)
      (w : OffAxisSource (G := G) ν C'.chart)
      (hz : z.val ∈ D.source) (hw : w.val = D z.val)
      (e : coverPoint ν C'.chart w = coverPoint ν C.chart z)
      (v : SU2Model) :
      C'.unitaryFrame w (e.symm ▸ (C.unitaryFrame z).symm v) = U (h z.val) v := by
    rw [← hr z w hz hw]
    exact hf z w e v
  have hFrames (z : OffAxisSource (G := G) ν C.chart)
      (w : OffAxisSource (G := G) ν C'.chart)
      (hz : z.val ∈ D.source) (hw : w.val = D z.val)
      (e : coverPoint ν C'.chart w = coverPoint ν C.chart z) :=
    readFrames E _ _ e (C.unitaryFrame z) (C'.unitaryFrame w) (U (h z.val))
      (hRead z w hz hw e)
  obtain ⟨_, _, _, _, _, hMake⟩ :=
    smoothCirclePhaseGivesTheActualOrbifoldTransition E q₀ F₀ ell U hU hV D.source h hh
  obtain ⟨P, hP, hPL, hBack⟩ :=
    hMake ν omega C C' D (fun _ hmem => hmem) hs ht hd hi hb
      (fun z w hz hw e => (hFrames z w hz hw e).1)
  obtain ⟨Q, hQ, hQL⟩ := reverseTransition E C C' P (by
    rw [hP]
    exact hBack)
  have hQD : Q.change = D.symm := by rw [hQ, hP]
  have hQLD : Q.linear = (fun w => (L (h (D.symm w))).symm) := by
    rw [hQL, hP, hPL]
  have hBoth := offAxisCorrespondence E C C' P
  rw [hP] at hBoth
  have hPS := P.linear_smooth
  have hPI := P.linear_inverse_smooth
  have hQS := Q.linear_smooth
  have hQI := Q.linear_inverse_smooth
  rw [hP] at hPS hPI
  rw [hQD] at hQS hQI
  obtain ⟨hAction, hInvAction, _⟩ :=
    circlePhaseTransportsTheActualAdjointFrames E q₀ F₀ ell U hU hV
  have hRound (z : Model 4) (hz : z ∈ D.source) :
      Q.change (P.change z) = z ∧ Q.linear (P.change z) = (P.linear z).symm := by
    rw [hQD, hQL, hP]
    exact ⟨D.left_inv hz, congrArg (fun t => (P.linear t).symm) (D.left_inv hz)⟩
  refine ⟨P, Q, hP, hQD, hPL, hQLD, hRound, ?_,
    hh.comp hi (fun _ hy => D.map_target hy),
    hPS, hPI, hQS, hQI, hBoth.1, hBoth.2, ?_, ?_, ?_⟩
  · intro w hw
    rw [hP, hQD, D.right_inv hw, hPL, hQLD]
    exact ⟨rfl, rfl⟩
  · intro z T v
    rw [hPL]
    exact hAction (h z) T v
  · intro w T v
    rw [hQLD]
    exact hInvAction (h (D.symm w)) T v
  · intro z w hz hw
    have hBase : coverPoint ν C'.chart w = coverPoint ν C.chart z := by
      apply Subtype.ext
      change ASDGeometry.uniformizingMap G ν C'.chart w.val =
        ASDGeometry.uniformizingMap G ν C.chart z.val
      rw [hw]
      exact hb z.val hz
    have hRatio := hr z w hz hw
    have hRev : D.symm w.val = z.val := by rw [hw, D.left_inv hz]
    have hRatioRev : θ z.val / θ w.val = (h (D.symm w.val))⁻¹ := by
      rw [hRev, ← hRatio, inv_div]
    refine ⟨hBase, hRatio, hRatioRev, ?_⟩
    intro e
    obtain ⟨hF, hH, hHinv, hFinv⟩ := hFrames z w hz hw e
    have hzP : z.val ∈ P.change.source := by rw [hP]; exact hz
    have hwP : w.val = P.change z.val := by rw [hP]; exact hw
    have hForward := P.actual_transition z w hzP hwP e
    have hInverse (T : ASDAdjoint.Fiber E (coverPoint ν C'.chart w)) :
        Q.linear w.val (C'.fiberIsometry w T) = C.fiberIsometry z (e ▸ T) := by
      have hEq := (hRound z.val hz).2
      rw [← hwP] at hEq
      rw [hEq]
      exact hBack z w hz hw e T
    refine ⟨hF, hH, hHinv, hFinv, hForward, hInverse, ?_, ?_⟩
    · intro T
      have he := hForward ((C.fiberIsometry z).symm T)
      rw [LinearIsometryEquiv.apply_symm_apply] at he
      exact he
    · intro T
      have he := hInverse ((C'.fiberIsometry w).symm T)
      rw [LinearIsometryEquiv.apply_symm_apply] at he
      exact he

end KnotHolonomy.ProofExecution20261113.OriginalSmoothPhaseRatiosGiveBothActualOrbifoldTransitions
