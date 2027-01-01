import CT01ActualOrientationSection
noncomputable section
set_option autoImplicit false
open Set Function CategoryTheory DifferentialGeometry.Topology Metric
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.CT01ActualOrientationChartSeed
open KnotHolonomy.FullContracts20261013 FloerObjects Completion
open KnotHolonomy.ContractRevision20261109 KnotHolonomy.ContractRevision20261110
open SourceEndpointContracts SourceActualTwoCapGluing001 SourceOpenCollarGluing GP031045V2 GP031050
attribute [local instance] quotientTopology

open CT01ActualChartBallSupport CT01ActualOrientationSection
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (G : Geometry d.disk)
local notation "Y" => OriginalSigma x d G
local notation "E" => EuclideanSpace ℝ (Fin 2)

private theorem shift_avoids (p c : E) : MapsTo (Homeomorph.addRight (c-p) : E ≃ₜ E)
    ({p}ᶜ) ({c}ᶜ) := by
  intro z hz he
  change z + (c-p) = c at he
  apply hz
  change z = p
  calc
    z = (z+(c-p))-(c-p) := by abel
    _ = c-(c-p) := congrArg (fun k => k-(c-p)) he
    _ = p := by abel

private theorem unshift_avoids (p c : E) : MapsTo (Homeomorph.addRight (c-p) : E ≃ₜ E).symm
    ({c}ᶜ) ({p}ᶜ) := by
  intro z hz he
  apply hz
  change (Homeomorph.addRight (c-p) : E ≃ₜ E).symm z = p at he
  have h := congrArg (Homeomorph.addRight (c-p) : E ≃ₜ E) he
  rw [(Homeomorph.addRight (c-p) : E ≃ₜ E).apply_symm_apply] at h
  exact h.trans (by change p + (c-p) = c; abel)

def chartShift (p c : E) :=
  integralRelativeHomologyMap 2 ((Homeomorph.addRight (c-p) : E ≃ₜ E) : C(E,E))
    (shift_avoids p c)

theorem chartShift_injective (p c : E) : Injective (chartShift p c) := by
  exact (integralRelativeHomologyHomeomorphIso 2 (Homeomorph.addRight (c-p) : E ≃ₜ E)
    _ _ (shift_avoids p c) (unshift_avoids p c)).toLinearEquiv.injective

/-- The same genuine chart-supported class gives the same translated class
at every point of the closed ball. No orientation or sign is inferred
from the arbitrary center class: the caller provides the chosen class. -/
theorem actual_chart_ball_has_uniform_translated_class
    (e : OpenPartialHomeomorph Y E) (c : E) (r : ℝ) (hr : 0 ≤ r)
    (inside : closedBall c r ⊆ e.target) (ζ : integralLocalHomology 2 c) :
    letI := GP031054.originalSigmaHausdorff x d G
    let K := e.symm '' closedBall c r
    ∃ a : integralRelativeHomology 2 Kᶜ, ∀ (p : Y) (hp : p ∈ K)
      (he : p ∈ e.source),
      chartShift (e p) c ((integralLocalHomologyOpenPartialHomeomorphIso 2 e p he).hom.hom
        (supportRestrict 2 (singleton_subset_iff.mpr hp) a)) = ζ := by
  let := GP031054.originalSigmaHausdorff x d G
  let K := e.symm '' closedBall c r
  let L := closedBall c r
  have hc : IsCompact L := isCompact_closedBall c r
  let A := integralRelativeHomologyOpenPartialHomeomorphIso 2 e L hc inside
  obtain ⟨b,read,_⟩ := existsUnique_closedBall_class_with_normalized_local_maps 2 c r hr ζ
  let a := A.toLinearEquiv.symm b
  refine ⟨a,?_⟩
  intro p hp he
  have hp' : e p ∈ L := by
    rcases hp with ⟨q,hq,rfl⟩
    exact (e.right_inv (inside hq)).symm ▸ hq
  have h := DFunLike.congr_fun
    (integralRelativeHomologyOpenPartialHomeomorphIso_local_restriction 2 e L hc inside p hp) a
  change (integralLocalHomologyOpenPartialHomeomorphIso 2 e p he).hom.hom
      (supportRestrict 2 (singleton_subset_iff.mpr hp) a) =
    supportRestrict 2 (singleton_subset_iff.mpr hp') (A.toLinearEquiv a) at h
  rw [h, show A.toLinearEquiv a = b from A.toLinearEquiv.apply_symm_apply b]
  exact read (e p) hp'

/-- If an actual pointwise family is in the same translated-center
coordinate on each such chart, the proved common support theorem supplies the
precise local-section hypothesis consumed by r383. -/
theorem uniform_chart_markings_give_original_locally_supported_section
    (s : ∀ p : Y, integralLocalHomology 2 p)
    (localMark : letI := GP031054.originalSigmaHausdorff x d G
      ∀ p : Y, ∃ (e : OpenPartialHomeomorph Y E) (c : E) (r : ℝ), 0 < r ∧
      closedBall c r ⊆ e.target ∧ ∃ (W : Set Y), IsOpen W ∧ p ∈ W ∧
      W ⊆ e.symm '' closedBall c r ∧ ∃ ζ : integralLocalHomology 2 c,
      ∀ (q : Y) (_ : q ∈ W) (he : q ∈ e.source),
        chartShift (e q) c ((integralLocalHomologyOpenPartialHomeomorphIso 2 e q he).hom.hom (s q)) = ζ) :
    ActualOrientationSectionLocallySupported x d G s := by
  let := GP031054.originalSigmaHausdorff x d G
  intro p
  obtain ⟨e,c,r,hr,inside,W,op,pW,incl,ζ,hmark⟩ := localMark p
  obtain ⟨a,ha⟩ := actual_chart_ball_has_uniform_translated_class x d G e c r hr.le inside ζ
  refine ⟨e,c,r,inside,W,op,pW,incl,a,?_⟩
  intro q hq
  have qs : q ∈ e.source := by
    rcases incl hq with ⟨y,hy,rfl⟩
    exact e.map_target (inside hy)
  apply (integralLocalHomologyOpenPartialHomeomorphIso 2 e q qs).toLinearEquiv.injective
  apply chartShift_injective (e q) c
  exact (ha q (incl hq) qs).trans (hmark q hq qs).symm

#print axioms actual_chart_ball_has_uniform_translated_class
#print axioms uniform_chart_markings_give_original_locally_supported_section
end KnotHolonomy.ContractRevision20261117.SourceForward0306.CT01ActualOrientationChartSeed
