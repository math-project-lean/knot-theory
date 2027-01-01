import KnotHolonomy.ContractRevision20261110.SourceActualIncomingUnknotCollar001
import KnotHolonomy.Geometry.CircleRadialDirectionDiffeomorph
noncomputable section
set_option autoImplicit false
open Set Function Manifold Metric
open scoped ContDiff Manifold InnerProductSpace
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GP01
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ContractRevision20261110.SourceActualIncomingUnknotCollar001

local instance : Fact (Module.finrank ℝ E4 = 3 + 1) := ⟨by simp [E4]⟩
abbrev EndModel := (𝓡 3).prod (modelWithCornersSelf ℝ ℝ)

theorem incomingOrdinary_radius_pos (y : incomingAnnulus) : 0 < ‖y.val‖ := by
  have hp : dist y.val (0 : E4) ∈ Ioo (1/2 : ℝ) 1 := y.property
  rw [dist_zero_right] at hp
  exact lt_trans (by norm_num) hp.1

/-- The exact inverse of the retained physical radial collar, not an inverse
of a branched normal projection. No divisor point is excluded. -/
theorem incomingOrdinary_inverse_values (b : ℝ) (hb : 0 < b) (y : incomingAnnulus) :
    let p := (incomingCollarHomeomorph b hb).symm y
    (p.1 : E4) = ‖y.val‖⁻¹ • y.val ∧ p.2.val = 2*b*(1 - ‖y.val‖) := by
  dsimp only
  let H := incomingCollarHomeomorph b hb
  let p := H.symm y
  let r := 1 - p.2.val / (2*b)
  have hr : 0 < r := lt_trans (by norm_num) (incomingRadiusClock b hb p.2).property.1
  have he : y.val = r • (p.1 : E4) := by
    have hv := incomingCollarHomeomorph_value b hb p
    have hh : H p = y := H.apply_symm_apply y
    change (H p).val = r • (p.1 : E4) at hv
    rwa [hh] at hv
  have hunit : ‖(p.1 : E4)‖ = 1 := by
    have h : (p.1 : E4) ∈ sphere (0 : E4) 1 := p.1.property
    simpa only [mem_sphere, dist_zero_right] using h
  have hnorm : ‖y.val‖ = r := by rw [he,norm_smul,Real.norm_eq_abs,abs_of_pos hr,hunit,mul_one]
  constructor
  · rw [hnorm,he,smul_smul,inv_mul_cancel₀ hr.ne',one_smul]
  · rw [hnorm]
    dsimp [r]
    field_simp [hb.ne']
    <;> ring

theorem incomingOrdinary_forward_smooth (b : ℝ) (hb : 0 < b) :
    ContMDiff EndModel 𝓘(ℝ,E4) ∞ (incomingCollarHomeomorph b hb) := by
  apply (ContMDiff.subtypeVal_comp_iff incomingAnnulus _).mp
  have ht : ContMDiff EndModel 𝓘(ℝ,ℝ) ∞ (fun p : UnitS3 × incomingTimeOpen b => p.2.val) :=
    contMDiff_subtype_val.comp contMDiff_snd
  have hscalar : ContMDiff EndModel 𝓘(ℝ,ℝ) ∞
      (fun p : UnitS3 × incomingTimeOpen b => 1 - p.2.val/(2*b)) :=
    contMDiff_const.sub (ht.div_const _)
  have hvec : ContMDiff EndModel 𝓘(ℝ,E4) ∞ (fun p : UnitS3 × incomingTimeOpen b => p.1.val) :=
    contMDiff_coe_sphere.comp contMDiff_fst
  convert hscalar.smul hvec using 1
  funext p
  exact incomingCollarHomeomorph_value b hb p

theorem incomingOrdinary_inverse_smooth (b : ℝ) (hb : 0 < b) :
    ContMDiff 𝓘(ℝ,E4) EndModel ∞ (incomingCollarHomeomorph b hb).symm := by
  let H := incomingCollarHomeomorph b hb
  have hn : ContMDiff 𝓘(ℝ,E4) 𝓘(ℝ,ℝ) ∞ (fun y : incomingAnnulus => ‖y.val‖) := by
    have ho : ContDiffOn ℝ ∞ (fun y : E4 => ‖y‖) (incomingAnnulus : Set E4) :=
      contDiffOn_id.norm ℝ (fun y hy => norm_ne_zero_iff.mp (incomingOrdinary_radius_pos ⟨y,hy⟩).ne')
    exact ho.contMDiffOn.comp_contMDiff contMDiff_subtype_val (fun y => y.property)
  have hs : ContMDiff 𝓘(ℝ,E4) (𝓡 3) ∞ (fun y : incomingAnnulus => (H.symm y).1) := by
    have hvec : ContMDiff 𝓘(ℝ,E4) 𝓘(ℝ,E4) ∞ (fun y : incomingAnnulus => ‖y.val‖⁻¹ • y.val) :=
      (hn.inv₀ (fun y => (incomingOrdinary_radius_pos y).ne')).smul contMDiff_subtype_val
    have hmem (y : incomingAnnulus) : ‖y.val‖⁻¹ • y.val ∈ sphere (0 : E4) 1 :=
      (incomingOrdinary_inverse_values b hb y).1 ▸ (H.symm y).1.property
    have hh := hvec.codRestrict_sphere (n := 3) hmem
    convert hh using 1
    funext y
    apply Subtype.ext
    exact (incomingOrdinary_inverse_values b hb y).1
  have ht : ContMDiff 𝓘(ℝ,E4) 𝓘(ℝ,ℝ) ∞ (fun y : incomingAnnulus => (H.symm y).2) := by
    apply (ContMDiff.subtypeVal_comp_iff (incomingTimeOpen b) _).mp
    have hm : ContMDiff 𝓘(ℝ,E4) 𝓘(ℝ,ℝ) ∞ (fun y : incomingAnnulus => 2*b*(1 - ‖y.val‖)) :=
      contMDiff_const.mul (contMDiff_const.sub hn)
    convert hm using 1
    funext y
    exact (incomingOrdinary_inverse_values b hb y).2
  exact hs.prodMk ht

/-- Smooth identification of the literal retained ordinary incoming
sphere/time band with the literal annulus, including its plane divisor. -/
def incomingOrdinaryRadialDiffeomorph (b : ℝ) (hb : 0 < b) :
    Diffeomorph EndModel 𝓘(ℝ,E4) (UnitS3 × incomingTimeOpen b) incomingAnnulus ∞ where
  toEquiv := (incomingCollarHomeomorph b hb).toEquiv
  contMDiff_toFun := incomingOrdinary_forward_smooth b hb
  contMDiff_invFun := incomingOrdinary_inverse_smooth b hb

#print axioms incomingOrdinary_inverse_values
#print axioms incomingOrdinaryRadialDiffeomorph
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GP01
