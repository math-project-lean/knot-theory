import CT01OriginalSourceIntegralAnnulusEnds
noncomputable section
set_option autoImplicit false
set_option warningAsError true
open Set Topology
open scoped unitInterval
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.CT01OriginalSourceIntegralAnnulusDirections
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 Completion
open KnotHolonomy.ContractRevision20261026 NativeActualSourceAnnulus
open KnotHolonomy.ContractRevision20261029.ActualNegativeCoreCollar
open KnotHolonomy.Family KnotNormalTwoFrame KnotBoundaryTorus
open Geometry.GG18
open CT01OriginalSourceIntegralAnnulusStrip CT01OriginalSourceIntegralAnnulusEnds

variable {K : Representative} (d : ImmersedDisk K)
local notation "Q" => {v : Dots.SharedGeometry.E2 // v ≠ 0}

def sourcePlaneDirection : C(Q,Circle) :=
  ⟨fun v => normalDirection v.val v.property, normalDirection_continuous⟩

private theorem coords_eq (θ : Circle) : circlePoint θ = circleCoordinates θ := by
  rfl

private theorem scaled_norm_le (u : unitInterval) (v : Dots.SharedGeometry.E2) : ‖u.val • v‖ ≤ ‖v‖ := by
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg u.property.1]
  exact mul_le_of_le_one_left (norm_nonneg v) u.property.2

private theorem outer_ne (p : PuncturedSource d) (hp : ‖p.val‖ < 1) (z : unitInterval × Circle) :
    circlePoint z.2 - z.1.val • p.val ≠ 0 := by
  intro h
  have hh := congrArg norm (sub_eq_zero.mp h)
  rw [coords_eq,circleCoordinates_norm] at hh
  have hb := scaled_norm_le z.1 p.val
  linarith

def sourceOuterDirectionSweep (p : PuncturedSource d) (hp : ‖p.val‖ < 1) :
    C(unitInterval × Circle,Circle) :=
  sourcePlaneDirection.comp
    ⟨fun z => ⟨circlePoint z.2 - z.1.val • p.val,outer_ne d p hp z⟩,
      ((circleCoordinates_contMDiff.continuous.comp continuous_snd).sub
        ((continuous_subtype_val.comp continuous_fst).smul continuous_const)).subtype_mk _⟩

theorem sourceOuterDirectionSweep_zero (p : PuncturedSource d) (hp : ‖p.val‖ < 1) (θ : Circle) :
    sourceOuterDirectionSweep d p hp (0,θ) = θ := by
  have hw := normalDirection_positive_circle 1 zero_lt_one θ
  change normalDirection (circlePoint θ - ((0 : unitInterval) : ℝ) • p.val) (outer_ne d p hp (0,θ)) = θ
  convert hw using 2
  simp [coords_eq]

theorem sourceOuterDirectionSweep_one (p : PuncturedSource d) (hp : ‖p.val‖ < 1) (θ : Circle) :
    ∃ h : (sourceAnnulusSlice d 1 θ).val - p.val ≠ 0,
      sourceOuterDirectionSweep d p hp (1,θ) =
        normalDirection ((sourceAnnulusSlice d 1 θ).val - p.val) h := by
  rw [original_integral_annulus_outer_actual]
  change ∃ h : circlePoint θ - p.val ≠ 0, sourceOuterDirectionSweep d p hp (1,θ) = _
  have h : circlePoint θ - p.val ≠ 0 := by
    intro hh
    have hn := congrArg norm (sub_eq_zero.mp hh)
    rw [coords_eq,circleCoordinates_norm] at hn
    linarith
  refine ⟨h,?_⟩
  change normalDirection (circlePoint θ - ((1 : unitInterval) : ℝ) • p.val) (outer_ne d p hp (1,θ)) = normalDirection (circlePoint θ - p.val) h
  simp

private theorem inner_ne (p : PuncturedSource d)
    (hp : |(punctureGeometry d).radius| < ‖(punctureGeometry d).center-p.val‖)
    (z : unitInterval × Circle) :
    (punctureGeometry d).center-p.val +
      z.1.val • ((punctureGeometry d).radius • circlePoint z.2) ≠ 0 := by
  intro h
  have h' := eq_neg_of_add_eq_zero_left h
  have hn := congrArg norm h'
  rw [norm_neg] at hn
  have hle := scaled_norm_le z.1 ((punctureGeometry d).radius • circlePoint z.2)
  have he : ‖(punctureGeometry d).radius • circlePoint z.2‖ = |(punctureGeometry d).radius| := by
    rw [norm_smul,coords_eq,circleCoordinates_norm,mul_one,Real.norm_eq_abs]
  linarith

def sourceInnerDirectionSweep (p : PuncturedSource d)
    (hp : |(punctureGeometry d).radius| < ‖(punctureGeometry d).center-p.val‖) :
    C(unitInterval × Circle,Circle) :=
  sourcePlaneDirection.comp
    ⟨fun z => ⟨(punctureGeometry d).center-p.val +
      z.1.val • ((punctureGeometry d).radius • circlePoint z.2),inner_ne d p hp z⟩,
      by
        apply Continuous.subtype_mk
        have cc : Continuous (fun _ : unitInterval × Circle => (punctureGeometry d).center - p.val) :=
          continuous_const
        have cr : Continuous (fun z : unitInterval × Circle =>
          (punctureGeometry d).radius • circlePoint z.2) :=
          (circleCoordinates_contMDiff.continuous.comp continuous_snd).const_smul (punctureGeometry d).radius
        exact cc.add ((continuous_subtype_val.comp continuous_fst).smul cr)⟩

theorem sourceInnerDirectionSweep_zero (p : PuncturedSource d)
    (hp : |(punctureGeometry d).radius| < ‖(punctureGeometry d).center-p.val‖) :
    ∃ q : Circle, ∀ θ : Circle, sourceInnerDirectionSweep d p hp (0,θ) = q := by
  have h : (punctureGeometry d).center-p.val ≠ 0 := by
    intro he
    rw [he,norm_zero] at hp
    exact (abs_nonneg _).not_gt hp
  refine ⟨normalDirection _ h,?_⟩
  intro θ
  change normalDirection ((punctureGeometry d).center-p.val +
    ((0 : unitInterval) : ℝ) • ((punctureGeometry d).radius • circlePoint θ)) (inner_ne d p hp (0,θ)) = _
  simp

theorem sourceInnerDirectionSweep_one (p : PuncturedSource d)
    (hp : |(punctureGeometry d).radius| < ‖(punctureGeometry d).center-p.val‖) (θ : Circle) :
    ∃ h : (sourceAnnulusSlice d 0 θ).val - p.val ≠ 0,
      sourceInnerDirectionSweep d p hp (1,θ) =
        normalDirection ((sourceAnnulusSlice d 0 θ).val - p.val) h := by
  let r := (punctureGeometry d).radius
  let c := (punctureGeometry d).center
  have he : (sourceAnnulusSlice d 0 θ).val - p.val = (c-p.val) + r • circlePoint θ := by
    rw [original_integral_annulus_inner_actual]
    change innerSource c r θ - p.val = _
    unfold innerSource
    abel
  have h : (sourceAnnulusSlice d 0 θ).val - p.val ≠ 0 := by
    rw [he]
    intro e
    have hn := congrArg norm (eq_neg_of_add_eq_zero_left e)
    rw [norm_neg,norm_smul,coords_eq,circleCoordinates_norm,mul_one,Real.norm_eq_abs] at hn
    exact hp.ne' hn
  refine ⟨h,?_⟩
  change normalDirection ((punctureGeometry d).center-p.val +
    ((1 : unitInterval) : ℝ) • ((punctureGeometry d).radius • circlePoint θ)) (inner_ne d p hp (1,θ)) = _
  convert (show normalDirection ((sourceAnnulusSlice d 0 θ).val-p.val) h =
    normalDirection ((sourceAnnulusSlice d 0 θ).val-p.val) h from rfl) using 2
  simpa using he.symm

#print axioms sourceOuterDirectionSweep_zero
#print axioms sourceOuterDirectionSweep_one
#print axioms sourceInnerDirectionSweep_zero
#print axioms sourceInnerDirectionSweep_one
end KnotHolonomy.ContractRevision20261117.SourceForward0306.CT01OriginalSourceIntegralAnnulusDirections
