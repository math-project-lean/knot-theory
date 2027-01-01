import KnotHolonomy.ContractRevision20261109.SourceNativeNormalWinding
import KnotHolonomy.ContractRevision20261109.SourceNativePositiveMeridianLift

/-! Literal native circle section and a positive radial homotopy. Its
norm is the convex combination of the two radii, so the same homotopy
restricts to every punctured native disk containing the basepoint. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology
open scoped unitInterval
namespace KnotHolonomy.ContractRevision20261109.SourceNativeNormalRadial
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Dots.Development.ReferenceConnection (normalComplexCLM)
open KnotHolonomy.Topology.CircleFundamentalGroup
open SourceActualCapNativeCoverTransition SourceNativeAngleCoverTopology SourceNativeAngleCovering
open SourceNativeNormalWinding SourceNativePositiveMeridianLift

theorem nativeCircleRotation_ne_zero (c : Circle) (v : PuncturedNativeNormal) :
    nativeNormalRotation (c : ℂ) v.val ≠ 0 := by
  intro h
  have hn := nativeNormalRotation_norm (c : ℂ) (Circle.norm_coe c) v.val
  rw [h, norm_zero] at hn
  exact (norm_ne_zero_iff.mpr v.property) hn.symm

def nativeCircleSection (v : PuncturedNativeNormal) : C(Circle, PuncturedNativeNormal) where
  toFun c := ⟨nativeNormalRotation (c : ℂ) v.val, nativeCircleRotation_ne_zero c v⟩
  continuous_toFun := (Complex.orthonormalBasisOneI.repr.continuous.comp
    ((continuous_subtype_val : Continuous (fun c : Circle => (c : ℂ))).mul continuous_const)).subtype_mk _

theorem nativeCircleSection_one (v : PuncturedNativeNormal) : nativeCircleSection v 1 = v := by
  apply Subtype.ext
  exact nativeNormalRotation_one v.val

theorem nativeCircleSection_norm (v : PuncturedNativeNormal) (c : Circle) :
    ‖(nativeCircleSection v c).val‖ = ‖v.val‖ :=
  nativeNormalRotation_norm (c : ℂ) (Circle.norm_coe c) v.val

theorem nativePhase_circleSection (v : PuncturedNativeNormal) (c : Circle) :
    nativePhase (nativeCircleSection v c) = c * nativePhase v := by
  apply Subtype.ext
  rw [nativePhase_coe]
  change normalComplexCLM (nativeNormalRotation (c : ℂ) v.val) /
    (‖nativeNormalRotation (c : ℂ) v.val‖ : ℂ) = (c : ℂ) * (nativePhase v : ℂ)
  rw [nativeNormalRotation_complex, nativeNormalRotation_norm _ (Circle.norm_coe c), nativePhase_coe]
  ring

theorem nativeRelativePhase_circleSection (v : PuncturedNativeNormal) (c : Circle) :
    nativeRelativePhase v (nativeCircleSection v c) = c := by
  change nativePhase (nativeCircleSection v c) / nativePhase v = c
  rw [nativePhase_circleSection]
  simp

theorem nativeRelativePhase_comp_circleSection (v : PuncturedNativeNormal) :
    (nativeRelativePhase v).comp (nativeCircleSection v) = ContinuousMap.id Circle :=
  ContinuousMap.ext (nativeRelativePhase_circleSection v)

theorem nativeCircleSection_relativePhase_value (v u : PuncturedNativeNormal) :
    (nativeCircleSection v (nativeRelativePhase v u)).val = (‖v.val‖ / ‖u.val‖) • u.val := by
  apply Complex.orthonormalBasisOneI.repr.symm.injective
  change normalComplexCLM (nativeNormalRotation ((nativeRelativePhase v u : Circle) : ℂ) v.val) =
    normalComplexCLM ((‖v.val‖ / ‖u.val‖) • u.val)
  rw [nativeNormalRotation_complex, map_smul]
  change ((nativePhase u : ℂ) / (nativePhase v : ℂ)) * normalComplexCLM v.val =
    ((‖v.val‖ / ‖u.val‖ : ℝ) : ℂ) * normalComplexCLM u.val
  rw [nativePhase_coe, nativePhase_coe, Complex.ofReal_div]
  have hru : (‖u.val‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr u.property)
  have hrv : (‖v.val‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr v.property)
  have hzv := actualNormalComplex_ne_zero v.property
  field_simp [hru, hrv, hzv]

def nativeRadialScale (v u : PuncturedNativeNormal) (t : I) : ℝ :=
  (1 - (t : ℝ)) * (‖v.val‖ / ‖u.val‖) + (t : ℝ)

theorem nativeRadialScale_pos (v u : PuncturedNativeNormal) (t : I) :
    0 < nativeRadialScale v u t := by
  have hr : 0 < ‖v.val‖ / ‖u.val‖ := div_pos (norm_pos_iff.mpr v.property) (norm_pos_iff.mpr u.property)
  by_cases ht : (t : ℝ) = 1
  · simp [nativeRadialScale, ht]
  · have ht' : (t : ℝ) < 1 := (lt_or_eq_of_le t.property.2).resolve_right ht
    exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr ht') hr) t.property.1

def nativeRadialHomotopy (v : PuncturedNativeNormal) :
    ((nativeCircleSection v).comp (nativeRelativePhase v)).Homotopy
      (ContinuousMap.id PuncturedNativeNormal) where
  toFun q := ⟨nativeRadialScale v q.2 q.1 • q.2.val,
    smul_ne_zero (ne_of_gt (nativeRadialScale_pos v q.2 q.1)) q.2.property⟩
  continuous_toFun := by
    have hu : Continuous (fun q : I × PuncturedNativeNormal => q.2.val) :=
      continuous_subtype_val.comp continuous_snd
    have ht : Continuous (fun q : I × PuncturedNativeNormal => (q.1 : ℝ)) :=
      continuous_subtype_val.comp continuous_fst
    have hr : Continuous (fun q : I × PuncturedNativeNormal => ‖v.val‖ / ‖q.2.val‖) :=
      continuous_const.div hu.norm (fun q => norm_ne_zero_iff.mpr q.2.property)
    exact ((((continuous_const.sub ht).mul hr).add ht).smul hu).subtype_mk _
  map_zero_left u := by
    apply Subtype.ext
    change nativeRadialScale v u 0 • u.val = (nativeCircleSection v (nativeRelativePhase v u)).val
    simpa [nativeRadialScale] using (nativeCircleSection_relativePhase_value v u).symm
  map_one_left u := by
    apply Subtype.ext
    change nativeRadialScale v u 1 • u.val = u.val
    simp [nativeRadialScale]

theorem nativeRadialHomotopy_value (v u : PuncturedNativeNormal) (t : I) :
    (nativeRadialHomotopy v (t,u)).val = nativeRadialScale v u t • u.val := rfl

theorem nativeRadialHomotopy_norm (v u : PuncturedNativeNormal) (t : I) :
    ‖(nativeRadialHomotopy v (t,u)).val‖ = (1 - (t : ℝ)) * ‖v.val‖ + (t : ℝ) * ‖u.val‖ := by
  rw [nativeRadialHomotopy_value, norm_smul, Real.norm_eq_abs, abs_of_pos (nativeRadialScale_pos v u t)]
  dsimp [nativeRadialScale]
  rw [add_mul, mul_assoc, div_mul_cancel₀ _ (norm_ne_zero_iff.mpr u.property)]

theorem nativeRadialHomotopy_norm_le_max (v u : PuncturedNativeNormal) (t : I) :
    ‖(nativeRadialHomotopy v (t,u)).val‖ ≤ max ‖v.val‖ ‖u.val‖ := by
  rw [nativeRadialHomotopy_norm]
  calc
    _ ≤ (1 - (t : ℝ)) * max ‖v.val‖ ‖u.val‖ + (t : ℝ) * max ‖v.val‖ ‖u.val‖ :=
      add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) (sub_nonneg.mpr t.property.2))
        (mul_le_mul_of_nonneg_left (le_max_right _ _) t.property.1)
    _ = _ := by ring

theorem nativeRadialHomotopy_norm_lt (v u : PuncturedNativeNormal) (t : I)
    (r : ℝ) (hv : ‖v.val‖ < r) (hu : ‖u.val‖ < r) :
    ‖(nativeRadialHomotopy v (t,u)).val‖ < r :=
  (nativeRadialHomotopy_norm_le_max v u t).trans_lt (max_lt hv hu)

theorem nativeRadialHomotopy_basepoint (v : PuncturedNativeNormal) (t : I) :
    nativeRadialHomotopy v (t,v) = v := by
  apply Subtype.ext
  rw [nativeRadialHomotopy_value]
  simp [nativeRadialScale, div_self (norm_ne_zero_iff.mpr v.property)]

def nativePhaseHomotopyEquiv (v : PuncturedNativeNormal) :
    ContinuousMap.HomotopyEquiv PuncturedNativeNormal Circle where
  toFun := nativeRelativePhase v
  invFun := nativeCircleSection v
  left_inv := ⟨nativeRadialHomotopy v⟩
  right_inv := by rw [nativeRelativePhase_comp_circleSection]

theorem nativeCircleSection_positive_value (v : PuncturedNativeNormal) (t : I) :
    (nativeCircleSection v (positiveLoop t)).val = nativePositiveNormalLoop v.val t := by
  change nativeNormalRotation ((Circle.exp (2 * Real.pi * (t : ℝ))) : ℂ) v.val =
    nativeNormalRotation (nativeAnglePhase (2 * Real.pi * (t : ℝ))) v.val
  rfl

#print axioms nativePhaseHomotopyEquiv
#print axioms nativeRadialHomotopy_norm_lt
#print axioms nativeCircleSection_positive_value
end KnotHolonomy.ContractRevision20261109.SourceNativeNormalRadial
