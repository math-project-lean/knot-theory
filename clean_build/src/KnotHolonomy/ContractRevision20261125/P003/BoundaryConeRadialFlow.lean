import KnotHolonomy.ContractRevision20261125.P003.BoundaryConeRadiusCalculus
import KnotHolonomy.ContractRevision20261020.NativeNormalCoverMetricCoordinates

/-!
Equality in the original cone radial energy forces the actual radial flow.
The statements retain the original base metric and normal connection.
This file supplies the analytic step from radius preservation to normal
homogeneity; no radial rigidity is inserted as a B01 input assumption.
-/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Manifold Bundle
open scoped Topology Manifold ContDiff InnerProductSpace

namespace KnotHolonomy.ContractRevision20261125.P003.BoundaryConeRadialFlow
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013.ASDGeometry
open KnotHolonomy.Dots.Development.SingularAnalysis.NormalCone
open KnotHolonomy.ContractRevision20261020.NativeNormalCoverMetricCoordinates
open BoundaryConeRadialRigidity BoundaryConeRadiusCalculus

theorem normal_velocity_of_angular_zero {z : Model 4}
    (hz : normalProjection z ≠ 0) (v : Model 4) (ha : angularCoefficient z v = 0) :
    normalProjection v = (radialCoefficient z v / normalRadius z) • normalProjection z := by
  have ha0 : angularForm (normalProjection z) (normalProjection v) = 0 := by
    rw [actualAngularCoefficient_normalForm z v hz, thetaForm_eq hz] at ha
    change ‖normalProjection z‖⁻¹ * angularForm (normalProjection z) (normalProjection v) = 0 at ha
    exact (mul_eq_zero.mp ha).resolve_left (inv_ne_zero (norm_ne_zero_iff.mpr hz))
  have h := frame_expansion hz (normalProjection v)
  rw [ha0, zero_smul, add_zero, ← actualRadialCoefficient_normalForm z v,
    radialUnit, smul_smul, actualNormalProjection_norm] at h
  simpa only [div_eq_mul_inv] using h.symm

/-- Radius preservation and the original cone energy identify both the
base velocity and the complete Cartesian normal velocity in the interior. -/
theorem radial_curve_velocity (n : ℕ) (hn : n ≠ 0)
    (b : SmoothMetric (n := 2) (Model 2)) (a : Model 2 → Model 2 →L[ℝ] ℝ)
    (gamma velocity : ℝ → Model 4) (R : ℝ) (hR : 0 < R)
    (hd : ∀ r ∈ Ioo (0 : ℝ) 1, HasDerivAt gamma (velocity r) r)
    (hradius : ∀ r ∈ Icc (0 : ℝ) 1, normalRadius (gamma r) = r * R)
    (henergy : ∀ r ∈ Ioo (0 : ℝ) 1,
      coneTensor n b a (gamma r) (velocity r) (velocity r) ≤ R^2)
    {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    baseCoordinates (velocity r) = 0 ∧
      normalProjection (velocity r) = r⁻¹ • normalProjection (gamma r) := by
  have hrad : normalRadius (gamma r) = r * R := hradius r ⟨hr.1.le, hr.2.le⟩
  have hpos : 0 < normalRadius (gamma r) := by rw [hrad]; exact mul_pos hr.1 hR
  have hoff : ¬ (gamma r 2 = 0 ∧ gamma r 3 = 0) := by
    rintro ⟨h2,h3⟩
    simp only [normalRadius, h2, h3, zero_pow (by decide : 2 ≠ 0), add_zero,
      Real.sqrt_zero] at hpos
    exact lt_irrefl 0 hpos
  have he : (fun s => normalRadius (gamma s)) =ᶠ[𝓝 r] (fun s => s * R) := by
    filter_upwards [isOpen_Ioo.mem_nhds hr] with s hs
    exact hradius s ⟨hs.1.le, hs.2.le⟩
  have hlinear : HasDerivAt (fun s : ℝ => s * R) R r := by
    simpa only [one_mul] using! (hasDerivAt_id r).mul_const R
  have hcoef : radialCoefficient (gamma r) (velocity r) = R :=
    (hasDerivAt_normalRadius (hd r hr) hoff).unique
      (hlinear.congr_of_eventuallyEq he)
  have hEq : coneTensor n b a (gamma r) (velocity r) (velocity r) =
      radialCoefficient (gamma r) (velocity r)^2 := by
    apply le_antisymm
    · rw [hcoef]
      exact henergy r hr
    · exact radialCoefficient_sq_le n b a _ _
  have hs := (coneTensor_eq_radial_sq_iff_offAxis n hn b a hoff (velocity r)).mp hEq
  have hnormal : normalProjection (gamma r) ≠ 0 :=
    norm_ne_zero_iff.mp (by rw [actualNormalProjection_norm]; exact hpos.ne')
  refine ⟨hs.1, ?_⟩
  rw [normal_velocity_of_angular_zero hnormal (velocity r) hs.2, hcoef, hrad]
  congr 1
  field_simp

section Constancy
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Interior zero derivative suffices: endpoint differentiation is not used. -/
theorem constant_on_unitInterval (f : ℝ → E)
    (hc : ContinuousOn f (Icc (0 : ℝ) 1))
    (hd : ∀ r ∈ Ioo (0 : ℝ) 1, HasDerivAt f 0 r) :
    ∀ r ∈ Icc (0 : ℝ) 1, f r = f 0 := by
  obtain ⟨v, hv⟩ := isOpen_Ioo.exists_is_const_of_deriv_eq_zero
    (convex_Ioo (0 : ℝ) 1).isPreconnected
    (fun r hr => (hd r hr).differentiableAt.differentiableWithinAt)
    (fun r hr => (hd r hr).deriv)
  have he : ∀ r ∈ Icc (0 : ℝ) 1, f r = v := by
    intro r hr
    apply ((hc r hr).mono Ioo_subset_Icc_self).eq_const_of_mem_closure
    · rw [closure_Ioo (by norm_num : (0 : ℝ) ≠ 1)]
      exact hr
    · exact hv
  intro r hr
  exact (he r hr).trans (he 0 (by constructor <;> norm_num)).symm

/-- A continuous vector curve satisfying the radial Euler equation is
linear along the positive unit interval, including both endpoints. -/
theorem radial_ode_homogeneous (f : ℝ → E)
    (hc : ContinuousOn f (Icc (0 : ℝ) 1)) (hzero : f 0 = 0)
    (hd : ∀ r ∈ Ioo (0 : ℝ) 1, HasDerivAt f (r⁻¹ • f r) r) :
    ∀ r ∈ Icc (0 : ℝ) 1, f r = r • f 1 := by
  let g : ℝ → E := fun r => r⁻¹ • f r
  have hg : ∀ r ∈ Ioo (0 : ℝ) 1, HasDerivAt g 0 r := by
    intro r hr
    have h := ((hasDerivAt_id r).inv hr.1.ne').smul (hd r hr)
    convert h using 1
    · rfl
    · change (0 : E) = r⁻¹ • r⁻¹ • f r + (-1 / r^2) • f r
      rw [smul_smul, ← add_smul]
      have he : r⁻¹ * r⁻¹ + (-1 / r^2) = 0 := by field_simp; ring
      rw [he, zero_smul]
  obtain ⟨v, hv⟩ := isOpen_Ioo.exists_is_const_of_deriv_eq_zero
    (convex_Ioo (0 : ℝ) 1).isPreconnected
    (fun r hr => (hg r hr).differentiableAt.differentiableWithinAt)
    (fun r hr => (hg r hr).deriv)
  have hlinear : ∀ r ∈ Ioo (0 : ℝ) 1, f r = r • v := by
    intro r hr
    have he := congrArg (fun w : E => r • w) (hv r hr)
    simpa only [g, smul_smul, mul_inv_cancel₀ hr.1.ne', one_smul] using he
  have hlinClosed : ∀ r ∈ Icc (0 : ℝ) 1, f r = r • v := by
    intro r hr
    by_cases hz : r = 0
    · simp only [hz, hzero, zero_smul]
    · have hcont : ContinuousWithinAt (fun s => f s - s • v) (Ioo (0 : ℝ) 1) r :=
        ((hc r hr).sub ((continuous_id.smul continuous_const).continuousWithinAt)).mono
          Ioo_subset_Icc_self
      have he : f r - r • v = 0 := hcont.eq_const_of_mem_closure
        (by rw [closure_Ioo (by norm_num : (0 : ℝ) ≠ 1)]; exact hr)
        (fun s hs => sub_eq_zero.mpr (hlinear s hs))
      exact sub_eq_zero.mp he
  have h1 : f 1 = v := by simpa only [one_smul] using hlinClosed 1 (by constructor <;> norm_num)
  intro r hr
  rw [h1]
  exact hlinClosed r hr

end Constancy

theorem radial_curve_homogeneous (n : ℕ) (hn : n ≠ 0)
    (b : SmoothMetric (n := 2) (Model 2)) (a : Model 2 → Model 2 →L[ℝ] ℝ)
    (gamma velocity : ℝ → Model 4) (R : ℝ) (hR : 0 < R)
    (hc : ContinuousOn gamma (Icc (0 : ℝ) 1))
    (hd : ∀ r ∈ Ioo (0 : ℝ) 1, HasDerivAt gamma (velocity r) r)
    (hradius : ∀ r ∈ Icc (0 : ℝ) 1, normalRadius (gamma r) = r * R)
    (henergy : ∀ r ∈ Ioo (0 : ℝ) 1,
      coneTensor n b a (gamma r) (velocity r) (velocity r) ≤ R^2) :
    ∀ r ∈ Icc (0 : ℝ) 1,
      baseCoordinates (gamma r) = baseCoordinates (gamma 0) ∧
        normalProjection (gamma r) = r • normalProjection (gamma 1) := by
  have hvel := fun (r : ℝ) (hr : r ∈ Ioo (0 : ℝ) 1) =>
    radial_curve_velocity n hn b a gamma velocity R hR hd hradius henergy hr
  have hbaseFun : (actualBaseProjection ∘ gamma) =
      (fun r => baseCoordinates (gamma r)) :=
    funext (fun r => actualBaseProjection_apply (gamma r))
  have hbc : ContinuousOn (fun r => baseCoordinates (gamma r)) (Icc (0 : ℝ) 1) := by
    rw [← hbaseFun]
    exact actualBaseProjection.continuous.comp_continuousOn hc
  have hbd : ∀ r ∈ Ioo (0 : ℝ) 1,
      HasDerivAt (fun s => baseCoordinates (gamma s)) 0 r := by
    intro r hr
    have h := actualBaseProjection.hasFDerivAt.comp_hasDerivAt r (hd r hr)
    rw [hbaseFun, actualBaseProjection_apply, (hvel r hr).1] at h
    exact h
  have hbase := constant_on_unitInterval _ hbc hbd
  have hnc : ContinuousOn (fun r => normalProjection (gamma r)) (Icc (0 : ℝ) 1) :=
    normalProjection.continuous.comp_continuousOn hc
  have hn0 : normalProjection (gamma 0) = 0 := by
    apply norm_eq_zero.mp
    rw [actualNormalProjection_norm, hradius 0 (by constructor <;> norm_num), zero_mul]
  have hnd : ∀ r ∈ Ioo (0 : ℝ) 1,
      HasDerivAt (fun s => normalProjection (gamma s))
        (r⁻¹ • normalProjection (gamma r)) r := by
    intro r hr
    have h := normalProjection.hasFDerivAt.comp_hasDerivAt r (hd r hr)
    simpa only [Function.comp_apply, (hvel r hr).2] using! h
  have hnormal := radial_ode_homogeneous _ hnc hn0 hnd
  exact fun r hr => ⟨hbase r hr, hnormal r hr⟩

/-- The normal endpoint is the actual derivative at the axis. This removes
the apparent freedom to choose a nonlinear normal map along a ray. -/
theorem radial_curve_endpoint_eq_axis_derivative (n : ℕ) (hn : n ≠ 0)
    (b : SmoothMetric (n := 2) (Model 2)) (a : Model 2 → Model 2 →L[ℝ] ℝ)
    (gamma velocity : ℝ → Model 4) (R : ℝ) (hR : 0 < R)
    (hc : ContinuousOn gamma (Icc (0 : ℝ) 1))
    (hd : ∀ r ∈ Ioo (0 : ℝ) 1, HasDerivAt gamma (velocity r) r)
    (hradius : ∀ r ∈ Icc (0 : ℝ) 1, normalRadius (gamma r) = r * R)
    (henergy : ∀ r ∈ Ioo (0 : ℝ) 1,
      coneTensor n b a (gamma r) (velocity r) (velocity r) ≤ R^2)
    (v0 : Model 4) (haxis : HasDerivAt gamma v0 0) :
    baseCoordinates (gamma 1) = baseCoordinates (gamma 0) ∧
      normalProjection (gamma 1) = normalProjection v0 := by
  have hhom := radial_curve_homogeneous n hn b a gamma velocity R hR hc hd hradius henergy
  refine ⟨(hhom 1 (by constructor <;> norm_num)).1, ?_⟩
  have hlinear : HasDerivAt (fun r : ℝ => r • normalProjection (gamma 1))
      (normalProjection (gamma 1)) 0 := by
    simpa only [one_smul] using! (hasDerivAt_id (0 : ℝ)).smul_const (normalProjection (gamma 1))
  have hw : HasDerivWithinAt (fun r => normalProjection (gamma r))
      (normalProjection (gamma 1)) (Icc (0 : ℝ) 1) 0 :=
    hlinear.hasDerivWithinAt.congr_of_mem (fun r hr => (hhom r hr).2)
      (by constructor <;> norm_num)
  have hd0 : HasDerivAt (fun r => normalProjection (gamma r)) (normalProjection v0) 0 :=
    normalProjection.hasFDerivAt.comp_hasDerivAt 0 haxis
  have hu := uniqueDiffOn_Icc_zero_one 0 (by constructor <;> norm_num)
  exact (hw.derivWithin hu).symm.trans (hd0.hasDerivWithinAt.derivWithin hu)

#print axioms radial_curve_velocity
#print axioms constant_on_unitInterval
#print axioms radial_ode_homogeneous
#print axioms radial_curve_endpoint_eq_axis_derivative

end KnotHolonomy.ContractRevision20261125.P003.BoundaryConeRadialFlow
