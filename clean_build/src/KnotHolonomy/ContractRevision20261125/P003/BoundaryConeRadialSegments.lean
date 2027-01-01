import KnotHolonomy.ContractRevision20261125.P003.BoundaryConeRadiusCalculus

/-!
Radial-segment comparisons for actual local coordinate maps. The domain
conditions are stated explicitly as local geometric conditions; no full-axis
lift, radius preservation, or field-regularity conclusion is an input.
-/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
open Set Function Filter Manifold Bundle
open scoped Topology Manifold ContDiff InnerProductSpace

namespace KnotHolonomy.ContractRevision20261125.P003.BoundaryConeRadialSegments
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013.ASDGeometry
open KnotHolonomy.Dots.Development.SingularAnalysis
open BoundaryConeRadialRigidity BoundaryConeRadiusCalculus

def axisPoint (z : Model 4) : Model 4 := WithLp.toLp 2 ![z 0,z 1,0,0]

def normalVector (z : Model 4) : Model 4 := WithLp.toLp 2 ![0,0,z 2,z 3]

def radialSegment (z : Model 4) (t : ℝ) : Model 4 := axisPoint z + t • normalVector z

@[simp] theorem radialSegment_zero (z : Model 4) : radialSegment z 0 = axisPoint z := by
  simp only [radialSegment, zero_smul, add_zero]

@[simp] theorem radialSegment_one (z : Model 4) : radialSegment z 1 = z := by
  ext i
  fin_cases i <;> simp [radialSegment, axisPoint, normalVector]

@[simp] theorem normalRadius_axisPoint (z : Model 4) : normalRadius (axisPoint z) = 0 := by
  simp [normalRadius, axisPoint]

theorem radialSegment_continuous (z : Model 4) : Continuous (radialSegment z) :=
  continuous_const.add (continuous_id.smul continuous_const)

theorem radialSegment_hasDerivAt (z : Model 4) (t : ℝ) :
    HasDerivAt (radialSegment z) (normalVector z) t := by
  unfold radialSegment
  simpa only [one_smul, zero_add, Function.id_def] using
    (hasDerivAt_const t (axisPoint z)).fun_add ((hasDerivAt_id t).smul_const (normalVector z))

/-- Forward comparison on one actual native normal fibre. The velocity in
the energy premise is the actual derivative of f along t↦t*z. -/
theorem normalRadius_map_le_of_radial_energy (n : ℕ)
    (b : SmoothMetric (n := 2) (Model 2)) (a : Model 2 → Model 2 →L[ℝ] ℝ)
    (f : Model 2 → Model 4) (U : Set (Model 2)) (hU : IsOpen U)
    (hf : ContDiffOn ℝ ∞ f U) (z : Model 2)
    (hsegment : ∀ t ∈ Icc (0 : ℝ) 1, t • z ∈ U)
    (haxis : normalRadius (f 0) = 0)
    (hoff : ∀ t ∈ Ioo (0 : ℝ) 1, ¬ (f (t • z) 2 = 0 ∧ f (t • z) 3 = 0))
    (henergy : ∀ t ∈ Ioo (0 : ℝ) 1,
      coneTensor n b a (f (t • z)) (fderiv ℝ f (t • z) z) (fderiv ℝ f (t • z) z) ≤ ‖z‖^2) :
    normalRadius (f z) ≤ ‖z‖ := by
  have hcont : ContinuousOn (fun t : ℝ => f (t • z)) (Icc (0 : ℝ) 1) :=
    hf.continuousOn.comp (continuous_id.smul continuous_const).continuousOn hsegment
  have hderiv : ∀ t ∈ Ioo (0 : ℝ) 1,
      HasDerivAt (fun t : ℝ => f (t • z)) (fderiv ℝ f (t • z) z) t := by
    intro t ht
    have hF := (hf.contDiffAt (hU.mem_nhds (hsegment t ⟨ht.1.le, ht.2.le⟩))).differentiableAt (by simp)
    have hline : HasDerivAt (fun s : ℝ => s • z) z t := by
      simpa only [one_smul, Function.id_def] using (hasDerivAt_id t).smul_const z
    exact hF.hasFDerivAt.comp_hasDerivAt t hline
  have hzero : normalRadius (f ((0 : ℝ) • z)) = 0 := by
    simpa only [zero_smul] using haxis
  have h := normalRadius_endpoint_le_of_cone_energy n b a
    (fun t : ℝ => f (t • z)) (fun t => fderiv ℝ f (t • z) z) ‖z‖ (norm_nonneg z)
    hcont hderiv hoff henergy hzero
  simpa only [one_smul] using h

/-- Reverse comparison along a genuine target-cone radial segment. The map
g will be the normal projection of the actual inverse chart. -/
theorem normalNorm_map_le_on_radialSegment
    (g : Model 4 → Model 2) (V : Set (Model 4)) (hV : IsOpen V)
    (hg : ContDiffOn ℝ ∞ g V) (z : Model 4)
    (hsegment : ∀ t ∈ Icc (0 : ℝ) 1, radialSegment z t ∈ V)
    (haxis : g (axisPoint z) = 0)
    (hoff : ∀ t ∈ Ioo (0 : ℝ) 1, g (radialSegment z t) ≠ 0)
    (henergy : ∀ t ∈ Ioo (0 : ℝ) 1,
      NormalCone.radialForm (g (radialSegment z t))
        (fderiv ℝ g (radialSegment z t) (normalVector z)) ^ 2 ≤ normalRadius z ^ 2) :
    ‖g z‖ ≤ normalRadius z := by
  have hcont : ContinuousOn (fun t => g (radialSegment z t)) (Icc (0 : ℝ) 1) :=
    hg.continuousOn.comp (radialSegment_continuous z).continuousOn hsegment
  have hderiv : ∀ t ∈ Ioo (0 : ℝ) 1,
      HasDerivAt (fun t => g (radialSegment z t))
        (fderiv ℝ g (radialSegment z t) (normalVector z)) t := by
    intro t ht
    have hG := (hg.contDiffAt (hV.mem_nhds (hsegment t ⟨ht.1.le,ht.2.le⟩))).differentiableAt (by simp)
    exact hG.hasFDerivAt.comp_hasDerivAt t (radialSegment_hasDerivAt z t)
  have h := normalNorm_endpoint_le_of_radial_energy
    (fun t => g (radialSegment z t))
    (fun t => fderiv ℝ g (radialSegment z t) (normalVector z))
    (normalRadius z) (normalRadius_nonneg z) hcont hderiv hoff henergy
    (by simpa only [radialSegment_zero] using haxis)
  simpa only [radialSegment_one] using h

end KnotHolonomy.ContractRevision20261125.P003.BoundaryConeRadialSegments
