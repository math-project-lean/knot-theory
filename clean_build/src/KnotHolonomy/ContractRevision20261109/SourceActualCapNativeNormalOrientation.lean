import KnotHolonomy.ContractRevision20261109.SourceActualCapNativeNormalFrame

/-!
The determinant sign is generated on the SAME compact native collar and
proved constant by connectedness and the intermediate-value theorem.
One fixed reflection of the global metric frame then makes the actual
boundary transition orientation preserving. This concerns normal fibers;
the actual cap intersection orientation remains a separate identification.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
open Set Function Manifold Filter Topology
open scoped Topology Manifold ContDiff InnerProductSpace

namespace KnotHolonomy.ContractRevision20261109.SourceActualCapNativeNormalOrientation
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013.FloerObjects KnotHolonomy.Geometry KnotHolonomy.Family
open SurfaceLocalGeometry
open SourceEndpointContracts SourceActualSeifertCap SourceActualCapNormalCharts
open SourceActualCapBoundaryNormal SourceActualCapIntrinsicCollar SourceActualCapNativeBoundaryGerm
open SourceActualCapRelativeNormalMetric SourceActualCapNormalOrthonormalFrame SourceActualCapNativeNormalFrame

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)

local instance capNativeClosedCollar_preconnected : PreconnectedSpace (CapNativeClosedCollar x d) := by
  letI : PreconnectedSpace (Icc (0 : ℝ) (capNativeCollarWidth x d)) :=
    Subtype.preconnectedSpace isPreconnected_Icc
  infer_instance

def capNativeOrientationBase : CapNativeClosedCollar x d :=
  (1,⟨0,le_rfl,(capNativeCollarWidth_pos x d).le⟩)

def capNormalOrientationSign : ℝ := capNativeFrameDet x d (capNativeOrientationBase x d)

theorem capNormalOrientationSign_sq : (capNormalOrientationSign x d)^2=1 :=
  capNativeFrameDet_sq x d _

theorem capNativeFrameDet_ne_zero (q : CapNativeClosedCollar x d) : capNativeFrameDet x d q≠0 := by
  intro he
  have h := capNativeFrameDet_sq x d q
  rw [he] at h
  norm_num at h

theorem capNormalOrientationSign_ne_zero : capNormalOrientationSign x d≠0 :=
  capNativeFrameDet_ne_zero x d _

theorem capNativeFrameDet_eq_sign (q : CapNativeClosedCollar x d) :
    capNativeFrameDet x d q=capNormalOrientationSign x d := by
  let g : CapNativeClosedCollar x d → ℝ := fun r =>
    capNormalOrientationSign x d*capNativeFrameDet x d r
  have hc : Continuous g := continuous_const.mul (capNativeFrameDet_continuous x d)
  have hn : ∀ r, g r≠0 := fun r =>
    mul_ne_zero (capNormalOrientationSign_ne_zero x d) (capNativeFrameDet_ne_zero x d r)
  have hb : 0<g (capNativeOrientationBase x d) := by
    change 0<capNormalOrientationSign x d*capNormalOrientationSign x d
    nlinarith [capNormalOrientationSign_sq x d]
  have hpos : 0<g q := by
    by_contra hneg
    have hzero : (0 : ℝ)∈g ''(univ : Set (CapNativeClosedCollar x d)) :=
      (isPreconnected_univ.intermediate_value (mem_univ q)
        (mem_univ (capNativeOrientationBase x d)) hc.continuousOn)
          ⟨le_of_not_gt hneg,hb.le⟩
    rcases hzero with ⟨r,_,hr⟩
    exact hn r hr
  have hsq : (g q)^2=1 := by
    dsimp [g]
    rw [mul_pow,capNormalOrientationSign_sq,capNativeFrameDet_sq,one_mul]
  have he : g q=1 := by nlinarith
  apply mul_left_cancel₀ (capNormalOrientationSign_ne_zero x d)
  change g q=capNormalOrientationSign x d*capNormalOrientationSign x d
  nlinarith [capNormalOrientationSign_sq x d]

def capPositiveNormalSecond (p : CapSurface x) : ℝ × ℝ :=
  capNormalOrientationSign x d • capNormalUnitSecond x d p

theorem capPositiveNormalSecond_smooth :
    ContMDiff boundaryModel 𝓘(ℝ,ℝ × ℝ) ∞ (capPositiveNormalSecond x d) := by
  have hc : ContMDiff boundaryModel 𝓘(ℝ,ℝ) ∞
      (fun _ : CapSurface x => capNormalOrientationSign x d) := contMDiff_const
  exact hc.smul (capNormalUnitSecond_smooth x d)

theorem capPositiveNormalSecond_norm (p : CapSurface x) :
    capRelativeNormalMetric x d p (capPositiveNormalSecond x d p)
      (capPositiveNormalSecond x d p)=1 := by
  rw [capPositiveNormalSecond,capRelativeNormalMetric_smul_left,
    capRelativeNormalMetric_smul_right,capNormalUnitSecond_norm]
  nlinarith [capNormalOrientationSign_sq x d]

theorem capPositiveNormal_orthogonal (p : CapSurface x) :
    capRelativeNormalMetric x d p (capNormalUnitFirst x d p)
      (capPositiveNormalSecond x d p)=0 := by
  rw [capPositiveNormalSecond,capRelativeNormalMetric_smul_right,capNormalUnit_orthogonal,mul_zero]

def capNativePositiveSecond (q : CapNativeClosedCollar x d) : NormalE2 :=
  capNormalOrientationSign x d • capNativeFrameSecond x d q

theorem capNativePositiveSecond_actual (q : CapNativeClosedCollar x d) :
    capNativePositiveSecond x d q=
      capBoundaryNormalTransition x d
        (capCollarParameter x d (capNativeClosedCollarInclude x d q))
        (capPositiveNormalSecond x d
          (capCollarParameter x d (capNativeClosedCollarInclude x d q))) := by
  simp only [capPositiveNormalSecond,map_smul,capNativePositiveSecond,
    capNativeFrameSecond,capNativeBoundarySecond]

theorem capNativePositiveSecond_continuous : Continuous (capNativePositiveSecond x d) := by
  have hc : Continuous (fun _ : CapNativeClosedCollar x d => capNormalOrientationSign x d) :=
    continuous_const
  exact hc.smul (capNativeFrameSecond_continuous x d)

theorem capNativePositiveSecond_inner (q : CapNativeClosedCollar x d) :
    inner ℝ (capNativePositiveSecond x d q) (capNativePositiveSecond x d q)=1 := by
  rw [capNativePositiveSecond,real_inner_smul_left,real_inner_smul_right,
    capNativeFrameSecond_inner]
  nlinarith [capNormalOrientationSign_sq x d]

theorem capNativePositive_orthogonal (q : CapNativeClosedCollar x d) :
    inner ℝ (capNativeFrameFirst x d q) (capNativePositiveSecond x d q)=0 := by
  rw [capNativePositiveSecond,real_inner_smul_right,capNativeFrame_orthogonal,mul_zero]

theorem capNativePositive_det (q : CapNativeClosedCollar x d) :
    (capNativeFrameFirst x d q) 0*(capNativePositiveSecond x d q) 1-
      (capNativeFrameFirst x d q) 1*(capNativePositiveSecond x d q) 0=1 := by
  have h0 : (capNativePositiveSecond x d q) 0=
      capNormalOrientationSign x d*(capNativeFrameSecond x d q) 0 := rfl
  have h1 : (capNativePositiveSecond x d q) 1=
      capNormalOrientationSign x d*(capNativeFrameSecond x d q) 1 := rfl
  rw [h0,h1]
  calc
    _=capNormalOrientationSign x d*capNativeFrameDet x d q := by unfold capNativeFrameDet;ring
    _=1 := by rw [capNativeFrameDet_eq_sign];nlinarith [capNormalOrientationSign_sq x d]

#print axioms capNativeFrameDet_eq_sign
#print axioms capNativePositive_det
end KnotHolonomy.ContractRevision20261109.SourceActualCapNativeNormalOrientation
