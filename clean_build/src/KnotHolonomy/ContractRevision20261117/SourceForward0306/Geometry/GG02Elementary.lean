import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG17PositiveLift
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
open KnotHolonomy.FullContracts20261013 ASDGeometry
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.Development.SingularAnalysis.CompatibleCover
open KnotHolonomy.Dots.Development.SingularAnalysis.NormalCone

/-- The determinant uses the SAME two ordered original normal coordinates. -/
def normalDet (v w : Model 2) : ℝ := v 0*w 1-v 1*w 0

def nativeSegment (x y : Model 4) (t : ℝ) : Model 4 := (1-t) • x+t • y

theorem normalDet_left_segment (x y : Model 4) (t : ℝ) :
    normalDet (normalProjection x) (normalProjection (nativeSegment x y t)) =
      t*normalDet (normalProjection x) (normalProjection y) := by
  simp only [nativeSegment,map_add,map_smul,normalDet,PiLp.add_apply,PiLp.smul_apply]
  ring

/-- Transverse normal endpoints give a full straight segment avoiding the actual axis.
No geodesic claim and no metric replacement is involved. -/
theorem nativeSegment_avoids_axis (x y : Model 4)
    (h : normalDet (normalProjection x) (normalProjection y) ≠ 0) (t : ℝ) :
    normalProjection (nativeSegment x y t) ≠ 0 := by
  intro hz
  have htx := normalDet_left_segment x y t
  rw [hz] at htx
  have ht : t=0 := by
    have hh : t*normalDet (normalProjection x) (normalProjection y)=0 := by
      simpa [normalDet] using htx.symm
    exact (mul_eq_zero.mp hh).resolve_right h
  subst t
  have hx : normalProjection x=0 := by simpa [nativeSegment] using hz
  apply h
  simp [normalDet,hx]

/-- This is the actual local normal box segment, including both fixed endpoints. -/
theorem nativeSegment_mem_ball (c x y : Model 4) (r : ℝ)
    (hx : x∈Metric.ball c r) (hy : y∈Metric.ball c r) (t : ℝ)
    (ht : t∈Icc (0:ℝ) 1) : nativeSegment x y t∈Metric.ball c r := by
  exact (convex_ball c r) hx hy (sub_nonneg.mpr ht.2) ht.1 (by ring)

theorem nativeSegment_initial (x y : Model 4) : nativeSegment x y 0=x := by
  simp [nativeSegment]
theorem nativeSegment_terminal (x y : Model 4) : nativeSegment x y 1=y := by
  simp [nativeSegment]

theorem nativeSegment_hasDerivAt (x y : Model 4) (t : ℝ) :
    HasDerivAt (nativeSegment x y) (y-x) t := by
  have h := (((hasDerivAt_const t (1:ℝ)).sub (hasDerivAt_id t)).smul_const x).add
    ((hasDerivAt_id t).smul_const y)
  change HasDerivAt (fun s : ℝ => (1-s) • x+s • y) (y-x) t
  convert h using 1 <;> simp [sub_eq_add_neg,add_comm]
  rfl

end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.nativeSegment_avoids_axis
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.nativeSegment_mem_ball
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.nativeSegment_hasDerivAt
