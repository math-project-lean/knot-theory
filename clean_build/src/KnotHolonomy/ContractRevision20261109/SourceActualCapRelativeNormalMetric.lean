import KnotHolonomy.ContractRevision20261109.SourceActualCapNativeBoundaryGerm

/-!
A positive smooth metric on the actual globally framed normal quotient.
Its restriction to the generated boundary collar is the pullback of the
literal native Euclidean normal metric. Positivity, smoothness and the
boundary identity are proved from the original chosen cap and cutoff.
No orientation or complex structure is inferred merely from a real frame.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
open Set Function Manifold Filter Topology
open scoped Topology Manifold ContDiff InnerProductSpace

namespace KnotHolonomy.ContractRevision20261109.SourceActualCapRelativeNormalMetric
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013.FloerObjects KnotHolonomy.Geometry KnotHolonomy.Family
open SurfaceLocalGeometry
open SourceEndpointContracts SourceActualSeifertCap SourceActualCapNormalCharts
open SourceActualCapBoundaryTube SourceActualCapBoundaryCoordinates SourceActualCapBoundaryNormal
open SourceActualCapAlignedBoundaryGerm SourceActualCapBoundaryCutoff SourceActualCapRelativeNormalMap
open SourceActualCapUniformInjectivity SourceActualCapBallTube SourceActualCapIntrinsicCollar
open SourceActualCapBoundaryNormalTrivialization SourceActualCapNativeBoundaryGerm

/-- The product chart uses its native sup norm, so its Euclidean bilinear
form is written explicitly instead of changing the chart's norm instance. -/
def normalCoordinateDot (u v : ℝ × ℝ) : ℝ := u.1*v.1+u.2*v.2

theorem normalCoordinateDot_nonneg (u : ℝ × ℝ) : 0≤normalCoordinateDot u u := by
  dsimp [normalCoordinateDot]
  nlinarith [sq_nonneg u.1,sq_nonneg u.2]

theorem normalCoordinateDot_pos (u : ℝ × ℝ) (hu : u≠0) :
    0<normalCoordinateDot u u := by
  by_cases h1 : u.1=0
  · have h2 : u.2≠0 := fun h2 => hu (Prod.ext h1 h2)
    dsimp [normalCoordinateDot]
    nlinarith [sq_pos_of_ne_zero h2,sq_nonneg u.1]
  · dsimp [normalCoordinateDot]
    nlinarith [sq_pos_of_ne_zero h1,sq_nonneg u.2]

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)

def capRelativeNormalMetric (p : CapSurface x) (u v : ℝ × ℝ) : ℝ :=
  (1-capBoundaryWeight x d p)*normalCoordinateDot u v+
    capBoundaryWeight x d p*inner ℝ (capBoundaryNormalTransition x d p u)
      (capBoundaryNormalTransition x d p v)

theorem capRelativeNormalMetric_symm (p : CapSurface x) (u v : ℝ × ℝ) :
    capRelativeNormalMetric x d p u v=capRelativeNormalMetric x d p v u := by
  unfold capRelativeNormalMetric normalCoordinateDot
  rw [real_inner_comm (capBoundaryNormalTransition x d p u)
    (capBoundaryNormalTransition x d p v)]
  ring

theorem capRelativeNormalMetric_add_left (p : CapSurface x) (u v w : ℝ × ℝ) :
    capRelativeNormalMetric x d p (u+v) w=
      capRelativeNormalMetric x d p u w+capRelativeNormalMetric x d p v w := by
  simp only [capRelativeNormalMetric,normalCoordinateDot,Prod.fst_add,Prod.snd_add,
    map_add,inner_add_left]
  ring

theorem capRelativeNormalMetric_smul_left (p : CapSurface x) (c : ℝ) (u v : ℝ × ℝ) :
    capRelativeNormalMetric x d p (c • u) v=c*capRelativeNormalMetric x d p u v := by
  have h1 : (c • u).1=c*u.1 := rfl
  have h2 : (c • u).2=c*u.2 := rfl
  simp only [capRelativeNormalMetric,normalCoordinateDot,h1,h2,map_smul,real_inner_smul_left]
  ring

theorem capRelativeNormalMetric_add_right (p : CapSurface x) (u v w : ℝ × ℝ) :
    capRelativeNormalMetric x d p u (v+w)=
      capRelativeNormalMetric x d p u v+capRelativeNormalMetric x d p u w := by
  rw [capRelativeNormalMetric_symm x d p u (v+w),capRelativeNormalMetric_add_left,
    capRelativeNormalMetric_symm x d p v u,capRelativeNormalMetric_symm x d p w u]

theorem capRelativeNormalMetric_smul_right (p : CapSurface x) (c : ℝ) (u v : ℝ × ℝ) :
    capRelativeNormalMetric x d p u (c • v)=c*capRelativeNormalMetric x d p u v := by
  rw [capRelativeNormalMetric_symm x d p u (c • v),capRelativeNormalMetric_smul_left,
    capRelativeNormalMetric_symm x d p v u]

theorem capRelativeNormalMetric_pos (p : CapSurface x) (u : ℝ × ℝ) (hu : u≠0) :
    0<capRelativeNormalMetric x d p u u := by
  have hχ := actualCapBoundaryCutoff_range x d p
  change capBoundaryWeight x d p∈Icc 0 1 at hχ
  by_cases hlt : capBoundaryWeight x d p<1
  · have hfirst := mul_pos (sub_pos.mpr hlt) (normalCoordinateDot_pos u hu)
    have hsecond : 0≤capBoundaryWeight x d p*inner ℝ
        (capBoundaryNormalTransition x d p u) (capBoundaryNormalTransition x d p u) :=
      mul_nonneg hχ.1 real_inner_self_nonneg
    exact add_pos_of_pos_of_nonneg hfirst hsecond
  · have he : capBoundaryWeight x d p=1 := le_antisymm hχ.2 (not_lt.mp hlt)
    have hp : p∈capBoundaryRegion x d := by
      by_contra hn
      have hz := capBoundaryWeight_zero x d p hn
      rw [he] at hz
      norm_num at hz
    have hAu : capBoundaryNormalTransition x d p u≠0 := by
      intro hz
      apply hu
      apply (capBoundaryNormalTransition_bijective x d p hp).1
      simpa only [map_zero] using hz
    simpa only [capRelativeNormalMetric,he,sub_self,zero_mul,one_mul,zero_add] using
      (real_inner_self_pos.mpr hAu)

def capRelativeNormalBilin (p : CapSurface x) : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ) →ₗ[ℝ] ℝ where
  toFun u := {
    toFun := capRelativeNormalMetric x d p u
    map_add' := capRelativeNormalMetric_add_right x d p u
    map_smul' := fun c v => capRelativeNormalMetric_smul_right x d p c u v }
  map_add' := fun u v => LinearMap.ext (capRelativeNormalMetric_add_left x d p u v)
  map_smul' := fun c u => LinearMap.ext (fun v => capRelativeNormalMetric_smul_left x d p c u v)

abbrev NormalMetricSource := (CapSurface x × (ℝ × ℝ)) × (ℝ × ℝ)
abbrev NormalMetricModel := (boundaryModel.prod 𝓘(ℝ,ℝ × ℝ)).prod 𝓘(ℝ,ℝ × ℝ)

theorem capRelativeNormalMetric_joint_smooth :
    ContMDiff NormalMetricModel 𝓘(ℝ,ℝ) ∞
      (fun q : NormalMetricSource x => capRelativeNormalMetric x d q.1.1 q.1.2 q.2) := by
  have hbase : ContMDiff NormalMetricModel 𝓘(ℝ,ℝ) ∞
      (fun q : NormalMetricSource x => normalCoordinateDot q.1.2 q.2) := by
    have hdot : ContDiff ℝ ∞
        (fun q : (ℝ × ℝ) × (ℝ × ℝ) => normalCoordinateDot q.1 q.2) :=
      ((contDiff_fst.fst).mul (contDiff_snd.fst)).add
        ((contDiff_fst.snd).mul (contDiff_snd.snd))
    have hu : ContMDiff NormalMetricModel 𝓘(ℝ,ℝ × ℝ) ∞
        (fun q : NormalMetricSource x => q.1.2) := contMDiff_fst.snd
    have hv : ContMDiff NormalMetricModel 𝓘(ℝ,ℝ × ℝ) ∞
        (fun q : NormalMetricSource x => q.2) := contMDiff_snd
    exact hdot.contMDiff.comp (hu.prodMk_space hv)
  have hweight : ContMDiff NormalMetricModel 𝓘(ℝ,ℝ) ∞
      (fun q : NormalMetricSource x => capBoundaryWeight x d q.1.1) :=
    (capBoundaryWeight_smooth x d).comp (contMDiff_fst.fst)
  intro q
  by_cases hp : q.1.1∈capBoundaryRegion x d
  · have hA : ContMDiffAt NormalMetricModel 𝓘(ℝ,(ℝ × ℝ) →L[ℝ] NormalE2) ∞
        (fun q : NormalMetricSource x => capBoundaryNormalTransition x d q.1.1) q :=
      (capBoundaryNormalTransition_smoothAt x d q.1.1 hp).comp q
        (contMDiffAt_fst.fst)
    have hu := hA.clm_apply (contMDiffAt_fst.snd)
    have hv := hA.clm_apply contMDiffAt_snd
    have hi : ContMDiffAt NormalMetricModel 𝓘(ℝ,ℝ) ∞
        (fun q : NormalMetricSource x => inner ℝ (capBoundaryNormalTransition x d q.1.1 q.1.2)
          (capBoundaryNormalTransition x d q.1.1 q.2)) q :=
      (contDiff_inner : ContDiff ℝ ∞ (fun u : NormalE2 × NormalE2 => inner ℝ u.1 u.2)).contMDiff.contMDiffAt.comp q
        (hu.prodMk_space hv)
    exact ((contMDiffAt_const.sub (hweight q)).mul (hbase q)).add ((hweight q).mul hi)
  · have hn : q.1.1∉tsupport (capBoundaryWeight x d) :=
      fun h => hp (actualCapBoundaryCutoff_support x d h)
    have hzero : capBoundaryWeight x d=ᶠ[𝓝 q.1.1] 0 :=
      notMem_tsupport_iff_eventuallyEq.mp hn
    apply (hbase q).congr_of_eventuallyEq
    filter_upwards [hzero.comp_tendsto (continuous_fst.fst.continuousAt :
      ContinuousAt (fun q : NormalMetricSource x => q.1.1) q)] with r hr
    change capBoundaryWeight x d r.1.1=0 at hr
    simp only [capRelativeNormalMetric,hr,sub_zero,one_mul,zero_mul,add_zero]

theorem capRelativeNormalMetric_smooth (u v : ℝ × ℝ) :
    ContMDiff boundaryModel 𝓘(ℝ,ℝ) ∞ (fun p => capRelativeNormalMetric x d p u v) :=
  (capRelativeNormalMetric_joint_smooth x d).comp
    ((contMDiff_id.prodMk contMDiff_const).prodMk contMDiff_const)

theorem capRelativeNormalMetric_native_collar (q : CapCollarSource x d)
    (hq : q.2.val≤capNativeCollarWidth x d) (u v : NormalE2) :
    capRelativeNormalMetric x d (capCollarParameter x d q)
      (capBoundaryNormalInverse x d (capCollarParameter x d q) u)
      (capBoundaryNormalInverse x d (capCollarParameter x d q) v)=inner ℝ u v := by
  have hχ := capBoundaryOneRegion_one x d _ (capNativeCollarWidth_one x d q hq)
  simp only [capRelativeNormalMetric,hχ,sub_self,zero_mul,one_mul,zero_add,
    capBoundaryNormalInverse_right x d _ (capCollarParameter_mem_region x d q)]

#print axioms capRelativeNormalMetric_pos
#print axioms capRelativeNormalMetric_joint_smooth
#print axioms capRelativeNormalMetric_native_collar
end KnotHolonomy.ContractRevision20261109.SourceActualCapRelativeNormalMetric
