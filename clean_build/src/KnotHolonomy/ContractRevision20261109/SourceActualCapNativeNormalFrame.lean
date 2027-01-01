import KnotHolonomy.ContractRevision20261109.SourceActualCapNormalOrthonormalFrame

/-!
Read the generated global metric frame in the actual native boundary tube.
On the common closed collar its two columns are literally Euclidean
orthonormal. Their determinant has square one; no orientation is assumed.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
open Set Function Manifold Filter Topology
open scoped Topology Manifold ContDiff InnerProductSpace

namespace KnotHolonomy.ContractRevision20261109.SourceActualCapNativeNormalFrame
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013.FloerObjects KnotHolonomy.Geometry KnotHolonomy.Family
open SurfaceLocalGeometry
open SourceEndpointContracts SourceActualSeifertCap SourceActualCapNormalCharts
open SourceActualCapBoundaryNormal SourceActualCapAlignedBoundaryGerm SourceActualCapRelativeNormalMap
open SourceActualCapBallTube SourceActualCapIntrinsicCollar SourceActualCapBoundaryNormalTrivialization
open SourceActualCapNativeBoundaryGerm SourceActualCapRelativeNormalMetric SourceActualCapNormalOrthonormalFrame

theorem nativeNormal_inner (u v : NormalE2) :
    inner ℝ u v=u 0*v 0+u 1*v 1 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct,Fin.sum_univ_succ]
  ring

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)

def capNativeBoundaryFirst (q : CapCollarSource x d) : NormalE2 :=
  capBoundaryNormalTransition x d (capCollarParameter x d q)
    (capNormalUnitFirst x d (capCollarParameter x d q))

def capNativeBoundarySecond (q : CapCollarSource x d) : NormalE2 :=
  capBoundaryNormalTransition x d (capCollarParameter x d q)
    (capNormalUnitSecond x d (capCollarParameter x d q))

theorem capNativeBoundaryFirst_smooth :
    ContMDiff CapCollarModel 𝓘(ℝ,NormalE2) ∞ (capNativeBoundaryFirst x d) := by
  intro q
  have hA := (capBoundaryNormalTransition_smoothAt x d (capCollarParameter x d q)
    (capCollarParameter_mem_region x d q)).comp q (capCollarParameter_smooth x d q)
  exact hA.clm_apply ((capNormalUnitFirst_smooth x d).comp (capCollarParameter_smooth x d) q)

theorem capNativeBoundarySecond_smooth :
    ContMDiff CapCollarModel 𝓘(ℝ,NormalE2) ∞ (capNativeBoundarySecond x d) := by
  intro q
  have hA := (capBoundaryNormalTransition_smoothAt x d (capCollarParameter x d q)
    (capCollarParameter_mem_region x d q)).comp q (capCollarParameter_smooth x d q)
  exact hA.clm_apply ((capNormalUnitSecond_smooth x d).comp (capCollarParameter_smooth x d) q)

abbrev CapNativeClosedCollar := Circle × Icc (0 : ℝ) (capNativeCollarWidth x d)

def capNativeClosedCollarInclude (q : CapNativeClosedCollar x d) : CapCollarSource x d :=
  (q.1,⟨q.2.val,q.2.property.1,q.2.property.2.trans (capNativeCollarWidth_lt x d).le⟩)

theorem capNativeClosedCollarInclude_continuous : Continuous (capNativeClosedCollarInclude x d) :=
  continuous_fst.prodMk ((continuous_subtype_val.comp continuous_snd).subtype_mk _)

theorem capNativeClosedCollarInclude_depth (q : CapNativeClosedCollar x d) :
    (capNativeClosedCollarInclude x d q).2.val≤capNativeCollarWidth x d := q.2.property.2

def capNativeFrameFirst (q : CapNativeClosedCollar x d) : NormalE2 :=
  capNativeBoundaryFirst x d (capNativeClosedCollarInclude x d q)

def capNativeFrameSecond (q : CapNativeClosedCollar x d) : NormalE2 :=
  capNativeBoundarySecond x d (capNativeClosedCollarInclude x d q)

theorem capNativeFrameFirst_continuous : Continuous (capNativeFrameFirst x d) :=
  (capNativeBoundaryFirst_smooth x d).continuous.comp (capNativeClosedCollarInclude_continuous x d)

theorem capNativeFrameSecond_continuous : Continuous (capNativeFrameSecond x d) :=
  (capNativeBoundarySecond_smooth x d).continuous.comp (capNativeClosedCollarInclude_continuous x d)

theorem capNativeFrameFirst_inner (q : CapNativeClosedCollar x d) :
    inner ℝ (capNativeFrameFirst x d q) (capNativeFrameFirst x d q)=1 := by
  have hχ := capBoundaryOneRegion_one x d _ (capNativeCollarWidth_one x d
    (capNativeClosedCollarInclude x d q) (capNativeClosedCollarInclude_depth x d q))
  have h := capNormalUnitFirst_norm x d
    (capCollarParameter x d (capNativeClosedCollarInclude x d q))
  simpa only [capRelativeNormalMetric,hχ,sub_self,zero_mul,one_mul,zero_add,
    capNativeFrameFirst,capNativeBoundaryFirst] using h

theorem capNativeFrameSecond_inner (q : CapNativeClosedCollar x d) :
    inner ℝ (capNativeFrameSecond x d q) (capNativeFrameSecond x d q)=1 := by
  have hχ := capBoundaryOneRegion_one x d _ (capNativeCollarWidth_one x d
    (capNativeClosedCollarInclude x d q) (capNativeClosedCollarInclude_depth x d q))
  have h := capNormalUnitSecond_norm x d
    (capCollarParameter x d (capNativeClosedCollarInclude x d q))
  simpa only [capRelativeNormalMetric,hχ,sub_self,zero_mul,one_mul,zero_add,
    capNativeFrameSecond,capNativeBoundarySecond] using h

theorem capNativeFrame_orthogonal (q : CapNativeClosedCollar x d) :
    inner ℝ (capNativeFrameFirst x d q) (capNativeFrameSecond x d q)=0 := by
  have hχ := capBoundaryOneRegion_one x d _ (capNativeCollarWidth_one x d
    (capNativeClosedCollarInclude x d q) (capNativeClosedCollarInclude_depth x d q))
  have h := capNormalUnit_orthogonal x d
    (capCollarParameter x d (capNativeClosedCollarInclude x d q))
  simpa only [capRelativeNormalMetric,hχ,sub_self,zero_mul,one_mul,zero_add,
    capNativeFrameFirst,capNativeBoundaryFirst,capNativeFrameSecond,capNativeBoundarySecond] using h

def capNativeFrameDet (q : CapNativeClosedCollar x d) : ℝ :=
  (capNativeFrameFirst x d q) 0*(capNativeFrameSecond x d q) 1-
    (capNativeFrameFirst x d q) 1*(capNativeFrameSecond x d q) 0

theorem capNativeFrameDet_continuous : Continuous (capNativeFrameDet x d) := by
  have h0 : ∀ j : Fin 2, Continuous (fun q : CapNativeClosedCollar x d =>
      (capNativeFrameFirst x d q) j) := fun j =>
    (EuclideanSpace.proj j).continuous.comp (capNativeFrameFirst_continuous x d)
  have h1 : ∀ j : Fin 2, Continuous (fun q : CapNativeClosedCollar x d =>
      (capNativeFrameSecond x d q) j) := fun j =>
    (EuclideanSpace.proj j).continuous.comp (capNativeFrameSecond_continuous x d)
  exact ((h0 0).mul (h1 1)).sub ((h0 1).mul (h1 0))

theorem capNativeFrameDet_sq (q : CapNativeClosedCollar x d) : (capNativeFrameDet x d q)^2=1 := by
  have ha := capNativeFrameFirst_inner x d q
  have hb := capNativeFrameSecond_inner x d q
  have hab := capNativeFrame_orthogonal x d q
  rw [nativeNormal_inner] at ha hb hab
  have he : (capNativeFrameDet x d q)^2=
      ((capNativeFrameFirst x d q) 0*(capNativeFrameFirst x d q) 0+
        (capNativeFrameFirst x d q) 1*(capNativeFrameFirst x d q) 1)*
      ((capNativeFrameSecond x d q) 0*(capNativeFrameSecond x d q) 0+
        (capNativeFrameSecond x d q) 1*(capNativeFrameSecond x d q) 1)-
      ((capNativeFrameFirst x d q) 0*(capNativeFrameSecond x d q) 0+
        (capNativeFrameFirst x d q) 1*(capNativeFrameSecond x d q) 1)^2 := by
    unfold capNativeFrameDet
    ring
  rw [ha,hb] at he
  have hc : (capNativeFrameFirst x d q) 0*(capNativeFrameSecond x d q) 0+
      (capNativeFrameFirst x d q) 1*(capNativeFrameSecond x d q) 1=0 := by
    nlinarith [hab]
  rw [hc] at he
  norm_num at he ⊢
  exact he

#print axioms capNativeFrameFirst_inner
#print axioms capNativeFrameDet_sq
end KnotHolonomy.ContractRevision20261109.SourceActualCapNativeNormalFrame
