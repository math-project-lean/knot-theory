import KnotHolonomy.ContractRevision20261109.SourceActualCapNativeNormalOrientation

/-!
The global normal metric frame is made positive in the literal native
boundary coordinates by the internally proved constant sign. Its forward
and inverse fiber maps are globally smooth, and give a genuine diffeomorphism
of the original normal-coordinate carrier. No base cap is replaced.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
open Set Function Manifold Filter Topology
open scoped Topology Manifold ContDiff InnerProductSpace

namespace KnotHolonomy.ContractRevision20261109.SourceActualCapPositiveNormalCoordinates
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013.FloerObjects KnotHolonomy.Geometry KnotHolonomy.Family
open SurfaceLocalGeometry
open SourceEndpointContracts SourceActualSeifertCap SourceActualCapNormalCharts
open SourceActualCapBoundaryNormal SourceActualCapUniformInjectivity SourceActualCapIntrinsicCollar
open SourceActualCapRelativeNormalMetric SourceActualCapNormalOrthonormalFrame
open SourceActualCapNativeNormalFrame SourceActualCapNativeNormalOrientation

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)

def capPositiveNormalFrame (p : CapSurface x) : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (capNormalUnitFirst x d p)+
    (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (capPositiveNormalSecond x d p)

theorem capPositiveNormalFrame_apply (p : CapSurface x) (z : ℝ × ℝ) :
    capPositiveNormalFrame x d p z=z.1 • capNormalUnitFirst x d p+
      z.2 • capPositiveNormalSecond x d p := rfl

theorem capPositiveNormalFrame_metric (p : CapSurface x) (u v : ℝ × ℝ) :
    capRelativeNormalMetric x d p (capPositiveNormalFrame x d p u)
      (capPositiveNormalFrame x d p v)=normalCoordinateDot u v := by
  rw [capPositiveNormalFrame_apply,capPositiveNormalFrame_apply,
    capRelativeNormalMetric_add_left]
  simp only [capRelativeNormalMetric_smul_left,capRelativeNormalMetric_add_right,
    capRelativeNormalMetric_smul_right,capNormalUnitFirst_norm,capPositiveNormalSecond_norm,
    capPositiveNormal_orthogonal,capRelativeNormalMetric_symm x d p (capPositiveNormalSecond x d p)
      (capNormalUnitFirst x d p),mul_one,mul_zero,add_zero,zero_add,normalCoordinateDot]
  ring

theorem capPositiveNormalFrame_bijective (p : CapSurface x) :
    Bijective (capPositiveNormalFrame x d p) := by
  have hi : Injective (capPositiveNormalFrame x d p) := by
    apply LinearMap.ker_eq_bot.mp
    rw [LinearMap.ker_eq_bot']
    intro u hu
    change capPositiveNormalFrame x d p u=0 at hu
    by_contra hn
    have hm := capPositiveNormalFrame_metric x d p u u
    rw [hu] at hm
    have hz : capRelativeNormalMetric x d p 0 0=0 :=
      (capRelativeNormalBilin x d p 0).map_zero
    rw [hz] at hm
    exact (normalCoordinateDot_pos u hn).ne' hm.symm
  exact ⟨hi,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hi⟩

theorem capPositiveNormalFrame_isInvertible (p : CapSurface x) :
    (capPositiveNormalFrame x d p).IsInvertible :=
  ⟨(LinearEquiv.ofBijective (capPositiveNormalFrame x d p).toLinearMap
    (capPositiveNormalFrame_bijective x d p)).toContinuousLinearEquiv,rfl⟩

theorem capPositiveNormalFrame_smooth :
    ContMDiff boundaryModel 𝓘(ℝ,(ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) ∞ (capPositiveNormalFrame x d) := by
  have h1 := ((ContinuousLinearMap.smulRightL ℝ (ℝ × ℝ) (ℝ × ℝ))
    (ContinuousLinearMap.fst ℝ ℝ ℝ)).contDiff.contMDiff.comp (capNormalUnitFirst_smooth x d)
  have h2 := ((ContinuousLinearMap.smulRightL ℝ (ℝ × ℝ) (ℝ × ℝ))
    (ContinuousLinearMap.snd ℝ ℝ ℝ)).contDiff.contMDiff.comp (capPositiveNormalSecond_smooth x d)
  exact h1.add h2

def capPositiveNormalInverse (p : CapSurface x) : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  (capPositiveNormalFrame x d p).inverse

theorem capPositiveNormalInverse_left (p : CapSurface x) (z : ℝ × ℝ) :
    capPositiveNormalInverse x d p (capPositiveNormalFrame x d p z)=z :=
  (capPositiveNormalFrame_isInvertible x d p).inverse_apply_self z

theorem capPositiveNormalInverse_right (p : CapSurface x) (z : ℝ × ℝ) :
    capPositiveNormalFrame x d p (capPositiveNormalInverse x d p z)=z := by
  rcases (capPositiveNormalFrame_bijective x d p).2 z with ⟨u,rfl⟩
  rw [capPositiveNormalInverse_left]

theorem capPositiveNormalInverse_smooth :
    ContMDiff boundaryModel 𝓘(ℝ,(ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) ∞ (capPositiveNormalInverse x d) := by
  intro p
  exact (SourceSmoothLinearInverse.invertibleLinearInverse_contDiffAt
    (capPositiveNormalFrame_isInvertible x d p)).contMDiffAt.comp p
      (capPositiveNormalFrame_smooth x d p)

def capPositiveNormalDiffeomorph :
    Diffeomorph (boundaryModel.prod 𝓘(ℝ,ℝ × ℝ)) (boundaryModel.prod 𝓘(ℝ,ℝ × ℝ))
      (CapNormalSource x) (CapNormalSource x) ∞ where
  toEquiv := {
    toFun := fun q => (q.1,capPositiveNormalFrame x d q.1 q.2)
    invFun := fun q => (q.1,capPositiveNormalInverse x d q.1 q.2)
    left_inv := fun q => Prod.ext rfl (capPositiveNormalInverse_left x d q.1 q.2)
    right_inv := fun q => Prod.ext rfl (capPositiveNormalInverse_right x d q.1 q.2) }
  contMDiff_toFun := contMDiff_fst.prodMk
    (((capPositiveNormalFrame_smooth x d).comp contMDiff_fst).clm_apply contMDiff_snd)
  contMDiff_invFun := contMDiff_fst.prodMk
    (((capPositiveNormalInverse_smooth x d).comp contMDiff_fst).clm_apply contMDiff_snd)

theorem capPositiveNormalFrame_native (q : CapNativeClosedCollar x d) (z : ℝ × ℝ) :
    capBoundaryNormalTransition x d
      (capCollarParameter x d (capNativeClosedCollarInclude x d q))
      (capPositiveNormalFrame x d
        (capCollarParameter x d (capNativeClosedCollarInclude x d q)) z)=
      z.1 • capNativeFrameFirst x d q+z.2 • capNativePositiveSecond x d q := by
  rw [capPositiveNormalFrame_apply,map_add,map_smul,map_smul,
    ←capNativePositiveSecond_actual]
  rfl

#print axioms capPositiveNormalFrame_metric
#print axioms capPositiveNormalDiffeomorph
#print axioms capPositiveNormalFrame_native
end KnotHolonomy.ContractRevision20261109.SourceActualCapPositiveNormalCoordinates
