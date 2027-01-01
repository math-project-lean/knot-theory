import KnotHolonomy.ContractRevision20261109.SourceActualCapRelativeNormalMetric

/-!
An internally generated global orthonormal frame for the actual relative
normal metric. This supplies the metric part of the unitary normal charts;
the sign against the prescribed boundary meridian is kept separate.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
open Set Function Manifold Filter Topology
open scoped Topology Manifold ContDiff InnerProductSpace

namespace KnotHolonomy.ContractRevision20261109.SourceActualCapNormalOrthonormalFrame
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013.FloerObjects KnotHolonomy.Geometry KnotHolonomy.Family
open SurfaceLocalGeometry
open SourceEndpointContracts SourceActualSeifertCap SourceActualCapNormalCharts
open SourceActualCapRelativeNormalMetric

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)

def normalFirst : ℝ × ℝ := (1,0)
def normalSecond : ℝ × ℝ := (0,1)

def capNormalGramFirst (p : CapSurface x) : ℝ :=
  capRelativeNormalMetric x d p normalFirst normalFirst

def capNormalGramCross (p : CapSurface x) : ℝ :=
  capRelativeNormalMetric x d p normalFirst normalSecond

def capNormalGramResidual (p : CapSurface x) : ℝ × ℝ :=
  normalSecond-(capNormalGramCross x d p/capNormalGramFirst x d p) • normalFirst

def capNormalGramResidualSq (p : CapSurface x) : ℝ :=
  capRelativeNormalMetric x d p (capNormalGramResidual x d p) (capNormalGramResidual x d p)

theorem capNormalGramFirst_pos (p : CapSurface x) : 0<capNormalGramFirst x d p :=
  capRelativeNormalMetric_pos x d p normalFirst (by simp [normalFirst])

theorem capNormalGramResidual_second (p : CapSurface x) :
    (capNormalGramResidual x d p).2=1 := by
  change 1-(capNormalGramCross x d p/capNormalGramFirst x d p)*0=1
  ring

theorem capNormalGramResidual_ne_zero (p : CapSurface x) : capNormalGramResidual x d p≠0 := by
  intro he
  have h := congrArg Prod.snd he
  rw [capNormalGramResidual_second] at h
  norm_num at h

theorem capNormalGramResidualSq_pos (p : CapSurface x) : 0<capNormalGramResidualSq x d p :=
  capRelativeNormalMetric_pos x d p _ (capNormalGramResidual_ne_zero x d p)

theorem capNormalGramResidual_orthogonal (p : CapSurface x) :
    capRelativeNormalMetric x d p normalFirst (capNormalGramResidual x d p)=0 := by
  change (capRelativeNormalBilin x d p normalFirst)
    (normalSecond-(capNormalGramCross x d p/capNormalGramFirst x d p) • normalFirst)=0
  rw [map_sub,map_smul]
  change capNormalGramCross x d p-
    (capNormalGramCross x d p/capNormalGramFirst x d p)*capNormalGramFirst x d p=0
  field_simp [(capNormalGramFirst_pos x d p).ne']
  ring

theorem capNormalGramFirst_smooth : ContMDiff boundaryModel 𝓘(ℝ,ℝ) ∞ (capNormalGramFirst x d) :=
  capRelativeNormalMetric_smooth x d _ _

theorem capNormalGramCross_smooth : ContMDiff boundaryModel 𝓘(ℝ,ℝ) ∞ (capNormalGramCross x d) :=
  capRelativeNormalMetric_smooth x d _ _

theorem capNormalGramResidual_smooth :
    ContMDiff boundaryModel 𝓘(ℝ,ℝ × ℝ) ∞ (capNormalGramResidual x d) := by
  intro p
  have ha := (capNormalGramFirst_smooth x d p).inv₀ (capNormalGramFirst_pos x d p).ne'
  exact contMDiffAt_const.sub (((capNormalGramCross_smooth x d p).mul ha).smul contMDiffAt_const)

theorem capNormalGramResidualSq_smooth :
    ContMDiff boundaryModel 𝓘(ℝ,ℝ) ∞ (capNormalGramResidualSq x d) := by
  exact (capRelativeNormalMetric_joint_smooth x d).comp
    ((contMDiff_id.prodMk (capNormalGramResidual_smooth x d)).prodMk
      (capNormalGramResidual_smooth x d))

def capNormalUnitFirst (p : CapSurface x) : ℝ × ℝ :=
  (Real.sqrt (capNormalGramFirst x d p))⁻¹ • normalFirst

def capNormalUnitSecond (p : CapSurface x) : ℝ × ℝ :=
  (Real.sqrt (capNormalGramResidualSq x d p))⁻¹ • capNormalGramResidual x d p

theorem capNormalUnitFirst_smooth :
    ContMDiff boundaryModel 𝓘(ℝ,ℝ × ℝ) ∞ (capNormalUnitFirst x d) := by
  intro p
  have hs := (Real.contDiffAt_sqrt (capNormalGramFirst_pos x d p).ne').comp_contMDiffAt
    (capNormalGramFirst_smooth x d p)
  exact (hs.inv₀ (Real.sqrt_pos.mpr (capNormalGramFirst_pos x d p)).ne').smul contMDiffAt_const

theorem capNormalUnitSecond_smooth :
    ContMDiff boundaryModel 𝓘(ℝ,ℝ × ℝ) ∞ (capNormalUnitSecond x d) := by
  intro p
  have hs := (Real.contDiffAt_sqrt (capNormalGramResidualSq_pos x d p).ne').comp_contMDiffAt
    (capNormalGramResidualSq_smooth x d p)
  exact (hs.inv₀ (Real.sqrt_pos.mpr (capNormalGramResidualSq_pos x d p)).ne').smul
    (capNormalGramResidual_smooth x d p)

theorem capNormalUnitFirst_norm (p : CapSurface x) :
    capRelativeNormalMetric x d p (capNormalUnitFirst x d p) (capNormalUnitFirst x d p)=1 := by
  rw [capNormalUnitFirst,capRelativeNormalMetric_smul_left,capRelativeNormalMetric_smul_right]
  change (Real.sqrt (capNormalGramFirst x d p))⁻¹*
    ((Real.sqrt (capNormalGramFirst x d p))⁻¹*capNormalGramFirst x d p)=1
  have hs := Real.sq_sqrt (capNormalGramFirst_pos x d p).le
  have hn := (Real.sqrt_pos.mpr (capNormalGramFirst_pos x d p)).ne'
  field_simp
  nlinarith

theorem capNormalUnitSecond_norm (p : CapSurface x) :
    capRelativeNormalMetric x d p (capNormalUnitSecond x d p) (capNormalUnitSecond x d p)=1 := by
  rw [capNormalUnitSecond,capRelativeNormalMetric_smul_left,capRelativeNormalMetric_smul_right]
  change (Real.sqrt (capNormalGramResidualSq x d p))⁻¹*
    ((Real.sqrt (capNormalGramResidualSq x d p))⁻¹*capNormalGramResidualSq x d p)=1
  have hs := Real.sq_sqrt (capNormalGramResidualSq_pos x d p).le
  have hn := (Real.sqrt_pos.mpr (capNormalGramResidualSq_pos x d p)).ne'
  field_simp
  nlinarith

theorem capNormalUnit_orthogonal (p : CapSurface x) :
    capRelativeNormalMetric x d p (capNormalUnitFirst x d p) (capNormalUnitSecond x d p)=0 := by
  rw [capNormalUnitFirst,capNormalUnitSecond,capRelativeNormalMetric_smul_left,
    capRelativeNormalMetric_smul_right,capNormalGramResidual_orthogonal]
  ring

def capNormalOrthonormalMap (p : CapSurface x) : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ) where
  toFun z := z.1 • capNormalUnitFirst x d p+z.2 • capNormalUnitSecond x d p
  map_add' := by intro u v; simp only [Prod.fst_add,Prod.snd_add,add_smul]; abel
  map_smul' := by
    intro c z
    change (c*z.1) • capNormalUnitFirst x d p+(c*z.2) • capNormalUnitSecond x d p=
      c • (z.1 • capNormalUnitFirst x d p+z.2 • capNormalUnitSecond x d p)
    rw [smul_add,mul_smul,mul_smul]

theorem capNormalOrthonormalMap_metric (p : CapSurface x) (u v : ℝ × ℝ) :
    capRelativeNormalMetric x d p (capNormalOrthonormalMap x d p u)
      (capNormalOrthonormalMap x d p v)=normalCoordinateDot u v := by
  change capRelativeNormalMetric x d p
    (u.1 • capNormalUnitFirst x d p+u.2 • capNormalUnitSecond x d p)
    (v.1 • capNormalUnitFirst x d p+v.2 • capNormalUnitSecond x d p)=_
  rw [capRelativeNormalMetric_add_left]
  simp only [capRelativeNormalMetric_smul_left,capRelativeNormalMetric_add_right,
    capRelativeNormalMetric_smul_right,capNormalUnitFirst_norm,capNormalUnitSecond_norm,
    capNormalUnit_orthogonal,capRelativeNormalMetric_symm x d p (capNormalUnitSecond x d p)
      (capNormalUnitFirst x d p),mul_one,mul_zero,add_zero,zero_add,normalCoordinateDot]
  ring

theorem capNormalOrthonormalMap_bijective (p : CapSurface x) :
    Bijective (capNormalOrthonormalMap x d p) := by
  have hi : Injective (capNormalOrthonormalMap x d p) := by
    apply LinearMap.ker_eq_bot.mp
    rw [LinearMap.ker_eq_bot']
    intro u hu
    by_contra hn
    have hm := capNormalOrthonormalMap_metric x d p u u
    rw [hu] at hm
    have hz : capRelativeNormalMetric x d p 0 0=0 :=
      (capRelativeNormalBilin x d p 0).map_zero
    rw [hz] at hm
    exact (normalCoordinateDot_pos u hn).ne' hm.symm
  exact ⟨hi,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hi⟩

def capNormalOrthonormalCoordinates (p : CapSurface x) : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) :=
  (LinearEquiv.ofBijective (capNormalOrthonormalMap x d p)
    (capNormalOrthonormalMap_bijective x d p)).toContinuousLinearEquiv

theorem capNormalOrthonormalMap_joint_smooth :
    ContMDiff (boundaryModel.prod 𝓘(ℝ,ℝ × ℝ)) 𝓘(ℝ,ℝ × ℝ) ∞
      (fun q : CapSurface x × (ℝ × ℝ) => capNormalOrthonormalMap x d q.1 q.2) := by
  have hf : ContMDiff (boundaryModel.prod 𝓘(ℝ,ℝ × ℝ)) 𝓘(ℝ,ℝ × ℝ) ∞
      (fun q : CapSurface x × (ℝ × ℝ) => capNormalUnitFirst x d q.1) :=
    (capNormalUnitFirst_smooth x d).comp contMDiff_fst
  have hs : ContMDiff (boundaryModel.prod 𝓘(ℝ,ℝ × ℝ)) 𝓘(ℝ,ℝ × ℝ) ∞
      (fun q : CapSurface x × (ℝ × ℝ) => capNormalUnitSecond x d q.1) :=
    (capNormalUnitSecond_smooth x d).comp contMDiff_fst
  have h0 : ContMDiff (boundaryModel.prod 𝓘(ℝ,ℝ × ℝ)) 𝓘(ℝ,ℝ) ∞
      (fun q : CapSurface x × (ℝ × ℝ) => q.2.1) :=
    (contDiff_fst.contMDiff).comp contMDiff_snd
  have h1 : ContMDiff (boundaryModel.prod 𝓘(ℝ,ℝ × ℝ)) 𝓘(ℝ,ℝ) ∞
      (fun q : CapSurface x × (ℝ × ℝ) => q.2.2) :=
    (contDiff_snd.contMDiff).comp contMDiff_snd
  exact (h0.smul hf).add (h1.smul hs)

#print axioms capNormalOrthonormalMap_metric
#print axioms capNormalOrthonormalCoordinates
#print axioms capNormalOrthonormalMap_joint_smooth
end KnotHolonomy.ContractRevision20261109.SourceActualCapNormalOrthonormalFrame
