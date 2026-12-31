import KnotHolonomy.Dots.SharedGeometry
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.LinearAlgebra.Orientation

/-! B4386 research only. A new direct Euclidean regular normal projector on
the SAME immersed disk. Unlike a proper-transform frame or arbitrary boundary
normal, the tangent operator is fderiv d.map at each actual original source
point. This reconstructs the first elementary geometry obligation using
current stock linear-calculus APIs; it is not an old module rebuild. -/
noncomputable section
open Set Function Filter Topology
open scoped ContDiff InnerProductSpace
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

namespace KnotHolonomy.ProofExecution20261113.OriginalImmersedDiskHasItsActualPositiveRadialNormalFrame


private def adjointR : (E2 →L[ℝ] E4) → E4 →L[ℝ] E2 :=
  ContinuousLinearMap.adjoint
private theorem adjointR_smooth : ContDiff ℝ ∞ adjointR := by
  let L : (E2 →L[ℝ] E4) →L[ℝ] E4 →L[ℝ] E2 :=
    ContinuousLinearMap.adjoint.toContinuousLinearEquiv.toContinuousLinearMap
  exact L.contDiff

private def tangent {K : Representative} (d : ImmersedDisk K) (p : E2) : E2 →L[ℝ] E4 :=
  fderiv ℝ d.map p
private def gram {K : Representative} (d : ImmersedDisk K) (p:E2) : E2 →L[ℝ] E2 :=
  (adjointR (tangent d p)).comp (tangent d p)
private theorem gram_inv {K : Representative} (d : ImmersedDisk K) (p:E2) (hp:p∈closedD2) :
    (gram d p).IsInvertible := by
  have h : Injective (gram d p) := by
    exact (ContinuousLinearMap.adjoint_comp_self_injective_iff (tangent d p)).mpr (d.regular p hp)
  exact ⟨(LinearEquiv.ofBijective (gram d p).toLinearMap
    ⟨h,LinearMap.surjective_of_injective (f := (gram d p).toLinearMap) h⟩).toContinuousLinearEquiv,rfl⟩

/-- The literal orthogonal complement projection: no quotient, normal
framing, section, Euler degree or collar geometry assumed. -/
private def physicalProjection {K : Representative} (d : ImmersedDisk K) (p:E2) : E4 →L[ℝ] E4 :=
  ContinuousLinearMap.id ℝ E4 - (tangent d p).comp
    ((gram d p).inverse.comp (adjointR (tangent d p)))

private theorem tangent_smooth {K : Representative} (d : ImmersedDisk K) :
    ContDiff ℝ ∞ (tangent d) := d.smooth.fderiv_right (by simp)

/-- Smoothness at every actual original closed-disk point, including its
boundary (the given ambient extension removes boundary chart issues). -/
private theorem physicalProjection_smoothAt {K : Representative} (d : ImmersedDisk K) (p:E2)
    (hp:p∈closedD2) : ContDiffAt ℝ ∞ (physicalProjection d) p := by
  have hA := tangent_smooth d
  have hAdj := adjointR_smooth.comp hA
  have hG : ContDiff ℝ ∞ (gram d) := hAdj.clm_comp hA
  have hI : ContDiffAt ℝ ∞ (fun p => (gram d p).inverse) p :=
    (gram_inv d p hp).contDiffAt_map_inverse.comp p hG.contDiffAt
  exact contDiffAt_const.sub (hA.contDiffAt.clm_comp (hI.clm_comp hAdj.contDiffAt))

private theorem projection_normal {K : Representative} (d : ImmersedDisk K) (p:E2)
    (hp:p∈closedD2) (v:E4) : adjointR (tangent d p) (physicalProjection d p v)=0 := by
  change adjointR (tangent d p) (v - tangent d p ((gram d p).inverse (adjointR (tangent d p) v)))=0
  rw [map_sub]
  change adjointR (tangent d p) v - gram d p ((gram d p).inverse (adjointR (tangent d p) v))=0
  rw [(gram_inv d p hp).self_apply_inverse,sub_self]

private theorem projection_orthogonal {K : Representative} (d : ImmersedDisk K) (p:E2)
    (hp:p∈closedD2) (v:E4) : physicalProjection d p v∈(LinearMap.range (tangent d p).toLinearMap)ᗮ := by
  apply ((LinearMap.range (tangent d p).toLinearMap).mem_orthogonal _).mpr
  rintro _ ⟨x,rfl⟩
  change inner ℝ ((tangent d p) x) (physicalProjection d p v)=0
  rw [real_inner_comm,← (tangent d p).adjoint_inner_left]
  change inner ℝ (adjointR (tangent d p) (physicalProjection d p v)) x=0
  rw [projection_normal d p hp,inner_zero_left]

private theorem projection_fixed {K : Representative} (d : ImmersedDisk K) (p:E2) (v:E4)
    (h:adjointR (tangent d p) v=0) : physicalProjection d p v=v := by
  change v - tangent d p ((gram d p).inverse (adjointR (tangent d p) v))=v
  rw [h,map_zero,map_zero,sub_zero]

private theorem projection_idempotent {K : Representative} (d : ImmersedDisk K) (p:E2)
    (hp:p∈closedD2) (v:E4) : physicalProjection d p (physicalProjection d p v)=physicalProjection d p v :=
  projection_fixed d p _ (projection_normal d p hp v)

/-- Each sufficiently close new projector is injective on the actual old
normal plane.  This is the quantitative finite radial transport mechanism. -/
private theorem closeProjection_injective_on_previous {K : Representative} (d:ImmersedDisk K)
    (p q:E2) (hclose:‖physicalProjection d q - physicalProjection d p‖<1)
    (v:E4) (hv:physicalProjection d p v=v) (hz:physicalProjection d q v=0) : v=0 := by
  have h := (physicalProjection d q - physicalProjection d p).le_opNorm v
  rw [sub_apply,hv,hz,zero_sub,norm_neg] at h
  by_contra hn
  have hv' := norm_pos_iff.mpr hn
  nlinarith


private abbrev Disk := ↥closedD2
private def normalPlane {K:Representative} (d:ImmersedDisk K) (p:E2) : Submodule ℝ E4 :=
  (LinearMap.range (tangent d p).toLinearMap)ᗮ

private theorem projection_fixes_normalPlane {K:Representative} (d:ImmersedDisk K) (p:E2)
    (v:E4) (hv:v∈normalPlane d p) : physicalProjection d p v=v := by
  apply projection_fixed
  change v∈(tangent d p).rangeᗮ at hv
  rw [(tangent d p).orthogonal_range] at hv
  exact hv

private theorem normalPlane_rank {K:Representative} (d:ImmersedDisk K) (p:E2) (hp:p∈closedD2) :
    Module.finrank ℝ (normalPlane d p)=2 := by
  let T := LinearMap.range (tangent d p).toLinearMap
  have ht : Module.finrank ℝ T=2 := by
    change Module.finrank ℝ (LinearMap.range (fderiv ℝ d.map p).toLinearMap)=2
    rw [LinearMap.finrank_range_of_inj (d.regular p hp)]
    simp [E2]
  have hquot := T.finrank_quotient_add_finrank
  rw [ht] at hquot
  have h4 : Module.finrank ℝ E4=4 := by simp [E4]
  rw [h4] at hquot
  have h := T.quotientEquivOrthogonal.toLinearEquiv.finrank_eq
  change Module.finrank ℝ (E4 ⧸ T)=Module.finrank ℝ (normalPlane d p) at h
  omega

private def radialParameter (n k:ℕ) : ℝ := min ((k:ℝ)/(n+1:ℝ)) 1
private theorem parameter_bounds (n k:ℕ) : 0≤radialParameter n k ∧ radialParameter n k≤1 :=
  ⟨le_min (by positivity) zero_le_one,min_le_right _ _⟩
private theorem parameter_eq (n k:ℕ) (hk:k≤n+1) :
    radialParameter n k=(k:ℝ)/(n+1:ℝ) :=
  min_eq_left ((div_le_one (by positivity : (0:ℝ)<n+1)).mpr (by exact_mod_cast hk))
private theorem parameter_zero (n:ℕ) : radialParameter n 0=0 := by simp [radialParameter]
private theorem parameter_last (n:ℕ) : radialParameter n (n+1)=1 := by
  rw [parameter_eq n (n+1) le_rfl]
  push_cast
  exact div_self (by positivity)
private theorem diskNorm (p:Disk) : ‖(p:E2)‖≤1 := by
  simpa only [closedD2,Metric.mem_closedBall,dist_zero_right] using p.property
private def radialPoint (n k:ℕ) (p:E2) : E2 := radialParameter n k • p
private theorem radial_mem (n k:ℕ) (p:E2) (hp:p∈closedD2) : radialPoint n k p∈closedD2 := by
  rw [radialPoint,closedD2,Metric.mem_closedBall,dist_zero_right,norm_smul,
    Real.norm_of_nonneg (parameter_bounds n k).1]
  simpa using mul_le_mul (parameter_bounds n k).2 (diskNorm ⟨p,hp⟩) (norm_nonneg _) zero_le_one
private theorem radial_smooth (n k:ℕ) : ContDiff ℝ ∞ (radialPoint n k) := by
  exact (contDiff_const (c:=radialParameter n k)).smul (contDiff_id : ContDiff ℝ ∞ (id:E2→E2))
private theorem step_dist (n k:ℕ) (p:Disk) (hk:k≤n) :
    dist (radialPoint n (k+1) p) (radialPoint n k p) ≤ 1/(n+1:ℝ) := by
  rw [radialPoint,radialPoint,dist_eq_norm,← sub_smul,norm_smul,Real.norm_eq_abs]
  have ht : radialParameter n (k+1)-radialParameter n k=1/(n+1:ℝ) := by
    rw [parameter_eq n (k+1) (Nat.add_le_add_right hk 1),
      parameter_eq n k (hk.trans (Nat.le_succ n))]
    push_cast; ring
  rw [ht,abs_of_pos (by positivity : 0<1/(n+1:ℝ))]
  simpa using mul_le_mul_of_nonneg_left (diskNorm p) (by positivity : 0≤1/(n+1:ℝ))

/-- One finite physical radial subdivision valid on the entire actual disk. -/
private theorem exists_actual_radial_subdivision {K:Representative} (d:ImmersedDisk K) :
    ∃ n:ℕ, ∀ p:E2, p∈closedD2 → ∀ k:ℕ, k≤n →
      ‖physicalProjection d (radialPoint n (k+1) p)-
        physicalProjection d (radialPoint n k p)‖<1 := by
  let : CompactSpace Disk := isCompact_iff_compactSpace.mp (isCompact_closedBall (0:E2) 1)
  have hc : Continuous (fun p:Disk => physicalProjection d p) := by
    apply continuous_iff_continuousAt.mpr
    intro p
    exact (physicalProjection_smoothAt d p p.property).continuousAt.comp
      continuous_subtype_val.continuousAt
  have hu := CompactSpace.uniformContinuous_of_continuous hc
  obtain ⟨δ,hδ,hbound⟩ := Metric.uniformContinuous_iff.mp hu 1 zero_lt_one
  obtain ⟨n,hn⟩ := exists_nat_one_div_lt hδ
  refine ⟨n,?_⟩
  intro p hp k hk
  let x:Disk := ⟨radialPoint n (k+1) p,radial_mem n (k+1) p hp⟩
  let y:Disk := ⟨radialPoint n k p,radial_mem n k p hp⟩
  have hxy : dist x y < δ := lt_of_le_of_lt (step_dist n k ⟨p,hp⟩ hk) hn
  simpa only [dist_eq_norm] using hbound hxy

private def subdiv {K:Representative} (d:ImmersedDisk K) : ℕ :=
  Classical.choose (exists_actual_radial_subdivision d)
private theorem subdiv_bound {K:Representative} (d:ImmersedDisk K) (p:E2) (hp:p∈closedD2)
    (k:ℕ) (hk:k≤subdiv d) :
    ‖physicalProjection d (radialPoint (subdiv d) (k+1) p)-
      physicalProjection d (radialPoint (subdiv d) k p)‖<1 :=
  Classical.choose_spec (exists_actual_radial_subdivision d) p hp k hk

private def centerEquiv {K:Representative} (d:ImmersedDisk K) : E2 ≃L[ℝ] normalPlane d 0 :=
  (LinearEquiv.ofFinrankEq E2 (normalPlane d 0) (by
    rw [normalPlane_rank d 0 (by simp [closedD2])]; simp [E2])).toContinuousLinearEquiv
private def centerFrame {K:Representative} (d:ImmersedDisk K) : E2 →L[ℝ] E4 :=
  (normalPlane d 0).subtypeL.comp (centerEquiv d).toContinuousLinearMap

/-- The literal finite radial ordered projection product, defined over E2
using its actual ambient extension, not only on an abstract disk carrier. -/
private def transport {K:Representative} (d:ImmersedDisk K) : ℕ → E2 → E2 →L[ℝ] E4
  | 0,_ => centerFrame d
  | k+1,p => (physicalProjection d (radialPoint (subdiv d) (k+1) p)).comp (transport d k p)

private theorem transport_normal {K:Representative} (d:ImmersedDisk K) (k:ℕ) (p:E2)
    (hp:p∈closedD2) (v:E2) : transport d k p v ∈ normalPlane d (radialPoint (subdiv d) k p) := by
  cases k with
  | zero =>
    simp only [radialPoint,parameter_zero,zero_smul]
    exact (centerEquiv d v).property
  | succ k =>
    exact projection_orthogonal d _ (radial_mem _ _ p hp) _

private theorem transport_smoothAt {K:Representative} (d:ImmersedDisk K) (k:ℕ) (p:E2)
    (hp:p∈closedD2) : ContDiffAt ℝ ∞ (transport d k) p := by
  induction k with
  | zero => exact contDiffAt_const
  | succ k ih =>
    exact ((physicalProjection_smoothAt d _ (radial_mem _ _ p hp)).comp p
      (radial_smooth _ _).contDiffAt).clm_comp ih

private theorem transport_injective {K:Representative} (d:ImmersedDisk K) (k:ℕ)
    (hk:k≤subdiv d+1) (p:E2) (hp:p∈closedD2) : Injective (transport d k p) := by
  induction k with
  | zero => exact Subtype.val_injective.comp (centerEquiv d).injective
  | succ k ih =>
    have hi := ih (k.le_succ.trans hk)
    intro v w h
    have hn : transport d k p (v-w) ∈ normalPlane d (radialPoint (subdiv d) k p) :=
      transport_normal d k p hp (v-w)
    have hz : physicalProjection d (radialPoint (subdiv d) (k+1) p)
        (transport d k p (v-w))=0 := by
      rw [map_sub,map_sub,sub_eq_zero]
      exact h
    have hzero := closeProjection_injective_on_previous d _ _
      (subdiv_bound d p hp k (Nat.le_of_succ_le_succ hk)) _
      (projection_fixes_normalPlane d _ _ hn) hz
    apply sub_eq_zero.mp
    apply hi
    simpa only [map_zero] using hzero

/-- Actual global transported physical normal frame. -/
private def frame {K:Representative} (d:ImmersedDisk K) (p:E2) : E2 →L[ℝ] E4 :=
  transport d (subdiv d+1) p

private theorem frame_smoothAt {K:Representative} (d:ImmersedDisk K) (p:E2) (hp:p∈closedD2) :
    ContDiffAt ℝ ∞ (frame d) p := transport_smoothAt d _ p hp
private theorem frame_normal {K:Representative} (d:ImmersedDisk K) (p:E2) (hp:p∈closedD2) (v:E2) :
    frame d p v∈normalPlane d p := by
  simpa only [frame,radialPoint,parameter_last,one_smul] using transport_normal d (subdiv d+1) p hp v
private theorem frame_injective {K:Representative} (d:ImmersedDisk K) (p:E2) (hp:p∈closedD2) :
    Injective (frame d p) := transport_injective d _ le_rfl p hp

private def frameL {K:Representative} (d:ImmersedDisk K) (p:E2) (hp:p∈closedD2) :
    E2 →ₗ[ℝ] normalPlane d p :=
  (frame d p).toLinearMap.codRestrict _ (frame_normal d p hp)

private theorem frame_bijective_normal {K:Representative} (d:ImmersedDisk K) (p:E2) (hp:p∈closedD2) :
    Bijective (frameL d p hp) := by
  have hi : Injective (frameL d p hp) := fun _ _ h => frame_injective d p hp (congrArg Subtype.val h)
  refine ⟨hi,?_⟩
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (by rw [normalPlane_rank d p hp]; simp [E2])).mp hi

private def frameEquiv {K:Representative} (d:ImmersedDisk K) (p:E2) (hp:p∈closedD2) :
    E2 ≃L[ℝ] normalPlane d p :=
  (LinearEquiv.ofBijective (frameL d p hp) (frame_bijective_normal d p hp)).toContinuousLinearEquiv

private theorem frame_equiv_physical {K:Representative} (d:ImmersedDisk K) (p:E2) (hp:p∈closedD2) (v:E2) :
    (frameEquiv d p hp v:E4)=frame d p v := rfl

private def fstBlock : E4 →L[ℝ] E2 :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi (fun i:Fin 2 => (EuclideanSpace.proj (Fin.castAdd 2 i) : E4→L[ℝ] ℝ)))
private def sndBlock : E4 →L[ℝ] E2 :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi (fun i:Fin 2 => (EuclideanSpace.proj (Fin.natAdd 2 i) : E4→L[ℝ] ℝ)))
private theorem block_injective (v w:E4) (h₁:fstBlock v=fstBlock w) (h₂:sndBlock v=sndBlock w) : v=w := by
  ext i
  fin_cases i
  · exact congrArg (fun x:E2=>x 0) h₁
  · exact congrArg (fun x:E2=>x 1) h₁
  · exact congrArg (fun x:E2=>x 0) h₂
  · exact congrArg (fun x:E2=>x 1) h₂
private theorem projection_kills_tangent {K:Representative} (d:ImmersedDisk K) (p:E2) (hp:p∈closedD2) (v:E2) :
    physicalProjection d p (tangent d p v)=0 := by
  change tangent d p v - tangent d p ((gram d p).inverse (gram d p v))=0
  rw [(gram_inv d p hp).inverse_apply_self,sub_self]
private def allColumns {K:Representative} (d:ImmersedDisk K) (p:E2) : E4→L[ℝ] E4 :=
  (tangent d p).comp fstBlock + (frame d p).comp sndBlock
private theorem allColumns_bij {K:Representative} (d:ImmersedDisk K) (p:E2) (hp:p∈closedD2) :
    Bijective (allColumns d p) := by
  have hi : Injective (allColumns d p) := by
    intro v w h
    change tangent d p (fstBlock v)+frame d p (sndBlock v)=
      tangent d p (fstBlock w)+frame d p (sndBlock w) at h
    have hc := congrArg (physicalProjection d p) h
    simp only [map_add,projection_kills_tangent d p hp,
      projection_fixes_normalPlane d p _ (frame_normal d p hp _),zero_add] at hc
    have hs := frame_injective d p hp hc
    rw [hs] at h
    exact block_injective v w (d.regular p hp (add_right_cancel h)) hs
  exact ⟨hi,LinearMap.surjective_of_injective (f:=(allColumns d p).toLinearMap) hi⟩
private def allColumnsEquiv {K:Representative} (d:ImmersedDisk K) (p:E2) (hp:p∈closedD2) :
    E4≃ₗ[ℝ] E4 := LinearEquiv.ofBijective (allColumns d p).toLinearMap (allColumns_bij d p hp)

private def b4 : Module.Basis (Fin 4) ℝ E4 := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
private def orientedMatrix {K:Representative} (d:ImmersedDisk K) (p:E2) (F:E2→L[ℝ] E4) :
    Matrix (Fin 4) (Fin 4) ℝ :=
  fun i j => (![tangent d p (basis2 0),tangent d p (basis2 1),F (basis2 0),F (basis2 1)] : Fin 4→E4) j i
private theorem allColumns_eq_vector {K:Representative} (d:ImmersedDisk K) (p:E2) (j:Fin 4) :
    allColumns d p (b4 j) = (![tangent d p (basis2 0),tangent d p (basis2 1),
      frame d p (basis2 0),frame d p (basis2 1)] : Fin 4→E4) j := by
  have h₁ : fstBlock (b4 0)=basis2 0 := by ext i; fin_cases i <;> simp [fstBlock,b4,basis2]
  have h₂ : fstBlock (b4 1)=basis2 1 := by ext i; fin_cases i <;> simp [fstBlock,b4,basis2]
  have h₃ : fstBlock (b4 2)=0 := by ext i; fin_cases i <;> simp [fstBlock,b4]
  have h₄ : fstBlock (b4 3)=0 := by ext i; fin_cases i <;> simp [fstBlock,b4]
  have g₁ : sndBlock (b4 0)=0 := by ext i; fin_cases i <;> simp [sndBlock,b4]
  have g₂ : sndBlock (b4 1)=0 := by ext i; fin_cases i <;> simp [sndBlock,b4]
  have g₃ : sndBlock (b4 2)=basis2 0 := by ext i; fin_cases i <;> simp [sndBlock,b4,basis2]
  have g₄ : sndBlock (b4 3)=basis2 1 := by ext i; fin_cases i <;> simp [sndBlock,b4,basis2]
  fin_cases j <;> simp [allColumns,h₁,h₂,h₃,h₄,g₁,g₂,g₃,g₄]
private theorem frame_det_nezero {K:Representative} (d:ImmersedDisk K) (p:E2) (hp:p∈closedD2) :
    (orientedMatrix d p (frame d p)).det ≠ 0 := by
  let b := b4.map (allColumnsEquiv d p hp)
  have hM : orientedMatrix d p (frame d p)=b4.toMatrix b := by
    ext i j
    rw [Module.Basis.toMatrix_apply]
    change _ = b4.repr (allColumns d p (b4 j)) i
    rw [allColumns_eq_vector]
    simp [orientedMatrix,b4]
  rw [hM,← Module.Basis.det_apply]
  exact (b4.isUnit_det b).ne_zero

private theorem orientedDet_continuous {K:Representative} (d:ImmersedDisk K) :
    Continuous (fun p:Disk => (orientedMatrix d p (frame d p)).det) := by
  apply Continuous.matrix_det
  have ht : Continuous (fun p:Disk => tangent d p) := (tangent_smooth d).continuous.comp continuous_subtype_val
  have hf : Continuous (fun p:Disk => frame d p) := continuous_iff_continuousAt.mpr
    (fun p => (frame_smoothAt d p p.property).continuousAt.comp continuous_subtype_val.continuousAt)
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  fin_cases j <;> simp only [orientedMatrix,Fin.isValue] <;>
    first | exact (EuclideanSpace.proj i).continuous.comp (ht.clm_apply continuous_const)
          | exact (EuclideanSpace.proj i).continuous.comp (hf.clm_apply continuous_const)
private def center : Disk := ⟨0,by simp [closedD2]⟩
private theorem det_sign_center {K:Representative} (d:ImmersedDisk K) (p:Disk) :
    0<(orientedMatrix d p (frame d p)).det ↔ 0<(orientedMatrix d 0 (frame d 0)).det := by
  let : PreconnectedSpace Disk := Subtype.preconnectedSpace ((convex_closedBall (0:E2) 1).isPreconnected)
  have hc := orientedDet_continuous d
  constructor
  · intro hp
    by_contra hzero
    obtain ⟨q,hq⟩ := (intermediate_value_univ center p hc) ⟨le_of_not_gt hzero,hp.le⟩
    exact frame_det_nezero d q q.property hq
  · intro hzero
    by_contra hp
    obtain ⟨q,hq⟩ := (intermediate_value_univ p center hc) ⟨le_of_not_gt hp,hzero.le⟩
    exact frame_det_nezero d q q.property hq

/-- Constant correction of only the second normal coordinate for positive
source-first physical determinant in exactly the order of doublePointMatrix. -/
private def signScale {K:Representative} (d:ImmersedDisk K) : ℝ :=
  if 0<(orientedMatrix d 0 (frame d 0)).det then 1 else -1
private theorem signScale_sq {K:Representative} (d:ImmersedDisk K) : signScale d * signScale d=1 := by
  unfold signScale; split <;> norm_num
private def signMap {K:Representative} (d:ImmersedDisk K) : E2→L[ℝ] E2 :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi (![ (EuclideanSpace.proj 0:E2→L[ℝ] ℝ),
      signScale d • (EuclideanSpace.proj 1:E2→L[ℝ] ℝ)] : Fin 2→E2→L[ℝ] ℝ))
private theorem signMap_apply {K:Representative} (d:ImmersedDisk K) (v:E2) :
    signMap d v=WithLp.toLp 2 ![v 0,signScale d*v 1] := by
  ext i; fin_cases i <;> rfl
private theorem signMap_sq {K:Representative} (d:ImmersedDisk K) (v:E2) : signMap d (signMap d v)=v := by
  rw [signMap_apply,signMap_apply]
  ext i; fin_cases i
  · rfl
  · change signScale d * (signScale d * v 1)=v 1
    rw [← mul_assoc,signScale_sq,one_mul]
private theorem signMap_basis0 {K:Representative} (d:ImmersedDisk K) : signMap d (basis2 0)=basis2 0 := by
  rw [signMap_apply]; ext i; fin_cases i <;> simp [basis2]
private theorem signMap_basis1 {K:Representative} (d:ImmersedDisk K) :
    signMap d (basis2 1)=signScale d • basis2 1 := by
  rw [signMap_apply]; ext i; fin_cases i <;> simp [basis2]

private def positiveFrame {K:Representative} (d:ImmersedDisk K) (p:E2) : E2→L[ℝ] E4 :=
  (frame d p).comp (signMap d)
private theorem positiveFrame_smoothAt {K:Representative} (d:ImmersedDisk K) (p:E2) (hp:p∈closedD2) :
    ContDiffAt ℝ ∞ (positiveFrame d) p := (frame_smoothAt d p hp).clm_comp contDiffAt_const
private theorem positiveFrame_normal {K:Representative} (d:ImmersedDisk K) (p:E2) (hp:p∈closedD2) (v:E2) :
    positiveFrame d p v∈normalPlane d p := frame_normal d p hp _
private theorem positiveFrame_injective {K:Representative} (d:ImmersedDisk K) (p:E2) (hp:p∈closedD2) :
    Injective (positiveFrame d p) := (frame_injective d p hp).comp
      (Function.LeftInverse.injective (signMap_sq d))
private def positiveFrameL {K:Representative} (d:ImmersedDisk K) (p:E2) (hp:p∈closedD2) :
    E2→ₗ[ℝ] normalPlane d p := (positiveFrame d p).toLinearMap.codRestrict _ (positiveFrame_normal d p hp)
private theorem positiveFrameL_bij {K:Representative} (d:ImmersedDisk K) (p:E2) (hp:p∈closedD2) :
    Bijective (positiveFrameL d p hp) := by
  have hi : Injective (positiveFrameL d p hp) :=
    fun _ _ h => positiveFrame_injective d p hp (congrArg Subtype.val h)
  exact ⟨hi,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (by rw [normalPlane_rank d p hp]; simp [E2])).mp hi⟩
private def positiveFrameEquiv {K:Representative} (d:ImmersedDisk K) (p:E2) (hp:p∈closedD2) :
    E2≃L[ℝ] normalPlane d p :=
  (LinearEquiv.ofBijective (positiveFrameL d p hp) (positiveFrameL_bij d p hp)).toContinuousLinearEquiv

private theorem positiveFrame_det {K:Representative} (d:ImmersedDisk K) (p:E2) (hp:p∈closedD2) :
    0<(orientedMatrix d p (positiveFrame d p)).det := by
  have hmatrix : orientedMatrix d p (positiveFrame d p) =
      Matrix.of (fun i j => (![1,1,1,signScale d]:Fin 4→ℝ) j * orientedMatrix d p (frame d p) i j) := by
    ext i j
    fin_cases j <;> simp [orientedMatrix,positiveFrame,signMap_basis0,signMap_basis1, map_smul]
  rw [hmatrix, Matrix.det_mul_row]
  simp [Fin.prod_univ_succ]
  unfold signScale
  split
  · rename_i h
    simpa using (det_sign_center d ⟨p,hp⟩).mpr h
  · rename_i h
    have hn := frame_det_nezero d p hp
    have hlt : (orientedMatrix d p (frame d p)).det<0 := by
      have hle := le_of_not_gt (fun hpos => h ((det_sign_center d ⟨p,hp⟩).mp hpos))
      exact lt_of_le_of_ne hle hn
    linarith


private def frameRead (F : E2 →L[ℝ] E4) : E4 →L[ℝ] E2 :=
  ((adjointR F).comp F).inverse.comp (adjointR F)
private theorem frameGram_inv (F : E2 →L[ℝ] E4) (hF : Injective F) :
    ((adjointR F).comp F).IsInvertible := by
  let G := (adjointR F).comp F
  have hi : Injective G := (ContinuousLinearMap.adjoint_comp_self_injective_iff F).mpr hF
  exact ⟨(LinearEquiv.ofBijective G.toLinearMap
    ⟨hi,LinearMap.surjective_of_injective (f:=G.toLinearMap) hi⟩).toContinuousLinearEquiv,rfl⟩
private theorem frameRead_leftInverse (F : E2 →L[ℝ] E4) (hF : Injective F) (v : E2) :
    frameRead F (F v)=v :=
  (frameGram_inv F hF).inverse_apply_self v
private def positiveRead {K : Representative} (d : ImmersedDisk K) (p : E2) : E4 →L[ℝ] E2 :=
  frameRead (positiveFrame d p)
private theorem positiveRead_smoothAt {K : Representative} (d : ImmersedDisk K) (p : E2)
    (hp : p ∈ closedD2) : ContDiffAt ℝ ∞ (positiveRead d) p := by
  have hA := positiveFrame_smoothAt d p hp
  have hAdj : ContDiffAt ℝ ∞ (fun q => adjointR (positiveFrame d q)) p :=
    adjointR_smooth.contDiffAt.comp p hA
  have hG : ContDiffAt ℝ ∞ (fun q => (adjointR (positiveFrame d q)).comp (positiveFrame d q)) p :=
    hAdj.clm_comp hA
  have hI : ContDiffAt ℝ ∞ (fun q => ((adjointR (positiveFrame d q)).comp
      (positiveFrame d q)).inverse) p :=
    by
      have hout : ContDiffAt ℝ ∞ ContinuousLinearMap.inverse
          ((adjointR (positiveFrame d p)).comp (positiveFrame d p)) :=
        (frameGram_inv _ (positiveFrame_injective d p hp)).contDiffAt_map_inverse
      exact hout.comp p hG
  exact hI.clm_comp hAdj

/-- Actual frame and both smooth coordinate directions, constructed from the
literal regular immersed disk derivative. The order of the determinant is
the same source-first order used by the physical double-point sign. -/
theorem original_immersed_disk_has_its_actual_positive_radial_normal_frame :
  ∀ {K : Representative} (d : ImmersedDisk K),
    ∃ (F : E2 → E2 →L[ℝ] E4) (R : E2 → E4 →L[ℝ] E2),
      ∀ p : E2, p ∈ closedD2 →
        ContDiffAt ℝ ∞ F p ∧ ContDiffAt ℝ ∞ R p ∧
        (∀ v : E2, F p v ∈ (LinearMap.range (fderiv ℝ d.map p).toLinearMap)ᗮ) ∧
        (∀ v : E2, R p (F p v) = v) ∧
        (∀ w : E4, w ∈ (LinearMap.range (fderiv ℝ d.map p).toLinearMap)ᗮ →
          F p (R p w) = w) ∧
        0 < Matrix.det (fun i j =>
          (![fderiv ℝ d.map p (basis2 0), fderiv ℝ d.map p (basis2 1),
            F p (basis2 0), F p (basis2 1)] : Fin 4 → E4) j i) := by
  intro K d
  refine ⟨positiveFrame d,positiveRead d,?_⟩
  intro p hp
  refine ⟨positiveFrame_smoothAt d p hp,positiveRead_smoothAt d p hp,
    positiveFrame_normal d p hp,frameRead_leftInverse _ (positiveFrame_injective d p hp),
    ?_,positiveFrame_det d p hp⟩
  intro w hw
  obtain ⟨v,hv⟩ := (positiveFrameL_bij d p hp).2 (⟨w,hw⟩:normalPlane d p)
  have hv' : positiveFrame d p v=w := congrArg Subtype.val hv
  change positiveFrame d p (frameRead (positiveFrame d p) w)=w
  rw [← hv',frameRead_leftInverse _ (positiveFrame_injective d p hp)]

end KnotHolonomy.ProofExecution20261113.OriginalImmersedDiskHasItsActualPositiveRadialNormalFrame
