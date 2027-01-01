import P015IncomingDeckOrientation
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Topology.Order.IntermediateValue

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
open Set Function Filter Topology Manifold
open scoped Topology Manifold ContDiff

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG41Original
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open SourceActualCapSphereCoordinates SourceActualCapSphereRegularity SourceActualCapSphereCollar
open KnotHolonomy.ContractRevision20261110.SourceOriginalAxisAmbientOrientation

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)

def outgoingPhysicalFlowTangent (q : E4) (s : ℝ) : E4 →L[ℝ] E4 :=
  fderiv ℝ (fun y : E4 => capFlow x d y s) q

theorem outgoingPhysicalFlow_smooth (s : ℝ) :
    ContDiff ℝ ∞ (fun y : E4 => capFlow x d y s) :=
  (actualCapSphereFlowData x d).smooth.comp (contDiff_id.prodMk contDiff_const)

theorem outgoingPhysicalFlowTangent_inverse (q : E4) (s : ℝ) :
    (outgoingPhysicalFlowTangent x d (capFlow x d q s) (-s)).comp
      (outgoingPhysicalFlowTangent x d q s) = ContinuousLinearMap.id ℝ E4 := by
  have he : (fun y : E4 => capFlow x d (capFlow x d y s) (-s)) = id :=
    funext (fun y => (actualCapSphereFlowData x d).inverse y s)
  have h := congrArg (fun f : E4 → E4 => fderiv ℝ f q) he
  change fderiv ℝ ((fun y : E4 => capFlow x d y (-s)) ∘
    (fun y : E4 => capFlow x d y s)) q = fderiv ℝ id q at h
  rw [fderiv_comp q
    ((outgoingPhysicalFlow_smooth x d (-s)).differentiable (by simp) _)
    ((outgoingPhysicalFlow_smooth x d s).differentiable (by simp) _),fderiv_id] at h
  exact h

theorem outgoingPhysicalFlowTangent_det_ne_zero (q : E4) (s : ℝ) :
    (outgoingPhysicalFlowTangent x d q s).toLinearMap.det ≠ 0 := by
  have h := congrArg (fun L : E4 →L[ℝ] E4 => L.toLinearMap.det)
    (outgoingPhysicalFlowTangent_inverse x d q s)
  change ((outgoingPhysicalFlowTangent x d (capFlow x d q s) (-s)).toLinearMap.comp
    (outgoingPhysicalFlowTangent x d q s).toLinearMap).det = LinearMap.det LinearMap.id at h
  rw [LinearMap.det_comp,LinearMap.det_id] at h
  intro hz
  rw [hz,mul_zero] at h
  exact zero_ne_one h

theorem outgoingPhysicalFlowTangent_continuous (q : E4) :
    Continuous (outgoingPhysicalFlowTangent x d q) := by
  have h : ContDiff ℝ ∞ (fun z : ℝ × E4 => capFlow x d z.2 z.1) :=
    (actualCapSphereFlowData x d).smooth.comp (contDiff_snd.prodMk contDiff_fst)
  exact Continuous.fderiv (f := fun s y => capFlow x d y s)
    (g := fun _ : ℝ => q) h continuous_const (by simp)

theorem outgoingPhysicalFlowTangent_zero (q : E4) :
    outgoingPhysicalFlowTangent x d q 0 = ContinuousLinearMap.id ℝ E4 := by
  have he : (fun y : E4 => capFlow x d y 0) = id :=
    funext (actualCapSphereFlowData x d).zero
  unfold outgoingPhysicalFlowTangent
  rw [he,fderiv_id]

/-- The actual ambient physical cap flow preserves orientation for every raw
time. Positivity follows from its original smooth flow and inverse laws. -/
theorem outgoingPhysicalFlowTangent_det_pos (q : E4) (s : ℝ) :
    0 < (outgoingPhysicalFlowTangent x d q s).toLinearMap.det := by
  let f : ℝ → ℝ := fun t => (outgoingPhysicalFlowTangent x d q t).toLinearMap.det
  have hc : Continuous f := ContinuousLinearMap.continuous_det.comp
    (outgoingPhysicalFlowTangent_continuous x d q)
  have h0 : f 0 = 1 := by
    change (outgoingPhysicalFlowTangent x d q 0).toLinearMap.det = 1
    rw [outgoingPhysicalFlowTangent_zero]
    exact LinearMap.det_id
  by_contra hs
  have hz : (0 : ℝ) ∈ Icc (f s) (f 0) := ⟨le_of_not_gt hs,by rw [h0]; norm_num⟩
  obtain ⟨t,_,ht⟩ := isPreconnected_univ.intermediate_value
    (mem_univ s) (mem_univ (0 : ℝ)) hc.continuousOn hz
  exact outgoingPhysicalFlowTangent_det_ne_zero x d q t ht

theorem outgoingSphereTime_zero (q : UnitS3) : capSphereTimeMap x d (q,0) = q.val :=
  (actualCapSphereFlowData x d).zero q.val

theorem sphereRawShift_smooth (s : ℝ) :
    ContMDiff SphereTimeModel SphereTimeModel ∞
      (fun z : UnitS3 × ℝ => (z.1,z.2+s)) :=
  contMDiff_fst.prodMk (contMDiff_snd.add contMDiff_const)

theorem sphereRawShift_mfderiv (s : ℝ) (z : UnitS3 × ℝ) :
    mfderiv SphereTimeModel SphereTimeModel (fun p : UnitS3 × ℝ => (p.1,p.2+s)) z =
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3) × ℝ) := by
  have hs : ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ) ∞ (fun r : ℝ => r+s) :=
    contMDiff_id.add contMDiff_const
  have ht : MDifferentiableAt 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ) (fun r : ℝ => r+s) z.2 :=
    hs.mdifferentiableAt (by simp)
  apply ContinuousLinearMap.ext
  intro v
  change mfderiv SphereTimeModel SphereTimeModel (Prod.map id (fun r : ℝ => r+s)) z v = v
  rw [mfderiv_prodMap mdifferentiableAt_id ht,mfderiv_id]
  change (v.1,mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ) (fun r : ℝ => r+s) z.2 v.2) = v
  rw [mfderiv_eq_fderiv]
  change (v.1,fderiv ℝ (fun r : ℝ => r+s) z.2 v.2) = v
  have hd : HasFDerivAt (fun r : ℝ => r+s) (ContinuousLinearMap.id ℝ ℝ) z.2 :=
    (hasFDerivAt_id z.2).add_const s
  rw [hd.fderiv]
  rfl

/-- Exact differential evolution of the same physical cap collar. The raw
translation has derivative identity, so both spatial and time slots evolve
through one actual ambient flow differential. -/
theorem outgoingSphereTime_mfderiv_evolution (q : UnitS3) (s : ℝ) :
    mfderiv SphereTimeModel (𝓡 4) (capSphereTimeMap x d) (q,s) =
      (outgoingPhysicalFlowTangent x d q.val s).comp
        (mfderiv SphereTimeModel (𝓡 4) (capSphereTimeMap x d) (q,0)) := by
  let T : UnitS3 × ℝ → UnitS3 × ℝ := fun z => (z.1,z.2+s)
  let F : E4 → E4 := fun y => capFlow x d y s
  have he : capSphereTimeMap x d ∘ T = F ∘ capSphereTimeMap x d := by
    funext z
    exact (actualCapSphereFlowData x d).add z.1.val z.2 s
  let D : (UnitS3 × ℝ → E4) → (EuclideanSpace ℝ (Fin 3) × ℝ →L[ℝ] E4) :=
    fun f => mfderiv SphereTimeModel (𝓡 4) f (q,0)
  have h := congrArg D he
  change mfderiv SphereTimeModel (𝓡 4) (capSphereTimeMap x d ∘ T) (q,0) =
    mfderiv SphereTimeModel (𝓡 4) (F ∘ capSphereTimeMap x d) (q,0) at h
  have hT := (sphereRawShift_smooth s).mdifferentiableAt (x := (q,0)) (by simp)
  have hF : MDifferentiableAt (𝓡 4) (𝓡 4) F (capSphereTimeMap x d (q,0)) :=
    ((outgoingPhysicalFlow_smooth x d s).contMDiff).mdifferentiableAt (by simp)
  have hC := (capSphereTimeMap_contMDiff x d).mdifferentiable (by simp)
  rw [mfderiv_comp (q,0) (hC _) hT,mfderiv_comp (q,0) hF (hC _)] at h
  change (mfderiv SphereTimeModel (𝓡 4) (capSphereTimeMap x d) (q,0+s)).comp
      (mfderiv SphereTimeModel SphereTimeModel T (q,0)) = _ at h
  have hTd : mfderiv SphereTimeModel SphereTimeModel T (q,0) =
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3) × ℝ) := sphereRawShift_mfderiv s (q,0)
  have hFd : mfderiv (𝓡 4) (𝓡 4) F (capSphereTimeMap x d (q,0)) =
      outgoingPhysicalFlowTangent x d q.val s := by
    rw [mfderiv_eq_fderiv]
    change fderiv ℝ F (capSphereTimeMap x d (q,0)) = outgoingPhysicalFlowTangent x d q.val s
    rw [outgoingSphereTime_zero]
    rfl
  apply ContinuousLinearMap.ext
  intro v
  have hv := congrArg (fun L : (EuclideanSpace ℝ (Fin 3) × ℝ) →L[ℝ] E4 => L v) h
  change mfderiv SphereTimeModel (𝓡 4) (capSphereTimeMap x d) (q,0+s)
      (mfderiv SphereTimeModel SphereTimeModel T (q,0) v) =
    mfderiv (𝓡 4) (𝓡 4) F (capSphereTimeMap x d (q,0))
      (mfderiv SphereTimeModel (𝓡 4) (capSphereTimeMap x d) (q,0) v) at hv
  rw [hTd,hFd] at hv
  change mfderiv SphereTimeModel (𝓡 4) (capSphereTimeMap x d) (q,0+s) v = _ at hv
  rw [zero_add] at hv
  exact hv

theorem physicalFourVolume_linear (L : E4 →L[ℝ] E4) (v : Fin 4 → E4) :
    physicalFourVolume (L ∘ v) = L.toLinearMap.det * physicalFourVolume v := by
  let b := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
  have h := physicalFourVolume.toAlternatingMap.eq_smul_basis_det b
  have hL := congrArg (fun A : E4 [⋀^Fin 4]→ₗ[ℝ] ℝ => A (L ∘ v)) h
  have hv := congrArg (fun A : E4 [⋀^Fin 4]→ₗ[ℝ] ℝ => A v) h
  change physicalFourVolume (L ∘ v) = physicalFourVolume b * b.det (L.toLinearMap ∘ v) at hL
  change physicalFourVolume v = physicalFourVolume b * b.det v at hv
  rw [Module.Basis.det_comp] at hL
  rw [hL,hv]
  ring

/-- Full four-frame orientation transport for the literal physical collar,
with a strictly positive factor and every tangent slot kept. -/
theorem outgoingSphereTime_volume_evolution (q : UnitS3) (s : ℝ)
    (v : Fin 4 → EuclideanSpace ℝ (Fin 3) × ℝ) :
    physicalFourVolume (fun i => mfderiv SphereTimeModel (𝓡 4)
      (capSphereTimeMap x d) (q,s) (v i)) =
      (outgoingPhysicalFlowTangent x d q.val s).toLinearMap.det *
        physicalFourVolume (fun i => mfderiv SphereTimeModel (𝓡 4)
          (capSphereTimeMap x d) (q,0) (v i)) := by
  rw [outgoingSphereTime_mfderiv_evolution]
  exact physicalFourVolume_linear _ _

theorem outgoingSphereTime_volume_sign (q : UnitS3) (s : ℝ)
    (v : Fin 4 → EuclideanSpace ℝ (Fin 3) × ℝ) :
    (0 < physicalFourVolume (fun i => mfderiv SphereTimeModel (𝓡 4)
      (capSphereTimeMap x d) (q,s) (v i))) ↔
      0 < physicalFourVolume (fun i => mfderiv SphereTimeModel (𝓡 4)
        (capSphereTimeMap x d) (q,0) (v i)) := by
  rw [outgoingSphereTime_volume_evolution]
  exact mul_pos_iff_of_pos_left (outgoingPhysicalFlowTangent_det_pos x d q.val s)

#print axioms outgoingPhysicalFlowTangent_det_pos
#print axioms outgoingSphereTime_mfderiv_evolution
#print axioms outgoingSphereTime_volume_sign
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG41Original
