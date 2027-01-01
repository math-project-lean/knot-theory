import KnotHolonomy.ContractRevision20261109.SourceActualCapNativeLocalRoot

/-!
Smooth full-disk native cover transitions generated from the actual local
unit roots. Equivariance uses the ORIGINAL radius-preserving coverMap,
including its axis. The actual transition has a smooth inverse on the same
base patch. No global cyclic covering cocycle is claimed here.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
open Set Function Manifold Filter Topology
open scoped Topology Manifold ContDiff InnerProductSpace

namespace KnotHolonomy.ContractRevision20261109.SourceActualCapNativeCoverTransition
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013.FloerObjects KnotHolonomy.Geometry KnotHolonomy.Family
open SurfaceLocalGeometry
open KnotHolonomy.Dots.Development.ReferenceConnection (normalComplexCLM)
open KnotHolonomy.Dots.Development.SingularAnalysis.NormalCone
open SourceEndpointContracts SourceActualSeifertCap SourceActualCapBoundaryNormal
open SourceActualCapIntrinsicCollar SourceActualCapNativeBoundaryGerm
open SourceActualCapNativeUnitaryTransition SourceActualCapNativeLocalRoot

def nativeNormalRotation (a : ℂ) : NormalE2 →L[ℝ] NormalE2 :=
  Complex.orthonormalBasisOneI.repr.toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((ContinuousLinearMap.mul ℝ ℂ a).comp normalComplexCLM)

theorem nativeNormalRotation_complex (a : ℂ) (v : NormalE2) :
    normalComplexCLM (nativeNormalRotation a v)=a*normalComplexCLM v :=
  Complex.orthonormalBasisOneI.repr.symm_apply_apply _

theorem nativeNormalRotation_norm (a : ℂ) (ha : ‖a‖=1) (v : NormalE2) :
    ‖nativeNormalRotation a v‖=‖v‖ := by
  change ‖Complex.orthonormalBasisOneI.repr (a*normalComplexCLM v)‖=‖v‖
  rw [Complex.orthonormalBasisOneI.repr.norm_map,norm_mul,ha,one_mul]
  exact Complex.orthonormalBasisOneI.repr.symm.norm_map v

theorem nativeNormalRotation_comp (a b : ℂ) (v : NormalE2) :
    nativeNormalRotation a (nativeNormalRotation b v)=nativeNormalRotation (a*b) v := by
  apply Complex.orthonormalBasisOneI.repr.symm.injective
  change normalComplexCLM (nativeNormalRotation a (nativeNormalRotation b v))=
    normalComplexCLM (nativeNormalRotation (a*b) v)
  rw [nativeNormalRotation_complex,nativeNormalRotation_complex,nativeNormalRotation_complex,mul_assoc]

theorem nativeNormalRotation_one (v : NormalE2) : nativeNormalRotation 1 v=v := by
  change Complex.orthonormalBasisOneI.repr (1*normalComplexCLM v)=v
  rw [one_mul]
  exact Complex.orthonormalBasisOneI.repr.apply_symm_apply v

theorem nativeNormalRotation_inverse_left (a : ℂ) (ha : a≠0) (v : NormalE2) :
    nativeNormalRotation a⁻¹ (nativeNormalRotation a v)=v := by
  rw [nativeNormalRotation_comp,inv_mul_cancel₀ ha,nativeNormalRotation_one]

theorem nativeNormalRotation_inverse_right (a : ℂ) (ha : a≠0) (v : NormalE2) :
    nativeNormalRotation a (nativeNormalRotation a⁻¹ v)=v := by
  rw [nativeNormalRotation_comp,mul_inv_cancel₀ ha,nativeNormalRotation_one]

theorem actualAngleCover_complex (n : ℕ) (v : NormalE2) :
    normalComplexCLM (coverMap n v)=(‖v‖ : ℂ)*(normalComplexCLM (radialUnit v))^n := by
  rw [coverMap,map_smul]
  change (‖v‖ : ℂ)*Complex.orthonormalBasisOneI.repr.symm
    (Complex.orthonormalBasisOneI.repr ((normalComplexCLM (radialUnit v))^n))=_
  rw [Complex.orthonormalBasisOneI.repr.symm_apply_apply]

theorem radialUnit_nativeNormalRotation (a : ℂ) (ha : ‖a‖=1) (v : NormalE2) :
    radialUnit (nativeNormalRotation a v)=nativeNormalRotation a (radialUnit v) := by
  unfold radialUnit
  rw [nativeNormalRotation_norm a ha,map_smul]

theorem actualAngleCover_native_rotation (n : ℕ) (a : ℂ) (ha : ‖a‖=1) (v : NormalE2) :
    coverMap n (nativeNormalRotation a v)=nativeNormalRotation (a^n) (coverMap n v) := by
  apply Complex.orthonormalBasisOneI.repr.symm.injective
  change normalComplexCLM (coverMap n (nativeNormalRotation a v))=
    normalComplexCLM (nativeNormalRotation (a^n) (coverMap n v))
  rw [actualAngleCover_complex,nativeNormalRotation_norm a ha,
    radialUnit_nativeNormalRotation a ha,nativeNormalRotation_complex,
    nativeNormalRotation_complex,actualAngleCover_complex,mul_pow]
  ring

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)

theorem nativeNormalRotation_joint_smoothOn (U : Set (CapCollarSource x d))
    (a : CapCollarSource x d → ℂ) (ha : ContMDiffOn CapCollarModel 𝓘(ℝ,ℂ) ∞ a U) :
    ContMDiffOn (CapCollarModel.prod 𝓘(ℝ,NormalE2)) 𝓘(ℝ,NormalE2) ∞
      (fun q : CapCollarSource x d × NormalE2 => nativeNormalRotation (a q.1) q.2)
      (U ×ˢ univ) := by
  have hc : ContMDiffOn (CapCollarModel.prod 𝓘(ℝ,NormalE2)) 𝓘(ℝ,ℂ) ∞
      (fun q : CapCollarSource x d × NormalE2 => a q.1) (U ×ˢ univ) :=
    ha.comp contMDiff_fst.contMDiffOn (fun _ h => h.1)
  have hv : ContMDiffOn (CapCollarModel.prod 𝓘(ℝ,NormalE2)) 𝓘(ℝ,ℂ) ∞
      (fun q : CapCollarSource x d × NormalE2 => normalComplexCLM q.2) (U ×ˢ univ) :=
    (normalComplexCLM.contDiff.contMDiff.comp contMDiff_snd).contMDiffOn
  have hm : ContMDiff 𝓘(ℝ,ℂ × ℂ) 𝓘(ℝ,ℂ) ∞ (fun z : ℂ × ℂ => z.1*z.2) :=
    (contDiff_fst.mul contDiff_snd).contMDiff
  exact Complex.orthonormalBasisOneI.repr.toContinuousLinearEquiv.contDiff.contMDiff.comp_contMDiffOn
    (hm.comp_contMDiffOn (hc.prodMk_space hv))

/-- The branch is supplied internally at each actual base point, for every
positive n. The full normal fiber, including v=0, is covered by the smooth
map and its inverse, and the original radius and projection commute. -/
theorem exists_actualNativeFullCoverTransition (n : ℕ) (hn : 0<n)
    (q0 : CapCollarSource x d) (hq0 : q0.2.val<capNativeCollarWidth x d) :
    ∃ U : Set (CapCollarSource x d), IsOpen U ∧ q0∈U ∧
      ∃ a : CapCollarSource x d → ℂ,
      ∃ e : PartialDiffeomorph (CapCollarModel.prod 𝓘(ℝ,NormalE2))
        (CapCollarModel.prod 𝓘(ℝ,NormalE2))
        (CapCollarSource x d × NormalE2) (CapCollarSource x d × NormalE2) ∞,
        e.source=U ×ˢ univ ∧ e.target=U ×ˢ univ ∧
        (∀ q v, e (q,v)=(q,nativeNormalRotation (a q) v)) ∧
        ∀ q∈U, ‖a q‖=1 ∧ (a q)^n=capNativeUnitaryScalarFull x d q ∧
          ∀ v : NormalE2, ‖(e (q,v)).2‖=‖v‖ ∧
            coverMap n (e (q,v)).2=
              nativeNormalRotation (capNativeUnitaryScalarFull x d q) (coverMap n v) := by
  obtain ⟨U,hU,hqU,-,a,ha,hroot⟩ := exists_actualNativeUnitaryLocalRoot x d n hn q0 hq0
  have hnz : ∀ q∈U, a q≠0 := by
    intro q hq he
    have h := (hroot q hq).1
    rw [he,norm_zero] at h
    norm_num at h
  have hai : ContMDiffOn CapCollarModel 𝓘(ℝ,ℂ) ∞ (fun q => (a q)⁻¹) U := by
    intro q hq
    have hi : ContDiffAt ℝ ∞ (fun z : ℂ => z⁻¹) (a q) := contDiffAt_id.inv (hnz q hq)
    exact hi.contMDiffAt.comp_contMDiffWithinAt q (ha q hq)
  let e : PartialDiffeomorph (CapCollarModel.prod 𝓘(ℝ,NormalE2))
      (CapCollarModel.prod 𝓘(ℝ,NormalE2))
      (CapCollarSource x d × NormalE2) (CapCollarSource x d × NormalE2) ∞ := {
    toPartialEquiv := {
      toFun := fun q => (q.1,nativeNormalRotation (a q.1) q.2)
      invFun := fun q => (q.1,nativeNormalRotation (a q.1)⁻¹ q.2)
      source := U ×ˢ univ
      target := U ×ˢ univ
      map_source' := fun _ h => ⟨h.1,mem_univ _⟩
      map_target' := fun _ h => ⟨h.1,mem_univ _⟩
      left_inv' := fun q hq => Prod.ext rfl (nativeNormalRotation_inverse_left _ (hnz q.1 hq.1) q.2)
      right_inv' := fun q hq => Prod.ext rfl (nativeNormalRotation_inverse_right _ (hnz q.1 hq.1) q.2) }
    open_source := hU.prod isOpen_univ
    open_target := hU.prod isOpen_univ
    contMDiffOn_toFun := contMDiff_fst.contMDiffOn.prodMk (nativeNormalRotation_joint_smoothOn x d U a ha)
    contMDiffOn_invFun := contMDiff_fst.contMDiffOn.prodMk
      (nativeNormalRotation_joint_smoothOn x d U (fun q => (a q)⁻¹) hai) }
  refine ⟨U,hU,hqU,a,e,rfl,rfl,fun _ _ => rfl,?_⟩
  intro q hq
  refine ⟨(hroot q hq).1,(hroot q hq).2,?_⟩
  intro v
  refine ⟨nativeNormalRotation_norm _ (hroot q hq).1 v,?_⟩
  change coverMap n (nativeNormalRotation (a q) v)=_
  rw [actualAngleCover_native_rotation n _ (hroot q hq).1,(hroot q hq).2]

#print axioms actualAngleCover_native_rotation
#print axioms exists_actualNativeFullCoverTransition
end KnotHolonomy.ContractRevision20261109.SourceActualCapNativeCoverTransition
