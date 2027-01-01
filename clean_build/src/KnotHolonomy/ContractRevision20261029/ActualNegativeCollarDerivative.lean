import KnotHolonomy.ContractRevision20261029.ActualCollarFrameVolume

/-! Actual derivatives of the original negative compact collars. Both
the scalar time reversal and the puncture chart differential are retained. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Bundle Manifold
open scoped Topology ContDiff Manifold

namespace KnotHolonomy.ContractRevision20261029.ActualNegativeCollarDerivative
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 Completion
open KnotHolonomy.ContractRevision20261029.ActualNegativeCoreCollar
local notation "V4" => KnotHolonomy.Dots.SharedGeometry.E4
local instance : Fact (Module.finrank ℝ V4 = 3 + 1) := ⟨by simp [KnotHolonomy.Dots.SharedGeometry.E4]⟩

theorem actualOpenTime_mfderiv_val (U : TopologicalSpace.Opens ℝ) (t : U)
    (v : TangentSpace 𝓘(ℝ,ℝ) t) :
    mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ) (Subtype.val : U → ℝ) t v = v := by
  have hs : ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ) ∞ (Subtype.val : U → ℝ) := contMDiff_subtype_val
  have hm := (hs t).mdifferentiableAt (by simp)
  have hw : writtenInExtChartAt 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ) t (Subtype.val : U → ℝ) =ᶠ[
      𝓝 ((extChartAt 𝓘(ℝ,ℝ) t) t)] id := by
    change (fun x : ℝ => ((chartAt ℝ t).symm x).val) =ᶠ[𝓝 t.val] id
    have ht := (chartAt ℝ t).map_source (mem_chart_source ℝ t)
    filter_upwards [(chartAt ℝ t).open_target.mem_nhds ht] with x hx
    change (chartAt ℝ t) ((chartAt ℝ t).symm x) = x
    exact (chartAt ℝ t).right_inv hx
  have hd : fderivWithin ℝ (writtenInExtChartAt 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ) t
      (Subtype.val : U → ℝ)) (range 𝓘(ℝ,ℝ)) ((extChartAt 𝓘(ℝ,ℝ) t) t) =
      ContinuousLinearMap.id ℝ ℝ := by
    rw [show range 𝓘(ℝ,ℝ) = univ by simp,fderivWithin_univ,hw.fderiv_eq,fderiv_id]
  unfold mfderiv
  rw [ite_eq_left hm,hd]
  rfl

theorem actualOpenProductTime_mvfderiv (U : TopologicalSpace.Opens ℝ) (p : UnitS3 × U)
    (v : TangentSpace ambientEndModel p) :
    mvfderiv ambientEndModel (fun q : UnitS3 × U => q.2.val) p v = v.2 := by
  change mvfderiv ambientEndModel ((Subtype.val : U → ℝ) ∘ Prod.snd) p v = _
  rw [mvfderiv_comp p ((contMDiff_subtype_val (U := U) (n := ∞) p.2).mdifferentiableAt (by simp))
    mdifferentiableAt_snd,mfderiv_snd]
  change mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ) (Subtype.val : U → ℝ) p.2 v.2 = v.2
  exact actualOpenTime_mfderiv_val U p.2 v.2

theorem actualOpenProductSphere_mvfderiv (U : TopologicalSpace.Opens ℝ) (p : UnitS3 × U)
    (v : TangentSpace ambientEndModel p) :
    mvfderiv ambientEndModel (fun q : UnitS3 × U => (q.1 : V4)) p v =
      sphereAmbientTangent p.1 v.1 := by
  change mvfderiv ambientEndModel ((Subtype.val : UnitS3 → V4) ∘ Prod.fst) p v = _
  rw [mvfderiv_comp p ((contMDiff_coe_sphere (m := ∞) (n := 3) p.1).mdifferentiableAt (by simp))
    mdifferentiableAt_fst,mfderiv_fst]
  rfl

def actualSphereTimeRadial (U : TopologicalSpace.Opens ℝ) (r a : ℝ) (p : UnitS3 × U) : V4 :=
  (r+a*p.2.val) • (p.1 : V4)

theorem actualSphereTimeRadial_contMDiff (U : TopologicalSpace.Opens ℝ) (r a : ℝ) :
    ContMDiff ambientEndModel 𝓘(ℝ,V4) ∞ (actualSphereTimeRadial U r a) :=
  (contMDiff_const.add (contMDiff_const.mul (contMDiff_subtype_val.comp contMDiff_snd))).smul
    (contMDiff_coe_sphere.comp contMDiff_fst)

theorem actualSphereTimeRadial_mvfderiv (U : TopologicalSpace.Opens ℝ) (r a : ℝ)
    (p : UnitS3 × U) (v : TangentSpace ambientEndModel p) :
    mvfderiv ambientEndModel (actualSphereTimeRadial U r a) p v =
      (r+a*p.2.val) • sphereAmbientTangent p.1 v.1 + (a*v.2) • (p.1 : V4) := by
  have ht : MDifferentiableAt ambientEndModel 𝓘(ℝ,ℝ) (fun q : UnitS3 × U => q.2.val) p :=
    ((show ContMDiff ambientEndModel 𝓘(ℝ,ℝ) ∞ (fun q : UnitS3 × U => q.2.val) from
      contMDiff_subtype_val.comp contMDiff_snd) p).mdifferentiableAt (by simp)
  have hs : MDifferentiableAt ambientEndModel 𝓘(ℝ,V4) (fun q : UnitS3 × U => (q.1 : V4)) p :=
    ((show ContMDiff ambientEndModel 𝓘(ℝ,V4) ∞ (fun q : UnitS3 × U => (q.1 : V4)) from
      contMDiff_coe_sphere.comp contMDiff_fst) p).mdifferentiableAt (by simp)
  have ha : MDifferentiableAt ambientEndModel 𝓘(ℝ,ℝ)
      (fun q : UnitS3 × U => r+a*q.2.val) p := mdifferentiableAt_const.add (mdifferentiableAt_const.mul ht)
  have hd : mvfderiv ambientEndModel (fun q : UnitS3 × U => r+a*q.2.val) p v = a*v.2 := by
    change mvfderiv ambientEndModel ((fun _ : UnitS3 × U => r) +
      (fun _ => a) * (fun q => q.2.val)) p v = _
    rw [mvfderiv_add mdifferentiableAt_const (mdifferentiableAt_const.mul ht),
      mvfderiv_mul mdifferentiableAt_const ht]
    simp only [mvfderiv_const,ContinuousLinearMap.add_apply,ContinuousLinearMap.zero_apply,
      ContinuousLinearMap.smul_apply,smul_eq_mul,mul_zero,zero_add,add_zero,
      actualOpenProductTime_mvfderiv]
  unfold actualSphereTimeRadial
  rw [mvfderiv_fun_smul ha hs]
  simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.smulRight_apply,hd,actualOpenProductSphere_mvfderiv]

variable {K : Representative} (d : ImmersedDisk K)

theorem actualNegativeOuter_blowdown_mvfderiv (p : UnitS3 × negativeSeamTimeOpen d)
    (v : TangentSpace ambientEndModel p) :
    mvfderiv ambientEndModel (globalBlowdown d ∘ actualNegativeCoreCollar d true) p v =
      (1+p.2.val) • sphereAmbientTangent p.1 v.1 + v.2 • (p.1 : V4) := by
  have he : globalBlowdown d ∘ actualNegativeCoreCollar d true =
      actualSphereTimeRadial (negativeSeamTimeOpen d) 1 1 := by
    funext q
    simp only [Function.comp_apply,actualNegativeCoreCollar_outer_blowdown,actualSphereTimeRadial,one_mul]
  rw [he,actualSphereTimeRadial_mvfderiv]
  simp only [one_mul]

theorem actualNegativeInner_blowdown_mvfderiv (p : UnitS3 × negativeSeamTimeOpen d)
    (v : TangentSpace ambientEndModel p) :
    mvfderiv ambientEndModel (globalBlowdown d ∘ actualNegativeCoreCollar d false) p v =
      fderiv ℝ (punctureGeometry d).chart (((punctureGeometry d).radius-p.2.val) • (p.1 : V4))
        (((punctureGeometry d).radius-p.2.val) • sphereAmbientTangent p.1 v.1 - v.2 • (p.1 : V4)) := by
  have he : globalBlowdown d ∘ actualNegativeCoreCollar d false =
      (punctureGeometry d).chart ∘ actualSphereTimeRadial (negativeSeamTimeOpen d)
        (punctureGeometry d).radius (-1) := by
    funext q
    simp only [Function.comp_apply,actualNegativeCoreCollar_inner_blowdown,actualSphereTimeRadial,
      neg_one_mul,sub_eq_add_neg]
  rw [he,mvfderiv_comp p
    ((punctureGeometry d).smooth.differentiable (by simp) _).mdifferentiableAt
    ((actualSphereTimeRadial_contMDiff _ _ _ p).mdifferentiableAt (by simp)),mvfderiv_eq_fderiv]
  change fderiv ℝ (punctureGeometry d).chart _ (mvfderiv ambientEndModel
    (actualSphereTimeRadial (negativeSeamTimeOpen d) (punctureGeometry d).radius (-1)) p v) = _
  rw [actualSphereTimeRadial_mvfderiv]
  simp only [actualSphereTimeRadial,neg_one_mul,neg_smul,sub_eq_add_neg]

#print axioms actualSphereTimeRadial_mvfderiv
#print axioms actualNegativeOuter_blowdown_mvfderiv
#print axioms actualNegativeInner_blowdown_mvfderiv
end KnotHolonomy.ContractRevision20261029.ActualNegativeCollarDerivative
end
