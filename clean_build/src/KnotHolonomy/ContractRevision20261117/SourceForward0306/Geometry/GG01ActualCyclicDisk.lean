import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG01ActualCollarBox
noncomputable section
set_option autoImplicit false
open KnotHolonomy.ContractRevision20261109
open SourceNativeDiskWinding SourceNativeDiskRadial SourceNativeProductAngleCover SourceCapLocalNativeLift
open SourceActualCapCyclicCover SourceCapCyclicMonodromy SourceCoveringLoopCriterion SourceCapPointMeridianCharacter
open SourceEndpointContracts SourceActualSeifertCap
open KnotHolonomy.FullContracts20261013 FloerObjects
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG01
open GG25Canonical
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)

def capProj (n : ℕ) : C(CapCyclicComplementCover x d n,SourceCapComplement x d) :=
  ⟨capCyclicCoverProjection x d n,capCyclicCoverProjection_continuous x d n⟩
theorem actualCapDiskBased (n : ℕ) (r : ℝ) (h : C(puncturedNativeDisk r,SourceCapComplement x d))
    (v : puncturedNativeDisk r) (w : CapCyclicComplementCover x d n)
    (he : capProj x d n w=h (nativeDiskCover n r v)) :
    ∃! F : C(puncturedNativeDisk r,CapCyclicComplementCover x d n), F v=w ∧
      capProj x d n ∘ F = h ∘ nativeDiskCover n r := by
  letI := nativeDisk_pathConnected v
  letI := nativeDisk_locallyPathConnected r
  let C := nativeDiskCoverMap n r
  let cov := capCyclicCoverProjection_isCovering x d n
  apply cov.existsUnique_continuousMap_lifts_of_range_le (f:=h.comp C) he
  rintro y ⟨z,rfl⟩
  rw [FundamentalGroup.map_comp,MonoidHom.comp_apply]
  let b := h (nativeDiskCover n r v)
  let e : capCyclicCoverProjection x d n ⁻¹' {b} := ⟨w,he⟩
  apply (loop_mem_projection_range_iff cov b e _).mpr
  apply (capCyclic_anyFiber_monodromy_fixed_iff x d n e _).mpr
  have eq := nativeDiskClass_eq_positive_zpow (nativeDiskCover n r v) ((FundamentalGroup.map C v) z)
  rw [nativeDiskWinding_cover_integer] at eq
  rw [eq,mul_comm,zpow_mul,zpow_natCast]
  erw [map_pow,map_pow]
  simp
theorem actualCapParametricDisk {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (c : E) (R : ℝ) (hR : 0 < R) (n : ℕ) (r : ℝ)
    (h : C(Metric.ball c R × puncturedNativeDisk r,SourceCapComplement x d))
    (v : puncturedNativeDisk r) (w : CapCyclicComplementCover x d n)
    (he : capProj x d n w=h (⟨c,Metric.mem_ball_self hR⟩,nativeDiskCover n r v)) :
    ∃ F : C(Metric.ball c R × puncturedNativeDisk r,CapCyclicComplementCover x d n),
      F (⟨c,Metric.mem_ball_self hR⟩,v)=w ∧
      ∀ q, capProj x d n (F q) = h (q.1,nativeDiskCover n r q.2) := by
  let B := Metric.ball c R
  let a : B := ⟨c,Metric.mem_ball_self hR⟩
  let g := h.comp ((ContinuousMap.const _ a).prodMk (ContinuousMap.id (puncturedNativeDisk r)))
  obtain ⟨f,⟨hv,hf⟩,_⟩ := actualCapDiskBased x d n r g v w he
  let T : C(unitInterval × (B × puncturedNativeDisk r), B) :=
    ⟨fun x => ⟨(1-(x.1:ℝ)) • c + (x.1:ℝ) • (x.2.1:E),
      (convex_ball c R) a.property x.2.1.property (sub_nonneg.mpr x.1.property.2)
        x.1.property.1 (sub_add_cancel _ _)⟩,by fun_prop⟩
  let H : C(unitInterval × (B × puncturedNativeDisk r), SourceCapComplement x d) :=
    h.comp (T.prodMk ((nativeDiskCoverMap n r).comp (ContinuousMap.snd.comp ContinuousMap.snd)))
  let f₀ := f.comp (ContinuousMap.snd : C(B × puncturedNativeDisk r,puncturedNativeDisk r))
  have h0 (q : B × puncturedNativeDisk r) : H (0,q) = capProj x d n (f₀ q) := by
    have eq : T (0,q) = a := Subtype.ext (by simp [T,a])
    change h (T (0,q),_) = _
    rw [eq]
    exact (congrFun hf q.2).symm
  let cov := capCyclicCoverProjection_isCovering x d n
  let L := cov.liftHomotopy H f₀ h0
  let F := L.comp ((ContinuousMap.const _ (1:unitInterval)).prodMk (ContinuousMap.id _))
  refine ⟨F,?_,?_⟩
  · change L (1,(a,v)) = w
    have eγ : H.comp ((ContinuousMap.id unitInterval).prodMk (ContinuousMap.const _ (a,v))) =
        ContinuousMap.const _ (capProj x d n (f₀ (a,v))) := by
      apply ContinuousMap.ext
      intro t
      have eq : T (t,(a,v)) = a := Subtype.ext (by
        change (1-(t:ℝ)) • c + (t:ℝ) • c = c
        rw [← add_smul,sub_add_cancel,one_smul])
      change h (T (t,(a,v)),_) = _
      rw [eq]
      exact (congrFun hf v).symm
    rw [show L (1,(a,v)) = _ from cov.liftHomotopy_apply H f₀ h0 (1,(a,v))]
    generalize_proofs hp
    revert hp
    rw [eγ]
    intro hp
    exact (DFunLike.congr_fun (cov.liftPath_const (e:=f₀ (a,v)) (x:=capProj x d n (f₀ (a,v))) rfl) 1).trans hv
  · intro q
    have eq : T (1,q) = q.1 := Subtype.ext (by simp [T])
    exact (congrFun (cov.liftHomotopy_lifts H f₀ h0) (1,q)).trans
      (show h (T (1,q),_) = _ by rw [eq]; rfl)
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG01
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG01.actualCapParametricDisk
