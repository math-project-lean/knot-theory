import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25NativeCoherentDiskLift
noncomputable section
set_option autoImplicit false
open KnotHolonomy.ContractRevision20261109
open SourceNativeDiskWinding SourceNativeDiskRadial SourceNativeProductAngleCover SourceCapLocalNativeLift
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25Canonical
theorem exists_parametricNativeDiskLift {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (c : E) (R : ℝ) (hR : 0 < R) (n : ℕ) (hn : 0<n) (r s : ℝ)
    (h : C(Metric.ball c R × puncturedNativeDisk r,puncturedNativeDisk s))
    (v : puncturedNativeDisk r) (w : puncturedNativeDisk s)
    (he : nativeDiskCover n s w=h (⟨c,Metric.mem_ball_self hR⟩,nativeDiskCover n r v)) :
    ∃ F : C(Metric.ball c R × puncturedNativeDisk r,puncturedNativeDisk s),
      F (⟨c,Metric.mem_ball_self hR⟩,v)=w ∧
      ∀ q, nativeDiskCover n s (F q) = h (q.1,nativeDiskCover n r q.2) := by
  let B := Metric.ball c R
  let a : B := ⟨c,Metric.mem_ball_self hR⟩
  let g := h.comp ((ContinuousMap.const _ a).prodMk (ContinuousMap.id (puncturedNativeDisk r)))
  obtain ⟨f,⟨hv,hf⟩,_⟩ := existsUnique_coherentNativeDiskLift n hn r s g v w he
  let T : C(unitInterval × (B × puncturedNativeDisk r), B) :=
    ⟨fun x => ⟨(1-(x.1:ℝ)) • c + (x.1:ℝ) • (x.2.1:E),
      (convex_ball c R) a.property x.2.1.property (sub_nonneg.mpr x.1.property.2)
        x.1.property.1 (sub_add_cancel _ _)⟩,by fun_prop⟩
  let H : C(unitInterval × (B × puncturedNativeDisk r), puncturedNativeDisk s) :=
    h.comp (T.prodMk ((nativeDiskCoverMap n r).comp (ContinuousMap.snd.comp ContinuousMap.snd)))
  let f₀ := f.comp (ContinuousMap.snd : C(B × puncturedNativeDisk r,puncturedNativeDisk r))
  have h0 (q : B × puncturedNativeDisk r) : H (0,q) = nativeDiskCover n s (f₀ q) := by
    have eq : T (0,q) = a := Subtype.ext (by simp [T,a])
    change h (T (0,q),_) = _
    rw [eq]
    exact (congrFun hf q.2).symm
  let cov := nativeDiskCover_isCoveringMap n hn s
  let L := cov.liftHomotopy H f₀ h0
  let F := L.comp ((ContinuousMap.const _ (1:unitInterval)).prodMk (ContinuousMap.id _))
  refine ⟨F,?_,?_⟩
  · change L (1,(a,v)) = w
    have eγ : H.comp ((ContinuousMap.id unitInterval).prodMk (ContinuousMap.const _ (a,v))) =
        ContinuousMap.const _ (nativeDiskCover n s (f₀ (a,v))) := by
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
    exact (DFunLike.congr_fun (cov.liftPath_const (e:=f₀ (a,v)) (x:=nativeDiskCover n s (f₀ (a,v))) rfl) 1).trans hv
  · intro q
    have eq : T (1,q) = q.1 := Subtype.ext (by simp [T])
    exact (congrFun (cov.liftHomotopy_lifts H f₀ h0) (1,q)).trans
      (show h (T (1,q),_) = _ by rw [eq]; rfl)
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25Canonical
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25Canonical.exists_parametricNativeDiskLift
