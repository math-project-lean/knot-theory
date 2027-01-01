import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25FilledNativeBox
noncomputable section
set_option autoImplicit false
open Filter Set
open scoped Topology
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.SingularAnalysis.NormalCone
open KnotHolonomy.ContractRevision20261109
open SourceNativeDiskWinding SourceNativeDiskRadial SourceNativeProductAngleCover SourceCapLocalNativeLift
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25Canonical
theorem exists_arbitraryParametricNativeDiskLift {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (c : E) (R : ℝ) (hR : 0 < R) (n : ℕ) (hn : 0<n) (r s : ℝ)
    (h : C(Metric.ball c R × puncturedNativeDisk r,puncturedNativeDisk s))
    (k : Metric.ball c R) (v : puncturedNativeDisk r) (w : puncturedNativeDisk s)
    (he : nativeDiskCover n s w=h (k,nativeDiskCover n r v)) :
    ∃ F : C(Metric.ball c R × puncturedNativeDisk r,puncturedNativeDisk s),
      F (k,v)=w ∧
      ∀ q, nativeDiskCover n s (F q) = h (q.1,nativeDiskCover n r q.2) := by
  let B := Metric.ball c R
  let a : B := k
  let g := h.comp ((ContinuousMap.const _ a).prodMk (ContinuousMap.id (puncturedNativeDisk r)))
  obtain ⟨f,⟨hv,hf⟩,_⟩ := existsUnique_coherentNativeDiskLift n hn r s g v w he
  let T : C(unitInterval × (B × puncturedNativeDisk r), B) :=
    ⟨fun x => ⟨(1-(x.1:ℝ)) • (a:E) + (x.1:ℝ) • (x.2.1:E),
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
        change (1-(t:ℝ)) • (a:E) + (t:ℝ) • (a:E) = (a:E)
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
theorem exists_arbitraryFilledNativeBoxLift {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (c : E) (R : ℝ) (hR : 0<R) (n : ℕ) (hn : 0<n) (r s : ℝ)
    (h : C(Metric.ball c R × fullDisk r,E2))
    (hpair : ∀ q, h q=0 ↔ q.2.val=0) (hb : ∀ q, ‖h q‖ < s)
    (k : Metric.ball c R) (v : puncturedNativeDisk r) (w : puncturedNativeDisk s)
    (he : coverMap n w.val = h (k,capDiskProj n (capDiskIncl v))) :
    ∃ F : C(Metric.ball c R × fullDisk r,E2),
      F (k,capDiskIncl v)=w.val ∧
      ∀ q, coverMap n (F q)=h (q.1,capDiskProj n q.2) ∧
        (F q=0 ↔ q.2.val=0) := by
  classical
  let B := Metric.ball c R
  let hp : C(B × puncturedNativeDisk r,puncturedNativeDisk s) :=
    ⟨fun q => ⟨h (q.1,capDiskIncl q.2),fun e => q.2.property.1 ((hpair _).mp e),hb _⟩,
      by dsimp [capDiskIncl]; fun_prop⟩
  obtain ⟨f,hv,hf⟩ := exists_arbitraryParametricNativeDiskLift c R hR n hn r s hp k v w (Subtype.ext he)
  let F (q : B × fullDisk r) : E2 :=
    if hz : q.2.val ≠ 0 then (f (q.1,⟨q.2.val,hz,q.2.property⟩)).val else 0
  have cz (z : E2) : coverMap n z=0 ↔ z=0 := by
    rw [←norm_eq_zero (a:=coverMap n z),coverMap_norm,norm_eq_zero]
  have factor (q : B × fullDisk r) : coverMap n (F q)=h (q.1,capDiskProj n q.2) := by
    by_cases hz : q.2.val ≠ 0
    · rw [show F q = _ from dif_pos hz]
      exact congrArg Subtype.val (hf (q.1,⟨q.2.val,hz,q.2.property⟩))
    · rw [show F q=0 by simp [F,hz], (cz 0).mpr rfl]
      exact ((hpair _).mpr ((cz _).mpr (not_not.mp hz))).symm
  have pair (q : B × fullDisk r) : F q=0 ↔ q.2.val=0 := by
    rw [←cz, factor,hpair]; exact cz _
  have cont : Continuous F := by
    apply continuous_iff_continuousAt.mpr
    intro q
    by_cases hz : q.2.val=0
    · have cv : Tendsto (fun y : B × fullDisk r => coverMap n y.2.val) (𝓝 q) (𝓝 0) := by
        apply tendsto_zero_iff_norm_tendsto_zero.mpr
        simpa only [Function.comp_apply,coverMap_norm,hz,norm_zero] using
          ((continuous_subtype_val.comp continuous_snd).continuousAt (x:=q)).norm.tendsto
      have cN : ContinuousAt (fun y : B × fullDisk r => capDiskProj n y.2) q := by
        change Tendsto _ _ _
        rw [tendsto_subtype_rng]
        change Tendsto _ _ (𝓝 (coverMap n q.2.val))
        rw [(cz _).mpr hz]
        exact cv
      have H := (h.continuous.continuousAt.comp (continuous_fst.continuousAt.prodMk cN)).norm.tendsto
      change Tendsto F _ _
      rw [(pair q).mpr hz]
      apply tendsto_zero_iff_norm_tendsto_zero.mpr
      have hnorm (y : B × fullDisk r) : ‖F y‖=‖h (y.1,capDiskProj n y.2)‖ := by
        rw [← coverMap_norm n (F y),factor]
      simp only [hnorm]
      change Tendsto (fun y : B × fullDisk r => ‖h (y.1,capDiskProj n y.2)‖) _ _ at H
      have zq : h (q.1,capDiskProj n q.2)=0 := (hpair _).mpr ((cz _).mpr hz)
      simpa only [Function.comp_apply,zq,norm_zero] using H
    · let U : Set (B × fullDisk r) := {y | y.2.val ≠ 0}
      have ho : IsOpen U := isOpen_ne_fun (continuous_subtype_val.comp continuous_snd) continuous_const
      apply (ho.continuousOn_iff.mp _ hz)
      rw [continuousOn_iff_continuous_restrict]
      let j : C(U,B × puncturedNativeDisk r) := ⟨fun y => (y.val.1,⟨y.val.2.val,y.property,y.val.2.property⟩),by fun_prop⟩
      exact (continuous_subtype_val.comp (f.continuous.comp j.continuous)).congr
        (fun y => by
          have hy : y.val.2.val ≠ 0 := y.property
          change _ = F y.val
          rw [show F y.val = _ from dif_pos hy]
          rfl)
  refine ⟨⟨F,cont⟩,?_,fun q => ⟨factor q,pair q⟩⟩
  simpa only [ContinuousMap.coe_mk,F,capDiskIncl,dif_pos v.property.1] using congrArg Subtype.val hv
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25Canonical
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25Canonical.exists_arbitraryFilledNativeBoxLift
