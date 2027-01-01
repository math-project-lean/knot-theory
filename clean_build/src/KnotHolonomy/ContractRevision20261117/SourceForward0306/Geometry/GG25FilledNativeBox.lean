import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25NativeParametricDiskLift
noncomputable section
set_option autoImplicit false
open Filter Set
open scoped Topology
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.SingularAnalysis.NormalCone
open KnotHolonomy.ContractRevision20261109
open SourceNativeDiskWinding SourceNativeDiskRadial SourceNativeProductAngleCover SourceCapLocalNativeLift
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25Canonical
abbrev fullDisk (r : ℝ) := {z : E2 // ‖z‖ < r}
def capDiskIncl {r : ℝ} (z : puncturedNativeDisk r) : fullDisk r := ⟨z.val,z.property.2⟩
def capDiskProj (n : ℕ) {r : ℝ} (z : fullDisk r) : fullDisk r :=
  ⟨coverMap n z.val,by rw [coverMap_norm]; exact z.property⟩
theorem exists_filledNativeBoxLift {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (c : E) (R : ℝ) (hR : 0<R) (n : ℕ) (hn : 0<n) (r s : ℝ)
    (h : C(Metric.ball c R × fullDisk r,E2))
    (hpair : ∀ q, h q=0 ↔ q.2.val=0) (hb : ∀ q, ‖h q‖ < s)
    (v : puncturedNativeDisk r) (w : puncturedNativeDisk s)
    (he : coverMap n w.val = h (⟨c,Metric.mem_ball_self hR⟩,capDiskProj n (capDiskIncl v))) :
    ∃ F : C(Metric.ball c R × fullDisk r,E2),
      F (⟨c,Metric.mem_ball_self hR⟩,capDiskIncl v)=w.val ∧
      ∀ q, coverMap n (F q)=h (q.1,capDiskProj n q.2) ∧
        (F q=0 ↔ q.2.val=0) := by
  classical
  let B := Metric.ball c R
  let hp : C(B × puncturedNativeDisk r,puncturedNativeDisk s) :=
    ⟨fun q => ⟨h (q.1,capDiskIncl q.2),fun e => q.2.property.1 ((hpair _).mp e),hb _⟩,
      by dsimp [capDiskIncl]; fun_prop⟩
  obtain ⟨f,hv,hf⟩ := exists_parametricNativeDiskLift c R hR n hn r s hp v w (Subtype.ext he)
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
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25Canonical.exists_filledNativeBoxLift
