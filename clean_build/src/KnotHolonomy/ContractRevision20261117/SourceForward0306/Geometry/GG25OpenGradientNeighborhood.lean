import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25OriginalMixedAnchor
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter
open scoped Topology ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GC06
open GC03 GC04 GC05
variable {m : ℕ}
def anchorCov (F : Phase m → ℝ) (c a : Coord m) : Coord m :=
  fun i => fderiv ℝ F (a,c) (0,axisVector i)
theorem anchorCovChart (F : Phase m → ℝ) (c : Coord m) (sm : ContDiffAt ℝ ∞ F (c,c))
    (neg : ∀ v : Coord m, v ≠ 0 → fderiv ℝ (fderiv ℝ F) (c,c) (v,0) (0,v)<0) :
    ∃ H : OpenPartialHomeomorph (Coord m) (Coord m), (H : Coord m → Coord m) = anchorCov F c ∧
      c∈H.source ∧ ContDiffAt ℝ ∞ (H.symm : Coord m → Coord m) (H c) := by
  let G := anchorCov F c
  have cm : ContDiffAt ℝ ∞ (fun a : Coord m => (a,c)) c := contDiffAt_id.prodMk contDiffAt_const
  have cs : ContDiffAt ℝ ∞ G c := contDiffAt_pi.mpr fun i =>
    (((sm.fderiv_right (m:=∞) (by simp)).comp (f:=fun a : Coord m => (a,c)) c cm).clm_apply contDiffAt_const)
  let L := fderiv ℝ G c
  have hd : HasFDerivAt G L c := (cs.differentiableAt (by simp)).hasFDerivAt
  have form (v : Coord m) (i : Fin m) : L v i = fderiv ℝ (fderiv ℝ F) (c,c) (v,0) (0,axisVector i) := by
    let line := fun t : ℝ => c+t • v
    have dl : HasDerivAt line v 0 := by simpa [line] using ((hasDerivAt_id (0:ℝ)).smul_const v).const_add c
    have eq : line 0 = c := by simp [line]
    have dJ := ((sm.fderiv_right (m:=∞) (by simp)).differentiableAt (by simp)).hasFDerivAt
    have dl2 := (dl.prodMk (hasDerivAt_const (0:ℝ) c))
    have hh : HasFDerivAt (fderiv ℝ F) (fderiv ℝ (fderiv ℝ F) (c,c)) (line 0,c) := eq ▸ dJ
    have hG : HasFDerivAt G L (line 0) := eq ▸ hd
    exact (hasDerivAt_pi.mp (hG.comp_hasDerivAt 0 dl) i).unique (by simpa only [G,anchorCov,map_zero,zero_add,add_zero,Function.comp_def] using (hh.comp_hasDerivAt 0 dl2).clm_apply (hasDerivAt_const (0:ℝ) ((0,axisVector i):Phase m)))
  have inj : Injective L := by
    apply (injective_iff_map_eq_zero _).mpr
    intro v hv; by_contra vn
    have z (i : Fin m) : fderiv ℝ (fderiv ℝ F) (c,c) (v,0) (0,axisVector i) = 0 := by rw [←form,hv]; rfl
    have sum : (∑ i, v i • ((0,axisVector i):Phase m)) = (0,v) := by
      ext i <;> simp [axisVector,Finset.sum_apply,Pi.single_apply,Prod.fst_sum,Prod.snd_sum]
    have n := neg v vn
    rw [←sum,map_sum] at n
    simpa only [map_smul,z,smul_zero,Finset.sum_const_zero,lt_self_iff_false] using n
  let E := ContinuousLinearEquiv.ofBijective L (LinearMap.ker_eq_bot.mpr inj) (LinearMap.range_eq_top.mpr (LinearMap.injective_iff_surjective.mp inj))
  have strict : HasStrictFDerivAt G E.toContinuousLinearMap c := cs.hasStrictFDerivAt (by simp)
  let H := strict.toOpenPartialHomeomorph G
  have src : c∈H.source := strict.mem_toOpenPartialHomeomorph_source
  have ef : (H : Coord m → Coord m)=G := strict.toOpenPartialHomeomorph_coe
  refine ⟨H,ef,src,H.contDiffAt_symm (f₀':=E) (H.map_source src) ?_ ?_⟩
  · rw [H.left_inv src,ef]; exact hd
  · rw [H.left_inv src,ef]; exact cs
#print axioms anchorCovChart
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC06
