import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25RegularCovectorBasis
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter
open scoped Topology ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GC06
open GC03 GC04 GC05
variable {m : ℕ}
theorem tuple_inverse_of_anchor_basis (F : Phase m → ℝ) (a : Fin m → Coord m) (c : Coord m)
    (sm : ∀ i, ContDiffAt ℝ ∞ F (a i,c)) (B : Module.Basis (Fin m) ℝ (Coord m))
    (basis : ∀ i, anchorCov F c (a i)=B i) :
    let T := fun y : Coord m => fun i => F (a i,y)
    ∃ H : OpenPartialHomeomorph (Coord m) (Coord m), (H : Coord m → Coord m)=T ∧ c∈H.source ∧
      ContDiffAt ℝ ∞ (H.symm : Coord m → Coord m) (H c) := by
  intro T
  have cs : ContDiffAt ℝ ∞ T c := contDiffAt_pi.mpr (fun i => (sm i).comp (f:=fun y : Coord m => (a i,y)) c (contDiffAt_const.prodMk contDiffAt_id))
  let L := fderiv ℝ T c
  have hd : HasFDerivAt T L c := (cs.differentiableAt (by simp)).hasFDerivAt
  have coeff (v : Coord m) (i : Fin m) : L v i = fderiv ℝ F (a i,c) (0,v) := by
    let line := fun t : ℝ => c+t • v
    have dl : HasDerivAt line v 0 := by simpa [line] using ((hasDerivAt_id (0:ℝ)).smul_const v).const_add c
    have eq : line 0 = c := by simp [line]
    have hG : HasFDerivAt T L (line 0) := eq ▸ hd
    have hF : HasFDerivAt F (fderiv ℝ F (a i,c)) (a i,line 0) := eq ▸ ((sm i).differentiableAt (by simp)).hasFDerivAt
    exact (hasDerivAt_pi.mp (hG.comp_hasDerivAt 0 dl) i).unique (hF.comp_hasDerivAt 0 ((hasDerivAt_const (0:ℝ) (a i)).prodMk dl))
  have inj : Injective L := by
    apply (injective_iff_map_eq_zero _).mpr; intro v hv
    let P : Coord m →ₗ[ℝ] ℝ := ∑ j, v j • LinearMap.proj j
    have sum : (∑ j, v j • ((0,axisVector j):Phase m)) = (0,v) := by
      ext j <;> simp [axisVector,Finset.sum_apply,Pi.single_apply,Prod.fst_sum,Prod.snd_sum]
    have ev (i) : P (B i)=0 := by
      have z := coeff v i
      rw [hv,←sum,map_sum] at z
      rw [←basis i]
      simpa only [P,LinearMap.sum_apply,LinearMap.smul_apply,LinearMap.proj_apply,anchorCov,map_smul,smul_eq_mul,Pi.zero_apply] using z.symm
    have zz : P=0 := B.ext (fun i => ev i)
    funext i
    have val := congrArg (fun M : Coord m →ₗ[ℝ] ℝ => M (axisVector i)) zz
    simpa [P,axisVector,Pi.single_apply,LinearMap.sum_apply] using val
  let E := ContinuousLinearEquiv.ofBijective L (LinearMap.ker_eq_bot.mpr inj) (LinearMap.range_eq_top.mpr (LinearMap.injective_iff_surjective.mp inj))
  have strict : HasStrictFDerivAt T E.toContinuousLinearMap c := cs.hasStrictFDerivAt (by simp)
  let H := strict.toOpenPartialHomeomorph T
  have src : c∈H.source := strict.mem_toOpenPartialHomeomorph_source
  have ef : (H : Coord m → Coord m)=T := strict.toOpenPartialHomeomorph_coe
  refine ⟨H,ef,src,H.contDiffAt_symm (f₀':=E) (H.map_source src) ?_ ?_⟩
  · rw [H.left_inv src,ef]; exact hd
  · rw [H.left_inv src,ef]; exact cs
#print axioms tuple_inverse_of_anchor_basis
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC06
