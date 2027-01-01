import Physical705ChartSmallDiameter
noncomputable section
set_option autoImplicit false
open Set Filter Function
open scoped Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
abbrev AxisNormalPlane := EuclideanSpace ℝ (Fin 2)
theorem finiteAffineNormalTranslation {ι : Type*}
    (s : Finset ι) (a b : ι → AxisNormalPlane) (eps : ℝ) (he : 0<eps) :
    ∃ w : AxisNormalPlane, ‖w‖<eps ∧ ∀ i∈s,∀ t : ℝ,
      a i + t • (b i-a i) + w ≠ 0 := by
  classical
  have interval : (Ioo (-eps/2) (eps/2)).Infinite := Set.Ioo_infinite (by linarith)
  obtain ⟨x,hx,hxf⟩ := interval.exists_notMem_finite (s.image (fun i=>-(a i 0))).finite_toSet
  let f : ι → ℝ := fun i=>-(a i 1)-((-x-a i 0)/(b i 0-a i 0))*(b i 1-a i 1)
  obtain ⟨y,hy,hyf⟩ := interval.exists_notMem_finite (s.image f).finite_toSet
  let w : AxisNormalPlane := WithLp.toLp 2 ![x,y]
  have wsq : ‖w‖^2=x^2+y^2 := by
    simp [EuclideanSpace.norm_sq_eq,w,Fin.sum_univ_two,Real.norm_eq_abs]
  have wx : w 0=x := rfl
  have wy : w 1=y := rfl
  have small : ‖w‖<eps := by
    have px : 0<(eps/2-x)*(eps/2+x) := mul_pos (by linarith [hx.2]) (by linarith [hx.1])
    have py : 0<(eps/2-y)*(eps/2+y) := mul_pos (by linarith [hy.2]) (by linarith [hy.1])
    nlinarith [norm_nonneg w]
  refine ⟨w,small,?_⟩
  intro i hi t zero
  have xzero := congrArg (fun z : AxisNormalPlane=>z 0) zero
  have yzero := congrArg (fun z : AxisNormalPlane=>z 1) zero
  change a i 0+t*(b i 0-a i 0)+x=0 at xzero
  change a i 1+t*(b i 1-a i 1)+y=0 at yzero
  by_cases hd : b i 0-a i 0=0
  · apply hxf
    apply Finset.mem_image.mpr
    refine ⟨i,hi,?_⟩
    rw [hd,mul_zero,add_zero] at xzero
    linarith
  · have ht : t=(-x-a i 0)/(b i 0-a i 0) := (eq_div_iff hd).mpr (by linarith)
    apply hyf
    apply Finset.mem_image.mpr
    refine ⟨i,hi,?_⟩
    dsimp [f]
    rw [ht] at yzero
    linarith
#print axioms finiteAffineNormalTranslation
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
