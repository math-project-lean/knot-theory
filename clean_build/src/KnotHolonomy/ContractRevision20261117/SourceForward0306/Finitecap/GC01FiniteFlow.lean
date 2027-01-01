import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC01EuclideanFlow
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
open Set Function Topology Filter
open scoped ContDiff Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01

/-- Finite-order joint dependence of the actual globalSolution. This permits
finite reflection extensions to be compared by uniqueness, without postulating
one simultaneous infinite-order extension. -/
theorem globalSolution_contDiff_finiteOrder
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [CompleteSpace E]
    (v : E → E) {K : NNReal} (hK : LipschitzWith K v)
    {n : ℕ∞} (hn : 1 ≤ n) (hv : ContDiff ℝ (n : WithTop ℕ∞) v) :
    ContDiff ℝ (n : WithTop ℕ∞) (fun p : E × ℝ => ODE.globalSolution v hK p.1 p.2) := by
  let V : (x : E) → TangentSpace (modelWithCornersSelf ℝ E) x := fun x => v x
  have hV : ContMDiff (modelWithCornersSelf ℝ E) (modelWithCornersSelf ℝ E).tangent
      (n : WithTop ℕ∞) (fun y => (⟨y,V y⟩ : TangentBundle (modelWithCornersSelf ℝ E) E)) :=
    contMDiff_vectorSpace_iff_contDiff.mpr hv
  have hV1 := hV.of_le (show (1 : WithTop ℕ∞) ≤ (n : WithTop ℕ∞) from WithTop.coe_le_coe.mpr hn)
  have hcurve : ∀ x, IsMIntegralCurve (ODE.globalSolution v hK x) V :=
    fun x t => (ODE.hasDerivAt_globalSolution v hK x t).hasFDerivAt.hasMFDerivAt
  have hfull := fun x => (maximalIntegralCurveInterval_eq_univ_iff hV1).mpr
    ⟨ODE.globalSolution v hK x, ODE.globalSolution_zero v hK x, hcurve x⟩
  have heq := fun x => by
    have hm := isMIntegralCurveOn_maximalIntegralCurve hV1 (x := x)
    rw [hfull x] at hm
    have hm' := isMIntegralCurve_iff_isMIntegralCurveOn.mpr hm
    exact isMIntegralCurve_Ioo_eq_of_contMDiff_boundaryless hV1 (hcurve x) hm'
      ((ODE.globalSolution_zero v hK x).trans
        (maximalIntegralCurve_zero (v := V) (x := x) (by rw [hfull x]; trivial)).symm)
  have hs := TauCeti.contMDiffOn_maximalIntegralCurve hn hV
  have hdom : {p : E × ℝ | p.2 ∈ maximalIntegralCurveInterval V p.1} = Set.univ := by
    ext p
    simp only [Set.mem_setOf_eq, hfull p.1, Set.mem_univ]
  change ContMDiffOn _ _ _ _ {p : E × ℝ | p.2 ∈ maximalIntegralCurveInterval V p.1} at hs
  rw [hdom] at hs
  have hglobal := contMDiffOn_univ.mp hs
  rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at hglobal
  have h := hglobal.contDiff
  convert h using 1
  funext p
  exact congrFun (heq p.1) p.2

#print axioms globalSolution_contDiff_finiteOrder
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01
