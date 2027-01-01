import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC07BoundaryFirstSubcover
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open Set Filter Matrix
open scoped Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GC07
open GC03 GC04
variable {m : ℕ}
/-- The two metric facts are the constant unit normal row and the independence
of all coefficient functions of the normal coordinate in a product chart. -/
theorem product_normal_connection (g : MetricCoeff m) (n : Fin m) (q : Coord m)
    (row : ∀ᶠ x in 𝓝 q, ∀ j, g x n j = (1 : Mat m) n j)
    (flat : ∀ᶠ t : ℝ in 𝓝 0, g (q + t • axisVector n) = g q)
    (ds : ∀ i j, DifferentiableAt ℝ (fun x => g x i j) q)
    (nd : (g q).det ≠ 0) :
    (∀ i j, christoffel g q n i j = 0) ∧ ∀ v, acceleration g q v n = 0 := by
  have dr (a j : Fin m) : metricPartial g q a n j = 0 := by
    have E : (fun x => g x n j) =ᶠ[𝓝 q] fun _ => (1 : Mat m) n j := row.mono fun x h => h j
    simp [metricPartial,E.fderiv_eq]
  have dn (i j : Fin m) : metricPartial g q n i j = 0 := by
    have L : HasDerivAt (fun t : ℝ => q + t • axisVector n) (axisVector n) 0 := by
      simpa using (((hasDerivAt_id (0:ℝ)).smul_const (axisVector n)).const_add q)
    have H := (ds i j).hasFDerivAt.comp_hasDerivAt_of_eq 0 L (by simp)
    have E : (fun t : ℝ => g (q + t • axisVector n) i j) =ᶠ[𝓝 0] fun _ => g q i j :=
      flat.mono fun t h => congrFun (congrFun h i) j
    exact H.unique ((hasDerivAt_const 0 (g q i j)).congr_of_eventuallyEq E)
  have invrow (l : Fin m) : (g q)⁻¹ n l = (1 : Mat m) n l := by
    have eq := congrFun (congrFun (Matrix.mul_nonsing_inv (g q) (isUnit_iff_ne_zero.mpr nd)) n) l
    simpa [Matrix.mul_apply,row.self_of_nhds,Matrix.one_apply] using eq
  have C (i j : Fin m) : christoffel g q n i j = 0 := by
    simp [christoffel,invrow,Matrix.one_apply,ite_mul,Finset.sum_ite_eq,dr,dn]
  exact ⟨C,fun v => by simp [acceleration,C]⟩
#print axioms product_normal_connection
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC07
