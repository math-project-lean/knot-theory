import P012WholeOriginal

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Matrix
open scoped Topology ContDiff BigOperators

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P026LC
open GC03 GC04
variable {m : ℕ}

/-- Both tangent slots, without imposing a repeated direction. -/
def bilinearContract (C : DerivMat m) (u v : Coord m) : Coord m :=
  ∑ i, u i • (C i).mulVec v

def basisBilinear (i j k : Fin m) : Coord m →L[ℝ] Coord m →L[ℝ] Coord m :=
  (ContinuousLinearMap.proj i).smulRight
    ((ContinuousLinearMap.proj j).smulRight (axisVector k))

/-- The finite-dimensional bilinear LC operator associated to literal
Christoffel coefficients. -/
def bilinearMap (C : DerivMat m) : Coord m →L[ℝ] Coord m →L[ℝ] Coord m :=
  ∑ i, ∑ j, ∑ k, C i k j • basisBilinear i j k

theorem bilinearMap_apply (C : DerivMat m) (u v : Coord m) :
    bilinearMap C u v = bilinearContract C u v := by
  funext l
  simp [bilinearMap,bilinearContract,basisBilinear,axisVector,
    ContinuousLinearMap.sum_apply,ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.smulRight_apply,ContinuousLinearMap.proj_apply,
    Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Matrix.mulVec,dotProduct,
    Pi.single_apply,Finset.mul_sum,mul_assoc,mul_left_comm,mul_comm]

def coordinateLC (g : MetricCoeff m) (q : Coord m) :
    Coord m →L[ℝ] Coord m →L[ℝ] Coord m :=
  bilinearMap (frameConnection (g q) (metricPartial g q))

theorem coordinateLC_apply (g : MetricCoeff m) (q u v : Coord m) :
    coordinateLC g q u v = bilinearContract (frameConnection (g q) (metricPartial g q)) u v :=
  bilinearMap_apply _ _ _

theorem coordinateLC_smoothAt (g : MetricCoeff m) (q : Coord m)
    (hs : ∀ i j, ContDiffAt ℝ ∞ (fun y => g y i j) q)
    (hn : (g q).det ≠ 0) : ContDiffAt ℝ ∞ (coordinateLC g) q := by
  rw [← contDiffWithinAt_univ, contDiffWithinAt_clm_apply]
  intro u
  rw [contDiffWithinAt_clm_apply]
  intro v
  rw [contDiffWithinAt_pi]
  intro k
  simp_rw [coordinateLC_apply, bilinearContract, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, connection_readback]
  apply ContDiffWithinAt.sum
  intro i _
  apply contDiffWithinAt_const.mul
  apply ContDiffWithinAt.sum
  intro j _
  exact (christoffel_contDiffAt g q hs hn k i j).contDiffWithinAt.mul contDiffWithinAt_const

theorem bilinear_transport (J : Mat m) (C B P : DerivMat m) (u v : Coord m)
    (law : ∀ i, J * C i = P i + weighted J B i * J) :
    J.mulVec (bilinearContract C u v) =
      bilinearContract P u v + bilinearContract B (J.mulVec u) (J.mulVec v) := by
  have eq (i) : J.mulVec ((C i).mulVec v) = (P i).mulVec v +
      ∑ b, J b i • (B b).mulVec (J.mulVec v) := by
    rw [Matrix.mulVec_mulVec,law,Matrix.add_mulVec,←Matrix.mulVec_mulVec]
    simp [weighted,Finset.sum_mul,Matrix.smul_mul,Matrix.sum_mulVec,Matrix.smul_mulVec]
  simp only [bilinearContract,Matrix.mulVec_sum,Matrix.mulVec_smul,eq,smul_add,
    Finset.sum_add_distrib,Finset.smul_sum,smul_smul]
  congr 1
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  simp only [Matrix.mulVec,dotProduct,Finset.sum_smul]
  apply Finset.sum_congr rfl
  intro j _
  rw [mul_comm (u j)]

theorem hessian_bilinearContract (f : Coord m → Coord m) (q u v : Coord m) :
    fderiv ℝ (fderiv ℝ f) q u v = bilinearContract (hes f q) u v := by
  conv_lhs => arg 1; rw [← axis_decomp u]
  conv_lhs => rw [← axis_decomp v]
  funext k
  simp only [map_sum,map_smul,ContinuousLinearMap.sum_apply,ContinuousLinearMap.smul_apply,
    Pi.smul_apply,Finset.sum_apply,bilinearContract,Matrix.mulVec,dotProduct,hes,
    smul_eq_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- Full two-slot transformation of the LC connection of the SAME actual
metric. The Hessian is the derivative of the TRUE base arrow differential. -/
theorem coordinateLC_change {g h : MetricCoeff m} {f : Coord m → Coord m} {q : Coord m}
    (M : MetricOverlapAt g h f q) (u v : Coord m) :
    fderiv ℝ f q (coordinateLC g q u v) =
      fderiv ℝ (fderiv ℝ f) q u v +
        coordinateLC h (f q) (fderiv ℝ f q u) (fderiv ℝ f q v) := by
  have es (a b c : Fin m) : metricPartial h (f q) a b c = metricPartial h (f q) a c b := by
    have e : (fun x => h x b c) =ᶠ[𝓝 (f q)] fun x => h x c b :=
      M.target_symmetric.mono fun x hx => congrFun (congrFun hx c) b
    exact congrArg (fun L : Coord m →L[ℝ] ℝ => L (axisVector a)) e.fderiv_eq
  have ps (k i j : Fin m) : hes f q i k j = hes f q j k i :=
    congrFun ((M.smooth.isSymmSndFDerivAt (by simp)).eq (axisVector i) (axisVector j)) k
  have law := connection_change _ _ _ _ _ _ M.target_symmetric.self_of_nhds M.target_det
    M.source_det es ps M.pull.eq_of_nhds
    (metric_pullback_deriv g h f q M.smooth M.source_entries M.target_entries M.pull)
  rw [coordinateLC_apply,coordinateLC_apply,hessian_bilinearContract,
    derivative_mulVec,derivative_mulVec,derivative_mulVec]
  exact bilinear_transport _ _ _ _ u v law

#print axioms coordinateLC_change
#print axioms coordinateLC_smoothAt
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P026LC
end
