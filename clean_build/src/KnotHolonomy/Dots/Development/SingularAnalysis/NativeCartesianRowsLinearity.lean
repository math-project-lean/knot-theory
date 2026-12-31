import KnotHolonomy.Dots.Development.SingularAnalysis.NativeFourCoefficientDerivative

/-! Real linearity of the actual native Cartesian rows on genuinely smooth
coefficient functions, for the finite test-averaging argument. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
open Set Function Filter Topology Manifold Bundle
open scoped Manifold ContDiff InnerProductSpace Matrix Matrix.Norms.Elementwise
namespace KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Family.KnotTubeMap
open SphereIntegration ReferenceConnection GaugeGeometry ManifoldConnections SU2HilbertTrace SU2OneForm
open KnotHolonomy.Analysis.SU2AngularConnection

theorem cartesianRowVector_add (d e : Fin 3 → Fin 4 → HilbertSU2) :
    cartesianRowVector (d+e) = cartesianRowVector d + cartesianRowVector e := by
  ext j
  fin_cases j <;> simp [cartesianRowVector] <;> abel

theorem cartesianRowVector_smul (a : ℝ) (d : Fin 3 → Fin 4 → HilbertSU2) :
    cartesianRowVector (a • d) = a • cartesianRowVector d := by
  ext j
  fin_cases j <;> simp [cartesianRowVector,smul_add,smul_sub]

/-- Additivity uses actual differentiability; totalized derivatives do not
supply this hypothesis. -/
theorem nativeFourDerivative_add (K : Representative)
    (C : TangentMatrixForm sourceModel (M := nativeTubeSourceOpen K)) (hC : ∀ p v, C p v ∈ su2)
    (f g : nativeTubeSourceOpen K → RealForm) (x : nativeTubeSourceOpen K)
    (hf : MDifferentiableAt sourceModel 𝓘(ℝ,RealForm) f x)
    (hg : MDifferentiableAt sourceModel 𝓘(ℝ,RealForm) g x) (v : TangentSpace sourceModel x) :
    nativeFourDerivative K C hC (f+g) x v =
      nativeFourDerivative K C hC f x v + nativeFourDerivative K C hC g x v := by
  rw [nativeFourDerivative_apply K C hC _ x (hf.add hg),mvfderiv_add hf hg,
    nativeFourDerivative_apply K C hC f x hf,nativeFourDerivative_apply K C hC g x hg]
  ext j
  simp [fourColorAction]
  abel

/-- Scalar linearity is proved by the actual bounded linear coefficient-map
chain rule and the genuine color action. -/
theorem nativeFourDerivative_smul (K : Representative)
    (C : TangentMatrixForm sourceModel (M := nativeTubeSourceOpen K)) (hC : ∀ p v, C p v ∈ su2)
    (a : ℝ) (f : nativeTubeSourceOpen K → RealForm) (x : nativeTubeSourceOpen K)
    (hf : MDifferentiableAt sourceModel 𝓘(ℝ,RealForm) f x) (v : TangentSpace sourceModel x) :
    nativeFourDerivative K C hC (a • f) x v = a • nativeFourDerivative K C hC f x v := by
  let L : RealForm →L[ℝ] RealForm := a • ContinuousLinearMap.id ℝ RealForm
  have hL : MDifferentiableAt sourceModel 𝓘(ℝ,RealForm) (a • f) x :=
    L.differentiableAt.comp_mdifferentiableAt hf
  have hd : mvfderiv sourceModel (a • f) x = L.comp (mvfderiv sourceModel f x) :=
    clm_mvfderiv_comp sourceModel L hf
  rw [nativeFourDerivative_apply K C hC _ x hL,hd,nativeFourDerivative_apply K C hC f x hf]
  ext j
  simp [L,fourColorAction,smul_add]

variable (K : Representative)
  (C : TangentMatrixForm sourceModel (M := nativeTubeSourceOpen K)) (hC : ∀ p v, C p v ∈ su2)

/-- Zero is a genuine smooth zero output, for the unchanged original connection rows. -/
theorem nativeCartesianRows_zero : nativeCartesianRows K C hC 0 = 0 := by
  funext x
  ext j
  fin_cases j <;> simp [nativeCartesianRows,cartesianRowVector,hilbertNativeAdjointConnection_apply,mvfderiv_const]

theorem nativeCartesianRows_add (f g : nativeTubeSourceOpen K → RealForm)
    (hf : ContMDiff sourceModel 𝓘(ℝ,RealForm) ∞ f) (hg : ContMDiff sourceModel 𝓘(ℝ,RealForm) ∞ g) :
    nativeCartesianRows K C hC (f+g) = nativeCartesianRows K C hC f + nativeCartesianRows K C hC g := by
  funext x
  change cartesianRowVector (fun i j => nativeFourDerivative K C hC (f+g) x (nativeTubeCartesianFrame K x i) j) = _
  simp_rw [nativeFourDerivative_add K C hC f g x (hf.mdifferentiable (by simp) x) (hg.mdifferentiable (by simp) x),PiLp.add_apply]
  exact cartesianRowVector_add _ _

theorem nativeCartesianRows_smul (a : ℝ) (f : nativeTubeSourceOpen K → RealForm)
    (hf : ContMDiff sourceModel 𝓘(ℝ,RealForm) ∞ f) :
    nativeCartesianRows K C hC (a • f) = a • nativeCartesianRows K C hC f := by
  funext x
  change cartesianRowVector (fun i j => nativeFourDerivative K C hC (a • f) x (nativeTubeCartesianFrame K x i) j) = _
  simp_rw [nativeFourDerivative_smul K C hC a f x (hf.mdifferentiable (by simp) x),PiLp.smul_apply]
  exact cartesianRowVector_smul _ _

/-- Actual finite-sum differentiation on smooth tests, before operator averaging. -/
theorem nativeCartesianRows_finsetSum {ι : Type*} (s : Finset ι)
    (f : ι → nativeTubeSourceOpen K → RealForm)
    (hf : ∀ i ∈ s, ContMDiff sourceModel 𝓘(ℝ,RealForm) ∞ (f i)) :
    nativeCartesianRows K C hC (fun x => ∑ i ∈ s,f i x) = fun x => ∑ i ∈ s,nativeCartesianRows K C hC (f i) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact nativeCartesianRows_zero K C hC
  | @insert a s ha ih =>
    have hs : ContMDiff sourceModel 𝓘(ℝ,RealForm) ∞ (fun x => ∑ i ∈ s,f i x) := by
      apply contMDiff_finsetSum
      intro i hi
      exact hf i (Finset.mem_insert_of_mem hi)
    simp only [Finset.sum_insert ha]
    change nativeCartesianRows K C hC (f a + (fun x => ∑ i ∈ s,f i x)) =
      nativeCartesianRows K C hC (f a) + (fun x => ∑ i ∈ s,nativeCartesianRows K C hC (f i) x)
    rw [nativeCartesianRows_add K C hC _ _ (hf a (Finset.mem_insert_self _ _)) hs,
      ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))]

end KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone
