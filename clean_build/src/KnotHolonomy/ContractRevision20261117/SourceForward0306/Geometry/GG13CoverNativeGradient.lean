import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG13CoverNativeProduct
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter
open scoped Topology ContDiff BigOperators
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG13CoverNative
open KnotHolonomy.FullContracts20261013 ASDSectors ASDAdjoint
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG13
open KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG13CoverFirstOrder

def gradientCoefficient (y : Model 4 → Model 4) (v : Model 4) (i : Fin 4) (x : Model 4) : ℝ :=
  (fderiv ℝ y x v) i

theorem gradientCoefficient_smoothAt (y : Model 4 → Model 4) (U : Set (Model 4))
    (hU : IsOpen U) (hy : ContDiffOn ℝ ∞ y U) (x : Model 4) (hx : x∈U)
    (v : Model 4) (i : Fin 4) : ContDiffAt ℝ ∞ (gradientCoefficient y v i) x := by
  have hdy : ContDiffOn ℝ ∞ (fderiv ℝ y) U := hy.fderiv_of_isOpen hU (by simp)
  have h := (hdy.contDiffAt (hU.mem_nhds hx)).clm_apply
    (contDiffAt_const : ContDiffAt ℝ ∞ (fun _ : Model 4 => v) x)
  exact (PiLp.proj 2 (fun _ : Fin 4 => ℝ) i).contDiff.contDiffAt.comp x h

theorem gradientCoefficient_fderiv (y : Model 4 → Model 4) (U : Set (Model 4))
    (hU : IsOpen U) (hy : ContDiffOn ℝ ∞ y U) (x : Model 4) (hx : x∈U)
    (v w : Model 4) (i : Fin 4) :
    fderiv ℝ (gradientCoefficient y w i) x v = (fderiv ℝ (fderiv ℝ y) x v w) i := by
  have hdy : ContDiffOn ℝ ∞ (fderiv ℝ y) U := hy.fderiv_of_isOpen hU (by simp)
  have hd : DifferentiableAt ℝ (fderiv ℝ y) x :=
    (hdy.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)
  have h := (PiLp.proj 2 (fun _ : Fin 4 => ℝ) i).hasFDerivAt.comp x
    (hd.hasFDerivAt.clm_apply (hasFDerivAt_const w x))
  change HasFDerivAt (gradientCoefficient y w i) _ x at h
  rw [h.fderiv]
  simp only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.add_apply,
    ContinuousLinearMap.flip_apply,ContinuousLinearMap.zero_apply,map_zero,zero_add]
  rfl

theorem actualCoverDirection_congr_germ (B : ActualCoverCoefficients)
    (f g : Model 4 → AdjointModel) (x v : Model 4) (h : f =ᶠ[𝓝 x] g) :
    actualCoverDirection B f v x = actualCoverDirection B g v x := by
  unfold actualCoverDirection
  rw [h.fderiv_eq,h.eq_of_nhds]

/-- The mixed coordinate derivatives cancel by the actual Hessian symmetry.
This internal lemma consumes a first-order germ, which the native bridge
supplies from the original hS cover connection law. -/
theorem actualCoverCurvature_of_gradient_relation
    (B : ActualCoverCoefficients) (f : Model 4 → AdjointModel)
    (g : Fin 4 → Model 4 → AdjointModel) (y : Model 4 → Model 4)
    (U : Set (Model 4)) (hU : IsOpen U)
    (hB : ContDiffOn ℝ ∞ B U) (hf : ContDiffOn ℝ ∞ f U)
    (hy : ContDiffOn ℝ ∞ y U) (x : Model 4) (hx : x∈U)
    (hg : ∀ i, DifferentiableAt ℝ (g i) x)
    (hrel : ∀ ξ : Model 4, actualCoverDirection B f ξ =ᶠ[𝓝 x]
      fun r => ∑ i : Fin 4, gradientCoefficient y ξ i r • g i r)
    (v w : Model 4) :
    actualCoverCurvatureOperator B x v w (f x) =
      ∑ i : Fin 4, (gradientCoefficient y w i x • actualCoverDirection B (g i) v x -
        gradientCoefficient y v i x • actualCoverDirection B (g i) w x) := by
  rw [← actualCoverDirection_commutator B f U hU hB hf x hx v w]
  rw [actualCoverDirection_congr_germ B _ _ x v (hrel w),
    actualCoverDirection_congr_germ B _ _ x w (hrel v)]
  rw [actualCoverDirection_sum_smul B (fun i => gradientCoefficient y w i) g x v
      (fun i => (gradientCoefficient_smoothAt y U hU hy x hx w i).differentiableAt (by simp)) hg,
    actualCoverDirection_sum_smul B (fun i => gradientCoefficient y v i) g x w
      (fun i => (gradientCoefficient_smoothAt y U hU hy x hx v i).differentiableAt (by simp)) hg]
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [gradientCoefficient_fderiv y U hU hy x hx v w i,
    gradientCoefficient_fderiv y U hU hy x hx w v i]
  have hsym := ((hy.contDiffAt (hU.mem_nhds hx)).isSymmSndFDerivAt (by simp)) v w
  rw [hsym]
  abel

end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG13CoverNative
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG13CoverNative.gradientCoefficient_fderiv
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG13CoverNative.actualCoverCurvature_of_gradient_relation
