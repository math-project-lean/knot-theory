import KnotHolonomy.ContractRevision20261021.ActualNormalTraceHodgeCutoffs

/-!
The same full normal-cover inverse metric and Hodge matrix give the
inhomogeneous principal four-row identity.  The scalar row and all three
self-dual rows are retained.  There is no hypothesis that the scalar row
vanishes, and no ASD hypothesis is used to discard the right-hand side.

All changes of coefficients below use ONE constant actual inverse-Gram
frame at z0.  This file proves the finite pointwise readout identity;
identifying a maximal graph's genuine weak equations with these rows,
and the variable-coefficient distributional H1 argument, are subsequent
obligations. Proof-only API repair on the pinned 4.35.0-rc3 runtime: explicit fixed-frame let expressions and Fin.cases successors. Original statements unchanged; native status is recorded separately.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold
open scoped Topology ContDiff Manifold BigOperators Matrix

namespace KnotHolonomy.ContractRevision20261021.ActualNormalPrincipalReadout
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ContractRevision20261020
open NativeCovariantCalculus NativeNormalCoverHodge NativeNormalFullCoverOrientation
open ActualNormalTraceHodgeCutoffs

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega)
variable {W : Type*} [AddCommGroup W] [Module ℝ W]

/-- The inhomogeneous version of the original frozen Hodge identity.
Its source is the SAME original nonzero self-dual readout c + H(z)c. -/
theorem normalHodge_inhomogeneous_identity
    (s : Completion.Surface d) (z₀ z : Model 4)
    (hz₀ : z₀ ∈ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart)
    (c : Fin 6 → W) :
    let L := nativeExteriorTwoMatrix (nativeNormalFrozenFrameMatrix S s z₀)
    let u := nativeCoefficientMatrixAction L c
    u + actualNormalFullCoverOrientationSign S.completion nu (S.atlas.charts s).chart z₀ •
        nativeCoefficientMatrixAction nativeHodgePairMatrix u =
      nativeCoefficientMatrixAction L
        (c + nativeCoefficientMatrixAction (actualNormalCoverHodgeCoefficient S s z) c) +
      nativeCoefficientMatrixAction (nativeNormalFrozenHodgeDefectMatrix S s z₀ z) u := by
  let L := nativeExteriorTwoMatrix (nativeNormalFrozenFrameMatrix S s z₀)
  let B := nativeExteriorTwoMatrix (nativeNormalFrozenFrameInverse S s z₀)
  let u := nativeCoefficientMatrixAction L c
  have hBL : B * L = 1 := nativeExteriorTwoMatrix_inverse _ _
    (nativeNormalFrozenFrame_matrix_inverse S s z₀ hz₀).1
  have hBu : nativeCoefficientMatrixAction B u = c := by
    rw [← nativeCoefficientMatrixAction_mul,hBL,nativeCoefficientMatrixAction_one]
  have hfixed : nativeCoefficientMatrixAction L
      (nativeCoefficientMatrixAction (actualNormalCoverHodgeCoefficient S s z₀) c) =
      actualNormalFullCoverOrientationSign S.completion nu (S.atlas.charts s).chart z₀ •
        nativeCoefficientMatrixAction nativeHodgePairMatrix u := by
    rw [← nativeCoefficientMatrixAction_mul]
    change nativeCoefficientMatrixAction
      (nativeExteriorTwoMatrix (nativeNormalFrozenFrameMatrix S s z₀) *
        nativeActualNormalHodgeMatrix S s z₀) c = _
    rw [nativeNormalFrozenHodgeMatrix_intertwining S s z₀ hz₀,
      nativeCoefficientMatrixAction_mul,nativeCoefficientMatrixAction_smul]
  have hdefect : nativeCoefficientMatrixAction
      (nativeNormalFrozenHodgeDefectMatrix S s z₀ z) u =
      nativeCoefficientMatrixAction L
        (nativeCoefficientMatrixAction (actualNormalCoverHodgeCoefficient S s z₀) c) -
      nativeCoefficientMatrixAction L
        (nativeCoefficientMatrixAction (actualNormalCoverHodgeCoefficient S s z) c) := by
    change nativeCoefficientMatrixAction
      (L * (nativeActualNormalHodgeMatrix S s z₀ - nativeActualNormalHodgeMatrix S s z) * B) u = _
    rw [nativeCoefficientMatrixAction_mul,hBu,nativeCoefficientMatrixAction_mul,
      nativeCoefficientMatrixAction_sub,nativeCoefficientMatrixAction_map_sub]
    rfl
  change u + _ = _ + _
  rw [nativeCoefficientMatrixAction_map_add,hdefect,hfixed]
  change u + _ = (u + _) + (_ - _)
  abel

/-- The same identity expressed in the ONE fixed frame.  Its inverse
is the actual exterior-square inverse Q, not a new tensor witness. -/
theorem normalHodge_fixedFrame_identity
    (s : Completion.Surface d) (z₀ z : Model 4)
    (hz₀ : z₀ ∈ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart)
    (u : Fin 6 → W) :
    let L := nativeExteriorTwoMatrix (nativeNormalFrozenFrameMatrix S s z₀)
    let B := nativeExteriorTwoMatrix (nativeNormalFrozenFrameInverse S s z₀)
    let c := nativeCoefficientMatrixAction B u
    u + actualNormalFullCoverOrientationSign S.completion nu (S.atlas.charts s).chart z₀ •
        nativeCoefficientMatrixAction nativeHodgePairMatrix u =
      nativeCoefficientMatrixAction L
        (c + nativeCoefficientMatrixAction (actualNormalCoverHodgeCoefficient S s z) c) +
      nativeCoefficientMatrixAction (nativeNormalFrozenHodgeDefectMatrix S s z₀ z) u := by
  let L := nativeExteriorTwoMatrix (nativeNormalFrozenFrameMatrix S s z₀)
  let B := nativeExteriorTwoMatrix (nativeNormalFrozenFrameInverse S s z₀)
  let c := nativeCoefficientMatrixAction B u
  have hLB : L * B = 1 := nativeExteriorTwoMatrix_inverse _ _
    (nativeNormalFrozenFrame_matrix_inverse S s z₀ hz₀).2
  have hLc : nativeCoefficientMatrixAction L c = u := by
    rw [← nativeCoefficientMatrixAction_mul,hLB,nativeCoefficientMatrixAction_one]
  have h := normalHodge_inhomogeneous_identity S s z₀ z hz₀ c
  dsimp only at h ⊢
  change nativeCoefficientMatrixAction L c +
      actualNormalFullCoverOrientationSign S.completion nu (S.atlas.charts s).chart z₀ •
        nativeCoefficientMatrixAction nativeHodgePairMatrix (nativeCoefficientMatrixAction L c) =
      nativeCoefficientMatrixAction L
        (c + nativeCoefficientMatrixAction (actualNormalCoverHodgeCoefficient S s z) c) +
      nativeCoefficientMatrixAction (nativeNormalFrozenHodgeDefectMatrix S s z₀ z)
        (nativeCoefficientMatrixAction L c) at h
  rw [hLc] at h
  exact h

/-- Ordered first-derivative coefficients are converted to the SAME
alternating tensor in the original pair order 01,02,03,23,31,12. -/
def alternatingJetCoefficients (M : Fin 4 → Fin 4 → W) (k : Fin 6) : W :=
  M (ASDGeometry.pairFirst k) (ASDGeometry.pairSecond k) -
    M (ASDGeometry.pairSecond k) (ASDGeometry.pairFirst k)

def fourRowLowIndex : Fin 3 → Fin 6 := ![0,1,2]
def fourRowHighIndex : Fin 3 → Fin 6 := ![3,4,5]

def frozenFourJetReadout (sigma : ℝ) (M : Fin 4 → Fin 4 → W) : Fin 4 → W :=
  Fin.cases (∑ i, M i i) (fun r =>
    alternatingJetCoefficients M (fourRowLowIndex r) +
      sigma • alternatingJetCoefficients M (fourRowHighIndex r))

/-- The scalar row is the actual inverse-metric contraction.  The three
other rows are twice the actual self-dual tensor, read in ONE fixed
actual frame; the factor two has not been changed or silently removed. -/
def normalFourJetReadout (s : Completion.Surface d) (z₀ z : Model 4)
    (M : Fin 4 → Fin 4 → W) : Fin 4 → W :=
  let L := nativeExteriorTwoMatrix (nativeNormalFrozenFrameMatrix S s z₀)
  let B := nativeExteriorTwoMatrix (nativeNormalFrozenFrameInverse S s z₀)
  let c := nativeCoefficientMatrixAction B (alternatingJetCoefficients M)
  Fin.cases (∑ i, ∑ j, normalFrozenTraceMatrix S s z₀ z i j • M i j)
    (fun r => nativeCoefficientMatrixAction L
      (c + nativeCoefficientMatrixAction (actualNormalCoverHodgeCoefficient S s z) c)
      (fourRowLowIndex r))

def normalFourJetDefect (s : Completion.Surface d) (z₀ z : Model 4)
    (M : Fin 4 → Fin 4 → W) : Fin 4 → W :=
  Fin.cases (∑ i, ∑ j, normalFrozenTraceDefectMatrix S s z₀ z i j • M i j)
    (fun r => nativeCoefficientMatrixAction
      (nativeNormalFrozenHodgeDefectMatrix S s z₀ z)
      (alternatingJetCoefficients M) (fourRowLowIndex r))

/-- Original actual geometry supplies the scalar frozen-row identity.
No divergence-free or zero-scalar premise is imposed. -/
theorem normalTrace_inhomogeneous_identity
    (s : Completion.Surface d) (z₀ z : Model 4)
    (hz₀ : z₀ ∈ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart)
    (M : Fin 4 → Fin 4 → W) :
    (∑ i, M i i) =
      (∑ i, ∑ j, normalFrozenTraceMatrix S s z₀ z i j • M i j) +
      (∑ i, ∑ j, normalFrozenTraceDefectMatrix S s z₀ z i j • M i j) := by
  have hcenter : (∑ i, ∑ j, normalFrozenTraceMatrix S s z₀ z₀ i j • M i j) =
      ∑ i, M i i := by
    rw [normalFrozenTraceMatrix_self S s z₀ hz₀]
    simp [Matrix.one_apply]
  rw [← hcenter]
  simp only [normalFrozenTraceDefectMatrix,Matrix.sub_apply,sub_smul,
    Finset.sum_sub_distrib]
  abel

/-- All FOUR rows share the same original metric, Hodge operator,
derivative array M, freezing point, and coefficient transformation.
This is a finite readout identity, not yet an equality of closed graphs. -/
theorem normalFourJetReadout_add_defect
    (s : Completion.Surface d) (z₀ z : Model 4)
    (hz₀ : z₀ ∈ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart)
    (M : Fin 4 → Fin 4 → W) :
    frozenFourJetReadout
      (actualNormalFullCoverOrientationSign S.completion nu (S.atlas.charts s).chart z₀) M =
      normalFourJetReadout S s z₀ z M + normalFourJetDefect S s z₀ z M := by
  have hsp := normalHodge_fixedFrame_identity S s z₀ z hz₀
    (alternatingJetCoefficients M)
  dsimp only at hsp
  rw [nativeHodgePairMatrix_action] at hsp
  have hpair (r : Fin 3) :
      ASDGeometry.complementaryPair (fourRowLowIndex r) = fourRowHighIndex r := by
    fin_cases r <;> rfl
  funext i
  refine Fin.cases ?_ (fun r => ?_) i
  · exact normalTrace_inhomogeneous_identity S s z₀ z hz₀ M
  · have hr := congrFun hsp (fourRowLowIndex r)
    simpa only [frozenFourJetReadout,normalFourJetReadout,normalFourJetDefect,
      Fin.cases_succ,Pi.add_apply,Pi.smul_apply,hpair] using hr

/-- Expansion of the frozen readout into the actual four directional
rows.  The orientation sigma occurs only in the three curl terms. -/
theorem frozenFourJetReadout_formula (sigma : ℝ) (M : Fin 4 → Fin 4 → W) :
    frozenFourJetReadout sigma M =
      ![M 0 0 + M 1 1 + M 2 2 + M 3 3,
        M 0 1 - M 1 0 + sigma • (M 2 3 - M 3 2),
        M 0 2 - M 2 0 + sigma • (M 3 1 - M 1 3),
        M 0 3 - M 3 0 + sigma • (M 1 2 - M 2 1)] := by
  funext i
  refine Fin.cases ?_ (fun r => ?_) i
  · simp [frozenFourJetReadout,Fin.sum_univ_succ,add_assoc]
  · fin_cases r <;> rfl

#print axioms normalHodge_inhomogeneous_identity
#print axioms normalHodge_fixedFrame_identity
#print axioms normalTrace_inhomogeneous_identity
#print axioms normalFourJetReadout_add_defect
#print axioms frozenFourJetReadout_formula
end KnotHolonomy.ContractRevision20261021.ActualNormalPrincipalReadout
