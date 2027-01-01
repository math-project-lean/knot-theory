import KnotHolonomy.ContractRevision20261020.NativeNormalFrozenHodgeCutoffs

/-!
One common small coefficient cutoff for the ACTUAL scalar trace and the
ACTUAL Hodge matrix on a full original normal cover.  The frame inverse
is frozen at one point; no differentiability of a varying square root or
unmeasurable preferred frame is used.

The original inverse Gram and original signed Hodge coefficients supply
all smoothness and all small-amplitude bounds.  This is a geometric
supplier for the four-row perturbation argument, not yet a distributional
identification of the full maximal graph.  SOURCE-ONLY.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory Filter
open scoped Topology ContDiff Manifold BigOperators Matrix MatrixOrder
  Matrix.Norms.L2Operator

namespace KnotHolonomy.ContractRevision20261021.ActualNormalTraceHodgeCutoffs
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ContractRevision20261020
open NativeCovariantCalculus NativeNormalCoverMetricGram NativeNormalCoverHodge

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)

/-- The actual inverse metric in the ONE fixed inverse-Gram frame.
Q is the inverse of the frozen tangent frame P, so the same scalar
trace coefficients in the P-frame are Q g(z)^(-1) Q^t. -/
def normalFrozenTraceMatrix (s : Completion.Surface d) (z₀ z : Model 4) :
    Matrix (Fin 4) (Fin 4) ℝ :=
  nativeNormalFrozenFrameInverse S s z₀ * (nativeNormalCoverGram S s z)⁻¹ *
    (nativeNormalFrozenFrameInverse S s z₀)ᵀ

/-- The original metric, rather than a separately assumed Euclidean
principal symbol, gives the identity scalar trace at the freezing point. -/
theorem normalFrozenTraceMatrix_self (s : Completion.Surface d) (z₀ : Model 4)
    (hz₀ : z₀ ∈ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart) :
    normalFrozenTraceMatrix S s z₀ z₀ = 1 := by
  let P := nativeNormalFrozenFrameMatrix S s z₀
  let Q := nativeNormalFrozenFrameInverse S s z₀
  have hQP : Q * P = 1 := (nativeNormalFrozenFrame_matrix_inverse S s z₀ hz₀).2
  change Q * (nativeNormalCoverGram S s z₀)⁻¹ * Qᵀ = 1
  rw [nativeNormalMetric_inverse_frozenFrame S s z₀ hz₀]
  change Q * (P * Pᵀ) * Qᵀ = 1
  calc
    Q * (P * Pᵀ) * Qᵀ = (Q * P) * (Q * P)ᵀ := by
      rw [Matrix.transpose_mul]
      simp only [Matrix.mul_assoc]
    _ = 1 := by rw [hQP,Matrix.transpose_one,Matrix.one_mul]

include hS in
theorem normalFrozenTraceMatrix_contDiffOn (s : Completion.Surface d)
    (z₀ : Model 4) (i j : Fin 4) :
    ContDiffOn ℝ ∞ (fun z => normalFrozenTraceMatrix S s z₀ z i j)
      (ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart) := by
  have hI (a b : Fin 4) : ContDiffOn ℝ ∞
      (fun z => (nativeNormalCoverGram S s z)⁻¹ a b)
      (ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart) :=
    (actualCoverInverseMetric_coefficient_contDiff nu (S.metricData.surfaceMetrics s)
      (S.metricData.normalConnections s) (hS.metric.2.1.2.1 s) a b).contDiffOn
  simp only [normalFrozenTraceMatrix,Matrix.mul_apply]
  apply ContDiffOn.sum
  intro b hb
  apply ContDiffOn.mul _ contDiffOn_const
  apply ContDiffOn.sum
  intro a ha
  exact contDiffOn_const.mul (hI a b)

def normalFrozenTraceDefectMatrix (s : Completion.Surface d) (z₀ z : Model 4) :
    Matrix (Fin 4) (Fin 4) ℝ :=
  normalFrozenTraceMatrix S s z₀ z₀ - normalFrozenTraceMatrix S s z₀ z

abbrev NormalPrincipalDefectIndex := (Fin 4 × Fin 4) ⊕ (Fin 6 × Fin 6)

/-- The finite family contains BOTH the scalar inverse-metric defect
and the full retained signed Hodge defect, with the SAME freezing point. -/
def normalPrincipalDefect (s : Completion.Surface d) (z₀ : Model 4) :
    NormalPrincipalDefectIndex → Model 4 → ℝ
  | .inl ij, z => normalFrozenTraceDefectMatrix S s z₀ z ij.1 ij.2
  | .inr ij, z => nativeNormalFrozenHodgeDefectMatrix S s z₀ z ij.1 ij.2

theorem normalPrincipalDefect_self (s : Completion.Surface d) (z₀ : Model 4)
    (i : NormalPrincipalDefectIndex) : normalPrincipalDefect S s z₀ i z₀ = 0 := by
  cases i with
  | inl ij =>
      simp only [normalPrincipalDefect,normalFrozenTraceDefectMatrix,sub_self,Matrix.zero_apply]
  | inr ij =>
      simp only [normalPrincipalDefect,nativeNormalFrozenHodgeDefectMatrix_self,Matrix.zero_apply]

include hS in
theorem normalPrincipalDefect_contDiffOn (s : Completion.Surface d)
    (z₀ : Model 4) (i : NormalPrincipalDefectIndex) :
    ContDiffOn ℝ ∞ (normalPrincipalDefect S s z₀ i)
      (ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart) := by
  cases i with
  | inl ij =>
      exact contDiffOn_const.sub (normalFrozenTraceMatrix_contDiffOn S hS s z₀ ij.1 ij.2)
  | inr ij =>
      exact nativeNormalFrozenHodgeDefectMatrix_contDiffOn S hS s z₀ ij.1 ij.2

include hS in
/-- Actual Raw geometry supplies one common full-cover cutoff for both
principal defects.  The derivative cost is finite, never assumed small. -/
theorem normalTraceHodge_commonCutoff_exists (s : Completion.Surface d)
    (z₀ : Model 4) (U : Set (Model 4)) (hU : IsOpen U)
    (hUcover : U ⊆ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart)
    (hz₀ : z₀ ∈ U) (eta : ℝ) (heta : 0 < eta) :
    ∃ (Q : Set (Model 4)) (psi : Model 4 → ℝ) (D : ℝ),
      IsOpen Q ∧ z₀ ∈ Q ∧ Q ⊆ U ∧
      ContDiff ℝ ∞ psi ∧ HasCompactSupport psi ∧ tsupport psi ⊆ U ∧
      (∀ z ∈ Q, psi z = 1) ∧ (∀ z, psi z ∈ Icc 0 1) ∧ 0 ≤ D ∧
      (∀ i, ContDiff ℝ ∞ (fun z => psi z * normalPrincipalDefect S s z₀ i z)) ∧
      (∀ i, HasCompactSupport (fun z => psi z * normalPrincipalDefect S s z₀ i z)) ∧
      (∀ i z, ‖psi z * normalPrincipalDefect S s z₀ i z‖ ≤ eta) ∧
      (∀ i z, ‖fderiv ℝ (fun y => psi y * normalPrincipalDefect S s z₀ i y) z‖ ≤ D) := by
  have hf (i : NormalPrincipalDefectIndex) :
      ContDiffOn ℝ ∞ (normalPrincipalDefect S s z₀ i) U :=
    (normalPrincipalDefect_contDiffOn S hS s z₀ i).mono hUcover
  obtain ⟨Q,psi,hQ,hzQ,hQU,hpsi,hpc,hpU,hpQ,hpr,hfC,hfc,hfb,D,hD,hDb⟩ :=
    nativeFrozenCoefficientCutoffs_exists U hU (normalPrincipalDefect S s z₀)
      hf z₀ hz₀ eta heta
  refine ⟨Q,psi,D,hQ,hzQ,hQU,hpsi,hpc,hpU,hpQ,hpr,hD,?_,?_,?_,?_⟩
  · intro i
    simpa only [normalPrincipalDefect_self,sub_zero] using hfC i
  · intro i
    simpa only [normalPrincipalDefect_self,sub_zero] using hfc i
  · intro i z
    simpa only [normalPrincipalDefect_self,sub_zero] using hfb i z
  · intro i z
    simpa only [normalPrincipalDefect_self,sub_zero] using hDb i z

#print axioms normalFrozenTraceMatrix_self
#print axioms normalFrozenTraceMatrix_contDiffOn
#print axioms normalPrincipalDefect_self
#print axioms normalPrincipalDefect_contDiffOn
#print axioms normalTraceHodge_commonCutoff_exists
end KnotHolonomy.ContractRevision20261021.ActualNormalTraceHodgeCutoffs
