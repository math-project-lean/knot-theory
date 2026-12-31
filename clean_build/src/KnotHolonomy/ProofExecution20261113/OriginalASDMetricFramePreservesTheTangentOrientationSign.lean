import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Determinant
import Mathlib.Tactic.Ring
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import KnotHolonomy.FullContracts20261013.ASDSetup
import KnotHolonomy.ProofExecution20261113.CFCMetricReadout
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherHodgeLocalFrame

noncomputable section
open MeasureTheory Set Filter Function Bundle Manifold Module
open scoped MatrixOrder Matrix.Norms.L2Operator Topology ContDiff Manifold BigOperators Bundle Matrix
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 12000000

open scoped Classical
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofExecution20261113

namespace KnotHolonomy.ProofExecution20261113.OriginalASDMetricFramePreservesTheTangentOrientationSign

universe u

private theorem frame_sign {E : Type*} [AddCommGroup E] [Module ℝ E]
    (b : Basis (Fin 4) ℝ E) (o : E [⋀^Fin 4]→ₗ[ℝ] ℝ) (hn : o b ≠ 0)
    (A : Matrix (Fin 4) (Fin 4) ℝ) (ha : A.PosDef) :
    let e := fun i => ∑ j, (CFC.sqrt A)⁻¹ j i • b j
    let t := if 0 < o e then (1 : ℝ) else -1
    t = (if 0 < o b then (1 : ℝ) else -1) ∧ 0 < t * o e ∧ t * t = 1 := by
  intro e t
  have hs : (CFC.sqrt A).PosDef :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)).posDef_iff_isUnit.mpr
      ((CFC.isUnit_sqrt_iff A ha.posSemidef.nonneg).mpr ha.isUnit)
  have hd : 0 < ((CFC.sqrt A)⁻¹).det := by
    rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv]
    exact inv_pos.mpr hs.det_pos
  have hm : b.det e = ((CFC.sqrt A)⁻¹).det := by
    rw [Basis.det_apply]
    congr 1
    ext i j
    simp only [e, Basis.toMatrix_apply, ← b.equivFun_apply, ← b.equivFun_symm_apply,
      LinearEquiv.apply_symm_apply]
  have he := congrArg (fun f : E [⋀^Fin 4]→ₗ[ℝ] ℝ => f e) (o.eq_smul_basis_det b)
  change o e = o b * b.det e at he
  rw [hm] at he
  rcases lt_or_gt_of_ne hn with h | h
  · have h' : o e < 0 := by rw [he]; exact mul_neg_of_neg_of_pos h hd
    simp [t, ite_eq_right h'.not_gt, ite_eq_right h.not_gt, h']
  · have h' : 0 < o e := by rw [he]; exact mul_pos h hd
    simp [t, h, h']

theorem metric_frame_preserves_the_tangent_orientation_sign :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion
    let P := ASDGeometry.Complement G
    letI := G.ambientT2
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI : MeasurableSpace P := borel P
    let g := S.metricData.metric
    let e := fun q (i : Fin 4) => CovariantSobolev.metricFrame g q i
    let τ := fun q : P => if 0 < ASDGeometry.orientationForm G q (e q) then (1 : ℝ) else -1
    ∀ q : P,
      τ q = (if 0 < ASDGeometry.orientationForm G q (ASDGeometry.tangentFrame G q)
        then (1 : ℝ) else -1) ∧
      0 < τ q * ASDGeometry.orientationForm G q (e q) ∧ τ q * τ q = 1 := by
  intro K disk ν omega S G P g e τ q
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let b := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.map
    (ASDGeometry.tangentCoordinates G q).symm.toLinearEquiv
  let o := ASDGeometry.orientationForm G q
  have hn : o b ≠ 0 := by
    have hv : (b : Fin 4 → TangentSpace (𝓡 4) q) = fun i : Fin 4 =>
        (ASDGeometry.tangentCoordinates G q).symm (EuclideanSpace.single i 1) := by
      funext i
      exact congrArg (ASDGeometry.tangentCoordinates G q).symm
        (EuclideanSpace.basisFun_apply (Fin 4) ℝ i)
    rw [hv]
    exact OriginalASDRegularSourcePRO002HigherHodgeFrame.same_physical_orientation_nonzero_in_any_axes
      G q (ASDGeometry.tangentCoordinates G q).symm
  exact frame_sign b o.toAlternatingMap hn _
    (@CFCMetricReadout.metricGram_posDef 4 P _
      (ASDGeometry.complementCharts G) (ASDGeometry.complementManifold G) g q)

private theorem checkedExpected :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion
    let P := ASDGeometry.Complement G
    letI := G.ambientT2
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI : MeasurableSpace P := borel P
    let g := S.metricData.metric
    let e := fun q (i : Fin 4) => CovariantSobolev.metricFrame g q i
    let τ := fun q : P => if 0 < ASDGeometry.orientationForm G q (e q) then (1 : ℝ) else -1
    ∀ q : P,
      τ q = (if 0 < ASDGeometry.orientationForm G q (ASDGeometry.tangentFrame G q)
        then (1 : ℝ) else -1) ∧
      0 < τ q * ASDGeometry.orientationForm G q (e q) ∧ τ q * τ q = 1 := metric_frame_preserves_the_tangent_orientation_sign.{u}

end KnotHolonomy.ProofExecution20261113.OriginalASDMetricFramePreservesTheTangentOrientationSign
