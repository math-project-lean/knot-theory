import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherFullAxisCovariantRow
import KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholmNativeOrderAndCompactCutoff

noncomputable section
open Set Function Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open OriginalASDLinearizationToNativeFredholm OriginalASDDataToCoulombQuotient
open scoped Topology ContDiff Manifold BigOperators
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 8192
set_option maxHeartbeats 3500000
set_option synthInstance.maxHeartbeats 150000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherFullAxisFirstJetCoordinates
universe u v

/-- The original full-cover reconstruction retains every literal ordered
coordinate, in arbitrary tensor rank. -/
theorem same_full_cover_reconstruction_retains_every_ordered_coordinate
    {F : Type v} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (p : ℕ) (a : (Fin p → Fin 4) → F) (alpha : Fin p → Fin 4) :
    fullCoverTensorReconstruct p a
      (fun i => EuclideanSpace.basisFun (Fin 4) ℝ (alpha i)) = a alpha := by
  classical
  rw [full_cover_tensor_reconstruct_coefficient_sum]
  simp [fullCoverCoordinateMonomial]
  have hIndicator (x : Fin p → Fin 4) :
      (∏ i : Fin p, if x i = alpha i then (1 : ℝ) else 0) =
        if x = alpha then 1 else 0 := by
    by_cases hx : x = alpha
    · subst x
      simp
    · rw [ite_eq_right hx]
      obtain ⟨i,hi⟩ := Function.ne_iff.mp hx
      exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)
  simp_rw [hIndicator]
  simp

/-- The literal rank-one native covariant jet uses the same actual bundled
metric and the exact B from CoverConnectionCondition. This exposes the four
ordinary derivatives and the original Christoffel term without changing a
frame or introducing a native-admission premise. -/
theorem same_actual_full_axis_first_jet_has_its_four_literal_rank_one_rows
    {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk nu omega) (hGeom : S.GeometryConditions)
    (s : Completion.Surface disk)
    (B : Model 4 → Model 4 →L[ℝ] ASDAdjoint.AdjointModel →L[ℝ] ASDAdjoint.AdjointModel)
    (theta : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin 1 => Model 4)
      ASDAdjoint.AdjointModel) (z : Model 4) (i j : Fin 4) :
    let e := EuclideanSpace.basisFun (Fin 4) ℝ
    let gc := actualCoverSmoothMetric nu (S.metricData.surfaceMetrics s)
      (S.metricData.normalConnections s) (hGeom.metric.2.1.2.1 s)
    actualOriginalCoverFirstJetTensor S hGeom s 1 B theta z ![e i,e j] =
      (fderiv ℝ theta z (e i)) ![e j] + B z (e i) (theta z ![e j]) -
        ∑ o : Fin 4, CovariantSobolev.christoffel gc (0 : Model 4) z o i j •
          theta z ![e o] := by
  intro e gc
  unfold actualOriginalCoverFirstJetTensor
  have h := same_full_cover_reconstruction_retains_every_ordered_coordinate 2
    (fun alpha : Fin 2 → Fin 4 =>
      (fderiv ℝ theta z (e (alpha 0))) (fun j => e (alpha j.succ)) +
        B z (e (alpha 0)) (theta z (fun j => e (alpha j.succ))) -
        ∑ j : Fin 1, ∑ o : Fin 4,
          CovariantSobolev.christoffel gc (0 : Model 4) z o (alpha 0) (alpha j.succ) •
            theta z (Function.update (fun k => e (alpha k.succ)) j (e o))) ![i,j]
  have hVec2 : (fun k : Fin 2 => e (![i,j] k)) = ![e i,e j] := by
    funext k
    fin_cases k <;> rfl
  have hVec1 (v : Model 4) : (fun _ : Fin 1 => v) = ![v] := by
    funext k
    fin_cases k
    rfl
  have hUpdate (v w : Model 4) :
      Function.update (fun _ : Fin 1 => v) 0 w = ![w] := by
    funext k
    fin_cases k
    simp
  have hVec2' :
      (fun k : Fin 2 => EuclideanSpace.single (![i,j] k) (1 : ℝ)) =
        ![EuclideanSpace.single i (1 : ℝ),EuclideanSpace.single j (1 : ℝ)] := by
    simpa [e] using hVec2
  have hUpdateVec (v w : Model 4) :
      Function.update (![v] : Fin 1 → Model 4) 0 w = ![w] := by
    funext k
    fin_cases k
    simp
  simpa [e,gc,Fin.sum_univ_one,hVec2',hVec1,hUpdate,hUpdateVec] using h

/-- The exact weight-normalization symbol is the derivative of that same
scalar multiplied by the original one-form coefficient. -/
theorem same_actual_full_axis_scalar_symbol_has_its_literal_rank_one_row
    (df : Model 4 →L[ℝ] ℝ)
    (theta : ContinuousMultilinearMap ℝ (fun _ : Fin 1 => Model 4) ASDAdjoint.AdjointModel)
    (i j : Fin 4) :
    let e := EuclideanSpace.basisFun (Fin 4) ℝ
    actualCoverFirstJetScalarSymbol 1 df theta ![e i,e j] =
      df (e i) • theta ![e j] := by
  intro e
  unfold actualCoverFirstJetScalarSymbol
  rw [actual_original_cover_cutoff_jet_symbol_reconstruct]
  rfl

end KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherFullAxisFirstJetCoordinates
