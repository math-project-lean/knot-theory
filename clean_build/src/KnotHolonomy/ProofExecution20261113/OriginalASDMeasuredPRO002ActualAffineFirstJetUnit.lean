import KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002UniformFullAxisCores
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherActualCoverZeroIdentification
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherWeightOperators
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherFullAxisNativeClosure
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002LowRealizations
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherFullAxisFirstJetCoordinates
import Mathlib.Analysis.Normed.Module.Multilinear.Curry
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherFullAxisSignedCoefficientExtension
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherFullAxisReferenceCoefficient
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherOrdinarySmoothReferenceGain
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002NativeBodyFullRankRead


section

noncomputable section
open Set Function Manifold
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open OriginalASDLinearizationToNativeFredholm OriginalASDDataToCoulombQuotient
open OriginalASDRegularSourcePRO002HigherFullAxisFirstJetCoordinates
open scoped Topology ContDiff Manifold BigOperators InnerProductSpace
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 8192
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 170000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherFullAxisAffineFirstJet
universe u
private abbrev V := Model 4
private abbrev Ad := ASDAdjoint.AdjointModel
private abbrev One := ContinuousMultilinearMap ℝ (fun _ : Fin 1 => V) Ad

local instance : NormedAddCommGroup V := PiLp.normedAddCommGroup 2 (fun _ : Fin 4 => ℝ)
local instance : NormedSpace ℝ V := PiLp.normedSpace 2 ℝ (fun _ : Fin 4 => ℝ)
local instance : NormedAddCommGroup One := ContinuousMultilinearMap.normedAddCommGroup
local instance : NormedSpace ℝ One := ContinuousMultilinearMap.normedSpace

private def oneFormLinear : One →L[ℝ] (V →L[ℝ] Ad) :=
  (continuousMultilinearCurryFin1 ℝ V Ad).toContinuousLinearEquiv.toContinuousLinearMap

private theorem oneFormLinear_value (T : One) (v : V) : oneFormLinear T v = T ![v] := by
  change T (Fin.snoc 0 v) = _
  congr 1
  funext j
  fin_cases j
  rfl

private theorem curried_two_value (T : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => V) Ad)
    (u v : V) : oneFormLinear (T.curryLeft u) v = T ![u,v] := by
  rw [oneFormLinear_value,ContinuousMultilinearMap.curryLeft_apply]
  rfl

/-- The literal original Christoffel map has its printed finite standard-axis
value. It is the actual bundled metric map, not an independently chosen connection. -/
theorem same_original_cover_christoffel_has_its_standard_axis_value
    (g : SmoothMetric (n := 4) V) (z : V) (i j : Fin 4) :
    originalCoverChristoffelLinear g z
      (EuclideanSpace.basisFun (Fin 4) ℝ i) (EuclideanSpace.basisFun (Fin 4) ℝ j) =
      ∑ o : Fin 4, CovariantSobolev.christoffel g (0 : V) z o i j •
        EuclideanSpace.basisFun (Fin 4) ℝ o := by
  simp [originalCoverChristoffelLinear,EuclideanSpace.inner_single_left,PiLp.single_apply]

/-- The verified standard-axis first-jet identity is bilinear in both actual
cover directions, and therefore gives its literal formula for every u,v. -/
theorem same_actual_full_axis_first_jet_has_its_literal_two_direction_value
    {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk nu omega) (hGeom : S.GeometryConditions)
    (s : Completion.Surface disk) (B : V → V →L[ℝ] Ad →L[ℝ] Ad)
    (theta : V → One) (z u v : V) :
    let gc := actualCoverSmoothMetric nu (S.metricData.surfaceMetrics s)
      (S.metricData.normalConnections s) (hGeom.metric.2.1.2.1 s)
    actualOriginalCoverFirstJetTensor S hGeom s 1 B theta z ![u,v] =
      (fderiv ℝ theta z u) ![v] + B z u (theta z ![v]) -
        theta z ![originalCoverChristoffelLinear gc z u v] := by
  intro gc
  let native := actualOriginalCoverFirstJetTensor S hGeom s 1 B theta z
  let linearTheta := oneFormLinear (theta z)
  let cov : V →L[ℝ] V →L[ℝ] Ad :=
    oneFormLinear.comp (fderiv ℝ theta z) +
      (ContinuousLinearMap.precomp Ad linearTheta).comp (B z) -
      ((ContinuousLinearMap.compL ℝ V V Ad) linearTheta).comp (originalCoverChristoffelLinear gc z)
  let lhs : V →L[ℝ] V →L[ℝ] Ad := oneFormLinear.comp native.curryLeft
  let basis := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
  have hAxes (i j : Fin 4) : lhs (basis i) (basis j) = cov (basis i) (basis j) := by
    change oneFormLinear (native.curryLeft (basis i)) (basis j) =
      oneFormLinear (fderiv ℝ theta z (basis i)) (basis j) +
        B z (basis i) (linearTheta (basis j)) -
          linearTheta (originalCoverChristoffelLinear gc z (basis i) (basis j))
    rw [curried_two_value,oneFormLinear_value]
    change native ![EuclideanSpace.basisFun (Fin 4) ℝ i,EuclideanSpace.basisFun (Fin 4) ℝ j] =
      (fderiv ℝ theta z (EuclideanSpace.basisFun (Fin 4) ℝ i))
        ![EuclideanSpace.basisFun (Fin 4) ℝ j] +
      B z (EuclideanSpace.basisFun (Fin 4) ℝ i)
        (linearTheta (EuclideanSpace.basisFun (Fin 4) ℝ j)) -
      linearTheta (originalCoverChristoffelLinear gc z
        (EuclideanSpace.basisFun (Fin 4) ℝ i) (EuclideanSpace.basisFun (Fin 4) ℝ j))
    rw [same_original_cover_christoffel_has_its_standard_axis_value,map_sum]
    simp only [map_smul,linearTheta,oneFormLinear_value]
    exact same_actual_full_axis_first_jet_has_its_four_literal_rank_one_rows S hGeom s B theta z i j
  have hLinear : lhs.toLinearMap = cov.toLinearMap := by
    apply basis.ext
    intro i
    have hi : (lhs (basis i)).toLinearMap = (cov (basis i)).toLinearMap := by
      apply basis.ext
      intro j
      exact hAxes i j
    exact ContinuousLinearMap.ext (fun v => congrArg (fun f : V →ₗ[ℝ] Ad => f v) hi)
  have h := congrArg (fun f : V →ₗ[ℝ] (V →L[ℝ] Ad) => f u v) hLinear
  change oneFormLinear (native.curryLeft u) v =
    oneFormLinear (fderiv ℝ theta z u) v + B z u (oneFormLinear (theta z) v) -
      oneFormLinear (theta z) (originalCoverChristoffelLinear gc z u v) at h
  rw [curried_two_value] at h
  simpa only [oneFormLinear_value] using h

/-- Both affine coordinate precomposition and the actual covariant argument
slot L are present in the rank-one derivative. -/
theorem same_affine_rank_one_pullback_has_its_literal_first_derivative
    (center : V) (L : V ≃L[ℝ] V) (theta : V → One) (x : V)
    (hTheta : DifferentiableAt ℝ theta (center + L x)) (u v : V) :
    let pull := fun y => (theta (center + L y)).compContinuousLinearMap (fun _ => L.toContinuousLinearMap)
    (fderiv ℝ pull x u) ![v] = (fderiv ℝ theta (center + L x) (L u)) ![L v] := by
  intro pull
  let A : One →L[ℝ] One := ContinuousMultilinearMap.compContinuousLinearMapL
    (fun _ : Fin 1 => L.toContinuousLinearMap)
  have hCoord : HasFDerivAt (fun y : V => center + L y) L.toContinuousLinearMap x := by
    exact L.toContinuousLinearMap.hasFDerivAt.const_add center
  have hInner : HasFDerivAt (fun y : V => theta (center + L y))
      ((fderiv ℝ theta (center + L x)).comp L.toContinuousLinearMap) x := by
    simpa only [Function.comp_def] using
      (HasFDerivAt.comp (f := fun y : V => center + L y) (g := theta)
        (f' := L.toContinuousLinearMap) (g' := fderiv ℝ theta (center + L x))
        x hTheta.hasFDerivAt hCoord)
  have hAconst : HasFDerivAt (fun _ : V => A)
      (0 : V →L[ℝ] (One →L[ℝ] One)) x := hasFDerivAt_const A x
  have hCompose : HasFDerivAt pull
      (A.comp ((fderiv ℝ theta (center + L x)).comp L.toContinuousLinearMap)) x := by
    change HasFDerivAt (fun y : V => A (theta (center + L y)))
      (A.comp ((fderiv ℝ theta (center + L x)).comp L.toContinuousLinearMap)) x
    simpa only [ContinuousLinearMap.flip_zero,ContinuousLinearMap.zero_apply,add_zero] using
      (HasFDerivAt.clm_apply (𝕜 := ℝ) (E := V) (G := One) (H := One)
        (c := fun _ : V => A) (c' := (0 : V →L[ℝ] (One →L[ℝ] One)))
        (u := fun y : V => theta (center + L y))
        (u' := (fderiv ℝ theta (center + L x)).comp L.toContinuousLinearMap)
        (x := x) hAconst hInner)
  have h := hCompose.fderiv
  have hv := congrArg (fun D : V →L[ℝ] One => D u ![v]) h
  change (fderiv ℝ pull x u) ![v] =
    (fderiv ℝ theta (center + L x) (L u)) (fun j : Fin 1 => L (![v] j)) at hv
  have hArg : (fun j : Fin 1 => L (![v] j)) = ![L v] := by
    funext j
    fin_cases j
    rfl
  simpa only [hArg] using hv

/-- The same normalized L frame yields the actual covariant row with the
literal pulled original connection and Christoffel map. -/
theorem same_actual_affine_rank_one_first_jet_has_its_pulled_connection_row
    {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk nu omega) (hGeom : S.GeometryConditions)
    (s : Completion.Surface disk) (B : V → V →L[ℝ] Ad →L[ℝ] Ad)
    (center : V) (L : V ≃L[ℝ] V) (theta : V → One) (x : V)
    (hTheta : DifferentiableAt ℝ theta (center + L x)) (u v : V) :
    let gc := actualCoverSmoothMetric nu (S.metricData.surfaceMetrics s)
      (S.metricData.normalConnections s) (hGeom.metric.2.1.2.1 s)
    let pull := fun y => (theta (center + L y)).compContinuousLinearMap (fun _ => L.toContinuousLinearMap)
    actualOriginalCoverFirstJetTensor S hGeom s 1 B theta (center + L x) ![L u,L v] =
      (fderiv ℝ pull x u) ![v] + B (center + L x) (L u) (pull x ![v]) -
        pull x ![L.symm (originalCoverChristoffelLinear gc (center + L x) (L u) (L v))] := by
  intro gc pull
  rw [same_actual_full_axis_first_jet_has_its_literal_two_direction_value]
  rw [same_affine_rank_one_pullback_has_its_literal_first_derivative center L theta x hTheta u v]
  have hPull (w : V) : pull x ![w] = theta (center + L x) ![L w] := by
    change theta (center + L x) (fun j : Fin 1 => L (![w] j)) = _
    congr 1
    funext j
    fin_cases j
    rfl
  rw [hPull,hPull,L.apply_symm_apply]

end KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherFullAxisAffineFirstJet

end -- original noncomputable section
end -- isolated draft
