import P040DG03DoubleOrientation

/-! The original smooth top form defines exactly its fibre orientation ray.
Its tangent-trivialization coordinate is the original smooth chart density. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 300000
set_option maxRecDepth 4000
open Set Function Filter Bundle Manifold Module
open scoped Topology ContDiff Manifold
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P040Orientation

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Model n) M]
    [IsManifold (𝓡 n) ∞ M] (O : SmoothOrientation (n:=n) M)

lemma topForm_alternating_ne_zero (p : M) : (O.topForm p).toAlternatingMap ≠ 0 := by
  intro h
  apply O.nonvanishing p
  exact ContinuousAlternatingMap.toAlternatingMap_injective h

def topFormOrientationAt (p : M) : Orientation ℝ (TangentSpace (𝓡 n) p) (Fin n) :=
  rayOfNeZero ℝ (O.topForm p).toAlternatingMap (topForm_alternating_ne_zero O p)

def topFormChartEquiv (a p : M) (hp : p ∈ (chartAt (Model n) a).source) :
    TangentSpace (𝓡 n) p ≃L[ℝ] Model n :=
  (trivializationAt (Model n) (TangentSpace (𝓡 n)) a).continuousLinearEquivAt ℝ p
    (by simpa only [TangentBundle.trivializationAt_baseSet] using hp)

def topFormChartCoordinate (a p : M) (hp : p ∈ (chartAt (Model n) a).source) :
    Model n [⋀^Fin n]→ₗ[ℝ] ℝ :=
  (O.topForm p).toAlternatingMap.compLinearMap (topFormChartEquiv a p hp).symm.toLinearMap

lemma topFormChartCoordinate_ne_zero (a p : M) (hp : p ∈ (chartAt (Model n) a).source) :
    topFormChartCoordinate O a p hp ≠ 0 := by
  intro h
  exact topForm_alternating_ne_zero O p
    (((O.topForm p).toAlternatingMap.compLinearEquiv_eq_zero_iff
      (topFormChartEquiv a p hp).symm.toLinearEquiv).mp h)

lemma map_topFormOrientationAt (a p : M) (hp : p ∈ (chartAt (Model n) a).source) :
    (Trivialization.mapOrientation (Fin n)
      (trivializationAt (Model n) (TangentSpace (𝓡 n)) a) hp) (topFormOrientationAt O p) =
        rayOfNeZero ℝ (topFormChartCoordinate O a p hp) (topFormChartCoordinate_ne_zero O a p hp) := rfl

def topFormChartDensity (a : M) (z : Model n) : ℝ :=
  O.topForm ((extChartAt (𝓡 n) a).symm z) (chartFrame a z)

lemma topFormChartCoordinate_basis (a p : M) (hp : p ∈ (chartAt (Model n) a).source) :
    topFormChartCoordinate O a p hp (EuclideanSpace.basisFun (Fin n) ℝ) =
      topFormChartDensity O a (extChartAt (𝓡 n) a p) := by
  have hL : ((topFormChartEquiv a p hp).symm : Model n →L[ℝ] TangentSpace (𝓡 n) p) =
      mfderiv (𝓡 n) (𝓡 n) (extChartAt (𝓡 n) a).symm (extChartAt (𝓡 n) a p) := by
    rw [topFormChartEquiv,Trivialization.symm_continuousLinearEquivAt_eq',
      TangentBundle.symmL_trivializationAt hp]
    simp
  change O.topForm p (fun i => (topFormChartEquiv a p hp).symm
    (EuclideanSpace.basisFun (Fin n) ℝ i)) = _
  have hp' : p ∈ (extChartAt (𝓡 n) a).source := by simpa using hp
  have hform : (show Model n [⋀^Fin n]→L[ℝ] ℝ from
      O.topForm ((extChartAt (𝓡 n) a).symm (extChartAt (𝓡 n) a p))) = O.topForm p :=
    congrArg (fun q : M => (show Model n [⋀^Fin n]→L[ℝ] ℝ from O.topForm q))
      ((extChartAt (𝓡 n) a).left_inv hp')
  have hv : (fun i => (topFormChartEquiv a p hp).symm
      (EuclideanSpace.basisFun (Fin n) ℝ i)) = chartFrame a (extChartAt (𝓡 n) a p) := by
    funext i
    exact congrArg (fun f : Model n →L[ℝ] TangentSpace (𝓡 n) p => f
      (EuclideanSpace.basisFun (Fin n) ℝ i)) hL
  exact (congrArg (O.topForm p) hv).trans
    (congrArg (fun F : Model n [⋀^Fin n]→L[ℝ] ℝ => F
      (chartFrame a (extChartAt (𝓡 n) a p))) hform.symm)

lemma topFormChartDensity_continuousOn (a : M) :
    ContinuousOn (fun p => topFormChartDensity O a (extChartAt (𝓡 n) a p))
      (chartAt (Model n) a).source := by
  have h := (O.coefficients_smooth a).continuousOn.comp
    (continuousOn_extChartAt (I:=𝓡 n) a) (extChartAt (𝓡 n) a).mapsTo
  simpa only [topFormChartDensity,extChartAt_source,Function.comp_def] using! h

lemma topFormChartDensity_ne_zero (a p : M) (hp : p ∈ (chartAt (Model n) a).source) :
    topFormChartDensity O a (extChartAt (𝓡 n) a p) ≠ 0 := by
  rw [←topFormChartCoordinate_basis O a p hp]
  exact ((topFormChartCoordinate O a p hp).map_basis_ne_zero_iff
    (EuclideanSpace.basisFun (Fin n) ℝ).toBasis).mpr (topFormChartCoordinate_ne_zero O a p hp)

#print axioms map_topFormOrientationAt
#print axioms topFormChartCoordinate_basis
#print axioms topFormChartDensity_continuousOn
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P040Orientation
