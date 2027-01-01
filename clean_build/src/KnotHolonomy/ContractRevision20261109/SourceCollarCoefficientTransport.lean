import KnotHolonomy.ContractRevision20261109.SourcePointTensorCoefficients

/-!
The coordinate operator is the actual tangent/fibre pullback, conjugated by
the two actual metric coefficient maps. It is continuous in the coefficient
variable at each fixed point; continuity of a Borel frame in the base point
is neither claimed nor needed for the subsequent common-subsequence proof.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold
open scoped Topology ContDiff Manifold BigOperators

namespace KnotHolonomy.ContractRevision20261109.SourceCollarCoefficientTransport
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261021
open CovariantSobolev LocalMetricCoordinates
open SourcePointTensorCoefficients

variable {n m : ℕ} {M N : Type*}
  [TopologicalSpace M] [ChartedSpace (Model n) M] [IsManifold (𝓡 n) ∞ M]
  [TopologicalSpace N] [ChartedSpace (Model m) N] [IsManifold (𝓡 m) ∞ N]
  [SecondCountableTopology M] [SecondCountableTopology N]
  (F H : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup H] [NormedSpace ℝ H]
  {V : M → Type*} [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V (𝓡 n)]
  {W : N → Type*} [∀ y, NormedAddCommGroup (W y)] [∀ y, InnerProductSpace ℝ (W y)]
  [TopologicalSpace (TotalSpace H W)] [FiberBundle H W] [VectorBundle ℝ H W]
  [ContMDiffVectorBundle ∞ H W (𝓡 m)]
  (g : SmoothMetric (n := n) M) (h : SmoothMetric (n := m) N)
  {r s : ℕ} (b : Module.Basis (Fin r) ℝ F) (c : Module.Basis (Fin s) ℝ H)
  (x : M) (y : N) (p : ℕ)
  (D : TangentSpace (𝓡 n) x →L[ℝ] TangentSpace (𝓡 m) y)
  (L : W y →L[ℝ] V x)

def pointPullback
    (T : ContinuousMultilinearMap ℝ (fun _ : Fin p => TangentSpace (𝓡 m) y) (W y)) :
    ContinuousMultilinearMap ℝ (fun _ : Fin p => TangentSpace (𝓡 n) x) (V x) :=
  L.compContinuousMultilinearMap (T.compContinuousLinearMap (fun _ => D))

theorem pointPullback_apply
    (T : ContinuousMultilinearMap ℝ (fun _ : Fin p => TangentSpace (𝓡 m) y) (W y))
    (v : Fin p → TangentSpace (𝓡 n) x) :
    pointPullback x y p D L T v = L (T (fun j => D (v j))) := rfl

def pointPullbackLinear :
    ContinuousMultilinearMap ℝ (fun _ : Fin p => TangentSpace (𝓡 m) y) (W y) →ₗ[ℝ]
      ContinuousMultilinearMap ℝ (fun _ : Fin p => TangentSpace (𝓡 n) x) (V x) where
  toFun := pointPullback x y p D L
  map_add' := by
    intro T P
    ext v
    exact L.map_add _ _
  map_smul' := by
    intro a T
    ext v
    exact L.map_smul a _

def coefficientPullbackLinear :
    EuclideanSpace ℝ ((Fin p → Fin m) × Fin s) →ₗ[ℝ]
      EuclideanSpace ℝ ((Fin p → Fin n) × Fin r) :=
  (pointCoefficientEquiv F g b x p).toLinearMap.comp
    ((pointPullbackLinear x y p D L).comp
      (pointCoefficientEquiv H h c y p).symm.toLinearMap)

def coefficientPullback :
    EuclideanSpace ℝ ((Fin p → Fin m) × Fin s) →L[ℝ]
      EuclideanSpace ℝ ((Fin p → Fin n) × Fin r) :=
  (coefficientPullbackLinear F H g h b c x y p D L).toContinuousLinearMap

theorem coefficientPullback_apply
    (z : EuclideanSpace ℝ ((Fin p → Fin m) × Fin s)) :
    coefficientPullback F H g h b c x y p D L z =
      pointCoefficients F g b x p
        (pointPullback x y p D L (pointReconstruct H h c y p z)) := rfl

theorem coefficientPullback_coefficients
    (T : ContinuousMultilinearMap ℝ (fun _ : Fin p => TangentSpace (𝓡 m) y) (W y)) :
    coefficientPullback F H g h b c x y p D L (pointCoefficients H h c y p T) =
      pointCoefficients F g b x p (pointPullback x y p D L T) := by
  rw [coefficientPullback_apply, pointReconstruct_coefficients]

theorem coefficients_pullback_iff
    (P : ContinuousMultilinearMap ℝ (fun _ : Fin p => TangentSpace (𝓡 n) x) (V x))
    (T : ContinuousMultilinearMap ℝ (fun _ : Fin p => TangentSpace (𝓡 m) y) (W y)) :
    pointCoefficients F g b x p P =
      coefficientPullback F H g h b c x y p D L (pointCoefficients H h c y p T) ↔
    P = pointPullback x y p D L T := by
  rw [coefficientPullback_coefficients]
  exact (pointCoefficients_injective F g b x p).eq_iff

end KnotHolonomy.ContractRevision20261109.SourceCollarCoefficientTransport
