import KnotHolonomy.ContractRevision20261109.SourceCollarCovariantTransport
import KnotHolonomy.ContractRevision20261020.NativeMetricPullbackTensorNorm
import KnotHolonomy.ContractRevision20261021.CovariantWeakSobolev

/-!
Pointwise norm transport for the same physical covariant tensors on two
different four-manifolds.  The original measurable joint-frame coefficients
are used on each side.  Their vectors are not identified: intrinsic norms
are compared using the actual tangent metric and unitary fibre map.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold Filter
open scoped Topology ContDiff Manifold BigOperators

namespace KnotHolonomy.ContractRevision20261109.SourceCollarJetNorm
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013.CovariantSobolev
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open KnotHolonomy.ContractRevision20261020.NativeMetricPullbackTensorNorm
open KnotHolonomy.ContractRevision20261021
open SourceCollarCovariantTransport

variable {M N : Type*}
  [TopologicalSpace M] [ChartedSpace (Model 4) M] [IsManifold (𝓡 4) ∞ M]
  [TopologicalSpace N] [ChartedSpace (Model 4) N] [IsManifold (𝓡 4) ∞ N]
  [SecondCountableTopology M] [SecondCountableTopology N]
  (F H : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup H] [NormedSpace ℝ H]
  {V : M → Type*} [∀ x, NormedAddCommGroup (V x)]
  [∀ x, InnerProductSpace ℝ (V x)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V (𝓡 4)]
  {W : N → Type*} [∀ y, NormedAddCommGroup (W y)]
  [∀ y, InnerProductSpace ℝ (W y)]
  [TopologicalSpace (TotalSpace H W)] [FiberBundle H W] [VectorBundle ℝ H W]
  [ContMDiffVectorBundle ∞ H W (𝓡 4)]
  (g : SmoothMetric (n := 4) M) (h : SmoothMetric (n := 4) N)
  {r s : ℕ} (b : Module.Basis (Fin r) ℝ F) (c : Module.Basis (Fin s) ℝ H)

/-- Every covariant slot and the fibre are transported by genuine metric
isometries.  The two selected coefficient arrays need not be equal. -/
theorem tensorNorm_pullback {p : ℕ}
    (P : Tensor (n := 4) (V := V) p) (T : Tensor (n := 4) (V := W) p)
    (x : M) (y : N)
    (D : TangentSpace (𝓡 4) x →L[ℝ] TangentSpace (𝓡 4) y)
    (L : W y ≃ₗᵢ[ℝ] V x)
    (hmetric : ∀ v w, g.tensor x v w = h.tensor y (D v) (D w))
    (heq : ∀ v : Fin p → TangentSpace (𝓡 4) x,
      P x v = L (T y (fun j => D (v j)))) :
    ‖CovariantWeakSobolev.weightedTensor F g b (fun _ => 1) P x‖ =
      ‖CovariantWeakSobolev.weightedTensor H h c (fun _ => 1) T y‖ := by
  have hD : Bijective D := actualMetricPullback_bijective_of_positive h y D.toLinearMap
    (by
      intro v hv
      exact lt_of_lt_of_eq (g.positive x v hv) (hmetric v v))
  have hsource := actualWeightedTensor_norm_sq_of_pullback g x F b P
    (LinearMap.id : Model 4 →ₗ[ℝ] TangentSpace (𝓡 4) x)
    Function.bijective_id (LinearIsometryEquiv.refl ℝ (V x)) (P x) (fun _ => rfl)
  have htarget := actualWeightedTensor_norm_sq_of_pullback h y H c T
    D.toLinearMap hD L (P x) heq
  have hGram : actualTangentPullbackGram g x
      (LinearMap.id : Model 4 →ₗ[ℝ] TangentSpace (𝓡 4) x) =
      actualTangentPullbackGram h y D.toLinearMap := by
    ext i j
    exact hmetric _ _
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [CovariantWeakSobolev.weightedTensor_norm_eq_original,
    CovariantWeakSobolev.weightedTensor_norm_eq_original,hsource,htarget,hGram]

variable [T2Space M] [T2Space N]
  (A : CovariantDerivative (𝓡 4) F V)
  (B : CovariantDerivative (𝓡 4) H W)
  (hA : CovariantDerivative.ContMDiffCovariantDerivative A ∞)
  (hB : CovariantDerivative.ContMDiffCovariantDerivative B ∞)

include hA hB in
/-- Equality of every literal original covariant jet norm of the same
transported tensor, derived from first-order geometric parallelness. -/
theorem originalJetNorm_pullback
    (f : M → N) (U : Set M) (L : ∀ x, W (f x) ≃ₗᵢ[ℝ] V x)
    (hU : IsOpen U) (hf : ContMDiffOn (𝓡 4) (𝓡 4) ∞ f U)
    (hi : ∀ x ∈ U, (mfderiv (𝓡 4) (𝓡 4) f x).IsInvertible)
    (hmetric : ∀ x ∈ U, ∀ v w, g.tensor x v w =
      h.tensor (f x) (mfderiv (𝓡 4) (𝓡 4) f x v)
        (mfderiv (𝓡 4) (𝓡 4) f x w))
    (hconnection : ConnectionPreservingOn F H A B f U
      (fun x => (L x).toContinuousLinearEquiv.toContinuousLinearMap))
    {p : ℕ} (P : Tensor (n := 4) (V := V) p) (T : Tensor (n := 4) (V := W) p)
    (hP : SmoothTensor F P) (hT : SmoothTensor H T)
    (heq : ∀ x ∈ U, ∀ v : Fin p → TangentSpace (𝓡 4) x,
      P x v = L x (T (f x) (fun j => mfderiv (𝓡 4) (𝓡 4) f x (v j))))
    (j : ℕ) (x : M) (hx : x ∈ U) :
    ‖CovariantSobolev.weightedJet F g A b (fun _ => 1) P j x‖ =
      ‖CovariantSobolev.weightedJet H h B c (fun _ => 1) T j (f x)‖ := by
  rw [CovariantSobolev.weightedJet_eq_nativeSmoothTensorJet F g A b hA
    (fun _ => 1) P hP j,
    CovariantSobolev.weightedJet_eq_nativeSmoothTensorJet H h B c hB
      (fun _ => 1) T hT j]
  exact tensorNorm_pullback F H g h b c
    (nativeSmoothTensorJet F b g A hA P hP j).val
    (nativeSmoothTensorJet H c h B hB T hT j).val
    x (f x) (mfderiv (𝓡 4) (𝓡 4) f x) (L x) (hmetric x hx)
    (smoothTensorJet_pullback F H g h A B f U
      (fun x => (L x).toContinuousLinearEquiv.toContinuousLinearMap)
      hU hf hi hmetric hconnection b c hA hB P T hP hT heq j x hx)

end KnotHolonomy.ContractRevision20261109.SourceCollarJetNorm
