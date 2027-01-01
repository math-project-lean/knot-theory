import KnotHolonomy.ContractRevision20261109.SourceCollarPhysicalReadback
import KnotHolonomy.ContractRevision20261020.NativeTensorTraceCoordinates

/-! The literal original all-rank metric trace commutes with the actual
zero-extended collar tensor pullback. The tangent map is the actual mfderiv;
its invertibility and metric equality are geometric premises. No operator
commutation, target transport, or cap identification is assumed. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold Filter MeasureTheory
open scoped Topology ContDiff Manifold BigOperators Matrix
namespace KnotHolonomy.ContractRevision20261109.SourceCollarMetricTrace
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open KnotHolonomy.ContractRevision20261020.NativeMetricCoordinates
open KnotHolonomy.ContractRevision20261020.NativeTensorTraceLast
open KnotHolonomy.ContractRevision20261020.NativeTensorTraceCoordinates
open SourceCollarPhysicalReadback SourceCollarCoefficientTransport
section Collar
variable {M N : Type*}
  [TopologicalSpace M] [ChartedSpace (Model 4) M] [IsManifold (𝓡 4) ∞ M]
  [TopologicalSpace N] [ChartedSpace (Model 4) N] [IsManifold (𝓡 4) ∞ N]
  [SecondCountableTopology M] [SecondCountableTopology N] [T2Space M] [T2Space N]
  [MeasurableSpace M] [BorelSpace M] [MeasurableSpace N] [BorelSpace N]
  {V : M → Type*} [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  {W : N → Type*} [∀ y, NormedAddCommGroup (W y)] [∀ y, InnerProductSpace ℝ (W y)]

  (f : M → N) (U : Set M) (L : ∀ x,W (f x) ≃ₗᵢ[ℝ] V x)
  (g : SmoothMetric (n := 4) M) (h : SmoothMetric (n := 4) N)
  (hi : ∀ x∈U,(mfderiv (𝓡 4) (𝓡 4) f x).IsInvertible)
  (hmetric : ∀ x∈U,∀ v w,g.tensor x v w=
    h.tensor (f x) (mfderiv (𝓡 4) (𝓡 4) f x v)
      (mfderiv (𝓡 4) (𝓡 4) f x w))

include hi hmetric in
theorem roughPullback_trace {p : ℕ}
    (T : CovariantSobolev.Tensor (n := 4) (V := W) (p+2)) :
    nativeTensorTraceLast g (roughPullback f U L (p+2) T)=
      roughPullback f U L p (nativeTensorTraceLast h T) := by
  funext x
  apply ContinuousMultilinearMap.ext
  intro v
  by_cases hx : x∈U
  · obtain ⟨D,hD⟩ := hi x hx
    let e := actualMetricBasis g x
    let e' := e.map D.toLinearEquiv
    have hGram : (actualMetricBilinear g x).toMatrix e =
        (actualMetricBilinear h (f x)).toMatrix e' := by
      ext i j
      rw [LinearMap.BilinForm.toMatrix_apply,LinearMap.BilinForm.toMatrix_apply]
      change g.tensor x (e i) (e j)=h.tensor (f x) (D (e i)) (D (e j))
      have hm := hmetric x hx (e i) (e j)
      rw [← hD] at hm
      exact hm
    rw [nativeTensorTraceLast_in_basis g _ x e v,
      roughPullback_of_mem f U L p (nativeTensorTraceLast h T) x hx]
    change _ = L x (nativeTensorTraceLast h T (f x)
      (fun i => mfderiv (𝓡 4) (𝓡 4) f x (v i)))
    rw [nativeTensorTraceLast_in_basis h T (f x) e',map_sum]
    rw [hGram]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [map_smul]
    congr 1
    rw [roughPullback_of_mem f U L (p+2) T x hx]
    change L x (T (f x) (fun a => mfderiv (𝓡 4) (𝓡 4) f x
      (Fin.snoc (α := fun _ : Fin (p+2) => TangentSpace (𝓡 4) x)
        (Fin.snoc (α := fun _ : Fin (p+1) => TangentSpace (𝓡 4) x) v (e i))
          (e j) a))) = _
    congr 2
    simp only [nativeTrace_snoc_map]
    rw [←hD]
    rfl
  · rw [nativeTensorTraceLast_apply,
      roughPullback_of_not_mem f U L (p+2) T x hx,
      roughPullback_of_not_mem f U L p (nativeTensorTraceLast h T) x hx]
    simp only [ContinuousMultilinearMap.zero_apply,Finset.sum_const_zero]

end Collar
end KnotHolonomy.ContractRevision20261109.SourceCollarMetricTrace
