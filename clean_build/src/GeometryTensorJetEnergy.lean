import GeometryTensorCoordinates
import GeometryFlatJetEnergy
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
open Set Function
open scoped Topology BigOperators ContDiff
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open NativeFiniteJets NativeEuclideanL2
namespace P038.TensorJetEnergy
universe u v
variable {D q r : ℕ} {W : Type v} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- The same ordinary jets in every tensor coefficient. -/
def coefficientEnergy (c : W ≃L[ℝ] NativeE 3) (m : ℕ)
    (f : NativeE D → NativeOrdered D q W) (x : NativeE D) : ℝ :=
  ∑ a : JetIndex D m, ∑ b : Fin q → Fin D,
    ‖iteratedFDeriv ℝ a.1.val (fun y => P038.TensorCoordinates.extract c (f y) b) x
      (reverseBasisTuple D a.1.val a.2)‖^2

theorem coefficient_derivative (c : W ≃L[ℝ] NativeE 3)
    (f : NativeE D → NativeOrdered D q W) (x : NativeE D)
    (hf : ContDiffAt ℝ ∞ f x) (n : ℕ) (w : Fin n → NativeE D) (b : Fin q → Fin D) :
    iteratedFDeriv ℝ n (fun y => P038.TensorCoordinates.extract c (f y) b) x w =
      P038.TensorCoordinates.extract c (iteratedFDeriv ℝ n f x w) b := by
  let L := (ContinuousLinearMap.proj b).comp (P038.TensorCoordinates.extract c)
  have h := L.iteratedFDeriv_comp_left hf (show (n:ℕ∞) ≤ ∞ by simp)
  exact congrArg (fun T => T w) h

theorem fixed_jet_two_sided (c : W ≃L[ℝ] NativeE 3)
    (L : NativeOrdered D q W ≃L[ℝ] NativeE r) :
    ∃ F G : ℝ, 0 < F ∧ 0 < G ∧ ∀ (m : ℕ) (f : NativeE D → NativeOrdered D q W)
      (x : NativeE D), ContDiffAt ℝ ∞ f x →
      P038.FlatJetEnergy.energy D r m (L ∘ f) x ≤ F * coefficientEnergy c m f x ∧
      coefficientEnergy c m f x ≤ G * P038.FlatJetEnergy.energy D r m (L ∘ f) x := by
  classical
  obtain ⟨F,G,hF,hG,hbound⟩ := P038.TensorCoordinates.fixed_two_sided c L
  refine ⟨F,G,hF,hG,?_⟩
  intro m f x hf
  have hL (a : JetIndex D m) :
      iteratedFDeriv ℝ a.1.val (L ∘ f) x (reverseBasisTuple D a.1.val a.2) =
        L (iteratedFDeriv ℝ a.1.val f x (reverseBasisTuple D a.1.val a.2)) :=
    congrArg (fun T => T (reverseBasisTuple D a.1.val a.2)) L.iteratedFDeriv_comp_left
  simp only [P038.FlatJetEnergy.energy,coefficientEnergy,hL,
    coefficient_derivative c f x hf,Finset.mul_sum]
  constructor
  · apply Finset.sum_le_sum
    intro a ha
    simpa only [Finset.mul_sum] using
      (hbound (iteratedFDeriv ℝ a.1.val f x (reverseBasisTuple D a.1.val a.2))).1
  · apply Finset.sum_le_sum
    intro a ha
    exact (hbound _).2

section Native
variable {M : Type u} [TopologicalSpace M] [T2Space M] {A : NativeAtlasData M}
  {V : A.Chart → Type v} [∀ i, NormedAddCommGroup (V i)] [∀ i, InnerProductSpace ℝ (V i)]
  (Adj : NativeAdjointData A V) (C : LocalConnectionCoefficients A V)
  (i : A.Chart) (q : ℕ) (Rq : NativeOrderedTensorData A V Adj q)

 theorem native_coefficient_energy (m : ℕ)
    (s : NativeCompactCore.Core A (fun j => NativeOrdered A.dimension q (V j)) Rq.toNativeLinearTransport)
    (x : A.Model) :
    coefficientEnergy (Geometry.GG37.nativeColour A V Adj i).toContinuousLinearEquiv m (s.val i) x =
      P038.CovariantEnergy.ordinaryEnergy Adj C i q m Rq s x := by
  classical
  unfold coefficientEnergy P038.CovariantEnergy.ordinaryEnergy
  simp only [Fintype.sum_sigma,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro n hn
  rw [Finset.sum_comm]
  rfl

 theorem native_fixed_jet_two_sided (L : NativeOrdered A.dimension q (V i) ≃L[ℝ] NativeE r) :
    ∃ F G : ℝ, 0 < F ∧ 0 < G ∧ ∀ (m : ℕ)
      (s : NativeCompactCore.Core A (fun j => NativeOrdered A.dimension q (V j)) Rq.toNativeLinearTransport)
      (x : A.Model), x ∈ A.domain i →
      P038.FlatJetEnergy.energy A.dimension r m (L ∘ s.val i) x ≤
        F * P038.CovariantEnergy.ordinaryEnergy Adj C i q m Rq s x ∧
      P038.CovariantEnergy.ordinaryEnergy Adj C i q m Rq s x ≤
        G * P038.FlatJetEnergy.energy A.dimension r m (L ∘ s.val i) x := by
  obtain ⟨F,G,hF,hG,hbound⟩ := fixed_jet_two_sided
    (Geometry.GG37.nativeColour A V Adj i).toContinuousLinearEquiv L
  refine ⟨F,G,hF,hG,?_⟩
  intro m s x hx
  have h := hbound m (s.val i) x ((NativeCompactCore.core_smooth s i).contDiffAt ((A.domain_open i).mem_nhds hx))
  rwa [native_coefficient_energy Adj C i q Rq] at h

end Native
end P038.TensorJetEnergy
