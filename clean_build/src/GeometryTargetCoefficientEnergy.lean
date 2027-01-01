import GeometryFiniteCoefficientEnergy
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
open NativeFiniteJets NativeEuclideanL2 NativeTargetJets
namespace P038.TargetCoefficientEnergy
universe u
variable {D r : ℕ} {W : Type u} [NormedAddCommGroup W] [NormedSpace ℝ W]

abbrev Fibre (D : ℕ) (W : Type u) [NormedAddCommGroup W] [NormedSpace ℝ W] :=
  NativeOrdered D 0 W × NativeAlternating D 2 W
abbrev Index (D : ℕ) := (Fin 0 → Fin D) ⊕ (Fin 2 → Fin D)

/-- Literal scalar and alternating tensor coefficients; every ordered two-form
slot is retained, and the actual alternating fibre is never enlarged. -/
def extract (c : W ≃L[ℝ] NativeE 3) : Fibre D W →L[ℝ] (Index D → NativeE 3) :=
  ContinuousLinearMap.pi (fun a => match a with
    | .inl b => (ContinuousLinearMap.proj b).comp
      ((P038.TensorCoordinates.extract (D:=D) (q:=0) c).comp (ContinuousLinearMap.fst ℝ _ _))
    | .inr b => (ContinuousLinearMap.proj b).comp
      ((P038.TensorCoordinates.extract (D:=D) (q:=2) c).comp
        ((alternatingToOrdered (d:=D) (q:=2)).comp (ContinuousLinearMap.snd ℝ _ _))))

theorem extract_injective (c : W ≃L[ℝ] NativeE 3) : Function.Injective (extract (D:=D) c) := by
  intro p q h
  apply Prod.ext
  · apply P038.TensorCoordinates.extract_injective c
    funext a
    exact congrFun h (Sum.inl a)
  · have hh : p.2.toContinuousMultilinearMap = q.2.toContinuousMultilinearMap := by
      apply P038.TensorCoordinates.extract_injective c
      funext a
      exact congrFun h (Sum.inr a)
    ext w
    exact congrArg (fun T : NativeOrdered D 2 W => T w) hh

theorem split_energy (c : W ≃L[ℝ] NativeE 3) (m : ℕ)
    (f : NativeE D → Fibre D W) (x : NativeE D) :
    P038.FiniteCoefficientEnergy.coefficientEnergy (extract c) m f x =
      P038.TensorJetEnergy.coefficientEnergy c m (fun z => (f z).1) x +
      P038.TensorJetEnergy.coefficientEnergy c m (fun z => (f z).2.toContinuousMultilinearMap) x := by
  classical
  unfold P038.FiniteCoefficientEnergy.coefficientEnergy P038.TensorJetEnergy.coefficientEnergy
  simp only [Fintype.sum_sum_type,Finset.sum_add_distrib]
  rfl

/-- Fixed coordinates on the genuine scalar/alternating ambient fibre preserve
its full finite ordinary energy up to positive constants, uniformly in m. -/
theorem fixed_jet_two_sided (c : W ≃L[ℝ] NativeE 3)
    (L : Fibre D W ≃L[ℝ] NativeE r) :
    ∃ F G : ℝ, 0 < F ∧ 0 < G ∧ ∀ (m : ℕ) (f : NativeE D → Fibre D W)
      (x : NativeE D), ContDiffAt ℝ ∞ f x →
      P038.FlatJetEnergy.energy D r m (L ∘ f) x ≤ F *
        (P038.TensorJetEnergy.coefficientEnergy c m (fun z => (f z).1) x +
          P038.TensorJetEnergy.coefficientEnergy c m (fun z => (f z).2.toContinuousMultilinearMap) x) ∧
      (P038.TensorJetEnergy.coefficientEnergy c m (fun z => (f z).1) x +
          P038.TensorJetEnergy.coefficientEnergy c m (fun z => (f z).2.toContinuousMultilinearMap) x) ≤
        G * P038.FlatJetEnergy.energy D r m (L ∘ f) x := by
  obtain ⟨F,G,hF,hG,hbound⟩ := P038.FiniteCoefficientEnergy.fixed_jet_two_sided
    (extract c) (extract_injective c) L
  exact ⟨F,G,hF,hG,fun m f x hf => by simpa only [split_energy] using hbound m f x hf⟩
end P038.TargetCoefficientEnergy
