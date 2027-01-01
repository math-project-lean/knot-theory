import KnotHolonomy.ContractRevision20261125.P003.BoundaryL2Completion
import Mathlib.Analysis.InnerProductSpace.ProdL2

/-! Literal finite L2 sums for scalar and covector derivatives, followed by
exactly the adopted I03 null quotient and separated completion. Concrete
original measure and jet maps are supplied by the actual boundary producer.
-/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
open Set Function MeasureTheory Filter
open scoped Topology InnerProductSpace BigOperators
namespace KnotHolonomy.ContractRevision20261125.P003.BoundaryFiniteHilbertJets
open KnotHolonomy.ContractRevision20261020.NativeFredholm
open KnotHolonomy.ContractRevision20261117.SourceForward0306

universe u v w
variable {D : Type u} [AddCommGroup D] [Module ℝ D]

theorem realization_inner {X F : Type*} [MeasurableSpace X]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (μ : Measure X) (T : D →ₗ[ℝ] (X → F)) (hT : ∀ u, MemLp (T u) 2 μ) (u v : D) :
    ⟪nativeLinearL2Realization μ T hT u,nativeLinearL2Realization μ T hT v⟫_ℝ =
      ∫ x,⟪T u x,T v x⟫_ℝ ∂μ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [nativeLinearL2Realization_ae μ T hT u,nativeLinearL2Realization_ae μ T hT v]
    with x hu hv
  rw [hu,hv]

theorem realization_norm_sq {X F : Type*} [MeasurableSpace X]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (μ : Measure X) (T : D →ₗ[ℝ] (X → F)) (hT : ∀ u, MemLp (T u) 2 μ) (u : D) :
    ‖nativeLinearL2Realization μ T hT u‖ ^ 2 = ∫ x,‖T u x‖ ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq,realization_inner]
  simp only [real_inner_self_eq_norm_sq]

theorem realization_energy_integrable {X F : Type*} [MeasurableSpace X]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (μ : Measure X) (T : D →ₗ[ℝ] (X → F)) (hT : ∀ u, MemLp (T u) 2 μ) (u : D) :
    Integrable (fun x => ‖T u x‖ ^ 2) μ := by
  apply (L2.integrable_inner (𝕜 := ℝ)
    (nativeLinearL2Realization μ T hT u) (nativeLinearL2Realization μ T hT u)).congr
  filter_upwards [nativeLinearL2Realization_ae μ T hT u] with x hu
  rw [hu,real_inner_self_eq_norm_sq]

variable {F0 : ℕ → Type v} {F1 : ℕ → Type w}
  [∀ k,NormedAddCommGroup (F0 k)] [∀ k,InnerProductSpace ℝ (F0 k)]
  [∀ k,NormedAddCommGroup (F1 k)] [∀ k,InnerProductSpace ℝ (F1 k)]

abbrev FiniteProduct (m : ℕ) :=
  PiLp 2 (fun j : Fin (m+1) => WithLp 2 (F0 j.val × F1 j.val))

def finiteMap (T0 : ∀ k,D →ₗ[ℝ] F0 k) (T1 : ∀ k,D →ₗ[ℝ] F1 k) (m : ℕ) :
    D →ₗ[ℝ] FiniteProduct (F0 := F0) (F1 := F1) m :=
  (WithLp.linearEquiv 2 ℝ _).symm.toLinearMap.comp
    (LinearMap.pi (fun j : Fin (m+1) =>
      (WithLp.linearEquiv 2 ℝ _).symm.toLinearMap.comp ((T0 j.val).prod (T1 j.val))))

theorem finiteMap_inner (T0 : ∀ k,D →ₗ[ℝ] F0 k) (T1 : ∀ k,D →ₗ[ℝ] F1 k)
    (m : ℕ) (u v : D) :
    ⟪finiteMap T0 T1 m u,finiteMap T0 T1 m v⟫_ℝ =
      ∑ j : Fin (m+1), (⟪T0 j.val u,T0 j.val v⟫_ℝ + ⟪T1 j.val u,T1 j.val v⟫_ℝ) := rfl

theorem finiteMap_norm_sq (T0 : ∀ k,D →ₗ[ℝ] F0 k) (T1 : ∀ k,D →ₗ[ℝ] F1 k)
    (m : ℕ) (u : D) :
    ‖finiteMap T0 T1 m u‖ ^ 2 =
      ∑ j : Fin (m+1), (‖T0 j.val u‖ ^ 2 + ‖T1 j.val u‖ ^ 2) := by
  rw [← real_inner_self_eq_norm_sq,finiteMap_inner]
  simp only [real_inner_self_eq_norm_sq]

@[instance_reducible] def preInner (T0 : ∀ k,D →ₗ[ℝ] F0 k) (T1 : ∀ k,D →ₗ[ℝ] F1 k)
    (m : ℕ) : PreInnerProductSpace.Core ℝ D :=
  BoundaryL2.pullbackPreInner (finiteMap T0 T1 m)

abbrev completed (T0 : ∀ k,D →ₗ[ℝ] F0 k) (T1 : ∀ k,D →ₗ[ℝ] F1 k) (m : ℕ) :=
  NativeSobolevCompletion.completedCore (preInner T0 T1 m)

def insertion (T0 : ∀ k,D →ₗ[ℝ] F0 k) (T1 : ∀ k,D →ₗ[ℝ] F1 k) (m : ℕ) :
    D →ₗ[ℝ] completed T0 T1 m :=
  NativeSobolevCompletion.coreInsertion (preInner T0 T1 m)

theorem insertion_norm_sq (T0 : ∀ k,D →ₗ[ℝ] F0 k) (T1 : ∀ k,D →ₗ[ℝ] F1 k)
    (m : ℕ) (u : D) :
    ‖insertion T0 T1 m u‖ ^ 2 =
      ∑ j : Fin (m+1), (‖T0 j.val u‖ ^ 2 + ‖T1 j.val u‖ ^ 2) := by
  rw [insertion,NativeSobolevCompletion.coreInsertion_norm_sq]
  change ⟪finiteMap T0 T1 m u,finiteMap T0 T1 m u⟫_ℝ = _
  rw [real_inner_self_eq_norm_sq,finiteMap_norm_sq]

theorem insertion_inner (T0 : ∀ k,D →ₗ[ℝ] F0 k) (T1 : ∀ k,D →ₗ[ℝ] F1 k)
    (m : ℕ) (u v : D) :
    ⟪insertion T0 T1 m u,insertion T0 T1 m v⟫_ℝ =
      ∑ j : Fin (m+1), (⟪T0 j.val u,T0 j.val v⟫_ℝ + ⟪T1 j.val u,T1 j.val v⟫_ℝ) := by
  rw [insertion,NativeSobolevCompletion.coreInsertion_inner]
  exact finiteMap_inner T0 T1 m u v

theorem insertion_denseRange (T0 : ∀ k,D →ₗ[ℝ] F0 k) (T1 : ∀ k,D →ₗ[ℝ] F1 k) (m : ℕ) :
    DenseRange (insertion T0 T1 m) :=
  NativeSobolevCompletion.coreInsertion_denseRange _

#print axioms realization_norm_sq
#print axioms insertion_norm_sq
#print axioms insertion_denseRange
end KnotHolonomy.ContractRevision20261125.P003.BoundaryFiniteHilbertJets
