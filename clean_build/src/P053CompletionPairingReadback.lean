import P053CompletionAmbient

/-! Exact bilinear readback of the isometric raw completion embedding.
This identifies the completed physical L² distribution with the
restriction of its original raw native distribution. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxHeartbeats 200000
open scoped Topology
open KnotHolonomy.ContractRevision20261117.SourceForward0306.NativeSobolevCompletion
namespace P053.CompletionPairingReadback
universe u v
variable {E : Type u} [AddCommGroup E] [Module ℝ E]
  {F : Type v} [AddCommGroup F] [Module ℝ F]
  (A : PreInnerProductSpace.Core ℝ E) (B : PreInnerProductSpace.Core ℝ F)
  (L : E →ₗ[ℝ] F) (hInner : ∀ a, B.inner (L a) (L a) = A.inner a a)

include hInner

def embeddingIsometry : completedCore A →ₗᵢ[ℝ] completedCore B where
  toLinearMap := (P053.CompletionAmbient.embedding A B L).toLinearMap
  norm_map' := P053.CompletionAmbient.embedding_norm A B L hInner

theorem embedding_inner (u v : completedCore A) :
    inner ℝ (P053.CompletionAmbient.embedding A B L u)
      (P053.CompletionAmbient.embedding A B L v) = inner ℝ u v :=
  (embeddingIsometry A B L hInner).inner_map_map u v

theorem embedding_inner_core (u : completedCore A) (a : E) :
    inner ℝ (P053.CompletionAmbient.embedding A B L u) (coreInsertion B (L a)) =
      inner ℝ u (coreInsertion A a) := by
  rw [← P053.CompletionAmbient.embedding_core A B L hInner a]
  exact embedding_inner A B L hInner u (coreInsertion A a)

theorem weighted_readback (W : E →ₗ[ℝ] E) (Z : F →ₗ[ℝ] F)
    (hW : ∀ a, Z (L a) = L (W a)) (u : completedCore A) (a : E) :
    inner ℝ (P053.CompletionAmbient.embedding A B L u) (coreInsertion B (Z (L a))) =
      inner ℝ u (coreInsertion A (W a)) := by
  rw [hW]
  exact embedding_inner_core A B L hInner u (W a)
#print axioms embedding_inner
#print axioms embedding_inner_core
#print axioms weighted_readback
end P053.CompletionPairingReadback
