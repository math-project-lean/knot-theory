import CorePiece
import OperatorLinks

/-! A value bound on a pair of core automorphisms transfers the full graph.
No estimate for derivatives of the scalar weights is required. -/
noncomputable section
namespace Knot036.Excision
open Set ContinuousLinearMap
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option maxHeartbeats 1250000
set_option maxRecDepth 7600

variable {ι κ : Type*} [AddCommGroup ι] [Module ℝ ι] [AddCommGroup κ] [Module ℝ κ]
  (A B : Piece ι κ) (U : ι ≃ₗ[ℝ] ι) (V : κ ≃ₗ[ℝ] κ)

private theorem dense_equiv {Z E : Type*} [TopologicalSpace Z] [AddCommGroup E] [Module ℝ E]
    (a : E → Z) (h : DenseRange a) (P : E ≃ₗ[ℝ] E) : DenseRange (fun s => a (P s)) := by
  intro z
  apply closure_mono _ (h z)
  rintro _ ⟨s,rfl⟩
  exact ⟨P.symm s,congrArg a (P.apply_symm_apply s)⟩

theorem transfer_graph (c : ℝ) (hc : 0 ≤ c)
    (hu : ∀ a, ‖B.J (B.src (U a))‖ ≤ c * ‖A.J (A.src a)‖ ∧
      ‖A.J (A.src a)‖ ≤ c * ‖B.J (B.src (U a))‖)
    (hv : ∀ b, ‖B.tgt (V b)‖ ≤ c * ‖A.tgt b‖ ∧ ‖A.tgt b‖ ≤ c * ‖B.tgt (V b)‖)
    (hd : ∀ a, B.d (U a) = V (A.d a)) :
    ∃ P : A.X ≃L[ℝ] B.X, ∃ Q : A.Y ≃L[ℝ] B.Y,
      (∀ a, P (A.src a) = B.src (U a)) ∧
      (∀ b, Q (A.tgt b) = B.tgt (V b)) ∧
      B.D.comp P.toContinuousLinearMap = Q.toContinuousLinearMap.comp A.D := by
  obtain ⟨Q,hQ⟩ := core_bilateral A.tgt (fun b => B.tgt (V b)) A.target_dense
    (dense_equiv _ B.target_dense V)
    (fun i j r => ⟨i+r•j,by simp only [map_add,map_smul],by simp only [map_add,map_smul]⟩)
    c c (fun b => (hv b).1) (fun b => (hv b).2)
  have hh (a) : B.D (B.src (U a)) = Q (A.D (A.src a)) := by
    rw [A.read,B.read,hd,hQ]
  obtain ⟨P,hP⟩ := graph_equivalence A.J A.D B.J B.D Q A.src (fun a => B.src (U a))
    A.source_dense (dense_equiv _ B.source_dense U)
    (fun i j r => ⟨i+r•j,by simp only [map_add,map_smul],by simp only [map_add,map_smul]⟩)
    (fun a => A.control _) (fun a => B.control _) hc hc le_rfl
    (fun a => (hu a).1) (fun a => (hu a).2) (by intro a; rw [hh,sub_self,norm_zero,zero_mul])
  refine ⟨P,Q,hP,hQ,ContinuousLinearMap.ext ?_⟩
  intro x
  have h : range A.src ⊆ {s | B.D (P s) = Q (A.D s)} := by
    rintro _ ⟨a,rfl⟩
    change B.D (P (A.src a)) = _
    rw [hP,hh]
  exact closure_minimal h (isClosed_eq (B.D.continuous.comp P.continuous)
    (Q.continuous.comp A.D.continuous)) (A.source_dense x)

theorem transfer_index (c : ℝ) (hc : 0 ≤ c)
    (hu : ∀ a, ‖B.J (B.src (U a))‖ ≤ c * ‖A.J (A.src a)‖ ∧
      ‖A.J (A.src a)‖ ≤ c * ‖B.J (B.src (U a))‖)
    (hv : ∀ b, ‖B.tgt (V b)‖ ≤ c * ‖A.tgt b‖ ∧ ‖A.tgt b‖ ≤ c * ‖B.tgt (V b)‖)
    (hd : ∀ a, B.d (U a) = V (A.d a))
    (hf : B.D.IsFredholm) (hk : IsCompactOperator B.J) :
    A.D.IsFredholm ∧ IsCompactOperator A.J ∧ A.D.index = B.D.index := by
  obtain ⟨P,Q,hP,_,hD⟩ := transfer_graph A B U V c hc hu hv hd
  let L : IsoLink A.D B.D := ⟨P,Q,by rw [hD,sub_self]; exact isCompactOperator_zero⟩
  obtain ⟨ha,hi⟩ := L.symm.result hf
  refine ⟨ha,compact_on_core A.J (B.J.comp P.toContinuousLinearMap)
    (hk.comp_clm _) A.src A.source_dense c ?_,hi⟩
  intro a
  change ‖A.J (A.src a)‖ ≤ c * ‖B.J (P (A.src a))‖
  rw [hP]
  exact (hu a).2

#print axioms transfer_graph
#print axioms transfer_index
end Knot036.Excision
end
