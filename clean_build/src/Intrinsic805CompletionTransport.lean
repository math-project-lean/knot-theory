import Intrinsic805PseudoEMetric
import Mathlib.Topology.MetricSpace.Completion
noncomputable section
set_option autoImplicit false
open Set Filter Function UniformSpace
open scoped Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
universe u v
variable {A : Type u} {B : Type v} [PseudoEMetricSpace A] [PseudoEMetricSpace B]
def intrinsic805CompletionEquiv (e : A ≃ᵢ B) : Completion A ≃ᵤ Completion B where
  toFun := Completion.map e
  invFun := Completion.map e.symm
  left_inv z := by
    have eq : (e.symm : B→A) ∘ (e : A→B)=id := funext (fun a=>e.symm_apply_apply a)
    have h := congrFun (Completion.map_comp e.symm.isometry.uniformContinuous e.isometry.uniformContinuous) z
    rw [eq,Completion.map_id] at h
    exact h
  right_inv z := by
    have eq : (e : A→B) ∘ (e.symm : B→A)=id := funext (fun b=>e.apply_symm_apply b)
    have h := congrFun (Completion.map_comp e.isometry.uniformContinuous e.symm.isometry.uniformContinuous) z
    rw [eq,Completion.map_id] at h
    exact h
  uniformContinuous_toFun := Completion.uniformContinuous_map
  uniformContinuous_invFun := Completion.uniformContinuous_map
 theorem intrinsic805CompletionEquiv_coe (e : A ≃ᵢ B) (a : A) :
    intrinsic805CompletionEquiv e (a : Completion A) = (e a : Completion B) :=
  Completion.map_coe e.isometry.uniformContinuous a
 theorem intrinsic805CompletionEquiv_symm_coe (e : A ≃ᵢ B) (b : B) :
    (intrinsic805CompletionEquiv e).symm (b : Completion B) = (e.symm b : Completion A) :=
  Completion.map_coe e.symm.isometry.uniformContinuous b
 theorem intrinsic805_cauchy_iff (e : A ≃ᵢ B) (s : ℕ→A) :
    CauchySeq (e ∘ s) ↔ CauchySeq s := by
  have pair (i j : ℕ) : edist (e (s i)) (e (s j))=edist (s i) (s j) := e.isometry _ _
  simp only [EMetric.cauchySeq_iff,Function.comp_apply,pair]
 theorem intrinsic805_zero_iff (e : A ≃ᵢ B) (a b : A) :
    edist (e a) (e b)=0 ↔ edist a b=0 := by rw [e.isometry a b]
 theorem intrinsic805_sequences_zero_iff (e : A ≃ᵢ B) (s t : ℕ→A) :
    Tendsto (fun n=>edist (e (s n)) (e (t n))) atTop (𝓝 0) ↔
      Tendsto (fun n=>edist (s n) (t n)) atTop (𝓝 0) := by
  have h : (fun n=>edist (e (s n)) (e (t n)))=(fun n=>edist (s n) (t n)) :=
    funext (fun n=>e.isometry _ _)
  rw [h]
#print axioms intrinsic805CompletionEquiv
#print axioms intrinsic805_cauchy_iff
#print axioms intrinsic805_sequences_zero_iff
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
