import EndTilt036
import Slider036
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 13000
set_option maxHeartbeats 2700000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
open Set Filter Topology MeasureTheory
open scoped ContDiff
namespace Knot036.Tail
open KnotHolonomy.ContractRevision20261117.SourceForward0306 Knot036.NativeGraph
open P036OriginalTargetDensity NativePositiveWeights P053N12OriginalChannelDifferential
attribute [local instance] P043OriginalCompletionInstances.nativeSourceComplete

def slowBound (a : ℕ → ℝ) : Prop :=
  ∃ f : ℝ → ℝ, (∀ n : ℕ, f n = a n ^ 2) ∧
    ∀ c : ℝ, 0 < c → ConvexOn ℝ (Ici 0) (fun y => Real.exp (-c*y)*f y)

universe u v
variable (D : OriginalNativeAnalyticChannel.{u,v})
  (B : NativeAdjointLaws D.atlas D.atlasLaws D.colour D.adjoint)
  (w : ℝ → BaseWeight D.atlas)
  {U : Type*} [AddCommGroup U] [Module ℝ U] [FiniteDimensional ℝ U]
  (C : U →ₗ[ℝ] D.TargetCore)
local notation "P" => weighted D B w
local notation "W" => weakTest D B w

def primal : Prop :=
  ∃ R : ℝ, ∀ t, 0 < t → ∀ x u, (P t).D x = W t (C u) →
    ∀ a, reads D B w (observe D w R) t x a →
      slowBound (fun n => ‖a n‖) ∧ ((∀ n, ‖a n‖ ≤ ‖a 0‖) → x = 0 ∧ u = 0)

def dual : Prop :=
  ∀ t, 0 < t → ∀ y, (∀ s, inner ℝ y (W t (plain D B s)) = 0) →
    (∀ u, inner ℝ y (W t (C u)) = 0) → y = 0

def testEnd (U : Type*) [AddCommGroup U] [Module ℝ U] : Prop :=
  ∃ C : U →ₗ[ℝ] D.TargetCore, primal D B w C ∧ dual D B w C

def hasIndex (m : ℤ) : Prop :=
  ∃ e : ℝ, 0 < e ∧ ∀ t, 0 < t → t < e → (P t).D.IsFredholm →
    (P t).D.toLinearMap.index = m

theorem index_test {X : Type*} [TopologicalSpace X] (π : X → D.Base) (r : X → ℝ)
    (onto : Function.Surjective π) (compact : IsCompact {p | r p ≤ 0})
    (cts : ∀ t, Continuous (fun p => (w t).val (π p)))
    (out : ∀ t p, 0 < r p → (w t).val (π p) = Real.exp (t * r p))
    (hh : testEnd D B w U) : hasIndex D B w (-(Module.finrank ℝ U : ℤ)) := by
  obtain ⟨C,⟨R,h⟩,hd⟩ := hh
  let u := fun t => (w t).val
  have hpos (t p) : 0 < u t (π p) := (w t).pos _
  exact index_plain D B w C (observe D w R)
    (fun t b _ => end_ratio π r u compact hpos cts out onto t b)
    (observe_bound D B w R (fun t _ => log_bound π r u onto compact hpos cts out t))
    (fun t ht x v he a ha => (h t ht x v he a ha).1)
    (fun t ht x v he a ha => (h t ht x v he a ha).2) hd

theorem four_real : Module.finrank ℝ (Fin 2 → ℂ) = 4 := by
  rw [Module.finrank_pi_fintype]
  norm_num [Complex.finrank_real_complex]

theorem zero_real : Module.finrank ℝ (Fin 0 → ℝ) = 0 := by
  rw [Module.finrank_pi]
  simp

#print axioms slowBound
#print axioms primal
#print axioms dual
#print axioms testEnd
#print axioms hasIndex
#print axioms index_test
#print axioms four_real
#print axioms zero_real
end Knot036.Tail
end
