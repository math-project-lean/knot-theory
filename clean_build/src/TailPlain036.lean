import TiltForce036
import WeightDrop036
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option quotPrecheck false
set_option maxHeartbeats 5400000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 13000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
open Set Filter Topology
namespace Knot036.Tail
open KnotHolonomy.ContractRevision20261117.SourceForward0306 Knot036.NativeGraph
open P036OriginalTargetDensity NativePositiveWeights P053N12OriginalChannelDifferential

universe u v
variable (D : OriginalNativeAnalyticChannel.{u,v})
  (B : NativeAdjointLaws D.atlas D.atlasLaws D.colour D.adjoint)
  (w : ℝ → BaseWeight D.atlas)

def weighted (t : ℝ) : Excision.Piece D.SourceCore D.TargetCore :=
  piece (replaceWeight D (w t)) B

local notation "P" => weighted D B w
local notation "L" => fun t => liftSource D (w t)
local notation "R" => fun t => liftTarget D (w t)

def weakTest (t : ℝ) : D.TargetCore →ₗ[ℝ] (P t).Y :=
  (P t).tgt.comp ((R) t).symm.toLinearMap

local notation "W" => weakTest D B w

theorem weak_core (t : ℝ) (s : D.SourceCore) :
    (P t).tgt ((P t).d s) = W t (plain D B ((L) t s)) := by
  have h : plain D B ((L) t s) = (R) t ((P t).d s) :=
    weight_read (replaceWeight D (w t)) B s
  rw [h]
  exact congrArg (P t).tgt (((R) t).symm_apply_apply _).symm

variable {U : Type*} [AddCommGroup U] [Module ℝ U] [FiniteDimensional ℝ U]
  (C : U →ₗ[ℝ] D.TargetCore)
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  (A : ℕ → D.SourceCore →ₗ[ℝ] H)

def reads (t : ℝ) (x : (P t).X) (a : ℕ → H) : Prop :=
  ∀ s : ℕ → D.SourceCore, Tendsto (fun j => (P t).src (s j)) atTop (𝓝 x) →
    ∀ n, Tendsto (fun j => A n ((L) t (s j))) atTop (𝓝 (a n))

theorem index_plain
    (hr : ∀ t b, 0 < t → t ≤ b → ∃ K : ℝ, 0 ≤ K ∧
      ∀ p, ((w b).val p)⁻¹ * (w t).val p ≤ K)
    (hg : ∀ t, 0 < t → ∃ K : ℝ, 0 ≤ K ∧ ∀ n s, ‖A n ((L) t s)‖ ≤
      K * Real.exp (t*(n:ℝ)) * ‖(P t).J ((P t).src s)‖)
    (hs : ∀ t, 0 < t → ∀ x u, (P t).D x = W t (C u) →
      ∀ a, reads D B w A t x a →
      ∃ f : ℝ → ℝ, (∀ n : ℕ, f n = ‖a n‖ ^ 2) ∧
        ∀ c : ℝ, 0 < c → ConvexOn ℝ (Ici 0) (fun y => Real.exp (-c*y)*f y))
    (hk : ∀ t, 0 < t → ∀ x u, (P t).D x = W t (C u) →
      ∀ a, reads D B w A t x a →
      (∀ n, ‖a n‖ ≤ ‖a 0‖) → x = 0 ∧ u = 0)
    (hc : ∀ t, 0 < t → ∀ y, (∀ s, inner ℝ y (W t (plain D B s)) = 0) →
      (∀ u, inner ℝ y (W t (C u)) = 0) → y = 0) :
    ∃ e : ℝ, 0 < e ∧ ∀ t, 0 < t → t < e → (P t).D.IsFredholm →
      (P t).D.toLinearMap.index = -(Module.finrank ℝ U : ℤ) := by
  classical
  have hex (t : ℝ) (n : ℕ) : ∃ T : (P t).X →L[ℝ] H,
      0 < t → ∀ s, T ((P t).src s) = A n ((L) t s) := by
    by_cases ht : 0 < t
    · obtain ⟨K,hK,hg'⟩ := hg t ht
      obtain ⟨T,hT⟩ := core_extend (P t).src ((A n).comp ((L) t).toLinearMap)
        (P t).source_dense (K * Real.exp (t*(n:ℝ)) * ‖(P t).J‖) (by
          intro s
          refine (hg' n s).trans ?_
          rw [mul_assoc (K * _) ‖(P t).J‖]
          exact mul_le_mul_of_nonneg_left ((P t).J.le_opNorm _)
            (mul_nonneg hK (Real.exp_pos _).le))
      exact ⟨T,fun _ => hT⟩
    exact ⟨0,fun h => (ht h).elim⟩
  choose T hT using hex
  have hread (t : ℝ) (ht : 0 < t) (x : (P t).X) :
      reads D B w A t x (fun n => T t n x) := by
    intro s h n
    exact (((T t n).continuous.tendsto x).comp h).congr' (Eventually.of_forall
      fun j => hT t n ht (s j))
  refine index_from_tilt P (fun t => (W t).comp C) T ?_ ?_
    (fun t ht x u h => hs t ht x u h _ (hread t ht x))
    (fun t ht x u h => hk t ht x u h _ (hread t ht x)) ?_
  · intro t ht
    obtain ⟨K,_,h⟩ := hg t ht
    exact ⟨K,fun n s => (congrArg norm (hT t n ht s)).trans_le (h n s)⟩
  · intro t b ht hb
    obtain ⟨K,hK,h⟩ := hr t b ht hb
    obtain ⟨F,G,hF,hG,hD⟩ := rate_embedding D B (w t) (w b) K hK h
    refine ⟨F,?_,?_⟩
    · intro x u he
      refine (hD x).trans ((congrArg G he).trans ((hG _).trans ?_))
      exact congrArg (P b).tgt (congrArg ((R) b).symm (((R) t).apply_symm_apply _))
    · intro n s
      refine (congrArg (T b n) (hF s)).trans ((hT b n (ht.trans_le hb) _).trans ?_)
      exact (congrArg (A n) (((L) b).apply_symm_apply _)).trans (hT t n ht s).symm
  · intro t ht y hy hy'
    refine hc t ht y (fun s => ?_) hy'
    have h := hy (((L) t).symm s)
    rw [weak_core, LinearEquiv.apply_symm_apply] at h
    exact h

#print axioms weighted
#print axioms weakTest
#print axioms weak_core
#print axioms reads
#print axioms index_plain
end Knot036.Tail
end
