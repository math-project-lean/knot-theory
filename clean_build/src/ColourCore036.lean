import KnotHolonomy.ContractRevision20261117.SourceForward0306.Analytic.I01

noncomputable section

set_option Elab.async false
set_option debug.skipKernelTC false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 12000
set_option maxHeartbeats 3200000

open scoped ContDiff

namespace Knot036.Recolour

open KnotHolonomy.ContractRevision20261117.SourceForward0306

universe u v

section CompactCore

variable {M : Type u} [TopologicalSpace M] {A : NativeAtlasData M}
  {F G : A.Chart → Type v}
  [∀ i, NormedAddCommGroup (F i)] [∀ i, NormedSpace ℝ (F i)]
  [∀ i, NormedAddCommGroup (G i)] [∀ i, NormedSpace ℝ (G i)]

private def Intertwines (R : NativeLinearTransport A F) (S : NativeLinearTransport A G)
    (P : ∀ i, F i →L[ℝ] G i) : Prop :=
  (∀ (i : A.Chart) (k : ZMod (A.order i)), ∀ z ∈ A.domain i, ∀ t : F i,
    P i (R.deck i k z t) = S.deck i k z (P i t)) ∧
  (∀ (a : A.Arrow), ∀ z ∈ A.arrowDomain a, ∀ t : F (A.sourceChart a),
    P (A.targetChart a) (R.overlap a z t) = S.overlap a z (P (A.sourceChart a) t))

private def mapCore {R : NativeLinearTransport A F} {S : NativeLinearTransport A G}
    (P : ∀ i, F i →L[ℝ] G i) (hP : Intertwines R S P)
    (s : NativeCompactCore.Core A F R) : NativeCompactCore.Core A G S := by
  let K := (NativeCompactCore.core_compactlySupported s).choose
  have hK := (NativeCompactCore.core_compactlySupported s).choose_spec.1
  have hzero := (NativeCompactCore.core_compactlySupported s).choose_spec.2
  refine NativeCompactCore.ofFamily (fun i z => P i (s.val i z))
    (fun i => (P i).contDiff.comp_contDiffOn (NativeCompactCore.core_smooth s i)) ?_ K hK ?_ ?_
  · constructor
    · intro i k z hz
      exact (congrArg (P i) ((NativeCompactCore.core_compatible s).1 i k z hz)).trans
        (hP.1 i k z hz _)
    · intro a z hz
      exact (congrArg (P (A.targetChart a)) ((NativeCompactCore.core_compatible s).2 a z hz)).trans
        (hP.2 a z hz _)
  · intro i z hz hKz
    rw [hzero i z hz hKz, map_zero]
  · intro i z hz
    change P i (s.val i z) = 0
    rw [s.property.2.2.2 i z hz, map_zero]

private def coreEquiv {R : NativeLinearTransport A F} {S : NativeLinearTransport A G}
    (P : ∀ i, F i →L[ℝ] G i) (Q : ∀ i, G i →L[ℝ] F i)
    (hQP : ∀ (i : A.Chart) (t : F i), Q i (P i t) = t)
    (hPQ : ∀ (i : A.Chart) (t : G i), P i (Q i t) = t)
    (hP : Intertwines R S P) :
    NativeCompactCore.Core A F R ≃ₗ[ℝ] NativeCompactCore.Core A G S := by
  have hInjective (i : A.Chart) : Function.Injective (P i) :=
    (show Function.LeftInverse (Q i) (P i) from hQP i).injective
  have hQ : Intertwines S R Q := by
    constructor
    · intro i k z hz t
      apply hInjective i
      rw [hPQ i, hP.1 i k z hz, hPQ i]
    · intro a z hz t
      apply hInjective (A.targetChart a)
      rw [hPQ (A.targetChart a), hP.2 a z hz, hPQ (A.sourceChart a)]
  refine
    { toFun := mapCore P hP
      invFun := mapCore Q hQ
      left_inv := ?_
      right_inv := ?_
      map_add' := ?_
      map_smul' := ?_ }
  · intro s t
    apply NativeCompactCore.ext
    intro i z
    change P i (s.val i z + t.val i z) = P i (s.val i z) + P i (t.val i z)
    exact map_add (P i) _ _
  · intro c s
    apply NativeCompactCore.ext
    intro i z
    change P i (c • s.val i z) = c • P i (s.val i z)
    exact map_smul (P i) _ _
  · intro s
    apply NativeCompactCore.ext
    intro i z
    exact hQP i (s.val i z)
  · intro s
    apply NativeCompactCore.ext
    intro i z
    exact hPQ i (s.val i z)

end CompactCore

section Tensor

variable {M : Type u} [TopologicalSpace M] {A : NativeAtlasData M}
  {V W : A.Chart → Type v}
  [∀ i, NormedAddCommGroup (V i)] [∀ i, InnerProductSpace ℝ (V i)]
  [∀ i, NormedAddCommGroup (W i)] [∀ i, InnerProductSpace ℝ (W i)]
  {B : NativeAdjointData A V} {B' : NativeAdjointData A W} {q : ℕ}

private def orderedPost {d : ℕ} {X Y : Type v} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (e : X ≃ₗᵢ[ℝ] Y) :
    NativeOrdered d q X →L[ℝ] NativeOrdered d q Y :=
  ContinuousLinearMap.compContinuousMultilinearMapL ℝ (fun _ : Fin q => NativeE d) X Y
    e.toContinuousLinearEquiv.toContinuousLinearMap

private theorem orderedPost_apply {d : ℕ} {X Y : Type v}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (e : X ≃ₗᵢ[ℝ] Y) (T : NativeOrdered d q X) (v : Fin q → NativeE d) :
    orderedPost e T v = e (T v) := rfl

private def alternatingPost {d : ℕ} {X Y : Type v} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (e : X ≃ₗᵢ[ℝ] Y) :
    NativeAlternating d q X →L[ℝ] NativeAlternating d q Y :=
  ContinuousLinearMap.compContinuousAlternatingMapCLM ℝ (NativeE d) X Y (Fin q)
    e.toContinuousLinearEquiv.toContinuousLinearMap

private theorem alternatingPost_apply {d : ℕ} {X Y : Type v}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (e : X ≃ₗᵢ[ℝ] Y) (T : NativeAlternating d q X) (v : Fin q → NativeE d) :
    alternatingPost e T v = e (T v) := rfl

variable (e : ∀ i, V i ≃ₗᵢ[ℝ] W i)
  (hd : ∀ (i : A.Chart) (k : ZMod (A.order i)) (v : V i),
    e i (B.deck i k v) = B'.deck i k (e i v))
  (ha : ∀ (a : A.Arrow) (z : A.Model) (v : V (A.sourceChart a)),
    e (A.targetChart a) (B.transition a z v) = B'.transition a z (e (A.sourceChart a) v))

include hd ha

private theorem orderedIntertwines
    (R : NativeOrderedTensorData A V B q) (R' : NativeOrderedTensorData A W B' q) :
    Intertwines R.toNativeLinearTransport R'.toNativeLinearTransport
      (fun i => orderedPost (e i)) := by
  constructor
  · intro i k z hz T
    apply ContinuousMultilinearMap.ext
    intro v
    change orderedPost (e i) (R.deck i k z T) v =
      R'.deck i k z (orderedPost (e i) T) v
    rw [orderedPost_apply, R.deck_apply i k z hz, R'.deck_apply i k z hz, orderedPost_apply]
    exact hd i k _
  · intro a z hz T
    apply ContinuousMultilinearMap.ext
    intro v
    change orderedPost (e (A.targetChart a)) (R.overlap a z T) v =
      R'.overlap a z (orderedPost (e (A.sourceChart a)) T) v
    rw [orderedPost_apply, R.overlap_apply a z hz, R'.overlap_apply a z hz, orderedPost_apply]
    exact ha a z _

private theorem alternatingIntertwines
    (R : NativeAlternatingTensorData A V B q) (R' : NativeAlternatingTensorData A W B' q) :
    Intertwines R.toNativeLinearTransport R'.toNativeLinearTransport
      (fun i => alternatingPost (e i)) := by
  constructor
  · intro i k z hz T
    apply ContinuousAlternatingMap.ext
    intro v
    change alternatingPost (e i) (R.deck i k z T) v =
      R'.deck i k z (alternatingPost (e i) T) v
    rw [alternatingPost_apply, R.deck_apply i k z hz, R'.deck_apply i k z hz, alternatingPost_apply]
    exact hd i k _
  · intro a z hz T
    apply ContinuousAlternatingMap.ext
    intro v
    change alternatingPost (e (A.targetChart a)) (R.overlap a z T) v =
      R'.overlap a z (alternatingPost (e (A.sourceChart a)) T) v
    rw [alternatingPost_apply, R.overlap_apply a z hz, R'.overlap_apply a z hz, alternatingPost_apply]
    exact ha a z _

def orderedEquiv
    (R : NativeOrderedTensorData A V B q) (R' : NativeOrderedTensorData A W B' q) :
    NativeCompactCore.Core A (fun i => NativeOrdered A.dimension q (V i)) R.toNativeLinearTransport
      ≃ₗ[ℝ]
    NativeCompactCore.Core A (fun i => NativeOrdered A.dimension q (W i)) R'.toNativeLinearTransport :=
  coreEquiv (fun i => orderedPost (e i)) (fun i => orderedPost (e i).symm)
    (fun i T => by
      apply ContinuousMultilinearMap.ext
      intro v
      simpa only [orderedPost_apply] using (e i).symm_apply_apply (T v))
    (fun i T => by
      apply ContinuousMultilinearMap.ext
      intro v
      simpa only [orderedPost_apply] using (e i).apply_symm_apply (T v))
    (orderedIntertwines e hd ha R R')

theorem orderedEquiv_apply
    (R : NativeOrderedTensorData A V B q) (R' : NativeOrderedTensorData A W B' q)
    (s : NativeCompactCore.Core A (fun i => NativeOrdered A.dimension q (V i))
      R.toNativeLinearTransport)
    (i : A.Chart) (z : A.Model) (v : Fin q → A.Model) :
    (orderedEquiv e hd ha R R' s).val i z v = e i (s.val i z v) := rfl

def alternatingEquiv
    (R : NativeAlternatingTensorData A V B q) (R' : NativeAlternatingTensorData A W B' q) :
    NativeCompactCore.Core A (fun i => NativeAlternating A.dimension q (V i))
      R.toNativeLinearTransport
      ≃ₗ[ℝ]
    NativeCompactCore.Core A (fun i => NativeAlternating A.dimension q (W i))
      R'.toNativeLinearTransport :=
  coreEquiv (fun i => alternatingPost (e i)) (fun i => alternatingPost (e i).symm)
    (fun i T => by
      apply ContinuousAlternatingMap.ext
      intro v
      simpa only [alternatingPost_apply] using (e i).symm_apply_apply (T v))
    (fun i T => by
      apply ContinuousAlternatingMap.ext
      intro v
      simpa only [alternatingPost_apply] using (e i).apply_symm_apply (T v))
    (alternatingIntertwines e hd ha R R')

theorem alternatingEquiv_apply
    (R : NativeAlternatingTensorData A V B q) (R' : NativeAlternatingTensorData A W B' q)
    (s : NativeCompactCore.Core A (fun i => NativeAlternating A.dimension q (V i))
      R.toNativeLinearTransport)
    (i : A.Chart) (z : A.Model) (v : Fin q → A.Model) :
    (alternatingEquiv e hd ha R R' s).val i z v = e i (s.val i z v) := rfl

end Tensor

#print axioms orderedEquiv
#print axioms orderedEquiv_apply
#print axioms alternatingEquiv
#print axioms alternatingEquiv_apply

end Knot036.Recolour

end
