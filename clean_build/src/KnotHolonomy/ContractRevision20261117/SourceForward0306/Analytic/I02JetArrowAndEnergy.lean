import KnotHolonomy.ContractRevision20261117.SourceForward0306.Analytic.I02AllOrderedMetricArrow
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set
open scoped ContDiff Topology BigOperators
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.NativeFiniteJets
universe u v
variable {M : Type u} [TopologicalSpace M] [T2Space M] {A : NativeAtlasData M}
variable {V : A.Chart → Type v} [∀ i, NormedAddCommGroup (V i)]
  [∀ i, InnerProductSpace ℝ (V i)]
variable (B : NativeAdjointData A V)
abbrev JetFamily (k : ℕ) := ∀ i : A.Chart, A.Model → NativeOrdered A.dimension k (V i)
def ActualJetArrowLaw {r : ℕ} (f : JetFamily (A:=A) (V:=V) r) : Prop :=
  ∀ t x, x ∈ A.arrowDomain t → ∀ v : Fin r → A.Model,
    f (A.targetChart t) (A.arrow t x) (fun a => A.derivative t x (v a)) =
      B.transition t x (f (A.sourceChart t) x v)

variable {q : ℕ} {R : NativeOrderedTensorData A V B q}
variable (C : LocalConnectionCoefficients A V)
variable (hA : ∀ i, ContDiffOn ℝ ∞ (C.coefficient i) (A.domain i))
variable (hΓ : ∀ i, ContDiffOn ℝ ∞ (C.christoffel i) (A.domain i))

/-- The only missing input is the primitive first covariant derivative
naturality on actual arrows, not any higher-jet transport conclusion. -/
def ActualFirstCovariantArrowLaw : Prop :=
  ∀ (r : ℕ) (f : JetFamily (A:=A) (V:=V) r),
    (∀ i, ContDiffOn ℝ ∞ (f i) (A.domain i)) → ActualJetArrowLaw B f →
      ActualJetArrowLaw B (fun i => orderedCovariantTensor C i (f i))

include hA hΓ in
theorem orderedJets_follow_actual_first_arrow
    (hCov : ActualFirstCovariantArrowLaw B C)
    (s : NativeCompactCore.Core A (fun i => NativeOrdered A.dimension q (V i))
      R.toNativeLinearTransport) :
    ∀ n, ActualJetArrowLaw B (orderedCovariantTensorJet C s n) := by
  intro n
  induction n with
  | zero =>
    intro t x hx v
    change s.val (A.targetChart t) (A.arrow t x) _ = _
    rw [(NativeCompactCore.core_compatible s).2 t x hx,R.overlap_apply t x hx]
    simp [orderedCovariantTensorJet_zero]
  | succ n ih =>
    exact hCov (q+n) (orderedCovariantTensorJet C s n)
      (fun i => orderedCovariantTensorJet_smooth C s hA hΓ n i) ih

theorem nativeOrderedPairing_actual_arrow_family {r : ℕ} (g : NativeMetricData A)
    (F G : JetFamily (A:=A) (V:=V) r) (hF : ActualJetArrowLaw B F) (hG : ActualJetArrowLaw B G)
    (t : A.Arrow) (x : A.Model) (hx : x ∈ A.arrowDomain t) :
    nativeOrderedPairing g (A.targetChart t) (A.arrow t x)
      (F (A.targetChart t) (A.arrow t x)) (G (A.targetChart t) (A.arrow t x)) =
    nativeOrderedPairing g (A.sourceChart t) x (F (A.sourceChart t) x) (G (A.sourceChart t) x) := by
  let f := Geometry.GG37.nativeMetricFrame A g (A.sourceChart t) x
  let u := fun a => A.derivative t x (f a)
  have hf := Geometry.GG37.nativeMetricFrame_orthonormal A g (A.sourceChart t) x (A.arrowDomain_subset t hx)
  have hu (a b : Fin A.dimension) :
      g.tensor (A.targetChart t) (A.arrow t x) (u a) (u b) = if a=b then 1 else 0 := by
    change g.tensor (A.targetChart t) (A.arrow t x)
      (A.derivative t x (f a)) (A.derivative t x (f b)) = _
    exact (g.arrow_covariant t x hx _ _).trans (hf _ _)
  rw [← pairing_in_any_actual_orthonormalFrame g (A.targetChart t) (A.arrow t x) u hu,
    ← pairing_in_any_actual_orthonormalFrame g (A.sourceChart t) x f hf]
  apply Finset.sum_congr rfl
  intro a _
  change inner ℝ (F (A.targetChart t) (A.arrow t x) (fun j => A.derivative t x (f (a j))))
    (G (A.targetChart t) (A.arrow t x) (fun j => A.derivative t x (f (a j)))) = _
  rw [hF t x hx,hG t x hx,B.transition_inner t x hx]

include hA hΓ in
theorem nativeJetPairing_all_orders_arrow
    (hCov : ActualFirstCovariantArrowLaw B C) (g : NativeMetricData A)
    (s u : NativeCompactCore.Core A (fun i => NativeOrdered A.dimension q (V i))
      R.toNativeLinearTransport) (m : ℕ)
    (t : A.Arrow) (x : A.Model) (hx : x ∈ A.arrowDomain t) :
    nativeJetPairing C g s u m (A.targetChart t) (A.arrow t x) =
      nativeJetPairing C g s u m (A.sourceChart t) x := by
  unfold nativeJetPairing
  apply Finset.sum_congr rfl
  intro n _
  exact nativeOrderedPairing_actual_arrow_family B g (orderedCovariantTensorJet C s n)
    (orderedCovariantTensorJet C u n)
    (orderedJets_follow_actual_first_arrow B C hA hΓ hCov s n)
    (orderedJets_follow_actual_first_arrow B C hA hΓ hCov u n) t x hx

#print axioms orderedJets_follow_actual_first_arrow
#print axioms nativeJetPairing_all_orders_arrow
end KnotHolonomy.ContractRevision20261117.SourceForward0306.NativeFiniteJets
