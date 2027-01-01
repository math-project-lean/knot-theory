import P053NativeLCIsometry
import P026NativeTensorOperator
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Analytic.I02JetArrowAndEnergy

/-! Naturality of every ordered covariant slot under a genuine local
isometry and one constant signed coefficient isometry. This is independent
of the raw atlas's local deck order and therefore applies to the original
additional global finite action on the auxiliary manifolds. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096
set_option maxErrors 3
open Set Function Filter
open scoped Topology ContDiff BigOperators InnerProductSpace
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open NativeFiniteJets P026TensorAllSlots

namespace P053.SignedGlobalJets
universe u v
variable {M : Type u} [TopologicalSpace M] [T2Space M]
  (A : NativeAtlasData M) (g : NativeMetricData A)
  (V : Type v) [NormedAddCommGroup V] [InnerProductSpace ℝ V]

def connection : LocalConnectionCoefficients A (fun _ => V) where
  coefficient := fun _ _ => 0
  christoffel := P026LC.nativeLC A g

theorem connection_smooth (i : A.Chart) :
    ContDiffOn ℝ ∞ ((connection A g V).coefficient i) (A.domain i) := contDiffOn_const

theorem christoffel_smooth (i : A.Chart) :
    ContDiffOn ℝ ∞ ((connection A g V).christoffel i) (A.domain i) :=
  P026LC.nativeLC_smooth A g i

theorem covariant_is_operator {q : ℕ} (i : A.Chart)
    (s : A.Model → NativeOrdered A.dimension q V) (z : A.Model) :
    orderedCovariantTensor (connection A g V) i s z =
      P026NativeTensorOperator.operator A g (fun _ => V) (fun _ _ => 0) i s z := by
  ext a
  unfold P026NativeTensorOperator.operator
  rw [orderedCovariantTensor_apply,derivative_apply,tangentSlotDifferential_apply]
  rfl

variable (i j : A.Chart) (U : Set A.Model) (hU : IsOpen U)
  (hi : U ⊆ A.domain i) (f : A.Model → A.Model)
  (hf : ContDiffOn ℝ ∞ f U) (hj : MapsTo f U (A.domain j))
  (hmetric : ∀ z ∈ U, ∀ v w, g.tensor j (f z) (fderiv ℝ f z v) (fderiv ℝ f z w) = g.tensor i z v w)
  (T : V ≃L[ℝ] V)

include hU hi hf hj hmetric

theorem covariant_isometry_two {q : ℕ}
    (s t : A.Model → NativeOrdered A.dimension q V)
    (hs : ContDiffOn ℝ ∞ s (A.domain i)) (ht : ContDiffOn ℝ ∞ t (A.domain j))
    (hread : ∀ y ∈ U, ∀ a : Fin q → A.Model,
      t (f y) (fun k => fderiv ℝ f y (a k)) = T (s y a))
    (z : A.Model) (hz : z ∈ U) (a : Fin (q+1) → A.Model) :
    orderedCovariantTensor (connection A g V) j t (f z)
        (fun k => fderiv ℝ f z (a k)) =
      T (orderedCovariantTensor (connection A g V) i s z a) := by
  have hfz := hf.contDiffAt (hU.mem_nhds hz)
  have h := direction_natural (P026LC.nativeLC A g i) (P026LC.nativeLC A g j)
    (fun _ => (0 : A.Model →L[ℝ] V →L[ℝ] V)) (fun _ => (0 : A.Model →L[ℝ] V →L[ℝ] V))
    f (fun _ => T.toContinuousLinearMap) s t z (a 0) (Fin.tail a)
    (hfz.differentiableAt (by simp))
    ((hfz.fderiv_right (m := 1) (by simp)).differentiableAt (by simp))
    (differentiableAt_const _)
    ((hs.contDiffAt ((A.domain_open i).mem_nhds (hi hz))).differentiableAt (by simp))
    ((ht.contDiffAt ((A.domain_open j).mem_nhds (hj hz))).differentiableAt (by simp))
    (by
      filter_upwards [hU.mem_nhds hz] with y hy
      exact hread y hy)
    (by intro v; simp)
    (P053NativeLCIsometry.nativeLC_isometry A g i j U hU hi f hf hj hmetric z hz (a 0))
  rw [covariant_is_operator,covariant_is_operator]
  exact h

variable (B : NativeAdjointData A (fun _ => V)) {q : ℕ}
  (R : NativeOrderedTensorData A (fun _ => V) B q)
local notation "K" => NativeCompactCore.Core A (fun _ => NativeOrdered A.dimension q V) R.toNativeLinearTransport
local notation "C" => connection A g V
local notation "hC" => connection_smooth A g V
local notation "hΓ" => christoffel_smooth A g V

theorem jets_isometry (s : K)
    (hread : ∀ y ∈ U, ∀ a : Fin q → A.Model,
      s.val j (f y) (fun k => fderiv ℝ f y (a k)) = T (s.val i y a)) :
    ∀ k z, z ∈ U → ∀ a : Fin (q+k) → A.Model,
      orderedCovariantTensorJet C s k j (f z) (fun l => fderiv ℝ f z (a l)) =
        T (orderedCovariantTensorJet C s k i z a) := by
  intro k
  induction k with
  | zero => exact hread
  | succ k ih =>
      intro z hz a
      exact covariant_isometry_two A g V i j U hU hi f hf hj hmetric T
        (orderedCovariantTensorJet C s k i) (orderedCovariantTensorJet C s k j)
        (orderedCovariantTensorJet_smooth C s hC hΓ k i)
        (orderedCovariantTensorJet_smooth C s hC hΓ k j) ih z hz a

theorem pairing_isometry
    (hT : ∀ v w, inner ℝ (T v) (T w) = inner ℝ v w)
    (s t : K)
    (hs : ∀ y ∈ U, ∀ a : Fin q → A.Model,
      s.val j (f y) (fun k => fderiv ℝ f y (a k)) = T (s.val i y a))
    (ht : ∀ y ∈ U, ∀ a : Fin q → A.Model,
      t.val j (f y) (fun k => fderiv ℝ f y (a k)) = T (t.val i y a))
    (m : ℕ) (z : A.Model) (hz : z ∈ U) :
    nativeJetPairing C g s t m j (f z) = nativeJetPairing C g s t m i z := by
  let e := Geometry.GG37.nativeMetricFrame A g i z
  let v := fun a => fderiv ℝ f z (e a)
  have he := Geometry.GG37.nativeMetricFrame_orthonormal A g i z (hi hz)
  have hv (a b : Fin A.dimension) : g.tensor j (f z) (v a) (v b) = if a=b then 1 else 0 :=
    (hmetric z hz (e a) (e b)).trans (he a b)
  unfold nativeJetPairing
  apply Finset.sum_congr rfl
  intro k _
  rw [← pairing_in_any_actual_orthonormalFrame g j (f z) v hv,
    ← pairing_in_any_actual_orthonormalFrame g i z e he]
  apply Finset.sum_congr rfl
  intro a _
  change inner ℝ
    (orderedCovariantTensorJet C s k j (f z) (fun l => fderiv ℝ f z (e (a l))))
    (orderedCovariantTensorJet C t k j (f z) (fun l => fderiv ℝ f z (e (a l)))) = _
  rw [jets_isometry A g V i j U hU hi f hf hj hmetric T B R s hs k z hz,
    jets_isometry A g V i j U hU hi f hf hj hmetric T B R t ht k z hz,hT]

#print axioms covariant_isometry_two
#print axioms jets_isometry
#print axioms pairing_isometry
end P053.SignedGlobalJets
