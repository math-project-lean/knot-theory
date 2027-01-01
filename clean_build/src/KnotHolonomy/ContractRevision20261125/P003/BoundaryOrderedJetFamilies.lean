import KnotHolonomy.ContractRevision20261117.SourceForward0306.Analytic.I02

/-!
The literal I02 ordered-tensor recursion on an arbitrary exact I01 linear
transport core. NativeAdjointData/NativeOrderedTensorData only constrain the
initial core's type in I02; they are not used by its derivative step. This
adapter removes that unused type constraint, keeps every original I02 step,
and proves exact equality to I02.orderedCovariantTensorJet whenever its
more restrictive core type is supplied. No analytic rule is replaced.
-/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
open Set Function Filter
open scoped Topology ContDiff

namespace KnotHolonomy.ContractRevision20261125.P003.BoundaryOrderedJetFamilies
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open NativeFiniteJets

universe u v
variable {M : Type u} [TopologicalSpace M] [T2Space M] {A : NativeAtlasData M}
variable {V : A.Chart → Type v} [∀ i, NormedAddCommGroup (V i)]
  [∀ i, InnerProductSpace ℝ (V i)] {p : ℕ}

def orderedJetOfFamily (C : LocalConnectionCoefficients A V)
    (f : ∀ i, A.Model → NativeOrdered A.dimension p (V i)) :
    (k : ℕ) → (i : A.Chart) → A.Model → NativeOrdered A.dimension (p+k) (V i)
  | 0,i,x => f i x
  | k+1,i,x => orderedCovariantTensor C i (orderedJetOfFamily C f k i) x

@[simp] theorem orderedJetOfFamily_zero (C : LocalConnectionCoefficients A V)
    (f : ∀ i, A.Model → NativeOrdered A.dimension p (V i)) (i : A.Chart) (x : A.Model) :
    orderedJetOfFamily C f 0 i x = f i x := rfl

@[simp] theorem orderedJetOfFamily_succ (C : LocalConnectionCoefficients A V)
    (f : ∀ i, A.Model → NativeOrdered A.dimension p (V i)) (k : ℕ) (i : A.Chart) (x : A.Model) :
    orderedJetOfFamily C f (k+1) i x = orderedCovariantTensor C i (orderedJetOfFamily C f k i) x := rfl

theorem orderedJetOfFamily_eq_I02 (C : LocalConnectionCoefficients A V)
    {B : NativeAdjointData A V} {R : NativeOrderedTensorData A V B p}
    (s : NativeCompactCore.Core A (fun i => NativeOrdered A.dimension p (V i)) R.toNativeLinearTransport)
    (k : ℕ) : orderedJetOfFamily C s.val k = orderedCovariantTensorJet C s k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    funext i x
    simp only [orderedJetOfFamily_succ,orderedCovariantTensorJet_succ,ih]

theorem orderedJetOfFamily_smooth (C : LocalConnectionCoefficients A V)
    (f : ∀ i, A.Model → NativeOrdered A.dimension p (V i))
    (hf : ∀ i, ContDiffOn ℝ ∞ (f i) (A.domain i))
    (hC : ∀ i, ContDiffOn ℝ ∞ (C.coefficient i) (A.domain i))
    (hΓ : ∀ i, ContDiffOn ℝ ∞ (C.christoffel i) (A.domain i)) (k : ℕ) (i : A.Chart) :
    ContDiffOn ℝ ∞ (orderedJetOfFamily C f k i) (A.domain i) := by
  induction k with
  | zero => exact hf i
  | succ k ih => exact orderedCovariantTensor_smooth C i _ _ (A.domain_open i) ih (hC i) (hΓ i)

variable {L : NativeLinearTransport A (fun i => NativeOrdered A.dimension p (V i))}

abbrev coreJet (C : LocalConnectionCoefficients A V)
    (s : NativeCompactCore.Core A (fun i => NativeOrdered A.dimension p (V i)) L) :=
  orderedJetOfFamily C s.val

theorem coreJet_smooth (C : LocalConnectionCoefficients A V)
    (s : NativeCompactCore.Core A (fun i => NativeOrdered A.dimension p (V i)) L)
    (hC : ∀ i, ContDiffOn ℝ ∞ (C.coefficient i) (A.domain i))
    (hΓ : ∀ i, ContDiffOn ℝ ∞ (C.christoffel i) (A.domain i)) (k : ℕ) (i : A.Chart) :
    ContDiffOn ℝ ∞ (coreJet C s k i) (A.domain i) :=
  orderedJetOfFamily_smooth C s.val s.property.1 hC hΓ k i

theorem coreJet_add (C : LocalConnectionCoefficients A V)
    (s t : NativeCompactCore.Core A (fun i => NativeOrdered A.dimension p (V i)) L)
    (hC : ∀ i, ContDiffOn ℝ ∞ (C.coefficient i) (A.domain i))
    (hΓ : ∀ i, ContDiffOn ℝ ∞ (C.christoffel i) (A.domain i)) (k : ℕ) :
    ∀ i x, x ∈ A.domain i → coreJet C (s+t) k i x = coreJet C s k i x + coreJet C t k i x := by
  induction k with
  | zero => intro i x hx; rfl
  | succ k ih =>
    intro i x hx
    have hg : coreJet C (s+t) k i =ᶠ[𝓝 x] (fun y => coreJet C s k i y+coreJet C t k i y) := by
      filter_upwards [(A.domain_open i).mem_nhds hx] with y hy
      exact ih i y hy
    change orderedCovariantTensor C i (coreJet C (s+t) k i) x = _
    rw [orderedCovariantTensor_congr_germ C i _ _ x (ih i x hx) hg]
    exact orderedCovariantTensor_add C i _ _ x
      (((coreJet_smooth C s hC hΓ k i).contDiffAt ((A.domain_open i).mem_nhds hx)).differentiableAt (by simp))
      (((coreJet_smooth C t hC hΓ k i).contDiffAt ((A.domain_open i).mem_nhds hx)).differentiableAt (by simp))

theorem coreJet_smul (C : LocalConnectionCoefficients A V)
    (s : NativeCompactCore.Core A (fun i => NativeOrdered A.dimension p (V i)) L)
    (hC : ∀ i, ContDiffOn ℝ ∞ (C.coefficient i) (A.domain i))
    (hΓ : ∀ i, ContDiffOn ℝ ∞ (C.christoffel i) (A.domain i)) (r : ℝ) (k : ℕ) :
    ∀ i x, x ∈ A.domain i → coreJet C (r • s) k i x = r • coreJet C s k i x := by
  induction k with
  | zero => intro i x hx; rfl
  | succ k ih =>
    intro i x hx
    have hg : coreJet C (r • s) k i =ᶠ[𝓝 x] (fun y => r • coreJet C s k i y) := by
      filter_upwards [(A.domain_open i).mem_nhds hx] with y hy
      exact ih i y hy
    change orderedCovariantTensor C i (coreJet C (r • s) k i) x = _
    rw [orderedCovariantTensor_congr_germ C i _ _ x (ih i x hx) hg]
    exact orderedCovariantTensor_smul C i _ x
      (((coreJet_smooth C s hC hΓ k i).contDiffAt ((A.domain_open i).mem_nhds hx)).differentiableAt (by simp)) r

def coreJetLinear (C : LocalConnectionCoefficients A V)
    (hC : ∀ i, ContDiffOn ℝ ∞ (C.coefficient i) (A.domain i))
    (hΓ : ∀ i, ContDiffOn ℝ ∞ (C.christoffel i) (A.domain i))
    (k : ℕ) (i : A.Chart) (x : A.Model) (hx : x ∈ A.domain i) :
    NativeCompactCore.Core A (fun i => NativeOrdered A.dimension p (V i)) L →ₗ[ℝ]
      NativeOrdered A.dimension (p+k) (V i) where
  toFun s := coreJet C s k i x
  map_add' s t := coreJet_add C s t hC hΓ k i x hx
  map_smul' r s := coreJet_smul C s hC hΓ r k i x hx

#print axioms orderedJetOfFamily_eq_I02
#print axioms coreJet_smooth
#print axioms coreJetLinear

end KnotHolonomy.ContractRevision20261125.P003.BoundaryOrderedJetFamilies
