import P053NativeParallelRootIterates


/-! All-slot naturality for two independent original chart connections
and two independent colour spaces.  Both actual four-dimensional atlases
have the same Euclidean model, but no equality of the atlases, connection
records, or colour spaces is imposed.  The native readback lemmas below
identify the coefficient recursion and its frame pairing separately for
each atlas.  Actual coordinate, connection, metric, and colour laws are
supplied by their original geometric producers. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
open Set Function Filter
open scoped Topology ContDiff BigOperators InnerProductSpace
open KnotHolonomy.ContractRevision20261117.SourceForward0306 NativeFiniteJets

namespace P053.CrossAtlasTensorNaturality
open P026TensorAllSlots

section Charts
universe u v w
variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {V : Type v} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {W : Type w} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  (Γ : E → E →L[ℝ] E →L[ℝ] E)
  (CA : E → E →L[ℝ] V →L[ℝ] V)

def iterated {q : ℕ} (s : E → Tensor q E V) :
    (k : ℕ) → E → Tensor (q+k) E V :=
  Nat.rec (motive := fun k => E → Tensor (q+k) E V)
    s (fun _ previous => derivative Γ CA previous)

theorem iterated_zero {q : ℕ} (s : E → Tensor q E V) :
    iterated Γ CA s 0 = s := rfl

theorem iterated_succ {q : ℕ} (s : E → Tensor q E V) (k : ℕ) :
    iterated Γ CA s (k+1) = derivative Γ CA (iterated Γ CA s k) := rfl

theorem iterated_smooth (U : Set E) (hU : IsOpen U)
    (hΓ : ContDiffOn ℝ ∞ Γ U) (hCA : ContDiffOn ℝ ∞ CA U)
    {q : ℕ} (s : E → Tensor q E V) (hs : ContDiffOn ℝ ∞ s U) (k : ℕ) :
    ContDiffOn ℝ ∞ (iterated Γ CA s k) U := by
  induction k with
  | zero => exact hs
  | succ k ih => exact derivative_smoothOn Γ CA _ U hU hΓ hCA ih

/-- The complete finite covariant-jet pairing in one actual orthonormal
frame. Both the tensor slots and the derivative slots occur in the sum. -/
def finitePairing {q d : ℕ} (s t : E → Tensor q E V)
    (m : ℕ) (z : E) (e : Fin d → E) : ℝ :=
  ∑ k ∈ Finset.range (m+1), ∑ a : Fin (q+k) → Fin d,
    inner ℝ (iterated Γ CA s k z (fun j => e (a j)))
      (iterated Γ CA t k z (fun j => e (a j)))

/-- Covariant jets depend only on the actual coefficient and tensor germs.
This is also used to identify all translates with the fixed product chart. -/
theorem iterated_congr_on
    (Γ' : E → E →L[ℝ] E →L[ℝ] E) (CA' : E → E →L[ℝ] V →L[ℝ] V)
    (U : Set E) (hU : IsOpen U)
    (hΓ : ∀ z ∈ U, Γ z = Γ' z) (hCA : ∀ z ∈ U, CA z = CA' z)
    {q : ℕ} (s t : E → Tensor q E V) (h : ∀ z ∈ U, s z = t z) :
    ∀ k z, z ∈ U → iterated Γ CA s k z = iterated Γ' CA' t k z := by
  intro k
  induction k with
  | zero => exact h
  | succ k ih =>
    intro z hz
    have he : iterated Γ CA s k =ᶠ[𝓝 z] iterated Γ' CA' t k := by
      filter_upwards [hU.mem_nhds hz] with y hy
      exact ih y hy
    simp only [iterated_succ,derivative,direction,he.fderiv_eq,ih z hz,hΓ z hz,hCA z hz]

theorem finite_pairing_congr_on
    (Γ' : E → E →L[ℝ] E →L[ℝ] E) (CA' : E → E →L[ℝ] V →L[ℝ] V)
    (U : Set E) (hU : IsOpen U)
    (hΓ : ∀ z ∈ U, Γ z = Γ' z) (hCA : ∀ z ∈ U, CA z = CA' z)
    {q d : ℕ} (s t s' t' : E → Tensor q E V)
    (hs : ∀ z ∈ U, s z = s' z) (ht : ∀ z ∈ U, t z = t' z)
    (m : ℕ) (z : E) (hz : z ∈ U) (e : Fin d → E) :
    finitePairing Γ CA s t m z e = finitePairing Γ' CA' s' t' m z e := by
  unfold finitePairing
  apply Finset.sum_congr rfl
  intro k _
  rw [iterated_congr_on Γ CA Γ' CA' U hU hΓ hCA s s' hs k z hz,
    iterated_congr_on Γ CA Γ' CA' U hU hΓ hCA t t' ht k z hz]

theorem finite_pairing_congr_germ {q d : ℕ}
    (s t s' t' : E → Tensor q E V) (m : ℕ) (z : E) (e : Fin d → E)
    (hs : s =ᶠ[𝓝 z] s') (ht : t =ᶠ[𝓝 z] t') :
    finitePairing Γ CA s t m z e = finitePairing Γ CA s' t' m z e := by
  obtain ⟨U,hUsub,hU,hz⟩ := mem_nhds_iff.mp (hs.and ht)
  exact finite_pairing_congr_on Γ CA Γ CA U hU (fun _ _ => rfl) (fun _ _ => rfl)
    s t s' t' (fun y hy => (hUsub hy).1) (fun y hy => (hUsub hy).2) m z hz e

variable (Δ : E → E →L[ℝ] E →L[ℝ] E)
  (CB : E → E →L[ℝ] W →L[ℝ] W)
  (U U' : Set E) (hU : IsOpen U) (hU' : IsOpen U')
  (f : E → E) (hf : ContDiffOn ℝ ∞ f U) (hmap : MapsTo f U U')
  (T : E → V →L[ℝ] W) (hT : ContDiffOn ℝ ∞ T U)
  (connection_law : ∀ z ∈ U, ∀ v a,
    T z (CA z v a) = fderiv ℝ T z v a + CB (f z) (fderiv ℝ f z v) (T z a))
  (christoffel_law : ∀ z ∈ U, ∀ v w,
    fderiv ℝ f z (Γ z v w) = fderiv ℝ (fderiv ℝ f) z v w +
      Δ (f z) (fderiv ℝ f z v) (fderiv ℝ f z w))

include hU hU' hf hmap hT connection_law christoffel_law in
theorem covariant {q : ℕ} (s : E → Tensor q E V) (t : E → Tensor q E W)
    (hs : ContDiffOn ℝ ∞ s U) (ht : ContDiffOn ℝ ∞ t U')
    (hread : ∀ y ∈ U, ∀ a : Fin q → E,
      t (f y) (fun j => fderiv ℝ f y (a j)) = T y (s y a))
    (z : E) (hz : z ∈ U) (a : Fin (q+1) → E) :
    derivative Δ CB t (f z) (fun j => fderiv ℝ f z (a j)) =
      T z (derivative Γ CA s z a) := by
  have hfd := hf.contDiffAt (hU.mem_nhds hz)
  exact direction_natural Γ Δ CA CB f T s t z (a 0) (Fin.tail a)
    (hfd.differentiableAt (by simp))
    ((hfd.fderiv_right (m := 1) (by simp)).differentiableAt (by simp))
    ((hT.contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp))
    ((hs.contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp))
    ((ht.contDiffAt (hU'.mem_nhds (hmap hz))).differentiableAt (by simp))
    (by
      filter_upwards [hU.mem_nhds hz] with y hy
      exact hread y hy)
    (connection_law z hz (a 0)) (christoffel_law z hz (a 0))

variable (hΓ : ContDiffOn ℝ ∞ Γ U) (hCA : ContDiffOn ℝ ∞ CA U)
  (hΔ : ContDiffOn ℝ ∞ Δ U') (hCB : ContDiffOn ℝ ∞ CB U')

include hU hU' hf hmap hT connection_law christoffel_law hΓ hCA hΔ hCB in
theorem iterates {q : ℕ} (s : E → Tensor q E V) (t : E → Tensor q E W)
    (hs : ContDiffOn ℝ ∞ s U) (ht : ContDiffOn ℝ ∞ t U')
    (hread : ∀ y ∈ U, ∀ a : Fin q → E,
      t (f y) (fun j => fderiv ℝ f y (a j)) = T y (s y a)) :
    ∀ k z, z ∈ U → ∀ a : Fin (q+k) → E,
      iterated Δ CB t k (f z) (fun j => fderiv ℝ f z (a j)) =
        T z (iterated Γ CA s k z a) := by
  intro k
  induction k with
  | zero => exact hread
  | succ k ih =>
    intro z hz a
    exact covariant Γ CA Δ CB U U' hU hU' f hf hmap T hT
      connection_law christoffel_law
      (iterated Γ CA s k) (iterated Δ CB t k)
      (iterated_smooth Γ CA U hU hΓ hCA s hs k)
      (iterated_smooth Δ CB U' hU' hΔ hCB t ht k) ih z hz a

variable (hinner : ∀ z ∈ U, ∀ a b, inner ℝ (T z a) (T z b) = inner ℝ a b)

include hU hU' hf hmap hT connection_law christoffel_law hΓ hCA hΔ hCB hinner in
theorem pairing {q m : ℕ}
    (s s' : E → Tensor q E V) (t t' : E → Tensor q E W)
    (hs : ContDiffOn ℝ ∞ s U) (hs' : ContDiffOn ℝ ∞ s' U)
    (ht : ContDiffOn ℝ ∞ t U') (ht' : ContDiffOn ℝ ∞ t' U')
    (hread : ∀ y ∈ U, ∀ a : Fin q → E,
      t (f y) (fun j => fderiv ℝ f y (a j)) = T y (s y a))
    (hread' : ∀ y ∈ U, ∀ a : Fin q → E,
      t' (f y) (fun j => fderiv ℝ f y (a j)) = T y (s' y a))
    (k : ℕ) (z : E) (hz : z ∈ U) (e : Fin m → E) :
    (∑ a : Fin (q+k) → Fin m,
      inner ℝ (iterated Δ CB t k (f z) (fun j => fderiv ℝ f z (e (a j))))
        (iterated Δ CB t' k (f z) (fun j => fderiv ℝ f z (e (a j))))) =
    ∑ a : Fin (q+k) → Fin m,
      inner ℝ (iterated Γ CA s k z (fun j => e (a j)))
        (iterated Γ CA s' k z (fun j => e (a j))) := by
  apply Finset.sum_congr rfl
  intro a _
  rw [iterates Γ CA Δ CB U U' hU hU' f hf hmap T hT connection_law christoffel_law
      hΓ hCA hΔ hCB s t hs ht hread k z hz,
    iterates Γ CA Δ CB U U' hU hU' f hf hmap T hT connection_law christoffel_law
      hΓ hCA hΔ hCB s' t' hs' ht' hread' k z hz,hinner z hz]

include hU hU' hf hmap hT connection_law christoffel_law hΓ hCA hΔ hCB hinner in
theorem finite_pairing {q d : ℕ}
    (s s' : E → Tensor q E V) (t t' : E → Tensor q E W)
    (hs : ContDiffOn ℝ ∞ s U) (hs' : ContDiffOn ℝ ∞ s' U)
    (ht : ContDiffOn ℝ ∞ t U') (ht' : ContDiffOn ℝ ∞ t' U')
    (hread : ∀ y ∈ U, ∀ a : Fin q → E,
      t (f y) (fun j => fderiv ℝ f y (a j)) = T y (s y a))
    (hread' : ∀ y ∈ U, ∀ a : Fin q → E,
      t' (f y) (fun j => fderiv ℝ f y (a j)) = T y (s' y a))
    (m : ℕ) (z : E) (hz : z ∈ U) (e : Fin d → E) :
    finitePairing Δ CB t t' m (f z) (fun a => fderiv ℝ f z (e a)) =
      finitePairing Γ CA s s' m z e := by
  unfold finitePairing
  apply Finset.sum_congr rfl
  intro k _
  exact pairing Γ CA Δ CB U U' hU hU' f hf hmap T hT
    connection_law christoffel_law hΓ hCA hΔ hCB hinner
    s s' t t' hs hs' ht ht' hread hread' k z hz e
end Charts

section NativeReadback
universe u v
variable {M : Type u} [TopologicalSpace M] [T2Space M]
  (A : NativeAtlasData M) {V : Type v}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  (C : LocalConnectionCoefficients A (fun _ => V)) (i : A.Chart)

theorem native_derivative {q : ℕ} (s : A.Model → NativeOrdered A.dimension q V) :
    orderedCovariantTensor C i s = derivative (C.christoffel i) (C.coefficient i) s := by
  funext z
  apply ContinuousMultilinearMap.ext
  intro a
  rw [orderedCovariantTensor_apply,derivative_apply,tangentSlotDifferential_apply]
  rfl

theorem native_iterates {q : ℕ} (s : A.Model → NativeOrdered A.dimension q V) (k : ℕ) :
    NativeParallelRootIterates.iterate A C i s k =
      iterated (C.christoffel i) (C.coefficient i) s k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [NativeParallelRootIterates.iterate_succ,iterated_succ,ih]
    exact native_derivative A C i _

theorem native_pairing (g : NativeMetricData A) {q : ℕ}
    (s t : A.Model → NativeOrdered A.dimension q V) (k : ℕ)
    (z : A.Model) (e : Fin A.dimension → A.Model)
    (he : ∀ a b, g.tensor i z (e a) (e b) = if a=b then 1 else 0) :
    nativeOrderedPairing (V := fun _ => V) g i z
      (NativeParallelRootIterates.iterate A C i s k z)
      (NativeParallelRootIterates.iterate A C i t k z) =
    ∑ a : Fin (q+k) → Fin A.dimension,
      inner ℝ (iterated (C.christoffel i) (C.coefficient i) s k z (fun j => e (a j)))
        (iterated (C.christoffel i) (C.coefficient i) t k z (fun j => e (a j))) := by
  rw [native_iterates A C i s k,native_iterates A C i t k,
    ← pairing_in_any_actual_orthonormalFrame g i z e he]

variable {B : NativeAdjointData A (fun _ => V)} {q : ℕ}
  {Rq : NativeOrderedTensorData A (fun _ => V) B q}

theorem core_iterates
    (s : NativeCompactCore.Core A (fun _ => NativeOrdered A.dimension q V)
      Rq.toNativeLinearTransport) (k : ℕ) :
    orderedCovariantTensorJet C s k i =
      NativeParallelRootIterates.iterate A C i (s.val i) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change orderedCovariantTensor C i (orderedCovariantTensorJet C s k i) =
      orderedCovariantTensor C i (NativeParallelRootIterates.iterate A C i (s.val i) k)
    rw [ih]

/-- Read the original native finite-order pairing in a chosen actual
orthonormal frame. This equality does not replace the physical norm. -/
theorem native_finite_pairing (g : NativeMetricData A)
    (s t : NativeCompactCore.Core A (fun _ => NativeOrdered A.dimension q V)
      Rq.toNativeLinearTransport) (m : ℕ) (z : A.Model)
    (e : Fin A.dimension → A.Model)
    (he : ∀ a b, g.tensor i z (e a) (e b) = if a=b then 1 else 0) :
    nativeJetPairing C g s t m i z =
      finitePairing (C.christoffel i) (C.coefficient i) (s.val i) (t.val i) m z e := by
  unfold nativeJetPairing finitePairing
  apply Finset.sum_congr rfl
  intro k _
  rw [core_iterates A C i s k,core_iterates A C i t k]
  exact native_pairing A C i g (s.val i) (t.val i) k z e he
end NativeReadback

#print axioms covariant
#print axioms iterates
#print axioms pairing
#print axioms native_derivative
#print axioms native_iterates
#print axioms native_pairing
#print axioms finite_pairing
#print axioms iterated_congr_on
#print axioms finite_pairing_congr_on
#print axioms finite_pairing_congr_germ
#print axioms native_finite_pairing
end P053.CrossAtlasTensorNaturality
