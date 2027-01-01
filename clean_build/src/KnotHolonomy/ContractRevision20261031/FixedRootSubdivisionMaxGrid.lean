import KnotHolonomy.ContractRevision20261031.FixedRootPathSubdivision

/-!
The finite max-grid comparison of two actual path subdivisions.  The map
(u,v) |-> gamma(max u v) needs no sorted union of their breakpoints.  Each
cell lies in the interval whose right endpoint is larger.  Both families
of edges use the SAME original phase/potential atlas.  A degenerate edge
is identity by the literal endpoint formula, even if its point is outside
that edge's nominal chart; no field is evaluated along such an edge.

Only finite admissibility i<N and j<M is used.  Cell inclusion, genuine
shared subpaths, and constant top/right boundaries are proved here.  The
actual caller supplies compatibility from the original A-gradient and
same-eta AE representatives.  SOURCE_ONLY until native validation.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
open Set Function
open scoped Topology unitInterval

namespace KnotHolonomy.ContractRevision20261031.FixedRootSubdivisionMaxGrid
open FixedRootEndpointTransport FixedRootEndpointGrid FixedRootPathSubdivision

universe u v
variable {X : Type u} [TopologicalSpace X] {J : Type v}

/-- If the second right endpoint is larger, the entire max-image of the
closed cell belongs to that second original interval. -/
theorem maxGrid_cell_subset_right {a0 a1 b0 b1 : I} (h : a1 ≤ b1) :
    MapsTo (fun z : I × I => max z.1 z.2)
      (Icc a0 a1 ×ˢ Icc b0 b1) (Icc b0 b1) := by
  intro z hz
  exact ⟨hz.2.1.trans (le_max_right _ _),max_le (hz.1.2.trans h) hz.2.2⟩

/-- The other right-endpoint order gives the first original interval. -/
theorem maxGrid_cell_subset_left {a0 a1 b0 b1 : I} (h : b1 ≤ a1) :
    MapsTo (fun z : I × I => max z.1 z.2)
      (Icc a0 a1 ×ˢ Icc b0 b1) (Icc a0 a1) := by
  intro z hz
  exact ⟨hz.1.1.trans (le_max_left _ _),max_le hz.1.2 (hz.2.2.trans h)⟩

/-- The lower edge of a max-cell can be read in its containing chart.
If it is outside its own first interval, it is constant and both literal
endpoint maps are identity.  Otherwise the actual max-subpath supplies
JoinedIn in the two original charts. -/
theorem rootEndpointTransport_maxInterval_change
    (gamma : I → X) (hgamma : Continuous gamma) (U : J → Set X)
    (psi : J → X → ℝ) (F : J → Fin 3 → X → ℝ)
    (hcompat : ∀ i j x y, JoinedIn (U i ∩ U j) x y →
      rootEndpointTransport (psi i) (F i) x y = rootEndpointTransport (psi j) (F j) x y)
    (ia ib : J) (a0 a1 b0 b1 : I) (ha : a0 ≤ a1) (hb : b0 ≤ b1)
    (hnext : a1 ≤ b1) (hA : MapsTo gamma (Icc a0 a1) (U ia))
    (hB : MapsTo gamma (Icc b0 b1) (U ib)) :
    rootEndpointTransport (psi ia) (F ia) (gamma (max a0 b0)) (gamma (max a1 b0)) =
      rootEndpointTransport (psi ib) (F ib) (gamma (max a0 b0)) (gamma (max a1 b0)) := by
  by_cases hb0 : b0 ≤ a1
  · let edge : Path (gamma (max a0 b0)) (gamma (max a1 b0)) :=
      { toFun s := gamma (max (Icc.convexComb a0 a1 s) b0)
        continuous_toFun := hgamma.comp ((Icc.continuous_convexComb a0 a1).max continuous_const)
        source' := by simp
        target' := by simp }
    apply hcompat ia ib
    refine ⟨edge,?_⟩
    intro s
    have hs : Icc.convexComb a0 a1 s ∈ Icc a0 a1 :=
      ⟨Icc.le_convexComb ha s,Icc.convexComb_le ha s⟩
    exact ⟨hA ⟨hs.1.trans (le_max_left _ _),max_le hs.2 hb0⟩,
      hB ⟨le_max_right _ _,max_le (hs.2.trans hnext) hb⟩⟩
  · have hab : a1 ≤ b0 := le_of_not_ge hb0
    simp only [max_eq_right (ha.trans hab),max_eq_right hab]
    funext z
    rw [rootEndpointTransport_refl,rootEndpointTransport_refl]

/-- The existing grid induction with only its finitely used cell laws.
This avoids requiring admissibility beyond either subdivision's endpoint. -/
theorem rootGrid_rectangle_finite
    (horizontal vertical : ℕ → ℕ → (Fin 3 → ℝ) → (Fin 3 → ℝ))
    (n m : ℕ)
    (hcell : ∀ i < n, ∀ j < m, ∀ z,
      vertical (i+1) j (horizontal i j z) = horizontal i (j+1) (vertical i j z))
    (z : Fin 3 → ℝ) :
    rootGridColumn vertical n m (rootGridRow horizontal 0 n z) =
      rootGridRow horizontal m n (rootGridColumn vertical 0 m z) := by
  have hstrip : ∀ j < m, ∀ k, k ≤ n → ∀ w : Fin 3 → ℝ,
      vertical k j (rootGridRow horizontal j k w) =
        rootGridRow horizontal (j+1) k (vertical 0 j w) := by
    intro j hj k
    induction k with
    | zero => intro hk w; rfl
    | succ k ih =>
      intro hk w
      simp only [rootGridRow]
      rw [hcell k (Nat.lt_of_succ_le hk) j hj,ih (Nat.le_of_succ_le hk)]
  have hrect : ∀ l, l ≤ m → ∀ w : Fin 3 → ℝ,
      rootGridColumn vertical n l (rootGridRow horizontal 0 n w) =
        rootGridRow horizontal l n (rootGridColumn vertical 0 l w) := by
    intro l
    induction l with
    | zero => intro hl w; rfl
    | succ l ih =>
      intro hl w
      simp only [rootGridColumn]
      rw [ih (Nat.le_of_succ_le hl),hstrip l (Nat.lt_of_succ_le hl) n le_rfl]
  exact hrect m le_rfl z

def rootMaxGridHorizontal (gamma : I → X) (t r : ℕ → I) (chart : ℕ → J)
    (psi : J → X → ℝ) (F : J → Fin 3 → X → ℝ) (i j : ℕ) :
    (Fin 3 → ℝ) → (Fin 3 → ℝ) :=
  rootEndpointTransport (psi (chart i)) (F (chart i))
    (gamma (max (t i) (r j))) (gamma (max (t (i+1)) (r j)))

def rootMaxGridVertical (gamma : I → X) (t r : ℕ → I) (chart : ℕ → J)
    (psi : J → X → ℝ) (F : J → Fin 3 → X → ℝ) (i j : ℕ) :
    (Fin 3 → ℝ) → (Fin 3 → ℝ) :=
  rootEndpointTransport (psi (chart j)) (F (chart j))
    (gamma (max (t i) (r j))) (gamma (max (t i) (r (j+1))))

/-- Two arbitrary finite admissible subdivisions of the SAME path give
exactly the same endpoint map.  All cell and boundary facts are supplied
internally by gamma(max u v), with no choice of a new phase/potential. -/
theorem rootSubdivisionTransport_eq_via_maxGrid
    (gamma : I → X) (hgamma : Continuous gamma) (U : J → Set X)
    (psi : J → X → ℝ) (F : J → Fin 3 → X → ℝ)
    (hcompat : ∀ i j x y, JoinedIn (U i ∩ U j) x y →
      rootEndpointTransport (psi i) (F i) x y = rootEndpointTransport (psi j) (F j) x y)
    (t : ℕ → I) (ht0 : t 0 = 0) (ht : Monotone t) (N : ℕ) (htN : t N = 1)
    (chartT : ℕ → J)
    (hT : ∀ i < N, MapsTo gamma (Icc (t i) (t (i+1))) (U (chartT i)))
    (r : ℕ → I) (hr0 : r 0 = 0) (hr : Monotone r) (M : ℕ) (hrM : r M = 1)
    (chartR : ℕ → J)
    (hR : ∀ j < M, MapsTo gamma (Icc (r j) (r (j+1))) (U (chartR j))) :
    rootSubdivisionTransport gamma t chartT psi F N =
      rootSubdivisionTransport gamma r chartR psi F M := by
  let H := rootMaxGridHorizontal gamma t r chartT psi F
  let V := rootMaxGridVertical gamma t r chartR psi F
  have hcell : ∀ i < N, ∀ j < M, ∀ z : Fin 3 → ℝ,
      V (i+1) j (H i j z) = H i (j+1) (V i j z) := by
    intro i hi j hj z
    have hti : t i ≤ t (i+1) := ht (Nat.le_succ i)
    have hrj : r j ≤ r (j+1) := hr (Nat.le_succ j)
    change rootEndpointTransport (psi (chartR j)) (F (chartR j))
        (gamma (max (t (i+1)) (r j))) (gamma (max (t (i+1)) (r (j+1))))
        (rootEndpointTransport (psi (chartT i)) (F (chartT i))
          (gamma (max (t i) (r j))) (gamma (max (t (i+1)) (r j))) z) =
      rootEndpointTransport (psi (chartT i)) (F (chartT i))
        (gamma (max (t i) (r (j+1)))) (gamma (max (t (i+1)) (r (j+1))))
        (rootEndpointTransport (psi (chartR j)) (F (chartR j))
          (gamma (max (t i) (r j))) (gamma (max (t i) (r (j+1)))) z)
    by_cases hnext : t (i+1) ≤ r (j+1)
    · have he := rootEndpointTransport_maxInterval_change gamma hgamma U psi F hcompat
        (chartT i) (chartR j) (t i) (t (i+1)) (r j) (r (j+1)) hti hrj hnext
        (hT i hi) (hR j hj)
      have h01 : max (t i) (r (j+1)) = r (j+1) := max_eq_right (hti.trans hnext)
      have h11 : max (t (i+1)) (r (j+1)) = r (j+1) := max_eq_right hnext
      rw [he,h01,h11,rootEndpointTransport_refl,rootEndpointTransport_comp]
    · have hnext' : r (j+1) ≤ t (i+1) := le_of_not_ge hnext
      have he0 := rootEndpointTransport_maxInterval_change gamma hgamma U psi F hcompat
        (chartR j) (chartT i) (r j) (r (j+1)) (t i) (t (i+1)) hrj hti hnext'
        (hR j hj) (hT i hi)
      have he : rootEndpointTransport (psi (chartR j)) (F (chartR j))
          (gamma (max (t i) (r j))) (gamma (max (t i) (r (j+1)))) =
        rootEndpointTransport (psi (chartT i)) (F (chartT i))
          (gamma (max (t i) (r j))) (gamma (max (t i) (r (j+1)))) := by
        simpa only [max_comm] using he0
      have h10 : max (t (i+1)) (r j) = t (i+1) := max_eq_left (hrj.trans hnext')
      have h11 : max (t (i+1)) (r (j+1)) = t (i+1) := max_eq_left hnext'
      rw [he,h10,h11,rootEndpointTransport_refl,rootEndpointTransport_comp]
  have hmax0 (a : I) : max a 0 = a := max_eq_left unitInterval.nonneg'
  have h0max (a : I) : max 0 a = a := max_eq_right unitInterval.nonneg'
  have hmax1 (a : I) : max a 1 = 1 := max_eq_right unitInterval.le_one'
  have h1max (a : I) : max 1 a = 1 := max_eq_left unitInterval.le_one'
  have hbottom (n : ℕ) (z : Fin 3 → ℝ) :
      rootGridRow H 0 n z = rootSubdivisionTransport gamma t chartT psi F n z := by
    induction n with
    | zero => rfl
    | succ n ih =>
      change H n 0 (rootGridRow H 0 n z) =
        rootEndpointTransport (psi (chartT n)) (F (chartT n))
          (gamma (t n)) (gamma (t (n+1)))
          (rootSubdivisionTransport gamma t chartT psi F n z)
      rw [ih]
      simp only [H,rootMaxGridHorizontal,hr0,hmax0]
  have hleft (m : ℕ) (z : Fin 3 → ℝ) :
      rootGridColumn V 0 m z = rootSubdivisionTransport gamma r chartR psi F m z := by
    induction m with
    | zero => rfl
    | succ m ih =>
      change V 0 m (rootGridColumn V 0 m z) =
        rootEndpointTransport (psi (chartR m)) (F (chartR m))
          (gamma (r m)) (gamma (r (m+1)))
          (rootSubdivisionTransport gamma r chartR psi F m z)
      rw [ih]
      simp only [V,rootMaxGridVertical,ht0,h0max]
  have hright (m : ℕ) (z : Fin 3 → ℝ) : rootGridColumn V N m z = z := by
    induction m with
    | zero => rfl
    | succ m ih =>
      change V N m (rootGridColumn V N m z) = z
      rw [ih]
      simp only [V,rootMaxGridVertical,htN,h1max,rootEndpointTransport_refl]
  have htop (n : ℕ) (z : Fin 3 → ℝ) : rootGridRow H M n z = z := by
    induction n with
    | zero => rfl
    | succ n ih =>
      change H n M (rootGridRow H M n z) = z
      rw [ih]
      simp only [H,rootMaxGridHorizontal,hrM,hmax1,rootEndpointTransport_refl]
  funext z
  have h := rootGrid_rectangle_finite H V N M hcell z
  rw [hright,htop,hbottom,hleft] at h
  exact h

#print axioms maxGrid_cell_subset_right
#print axioms maxGrid_cell_subset_left
#print axioms rootEndpointTransport_maxInterval_change
#print axioms rootGrid_rectangle_finite
#print axioms rootSubdivisionTransport_eq_via_maxGrid
end KnotHolonomy.ContractRevision20261031.FixedRootSubdivisionMaxGrid
end
