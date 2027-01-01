import KnotHolonomy.ContractRevision20261114.ScalarPathValue075

/-!
Pure half-interval concatenation geometry is copied literally from the
original path source, with no weak-field or endpoint-rotation imports.
The new conclusion is ADDITION of real scalar sums in chronological order.
No exponentiation, legacy representation or parallel-holonomy identification.
SOURCE_ONLY/UNBUILT until actual parent kernel/axiom checks.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
open Set Function
open scoped Topology unitInterval BigOperators

namespace KnotHolonomy.ContractRevision20261114.ScalarPathConcatenation075
open ScalarPathSubdivision075 ScalarPathValue075

universe u v
variable {X : Type u} [TopologicalSpace X] {J : Type v}

def leftTime (s : I) : I := ⟨(s : ℝ)/2,by constructor <;> nlinarith [s.2.1,s.2.2]⟩
def rightTime (s : I) : I := ⟨(1+(s : ℝ))/2,by constructor <;> nlinarith [s.2.1,s.2.2]⟩

private theorem trans_leftTime {x y z : X} (p : Path x y) (q : Path y z) (s : I) :
    (p.trans q) (leftTime s) = p s := by
  calc
    (p.trans q) (leftTime s) = (p.trans q).extend ((s : ℝ)/2) :=
      (Path.extend_apply _ (leftTime s).property).symm
    _ = p.extend (2*((s : ℝ)/2)) :=
      Path.extend_trans_of_le_half p q (by nlinarith [s.2.2])
    _ = p s := by rw [show 2*((s : ℝ)/2) = (s : ℝ) by ring,Path.extend_apply]

private theorem trans_rightTime {x y z : X} (p : Path x y) (q : Path y z) (s : I) :
    (p.trans q) (rightTime s) = q s := by
  calc
    (p.trans q) (rightTime s) = (p.trans q).extend ((1+(s : ℝ))/2) :=
      (Path.extend_apply _ (rightTime s).property).symm
    _ = q.extend (2*((1+(s : ℝ))/2)-1) :=
      Path.extend_trans_of_half_le p q (by nlinarith [s.2.1])
    _ = q s := by rw [show 2*((1+(s : ℝ))/2)-1 = (s : ℝ) by ring,Path.extend_apply]

def concatTime (t r : ℕ → I) (N : ℕ) (k : ℕ) : I :=
  if k ≤ N then leftTime (t k) else rightTime (r (k-N))

def concatChart (a b : ℕ → J) (N : ℕ) (k : ℕ) : J :=
  if k < N then a k else b (k-N)

private theorem concatTime_left (t r : ℕ → I) (N k : ℕ) (hk : k ≤ N) :
    concatTime t r N k = leftTime (t k) := by simp only [concatTime,if_pos hk]

private theorem concatTime_right (t r : ℕ → I) (N : ℕ)
    (htN : t N = 1) (hr0 : r 0 = 0) (k : ℕ) :
    concatTime t r N (N+k) = rightTime (r k) := by
  by_cases hk : k = 0
  · subst k
    simp only [Nat.add_zero,concatTime,le_refl,if_true,htN,hr0]
    apply Subtype.ext
    norm_num [leftTime,rightTime]
  · have hn : ¬N+k ≤ N := by omega
    simp only [concatTime,if_neg hn,Nat.add_sub_cancel_left]

/-- Geometry of the concatenated subdivision; every cover inclusion is
inherited from the original two genuine paths. -/
theorem concatSubdivision_cover {x y z : X} (p : Path x y) (q : Path y z)
    (U : J → Set X)
    (t : ℕ → I) (ht0 : t 0 = 0) (ht : Monotone t) (N : ℕ) (htN : t N = 1)
    (a : ℕ → J) (ha : ∀ i < N, MapsTo p (Icc (t i) (t (i+1))) (U (a i)))
    (r : ℕ → I) (hr0 : r 0 = 0) (hr : Monotone r) (M : ℕ) (hrM : r M = 1)
    (b : ℕ → J) (hb : ∀ j < M, MapsTo q (Icc (r j) (r (j+1))) (U (b j))) :
    concatTime t r N 0 = 0 ∧ Monotone (concatTime t r N) ∧
      concatTime t r N (N+M) = 1 ∧
      ∀ k < N+M, MapsTo (p.trans q)
        (Icc (concatTime t r N k) (concatTime t r N (k+1)))
        (U (concatChart a b N k)) := by
  have hzero : concatTime t r N 0 = 0 := by
    rw [concatTime_left t r N 0 (Nat.zero_le N),ht0]
    apply Subtype.ext
    norm_num [leftTime]
  have hmono : Monotone (concatTime t r N) := by
    intro i j hij
    by_cases hi : i ≤ N
    · by_cases hj : j ≤ N
      · rw [concatTime_left t r N i hi,concatTime_left t r N j hj]
        change (t i : ℝ)/2 ≤ (t j : ℝ)/2
        exact div_le_div_of_nonneg_right (ht hij) (by norm_num)
      · rw [concatTime_left t r N i hi]
        simp only [concatTime,if_neg hj]
        change (t i : ℝ)/2 ≤ (1+(r (j-N) : ℝ))/2
        nlinarith [(t i).2.2,(r (j-N)).2.1]
    · have hj : ¬j ≤ N := by omega
      simp only [concatTime,if_neg hi,if_neg hj]
      change (1+(r (i-N) : ℝ))/2 ≤ (1+(r (j-N) : ℝ))/2
      have h := hr (Nat.sub_le_sub_right hij N)
      change (r (i-N) : ℝ) ≤ (r (j-N) : ℝ) at h
      linarith
  have hend : concatTime t r N (N+M) = 1 := by
    rw [concatTime_right t r N htN hr0 M,hrM]
    apply Subtype.ext
    norm_num [rightTime]
  refine ⟨hzero,hmono,hend,?_⟩
  intro k hk w hw
  by_cases hkn : k < N
  · have hkn' : k+1 ≤ N := by omega
    rw [concatTime_left t r N k (by omega),concatTime_left t r N (k+1) hkn'] at hw
    have hw0 : 0 ≤ (w : ℝ) := w.2.1
    have hw1 : 2*(w : ℝ) ≤ 1 := by
      have h := hw.2
      change (w : ℝ) ≤ (t (k+1) : ℝ)/2 at h
      nlinarith [(t (k+1)).2.2]
    let v : I := ⟨2*(w : ℝ),by constructor <;> nlinarith⟩
    have hv : v ∈ Icc (t k) (t (k+1)) := by
      constructor
      · have h := hw.1
        change (t k : ℝ)/2 ≤ (w : ℝ) at h
        change (t k : ℝ) ≤ 2*(w : ℝ)
        linarith
      · have h := hw.2
        change (w : ℝ) ≤ (t (k+1) : ℝ)/2 at h
        change 2*(w : ℝ) ≤ (t (k+1) : ℝ)
        linarith
    have hwv : w = leftTime v := by apply Subtype.ext; change (w : ℝ) = 2*(w : ℝ)/2; ring
    rw [hwv,trans_leftTime]
    simpa only [concatChart,if_pos hkn] using ha k hkn hv
  · let j := k-N
    have hkj : k = N+j := by dsimp [j]; omega
    have hj : j < M := by dsimp [j]; omega
    rw [hkj,show N+j+1 = N+(j+1) by omega,
      concatTime_right t r N htN hr0 j,concatTime_right t r N htN hr0 (j+1)] at hw
    have hw0 : 0 ≤ 2*(w : ℝ)-1 := by
      have h := hw.1
      change (1+(r j : ℝ))/2 ≤ (w : ℝ) at h
      nlinarith [(r j).2.1]
    have hw1 : 2*(w : ℝ)-1 ≤ 1 := by nlinarith [w.2.2]
    let v : I := ⟨2*(w : ℝ)-1,⟨hw0,hw1⟩⟩
    have hv : v ∈ Icc (r j) (r (j+1)) := by
      constructor
      · have h := hw.1
        change (1+(r j : ℝ))/2 ≤ (w : ℝ) at h
        change (r j : ℝ) ≤ 2*(w : ℝ)-1
        linarith
      · have h := hw.2
        change (w : ℝ) ≤ (1+(r (j+1) : ℝ))/2 at h
        change 2*(w : ℝ)-1 ≤ (r (j+1) : ℝ)
        linarith
    have hwv : w = rightTime v := by
      apply Subtype.ext
      change (w : ℝ) = (1+(2*(w : ℝ)-1))/2
      ring
    rw [hwv,trans_rightTime]
    simpa only [concatChart,if_neg hkn,j] using hb j hj hv

/-- Exact addition of the two finite real subdivision sums. -/
theorem concatSubdivision_sum {x y z : X} (p : Path x y) (q : Path y z)
    (t r : ℕ → I) (N M : ℕ) (htN : t N = 1) (hr0 : r 0 = 0)
    (a b : ℕ → J) (psi : J → X → ℝ) :
    scalarSubdivisionSum (p.trans q) (concatTime t r N) (concatChart a b N) psi (N+M) =
      scalarSubdivisionSum p t a psi N+scalarSubdivisionSum q r b psi M := by
  unfold scalarSubdivisionSum
  rw [Finset.sum_range_add]
  congr 1
  · apply Finset.sum_congr rfl
    intro i hi
    have hiN : i < N := Finset.mem_range.mp hi
    rw [concatTime_left t r N i (Nat.le_of_lt hiN),
      concatTime_left t r N (i+1) (Nat.succ_le_of_lt hiN),trans_leftTime,trans_leftTime]
    simp only [concatChart,if_pos hiN]
  · apply Finset.sum_congr rfl
    intro j hj
    rw [show N+j+1 = N+(j+1) by omega,
      concatTime_right t r N htN hr0 j,concatTime_right t r N htN hr0 (j+1),
      trans_rightTime,trans_rightTime]
    simp only [concatChart,if_neg (show ¬N+j < N by omega),Nat.add_sub_cancel_left]

/-- Genuine chronological concatenation adds the real path values.
The actual caller supplies cover/compatibility from S's local phases. -/
theorem scalarPathValue_trans
    (U : J → Set X) (hU : ∀ j, IsOpen (U j)) (hcover : ∀ x, ∃ j, x ∈ U j)
    (psi : J → X → ℝ)
    (hcompat : ∀ a b x y, JoinedIn (U a ∩ U b) x y →
      psi a y-psi a x = psi b y-psi b x)
    {x y z : X} (p : Path x y) (q : Path y z) :
    scalarPathValue U hU hcover psi hcompat (p.trans q) (p.trans q).continuous =
      scalarPathValue U hU hcover psi hcompat p p.continuous+
        scalarPathValue U hU hcover psi hcompat q q.continuous := by
  obtain ⟨t,ht0,ht,N,htN,a,ha⟩ :=
    exists_scalarPathCoverSubdivision p p.continuous U hU (fun s => hcover (p s))
  obtain ⟨r,hr0,hr,M,hrM,b,hb⟩ :=
    exists_scalarPathCoverSubdivision q q.continuous U hU (fun s => hcover (q s))
  obtain ⟨hc0,hc,hcend,hcoverc⟩ :=
    concatSubdivision_cover p q U t ht0 ht N htN a ha r hr0 hr M hrM b hb
  rw [scalarPathValue_eq_sum U hU hcover psi hcompat _ (p.trans q).continuous
    (concatTime t r N) hc0 hc (N+M) hcend (concatChart a b N) hcoverc,
    scalarPathValue_eq_sum U hU hcover psi hcompat p p.continuous t ht0 ht N htN a ha,
    scalarPathValue_eq_sum U hU hcover psi hcompat q q.continuous r hr0 hr M hrM b hb]
  exact concatSubdivision_sum p q t r N M htN hr0 a b psi

end KnotHolonomy.ContractRevision20261114.ScalarPathConcatenation075
end
