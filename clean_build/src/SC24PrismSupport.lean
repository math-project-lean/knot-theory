import SC24CellRealization

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option maxHeartbeats 3000000
set_option maxRecDepth 20000
open scoped BigOperators
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC24.Universal

def Good (m k : ℕ) : AddSubgroup Chain :=
  AddSubgroup.closure (simplex '' {c | Valid m k c})

theorem simplex_good (m k : ℕ) (c : Cell) (hc : Valid m k c) :
    simplex c ∈ Good m k := AddSubgroup.subset_closure ⟨c,hc,rfl⟩

theorem valid_cone (m k : ℕ) (c : Cell) (hc : Valid m k c) :
    Valid m (k+1) ((0,0)::c) := by
  refine ⟨by simp [hc.1], ?_, ?_⟩
  · intro v hv
    rcases List.mem_cons.mp hv with h | h
    · subst v
      exact ⟨Nat.zero_le _,Nat.zero_le _⟩
    · exact hc.2.1 v h
  · rw [List.pairwise_cons]
    exact ⟨fun _ _ => ⟨Nat.zero_le _,Nat.zero_le _⟩,hc.2.2⟩

theorem faceVertex_monotone (i : ℕ) : Monotone (faceVertex i) := by
  intro a b h
  constructor <;> simp only [faceVertex] <;> split_ifs <;>
    rcases h with ⟨h1,h2⟩ <;> omega

theorem valid_mapFace (m k : ℕ) (c : Cell) (hc : Valid m k c) (i : ℕ) :
    Valid (m+1) k (c.map (faceVertex i)) := by
  refine ⟨by simpa using hc.1, ?_, ?_⟩
  · intro v hv
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hv
    have h := hc.2.1 w hw
    constructor <;> simp only [faceVertex] <;> split_ifs <;>
      rcases h with ⟨h1,h2⟩ <;> omega
  · rw [List.pairwise_map]
    exact hc.2.2.imp (fun h => faceVertex_monotone i h)

theorem cone_good (m k : ℕ) (c : Chain) (hc : c ∈ Good m k) :
    cone (0,0) c ∈ Good m (k+1) := by
  have h : Good m k ≤ (Good m (k+1)).comap (cone (0,0)) := by
    apply (AddSubgroup.closure_le _).mpr
    rintro _ ⟨s,hs,rfl⟩
    change cone (0,0) (simplex s) ∈ Good m (k+1)
    rw [cone_simplex]
    exact simplex_good m (k+1) _ (valid_cone m k s hs)
  exact h hc

theorem mapFace_good (m k : ℕ) (c : Chain) (hc : c ∈ Good m k) (i : ℕ) :
    mapVertices (faceVertex i) c ∈ Good (m+1) k := by
  have h : Good m k ≤ (Good (m+1) k).comap (mapVertices (faceVertex i)) := by
    apply (AddSubgroup.closure_le _).mpr
    rintro _ ⟨s,hs,rfl⟩
    change mapVertices (faceVertex i) (simplex s) ∈ Good (m+1) k
    rw [mapVertices_simplex]
    exact simplex_good (m+1) k _ (valid_mapFace m k s hs i)
  exact h hc

theorem faceSum_good (m k : ℕ) (c : Chain) (hc : c ∈ Good m k) :
    faceSum (m+1) c ∈ Good (m+1) k := by
  apply AddSubgroup.sum_mem
  intro i _
  exact (Good (m+1) k).zsmul_mem (mapFace_good m k c hc i) _

theorem aw_good (m : ℕ)
    (h : ∀ s ∈ subsets m, Valid m m (shuffleCell m s)) :
    alexanderWhitneyDiagonal m ∈ Good m m := by
  apply AddSubgroup.list_sum_mem
  intro z hz
  obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hz
  exact (Good m m).zsmul_mem (simplex_good m m _ (h s hs)) _

theorem defect_good_one : defect 1 ∈ Good 1 1 := by
  apply (Good 1 1).sub_mem
  · exact simplex_good 1 1 _ (by decide)
  · exact aw_good 1 (by decide)

theorem defect_good_two : defect 2 ∈ Good 2 2 := by
  apply (Good 2 2).sub_mem
  · exact simplex_good 2 2 _ (by decide)
  · exact aw_good 2 (by decide)

theorem defect_good_three : defect 3 ∈ Good 3 3 := by
  apply (Good 3 3).sub_mem
  · exact simplex_good 3 3 _ (by decide)
  · exact aw_good 3 (by decide)

theorem defect_good_four : defect 4 ∈ Good 4 4 := by
  apply (Good 4 4).sub_mem
  · exact simplex_good 4 4 _ (by decide)
  · exact aw_good 4 (by decide)

theorem prism_good_succ (m : ℕ) (hd : defect (m+1) ∈ Good (m+1) (m+1))
    (hp : prism m ∈ Good m (m+1)) : prism (m+1) ∈ Good (m+1) (m+2) := by
  rw [prism_successor]
  exact cone_good (m+1) (m+1) _ ((Good (m+1) (m+1)).sub_mem hd (faceSum_good m (m+1) _ hp))

theorem prism_good_three : prism 3 ∈ Good 3 4 :=
  prism_good_succ 2 defect_good_three
    (prism_good_succ 1 defect_good_two
      (prism_good_succ 0 defect_good_one (by simp [prism])))

theorem prism_good_four : prism 4 ∈ Good 4 5 :=
  prism_good_succ 3 defect_good_four prism_good_three

/-- Evaluation against a closed original form vanishes on the prism
boundary once its value on each valid projected simplex is proved. -/
theorem good_closed_evaluation {A : Type*} [AddCommGroup A]
    (m k : ℕ) (I : Chain →+ A)
    (h : ∀ c, Valid m k c → I (boundaryCell c) = 0)
    (c : Chain) (hc : c ∈ Good m k) : I (boundary c) = 0 := by
  have hle : Good m k ≤ (I.comp boundary).ker := by
    apply (AddSubgroup.closure_le _).mpr
    rintro _ ⟨s,hs,rfl⟩
    change I (boundary (simplex s)) = 0
    rw [boundary_simplex]
    exact h s hs
  exact hle hc

theorem good_evaluation_congr {A : Type*} [AddCommGroup A]
    (m k : ℕ) (I J : Chain →+ A)
    (h : ∀ c, Valid m k c → I (simplex c) = J (simplex c))
    (c : Chain) (hc : c ∈ Good m k) : I c = J c := by
  have hle : Good m k ≤ (I-J).ker := by
    apply (AddSubgroup.closure_le _).mpr
    rintro _ ⟨s,hs,rfl⟩
    change I (simplex s) - J (simplex s) = 0
    rw [h s hs,sub_self]
  exact sub_eq_zero.mp (hle hc)

end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC24.Universal
