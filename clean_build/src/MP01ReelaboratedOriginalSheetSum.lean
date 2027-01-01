import MP01NamedAdjacentBasisExpansion
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
open Finset
open scoped BigOperators
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.MP01Port.SheetSum
abbrev CapVector := Fin 2 → ℂ

def sheetAt {n : ℕ} (a : Fin n → CapVector) (j : ℕ) : CapVector :=
  if h : j<n then a ⟨j,h⟩ else 0

@[simp] theorem sheetAt_index {n : ℕ} (a : Fin n → CapVector) (j : Fin n) :
    sheetAt a j.val=a j := by simp [sheetAt,j.isLt]

theorem sheetAt_of_lt {n j : ℕ} (a : Fin n → CapVector) (h : j<n) :
    sheetAt a j=a ⟨j,h⟩ := by simp [sheetAt,h]

theorem sheetAt_of_ge {n j : ℕ} (a : Fin n → CapVector) (h : n≤j) :
    sheetAt a j=0 := by simp [sheetAt,not_lt.mpr h]

def sheetTotal {n : ℕ} (a : Fin n → CapVector) : CapVector := ∑ j,a j

theorem sheetTotal_eq_range {n : ℕ} (a : Fin n → CapVector) :
    sheetTotal a=∑ j ∈ range n,sheetAt a j := by
  simpa only [sheetTotal,sheetAt_index] using Fin.sum_univ_eq_sum_range (sheetAt a) n

def adjacentBoundary {n : ℕ} (u : Fin n → CapVector) : Fin n → CapVector :=
  fun j => sheetAt u j.val-sheetAt u (j.val+1)

theorem sheetAt_adjacent_of_lt {n j : ℕ} (u : Fin n → CapVector) (h : j<n) :
    sheetAt (adjacentBoundary u) j=sheetAt u j-sheetAt u (j+1) := by
  rw [sheetAt_of_lt _ h]
  rfl

theorem sum_range_adjacent {n k : ℕ} (u : Fin n → CapVector) (hk : k≤n) :
    (∑ j ∈ range k,sheetAt (adjacentBoundary u) j)=sheetAt u 0-sheetAt u k := by
  calc
    _ = ∑ j ∈ range k,(sheetAt u j-sheetAt u (j+1)) := by
      apply Finset.sum_congr rfl
      intro j hj
      exact sheetAt_adjacent_of_lt u ((mem_range.mp hj).trans_le hk)
    _ = sheetAt u 0-sheetAt u k := by
      simpa only [neg_sub_neg] using Finset.sum_range_sub (fun j => -sheetAt u j) k

theorem adjacentBoundary_total {n : ℕ} (u : Fin n → CapVector) :
    sheetTotal (adjacentBoundary u)=sheetAt u 0 := by
  rw [sheetTotal_eq_range,sum_range_adjacent u le_rfl,sheetAt_of_ge u le_rfl,sub_zero]

def sheetPrefix {n : ℕ} (a : Fin n → CapVector) (j : ℕ) : CapVector :=
  -(∑ k ∈ range j,sheetAt a k)

@[simp] theorem sheetPrefix_zero {n : ℕ} (a : Fin n → CapVector) : sheetPrefix a 0=0 := by
  simp [sheetPrefix]

theorem sheetPrefix_succ {n : ℕ} (a : Fin n → CapVector) (j : ℕ) :
    sheetPrefix a (j+1)=sheetPrefix a j-sheetAt a j := by
  simp only [sheetPrefix,sum_range_succ]
  abel

theorem sheetPrefix_terminal {n : ℕ} (a : Fin n → CapVector) (h : sheetTotal a=0) :
    sheetPrefix a n=0 := by
  rw [sheetPrefix,←sheetTotal_eq_range,h,neg_zero]

def prefixCoordinates {n : ℕ} (a : Fin n → CapVector) : Fin n → CapVector :=
  fun j => sheetPrefix a j.val

theorem prefixCoordinates_at {n j : ℕ} (a : Fin n → CapVector)
    (h : sheetTotal a=0) (hj : j≤n) : sheetAt (prefixCoordinates a) j=sheetPrefix a j := by
  by_cases hjn : j<n
  · rw [sheetAt_of_lt _ hjn]
    rfl
  · have he : j=n := by omega
    subst j
    rw [sheetAt_of_ge _ le_rfl,sheetPrefix_terminal a h]

theorem adjacentBoundary_prefix {n : ℕ} (a : Fin n → CapVector) (h : sheetTotal a=0) :
    adjacentBoundary (prefixCoordinates a)=a := by
  funext j
  change sheetAt (prefixCoordinates a) j.val-sheetAt (prefixCoordinates a) (j.val+1)=a j
  rw [prefixCoordinates_at a h j.isLt.le,prefixCoordinates_at a h (by omega),sheetPrefix_succ]
  rw [sub_sub_cancel,sheetAt_index]

theorem sheetPrefix_adjacent {n j : ℕ} (u : Fin n → CapVector) (hj : j≤n) :
    sheetPrefix (adjacentBoundary u) j=sheetAt u j-sheetAt u 0 := by
  rw [sheetPrefix,sum_range_adjacent u hj]
  abel

theorem prefixCoordinates_adjacent {n : ℕ} (hn : 0<n) (u : Fin n → CapVector)
    (hu : u ⟨0,hn⟩=0) : prefixCoordinates (adjacentBoundary u)=u := by
  funext j
  change sheetPrefix (adjacentBoundary u) j.val=u j
  rw [sheetPrefix_adjacent u j.isLt.le,sheetAt_index,sheetAt_of_lt u hn,hu,sub_zero]

def relativeCoordinates (n : ℕ) (hn : 0<n) : Submodule ℂ (Fin n → CapVector) where
  carrier := {u | u ⟨0,hn⟩=0}
  zero_mem' := rfl
  add_mem' := by intro a b ha hb;change a ⟨0,hn⟩+b ⟨0,hn⟩=0;rw [ha,hb,add_zero]
  smul_mem' := by intro c a ha;change c • a ⟨0,hn⟩=0;rw [ha,smul_zero]

def sheetSumKernel (n : ℕ) : Submodule ℂ (Fin n → CapVector) where
  carrier := {a | sheetTotal a=0}
  zero_mem' := by simp [sheetTotal]
  add_mem' := by
    intro a b ha hb
    change (∑ j, (a j+b j))=0
    change (∑ j,a j)=0 at ha
    change (∑ j,b j)=0 at hb
    rw [sum_add_distrib,ha,hb,add_zero]
  smul_mem' := by
    intro c a ha
    change (∑ j,c • a j)=0
    change (∑ j,a j)=0 at ha
    rw [←Finset.smul_sum,ha,smul_zero]

theorem sheetAt_add {n : ℕ} (a b : Fin n → CapVector) (j : ℕ) :
    sheetAt (a+b) j=sheetAt a j+sheetAt b j := by
  by_cases hj : j<n <;> simp [sheetAt,hj]

theorem sheetAt_smul {n : ℕ} (c : ℂ) (a : Fin n → CapVector) (j : ℕ) :
    sheetAt (c • a) j=c • sheetAt a j := by
  by_cases hj : j<n <;> simp [sheetAt,hj]

def adjacentBoundaryMap (n : ℕ) (hn : 0<n) :
    relativeCoordinates n hn →ₗ[ℂ] sheetSumKernel n where
  toFun u := ⟨adjacentBoundary u.val,by
    change sheetTotal (adjacentBoundary u.val)=0
    rw [adjacentBoundary_total,sheetAt_of_lt u.val hn]
    exact u.property⟩
  map_add' a b := by
    apply Subtype.ext
    funext j
    change sheetAt (a.val+b.val) j.val-sheetAt (a.val+b.val) (j.val+1)=_
    rw [sheetAt_add,sheetAt_add]
    change _=(sheetAt a.val j.val-sheetAt a.val (j.val+1))+
      (sheetAt b.val j.val-sheetAt b.val (j.val+1))
    abel
  map_smul' c a := by
    apply Subtype.ext
    funext j
    change sheetAt (c • a.val) j.val-sheetAt (c • a.val) (j.val+1)=_
    rw [sheetAt_smul,sheetAt_smul]
    exact (smul_sub c _ _).symm

theorem adjacentBoundaryMap_bijective (n : ℕ) (hn : 0<n) :
    Function.Bijective (adjacentBoundaryMap n hn) := by
  constructor
  · intro a b h
    apply Subtype.ext
    have he : adjacentBoundary a.val=adjacentBoundary b.val := congrArg Subtype.val h
    have hh := congrArg prefixCoordinates he
    rw [prefixCoordinates_adjacent hn a.val a.property,prefixCoordinates_adjacent hn b.val b.property] at hh
    exact hh
  · intro a
    refine ⟨⟨prefixCoordinates a.val,?_⟩,?_⟩
    · change sheetPrefix a.val 0=0
      exact sheetPrefix_zero a.val
    · apply Subtype.ext
      exact adjacentBoundary_prefix a.val a.property

def adjacentSheetEquiv (n : ℕ) (hn : 0<n) :
    relativeCoordinates n hn ≃ₗ[ℂ] sheetSumKernel n :=
  LinearEquiv.ofBijective (adjacentBoundaryMap n hn) (adjacentBoundaryMap_bijective n hn)

theorem adjacentSheetEquiv_value (n : ℕ) (hn : 0<n) (u : relativeCoordinates n hn) :
    (adjacentSheetEquiv n hn u).val=adjacentBoundary u.val := rfl

theorem adjacentSheetEquiv_inverse_value (n : ℕ) (hn : 0<n) (a : sheetSumKernel n) :
    ((adjacentSheetEquiv n hn).symm a).val=prefixCoordinates a.val := by
  have h : (adjacentSheetEquiv n hn ⟨prefixCoordinates a.val,sheetPrefix_zero a.val⟩)=a :=
    Subtype.ext (adjacentBoundary_prefix a.val a.property)
  exact congrArg Subtype.val ((LinearEquiv.symm_apply_eq (adjacentSheetEquiv n hn)).mpr h.symm)

#print axioms adjacentBoundary_prefix
#print axioms prefixCoordinates_adjacent
#print axioms adjacentBoundaryMap_bijective
#print axioms adjacentSheetEquiv
#print axioms adjacentSheetEquiv_inverse_value
end KnotHolonomy.ContractRevision20261117.SourceForward0306.MP01Port.SheetSum
