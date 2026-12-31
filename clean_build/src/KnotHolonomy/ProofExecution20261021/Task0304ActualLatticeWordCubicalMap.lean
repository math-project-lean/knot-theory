import KnotHolonomy.ProofExecution20261021.Task0304ActualCubicalBoxContraction
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fin.VecNotation
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Abel

/-! M726 actual Type0 lattice-word to finite cubical chains. The ONE M723
boundary/contraction package supplies every actual operator and every anchor
contraction internally. No singular realization, 4-filler, or global H3 vanishing
is asserted. Draft only before Root model gate and actual registration. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
open scoped BigOperators

/-
M726 AUTHOR_UNELABORATED namespace-body fragment.
No imports or global instances are added here. Intended fixed APIs:
Mathlib.Data.Finset.Lattice.Fold and Mathlib.Data.Fin.SuccPred.
Every word and every deleted face below has a nonempty vertex index type.
-/
namespace M726WordBoxesSupport

private abbrev L : Type := Fin 3 → ℤ

private theorem latticeWordIndex_nonempty (n : ℕ) :
    (Finset.univ : Finset (Fin (n + 1))).Nonempty :=
  ⟨0, Finset.mem_univ 0⟩

private def latticeWordLower {n : ℕ} (v : Fin (n + 1) → L) : L :=
  fun j => (Finset.univ : Finset (Fin (n + 1))).inf'
    (latticeWordIndex_nonempty n) (fun i => v i j)

private def latticeWordUpper {n : ℕ} (v : Fin (n + 1) → L) : L :=
  fun j => (Finset.univ : Finset (Fin (n + 1))).sup'
    (latticeWordIndex_nonempty n) (fun i => v i j)

private def latticeWordDelete {n : ℕ} (v : Fin (n + 2) → L)
    (i : Fin (n + 2)) : Fin (n + 1) → L :=
  fun k => v (i.succAbove k)

private def latticeWordBox {n : ℕ} (v : Fin (n + 1) → L) : Set L :=
  Set.Icc (latticeWordLower v) (latticeWordUpper v)

private theorem latticeWordLower_le_vertex {n : ℕ} (v : Fin (n + 1) → L)
    (i : Fin (n + 1)) : latticeWordLower v ≤ v i := by
  intro j
  exact Finset.inf'_le (fun k : Fin (n + 1) => v k j) (Finset.mem_univ i)

private theorem latticeWordVertex_le_upper {n : ℕ} (v : Fin (n + 1) → L)
    (i : Fin (n + 1)) : v i ≤ latticeWordUpper v := by
  intro j
  exact Finset.le_sup' (fun k : Fin (n + 1) => v k j) (Finset.mem_univ i)

private theorem latticeWordLower_le_upper {n : ℕ} (v : Fin (n + 1) → L) :
    latticeWordLower v ≤ latticeWordUpper v := by
  exact (latticeWordLower_le_vertex v 0).trans (latticeWordVertex_le_upper v 0)

private theorem latticeWordVertex_mem_box {n : ℕ} (v : Fin (n + 1) → L)
    (i : Fin (n + 1)) : v i ∈ latticeWordBox v := by
  exact ⟨latticeWordLower_le_vertex v i, latticeWordVertex_le_upper v i⟩

private theorem latticeWordBox_nonempty {n : ℕ} (v : Fin (n + 1) → L) :
    (latticeWordBox v).Nonempty := by
  exact ⟨v 0, latticeWordVertex_mem_box v 0⟩

private theorem latticeWordLower_le_delete {n : ℕ} (v : Fin (n + 2) → L)
    (i : Fin (n + 2)) :
    latticeWordLower v ≤ latticeWordLower (latticeWordDelete v i) := by
  intro j
  change latticeWordLower v j ≤
    (Finset.univ : Finset (Fin (n + 1))).inf'
      (latticeWordIndex_nonempty n) (fun k => v (i.succAbove k) j)
  exact Finset.le_inf' (latticeWordIndex_nonempty n) _
    (fun k _ => latticeWordLower_le_vertex v (i.succAbove k) j)

private theorem latticeWordDelete_upper_le {n : ℕ} (v : Fin (n + 2) → L)
    (i : Fin (n + 2)) :
    latticeWordUpper (latticeWordDelete v i) ≤ latticeWordUpper v := by
  intro j
  change (Finset.univ : Finset (Fin (n + 1))).sup'
    (latticeWordIndex_nonempty n) (fun k => v (i.succAbove k) j) ≤
      latticeWordUpper v j
  exact Finset.sup'_le (latticeWordIndex_nonempty n) _
    (fun k _ => latticeWordVertex_le_upper v (i.succAbove k) j)

private theorem latticeBox_mono {a b c d : L} (hlo : a ≤ c) (hhi : d ≤ b) :
    Set.Icc c d ⊆ Set.Icc a b := by
  intro x hx
  exact ⟨hlo.trans hx.1, hx.2.trans hhi⟩

private theorem latticeWordDelete_box_subset {n : ℕ} (v : Fin (n + 2) → L)
    (i : Fin (n + 2)) :
    latticeWordBox (latticeWordDelete v i) ⊆ latticeWordBox v := by
  exact latticeBox_mono (latticeWordLower_le_delete v i)
    (latticeWordDelete_upper_le v i)

private theorem latticeWordBox_subset_box {n : ℕ} (v : Fin (n + 1) → L)
    {a b : L} (hv : ∀ k : Fin (n + 1), v k ∈ Set.Icc a b) :
    latticeWordBox v ⊆ Set.Icc a b := by
  have hlo : a ≤ latticeWordLower v := by
    intro j
    exact Finset.le_inf' (latticeWordIndex_nonempty n)
      (fun k : Fin (n + 1) => v k j) (fun k _ => (hv k).1 j)
  have hhi : latticeWordUpper v ≤ b := by
    intro j
    exact Finset.sup'_le (latticeWordIndex_nonempty n)
      (fun k : Fin (n + 1) => v k j) (fun k _ => (hv k).2 j)
  exact latticeBox_mono hlo hhi

private theorem latticeWordLower_const (n : ℕ) (k : L) :
    latticeWordLower (fun _ : Fin (n + 1) => k) = k := by
  funext j
  exact Finset.inf'_const (latticeWordIndex_nonempty n) (k j)

private theorem latticeWordUpper_const (n : ℕ) (k : L) :
    latticeWordUpper (fun _ : Fin (n + 1) => k) = k := by
  funext j
  exact Finset.sup'_const (latticeWordIndex_nonempty n) (k j)

private theorem latticeWordBox_const (n : ℕ) (k : L) :
    latticeWordBox (fun _ : Fin (n + 1) => k) = {k} := by
  apply Set.ext
  intro x
  change (latticeWordLower (fun _ : Fin (n + 1) => k) ≤ x ∧
    x ≤ latticeWordUpper (fun _ : Fin (n + 1) => k)) ↔ x = k
  rw [latticeWordLower_const, latticeWordUpper_const]
  constructor
  · intro hx
    exact le_antisymm hx.2 hx.1
  · intro hx
    subst x
    exact ⟨le_rfl, le_rfl⟩

private theorem latticeWordBox_eq_singleton_of_constant {n : ℕ}
    (v : Fin (n + 1) → L) (k : L) (hv : ∀ i, v i = k) :
    latticeWordBox v = {k} := by
  have hv' : v = fun _ : Fin (n + 1) => k := funext hv
  rw [hv']
  exact latticeWordBox_const n k

end M726WordBoxesSupport

namespace M726SignedFacesSupport
/- M726 AUTHOR support: fixed signed double-face cancellation.
   Source-only candidate; not elaborated or executed.
   No imports or project model declarations are introduced here.
   Required existing capabilities: Fin.sum_univ_succ/zero, ![...] notation,
   fin_cases, norm_num, abel.  No condition on q is assumed. -/

open scoped BigOperators

private lemma m726_signed_double_faces_q0
    {L V : Type*} [AddCommGroup V] [Module ℚ V]
    (q : (Fin 1 → L) → V) (v : Fin 3 → L) :
    (∑ i : Fin 3, (-1 : ℚ) ^ i.val •
      (∑ j : Fin 2, (-1 : ℚ) ^ j.val •
        q (fun k : Fin 1 => v (i.succAbove (j.succAbove k))))) = 0 := by
  classical
  have hface (i : Fin 3) (j : Fin 2) :
      (fun k : Fin 1 => v (i.succAbove (j.succAbove k))) =
        ![v (i.succAbove (j.succAbove (0 : Fin 1)))] := by
    funext k
    fin_cases k <;> rfl
  simp_rw [hface]
  norm_num [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.succAbove] <;> abel

private lemma m726_signed_double_faces_q1
    {L V : Type*} [AddCommGroup V] [Module ℚ V]
    (q : (Fin 2 → L) → V) (v : Fin 4 → L) :
    (∑ i : Fin 4, (-1 : ℚ) ^ i.val •
      (∑ j : Fin 3, (-1 : ℚ) ^ j.val •
        q (fun k : Fin 2 => v (i.succAbove (j.succAbove k))))) = 0 := by
  classical
  have hface (i : Fin 4) (j : Fin 3) :
      (fun k : Fin 2 => v (i.succAbove (j.succAbove k))) =
        ![v (i.succAbove (j.succAbove (0 : Fin 2))),
          v (i.succAbove (j.succAbove (1 : Fin 2)))] := by
    funext k
    fin_cases k <;> rfl
  simp_rw [hface]
  norm_num [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.succAbove] <;> abel

private lemma m726_signed_double_faces_q2
    {L V : Type*} [AddCommGroup V] [Module ℚ V]
    (q : (Fin 3 → L) → V) (v : Fin 5 → L) :
    (∑ i : Fin 5, (-1 : ℚ) ^ i.val •
      (∑ j : Fin 4, (-1 : ℚ) ^ j.val •
        q (fun k : Fin 3 => v (i.succAbove (j.succAbove k))))) = 0 := by
  classical
  have hface (i : Fin 5) (j : Fin 4) :
      (fun k : Fin 3 => v (i.succAbove (j.succAbove k))) =
        ![v (i.succAbove (j.succAbove (0 : Fin 3))),
          v (i.succAbove (j.succAbove (1 : Fin 3))),
          v (i.succAbove (j.succAbove (2 : Fin 3)))] := by
    funext k
    fin_cases k <;> rfl
  simp_rw [hface]
  norm_num [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.succAbove] <;> abel

end M726SignedFacesSupport

namespace M726LatticeWordCubicalInternal
open M726WordBoxesSupport M726SignedFacesSupport

private abbrev L := Fin 3 → ℤ
private abbrev C0 := L →₀ ℚ
private abbrev F := (Fin 3 × L) →₀ ℚ
private abbrev Supported {I : Type*} (P : I → Prop) (c : I →₀ ℚ) : Prop :=
  ∀ k ∈ c.support, P k
private abbrev PointBox (a b : L) (k : L) : Prop :=
  ∀ j : Fin 3, a j ≤ k j ∧ k j ≤ b j
private abbrev EdgeBox (a b : L) (e : Fin 3 × L) : Prop :=
  ∀ j : Fin 3, a j ≤ e.2 j ∧
    e.2 j + (if j = e.1 then (1 : ℤ) else 0) ≤ b j
private abbrev FaceBox (a b : L) (f : Fin 3 × L) : Prop :=
  ∀ j : Fin 3, a j ≤ f.2 j ∧
    f.2 j + (if j ≠ f.1 then (1 : ℤ) else 0) ≤ b j
private abbrev CubeBox (a b : L) (k : L) : Prop :=
  ∀ j : Fin 3, a j ≤ k j ∧ k j + 1 ≤ b j

/-- This is internal data extracted from the closed M723 producer, not a public premise. -/
private structure AnchorData
    (d3 : C0 →ₗ[ℚ] F) (d2 : F →ₗ[ℚ] F) (d1 : F →ₗ[ℚ] C0) (a : L) where
  H0 : C0 →ₗ[ℚ] F
  H1 : F →ₗ[ℚ] F
  H2 : F →ₗ[ℚ] C0
  h0 : ∀ c : C0,
    d1 (H0 c) = c - (c.sum (fun _ q => q)) • Finsupp.single a (1 : ℚ)
  h01 : d2.comp H1 + H0.comp d1 = LinearMap.id (R := ℚ) (M := F)
  h12 : d3.comp H2 + H1.comp d2 = LinearMap.id (R := ℚ) (M := F)
  h23 : H2.comp d3 = LinearMap.id (R := ℚ) (M := C0)
  box_support : ∀ b : L, (∀ j : Fin 3, a j ≤ b j) →
    (∀ c : C0, Supported (PointBox a b) c → Supported (EdgeBox a b) (H0 c)) ∧
    (∀ e : F, Supported (EdgeBox a b) e → Supported (FaceBox a b) (H1 e)) ∧
    (∀ f : F, Supported (FaceBox a b) f → Supported (CubeBox a b) (H2 f))

private structure CubicalData where
  d3 : C0 →ₗ[ℚ] F
  d2 : F →ₗ[ℚ] F
  d1 : F →ₗ[ℚ] C0
  d3_injective : Function.Injective d3
  H : ∀ a : L, AnchorData d3 d2 d1 a

private def augmentation : C0 →ₗ[ℚ] ℚ :=
  Finsupp.linearCombination ℚ (fun _ : L => (1 : ℚ))

private lemma augmentation_apply (c : C0) :
    augmentation c = c.sum (fun _ q => q) := by
  simp only [augmentation, Finsupp.linearCombination_apply, smul_eq_mul, mul_one]

private def q0 (v : Fin 1 → L) : C0 := Finsupp.single (v 0) (1 : ℚ)
private def edgeBoundary (v : Fin 2 → L) : C0 :=
  Finsupp.single (v 1) (1 : ℚ) - Finsupp.single (v 0) (1 : ℚ)

private lemma edgeBoundary_augmentation (v : Fin 2 → L) :
    (edgeBoundary v).sum (fun _ q => q) = 0 := by
  rw [← augmentation_apply]
  simp only [edgeBoundary, map_sub, augmentation, Finsupp.linearCombination_single,
    one_smul, sub_self]

private lemma edgeBoundary_eq_alternating_q0 (v : Fin 2 → L) :
    edgeBoundary v = ∑ i : Fin 2, (-1 : ℚ) ^ i.val •
      q0 (fun j : Fin 1 => v (i.succAbove j)) := by
  norm_num [edgeBoundary, q0, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.succAbove] <;> abel

private def q1 (D : CubicalData) (v : Fin 2 → L) : F :=
  (D.H (latticeWordLower v)).H0 (edgeBoundary v)
private def triangleBoundary (D : CubicalData) (v : Fin 3 → L) : F :=
  ∑ i : Fin 3, (-1 : ℚ) ^ i.val • q1 D (latticeWordDelete v i)
private def q2 (D : CubicalData) (v : Fin 3 → L) : F :=
  (D.H (latticeWordLower v)).H1 (triangleBoundary D v)
private def tetraBoundary (D : CubicalData) (v : Fin 4 → L) : F :=
  ∑ i : Fin 4, (-1 : ℚ) ^ i.val • q2 D (latticeWordDelete v i)
private def q3 (D : CubicalData) (v : Fin 4 → L) : C0 :=
  (D.H (latticeWordLower v)).H2 (tetraBoundary D v)

private theorem boundary_q1 (D : CubicalData) (v : Fin 2 → L) :
    D.d1 (q1 D v) = edgeBoundary v := by
  have h := (D.H (latticeWordLower v)).h0 (edgeBoundary v)
  rw [edgeBoundary_augmentation] at h
  simpa only [q1, zero_smul, sub_zero] using h

private theorem triangleBoundary_cycle (D : CubicalData) (v : Fin 3 → L) :
    D.d1 (triangleBoundary D v) = 0 := by
  simp only [triangleBoundary, map_sum, map_smul, boundary_q1,
    edgeBoundary_eq_alternating_q0, latticeWordDelete]
  exact m726_signed_double_faces_q0 q0 v

private theorem boundary_q2 (D : CubicalData) (v : Fin 3 → L) :
    D.d2 (q2 D v) = triangleBoundary D v := by
  have h := LinearMap.congr_fun (D.H (latticeWordLower v)).h01 (triangleBoundary D v)
  simpa only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.id_apply,
    triangleBoundary_cycle, map_zero, add_zero, q2] using h

private theorem tetraBoundary_cycle (D : CubicalData) (v : Fin 4 → L) :
    D.d2 (tetraBoundary D v) = 0 := by
  simp only [tetraBoundary, map_sum, map_smul, boundary_q2, triangleBoundary,
    latticeWordDelete]
  exact m726_signed_double_faces_q1 (q1 D) v

private theorem boundary_q3 (D : CubicalData) (v : Fin 4 → L) :
    D.d3 (q3 D v) = tetraBoundary D v := by
  have h := LinearMap.congr_fun (D.H (latticeWordLower v)).h12 (tetraBoundary D v)
  simpa only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.id_apply,
    tetraBoundary_cycle, map_zero, add_zero, q3] using h

/-- The top relation uses the SAME actual d3 injectivity, not a four-dimensional filler. -/
private theorem fiveWord_relation (D : CubicalData) (v : Fin 5 → L) :
    ∑ i : Fin 5, (-1 : ℚ) ^ i.val • q3 D (latticeWordDelete v i) = 0 := by
  apply D.d3_injective
  rw [map_zero]
  simp only [map_sum, map_smul, boundary_q3, tetraBoundary, latticeWordDelete]
  exact m726_signed_double_faces_q2 (q2 D) v

private lemma supported_smul {I : Type*} (P : I → Prop) (r : ℚ)
    (c : I →₀ ℚ) (hc : Supported P c) : Supported P (r • c) := by
  intro k hk
  apply hc k
  apply Finsupp.mem_support_iff.mpr
  intro hz
  exact (Finsupp.mem_support_iff.mp hk) (by simp [hz])

private lemma supported_add {I : Type*} (P : I → Prop) (c d : I →₀ ℚ)
    (hc : Supported P c) (hd : Supported P d) : Supported P (c + d) := by
  intro k hk
  by_cases hck : c k = 0
  · apply hd k
    apply Finsupp.mem_support_iff.mpr
    intro hdk
    exact (Finsupp.mem_support_iff.mp hk) (by simp [hck, hdk])
  · exact hc k (Finsupp.mem_support_iff.mpr hck)

private lemma supported_sub {I : Type*} (P : I → Prop) (c d : I →₀ ℚ)
    (hc : Supported P c) (hd : Supported P d) : Supported P (c - d) := by
  simpa only [neg_one_smul, sub_eq_add_neg] using
    supported_add P c ((-1 : ℚ) • d) hc (supported_smul P (-1) d hd)

private lemma supported_sum {I J : Type*} [Fintype I]
    (P : J → Prop) (f : I → (J →₀ ℚ)) (hf : ∀ i, Supported P (f i)) :
    Supported P (∑ i : I, f i) := by
  classical
  intro k hk
  by_contra hp
  have hz (i : I) : f i k = 0 := by
    by_contra hne
    exact hp (hf i k (Finsupp.mem_support_iff.mpr hne))
  apply (Finsupp.mem_support_iff.mp hk)
  rw [Finsupp.finsetSum_apply]
  exact Finset.sum_eq_zero (fun i _ => hz i)

private lemma supported_single (P : L → Prop) (k : L) (q : ℚ) (hk : P k) :
    Supported P (Finsupp.single k q) := by
  classical
  intro l hl
  have hleq : l = k := by
    by_contra h
    exact (Finsupp.mem_support_iff.mp hl)
      (by simp [Finsupp.single_apply, h, Ne.symm h])
  subst l
  exact hk

private lemma edgeBoundary_supported (v : Fin 2 → L) :
    Supported (PointBox (latticeWordLower v) (latticeWordUpper v)) (edgeBoundary v) := by
  apply supported_sub
  · exact supported_single _ (v 1) 1
      (fun j => ⟨latticeWordLower_le_vertex v 1 j, latticeWordVertex_le_upper v 1 j⟩)
  · exact supported_single _ (v 0) 1
      (fun j => ⟨latticeWordLower_le_vertex v 0 j, latticeWordVertex_le_upper v 0 j⟩)

private lemma edge_box_mono {a b c d : L} (hlo : a ≤ c) (hhi : d ≤ b)
    (e : Fin 3 × L) (he : EdgeBox c d e) : EdgeBox a b e := by
  intro j
  exact ⟨(hlo j).trans (he j).1, (he j).2.trans (hhi j)⟩

private lemma face_box_mono {a b c d : L} (hlo : a ≤ c) (hhi : d ≤ b)
    (f : Fin 3 × L) (hf : FaceBox c d f) : FaceBox a b f := by
  intro j
  exact ⟨(hlo j).trans (hf j).1, (hf j).2.trans (hhi j)⟩

private theorem q1_supported (D : CubicalData) (v : Fin 2 → L) :
    Supported (EdgeBox (latticeWordLower v) (latticeWordUpper v)) (q1 D v) := by
  exact ((D.H (latticeWordLower v)).box_support (latticeWordUpper v)
    (latticeWordLower_le_upper v)).1 (edgeBoundary v) (edgeBoundary_supported v)

private theorem triangleBoundary_supported (D : CubicalData) (v : Fin 3 → L) :
    Supported (EdgeBox (latticeWordLower v) (latticeWordUpper v)) (triangleBoundary D v) := by
  apply supported_sum
  intro i
  apply supported_smul
  intro e he
  exact edge_box_mono (latticeWordLower_le_delete v i) (latticeWordDelete_upper_le v i)
    e (q1_supported D (latticeWordDelete v i) e he)

private theorem q2_supported (D : CubicalData) (v : Fin 3 → L) :
    Supported (FaceBox (latticeWordLower v) (latticeWordUpper v)) (q2 D v) := by
  exact ((D.H (latticeWordLower v)).box_support (latticeWordUpper v)
    (latticeWordLower_le_upper v)).2.1 (triangleBoundary D v) (triangleBoundary_supported D v)

private theorem tetraBoundary_supported (D : CubicalData) (v : Fin 4 → L) :
    Supported (FaceBox (latticeWordLower v) (latticeWordUpper v)) (tetraBoundary D v) := by
  apply supported_sum
  intro i
  apply supported_smul
  intro f hf
  exact face_box_mono (latticeWordLower_le_delete v i) (latticeWordDelete_upper_le v i)
    f (q2_supported D (latticeWordDelete v i) f hf)

private theorem q3_supported (D : CubicalData) (v : Fin 4 → L) :
    Supported (CubeBox (latticeWordLower v) (latticeWordUpper v)) (q3 D v) := by
  exact ((D.H (latticeWordLower v)).box_support (latticeWordUpper v)
    (latticeWordLower_le_upper v)).2.2 (tetraBoundary D v) (tetraBoundary_supported D v)

end M726LatticeWordCubicalInternal

namespace KnotHolonomy.ProofExecution20261021.Task0304ActualLatticeWordCubicalMap
open M726LatticeWordCubicalInternal in
/-- SAME finite cubical complex and all anchor contractions, with recursive
word fillings and coordinatewise min/max support, for every ordered word. -/
theorem actual_lattice_word_cubical_map :
let L := Fin 3 → ℤ
∃ d3 : (L →₀ ℚ) →ₗ[ℚ] ((Fin 3 × L) →₀ ℚ),
  (∀ (c : L →₀ ℚ) (i : Fin 3) (k : L),
    d3 c (i, k) = (-1 : ℚ) ^ i.val *
      (c (k - Pi.single i 1) - c k)) ∧
  Function.Injective d3 ∧
  ∃ d2 : ((Fin 3 × L) →₀ ℚ) →ₗ[ℚ] ((Fin 3 × L) →₀ ℚ),
    (∀ (f : (Fin 3 × L) →₀ ℚ) (k : L),
      d2 f (0, k) = -(f (1, k - Pi.single (2 : Fin 3) 1) - f (1, k))
        - (f (2, k - Pi.single (1 : Fin 3) 1) - f (2, k))) ∧
    (∀ (f : (Fin 3 × L) →₀ ℚ) (k : L),
      d2 f (1, k) = -(f (0, k - Pi.single (2 : Fin 3) 1) - f (0, k))
        + (f (2, k - Pi.single (0 : Fin 3) 1) - f (2, k))) ∧
    (∀ (f : (Fin 3 × L) →₀ ℚ) (k : L),
      d2 f (2, k) = (f (0, k - Pi.single (1 : Fin 3) 1) - f (0, k))
        + (f (1, k - Pi.single (0 : Fin 3) 1) - f (1, k))) ∧
    ∃ d1 : ((Fin 3 × L) →₀ ℚ) →ₗ[ℚ] (L →₀ ℚ),
      (∀ (e : (Fin 3 × L) →₀ ℚ) (k : L),
        d1 e k = ∑ i : Fin 3, (e (i, k - Pi.single i 1) - e (i, k))) ∧
      d2.comp d3 = 0 ∧ d1.comp d2 = 0 ∧
      (∀ a : L,
      ∃ (H0 : (L →₀ ℚ) →ₗ[ℚ] ((Fin 3 × L) →₀ ℚ))
        (H1 : ((Fin 3 × L) →₀ ℚ) →ₗ[ℚ] ((Fin 3 × L) →₀ ℚ))
        (H2 : ((Fin 3 × L) →₀ ℚ) →ₗ[ℚ] (L →₀ ℚ)),
        (∀ c : L →₀ ℚ,
          d1 (H0 c) = c - (c.sum (fun _ q => q)) • Finsupp.single a (1 : ℚ)) ∧
        d2.comp H1 + H0.comp d1 = LinearMap.id ∧
        d3.comp H2 + H1.comp d2 = LinearMap.id ∧
        H2.comp d3 = LinearMap.id ∧
        ∀ b : L, (∀ j : Fin 3, a j ≤ b j) →
          (∀ c : L →₀ ℚ,
            (∀ k ∈ c.support, ∀ j : Fin 3, a j ≤ k j ∧ k j ≤ b j) →
            ∀ e ∈ (H0 c).support, ∀ j : Fin 3,
              a j ≤ e.2 j ∧ e.2 j + (if j = e.1 then (1 : ℤ) else 0) ≤ b j) ∧
          (∀ e : (Fin 3 × L) →₀ ℚ,
            (∀ k ∈ e.support, ∀ j : Fin 3,
              a j ≤ k.2 j ∧ k.2 j + (if j = k.1 then (1 : ℤ) else 0) ≤ b j) →
            ∀ f ∈ (H1 e).support, ∀ j : Fin 3,
              a j ≤ f.2 j ∧ f.2 j + (if j ≠ f.1 then (1 : ℤ) else 0) ≤ b j) ∧
          (∀ f : (Fin 3 × L) →₀ ℚ,
            (∀ k ∈ f.support, ∀ j : Fin 3,
              a j ≤ k.2 j ∧ k.2 j + (if j ≠ k.1 then (1 : ℤ) else 0) ≤ b j) →
            ∀ k ∈ (H2 f).support, ∀ j : Fin 3,
              a j ≤ k j ∧ k j + 1 ≤ b j)) ∧
      let lower : (n : ℕ) → (Fin (n + 1) → L) → L := fun n v j =>
        (Finset.univ : Finset (Fin (n + 1))).inf'
          ⟨0, Finset.mem_univ 0⟩ (fun i => v i j)
      let upper : (n : ℕ) → (Fin (n + 1) → L) → L := fun n v j =>
        (Finset.univ : Finset (Fin (n + 1))).sup'
          ⟨0, Finset.mem_univ 0⟩ (fun i => v i j)
      ∃ (q1 : (Fin 2 → L) → ((Fin 3 × L) →₀ ℚ))
        (q2 : (Fin 3 → L) → ((Fin 3 × L) →₀ ℚ))
        (q3 : (Fin 4 → L) → (L →₀ ℚ)),
        (∀ v : Fin 2 → L,
          d1 (q1 v) = Finsupp.single (v 1) (1 : ℚ) -
            Finsupp.single (v 0) (1 : ℚ)) ∧
        (∀ v : Fin 3 → L,
          d2 (q2 v) = ∑ i : Fin 3, (-1 : ℚ) ^ i.val •
            q1 (fun j : Fin 2 => v (i.succAbove j))) ∧
        (∀ v : Fin 4 → L,
          d3 (q3 v) = ∑ i : Fin 4, (-1 : ℚ) ^ i.val •
            q2 (fun j : Fin 3 => v (i.succAbove j))) ∧
        (∀ v : Fin 5 → L,
          ∑ i : Fin 5, (-1 : ℚ) ^ i.val •
            q3 (fun j : Fin 4 => v (i.succAbove j)) = 0) ∧
        (∀ (v : Fin 2 → L) (e : Fin 3 × L), e ∈ (q1 v).support →
          ∀ j : Fin 3, lower 1 v j ≤ e.2 j ∧
            e.2 j + (if j = e.1 then (1 : ℤ) else 0) ≤ upper 1 v j) ∧
        (∀ (v : Fin 3 → L) (f : Fin 3 × L), f ∈ (q2 v).support →
          ∀ j : Fin 3, lower 2 v j ≤ f.2 j ∧
            f.2 j + (if j ≠ f.1 then (1 : ℤ) else 0) ≤ upper 2 v j) ∧
        (∀ (v : Fin 4 → L) (k : L), k ∈ (q3 v).support →
          ∀ j : Fin 3, lower 3 v j ≤ k j ∧ k j + 1 ≤ upper 3 v j) := by
  classical
  dsimp only
  have hParent :=
    KnotHolonomy.ProofExecution20261021.Task0304ActualCubicalBoxContraction.actual_cubical_box_contraction
  dsimp only at hParent
  obtain ⟨d3, h3, hinj, d2, h20, h21, h22, d1, h1, h23zero, h12zero, hFill⟩ := hParent
  let A : ∀ a : L, AnchorData d3 d2 d1 a := fun a =>
    let H0 := Classical.choose (hFill a)
    let hH0 := Classical.choose_spec (hFill a)
    let H1 := Classical.choose hH0
    let hH1 := Classical.choose_spec hH0
    let H2 := Classical.choose hH1
    let hs := Classical.choose_spec hH1
    AnchorData.mk H0 H1 H2 hs.1 hs.2.1 hs.2.2.1 hs.2.2.2.1 hs.2.2.2.2
  let D : CubicalData := CubicalData.mk d3 d2 d1 hinj A
  refine ⟨d3, h3, hinj, d2, h20, h21, h22, d1, h1, h23zero, h12zero, hFill, ?_⟩
  refine ⟨q1 D, q2 D, q3 D, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro v
    exact boundary_q1 D v
  · intro v
    exact boundary_q2 D v
  · intro v
    exact boundary_q3 D v
  · intro v
    exact fiveWord_relation D v
  · intro v e he j
    exact q1_supported D v e he j
  · intro v f hf j
    exact q2_supported D v f hf j
  · intro v k hk j
    exact q3_supported D v k hk j

end KnotHolonomy.ProofExecution20261021.Task0304ActualLatticeWordCubicalMap
