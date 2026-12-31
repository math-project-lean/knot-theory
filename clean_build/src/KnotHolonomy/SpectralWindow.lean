import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Instances.Int
import Mathlib.Topology.LocallyFinite
import Mathlib.Topology.Connected.Clopen
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Lean.Elab.Tactic.Omega

/-!
# A continuous narrow window selects one global integer

Let `e`, `eta`, and `B` be continuous real-valued functions on a nonempty
connected space. If `0 ≤ B x < |eta x|` and an integer translate of `e x`
lies in `[0, B x]` on a dense subset, the same unique integer works everywhere.
No function of selected labels, and no continuity of such labels, is assumed.

The local finiteness needed for the dense extension is proved here from the
explicit bound `|j| ≤ (|e x| + B x) / |eta x|` and continuity. The ambient
space need not be compact or locally compact. `ConnectedSpace` includes the
nonemptiness needed for uniqueness of the global integer.
-/

open Set Filter
open scoped Topology

namespace KnotHolonomy
/-- An interval shorter than one translation step contains at most one integer translate. -/
theorem window_label_unique
    {e eta B : ℝ} {j k : ℤ}
    (_hB : 0 ≤ B) (hstep : B < |eta|)
    (hj : 0 ≤ e + (j : ℝ) * eta ∧ e + (j : ℝ) * eta ≤ B)
    (hk : 0 ≤ e + (k : ℝ) * eta ∧ e + (k : ℝ) * eta ≤ B) :
    j = k := by
  by_contra hne
  have hgap_int : (1 : ℤ) ≤ |j - k| := by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · rw [abs_of_neg (sub_neg.mpr hlt)]
      omega
    · rw [abs_of_pos (sub_pos.mpr hgt)]
      omega
  have hgap : (1 : ℝ) ≤ |(j : ℝ) - (k : ℝ)| := by
    exact_mod_cast hgap_int
  have hwidth : |((j : ℝ) - (k : ℝ)) * eta| ≤ B := by
    apply abs_le.mpr
    constructor <;> nlinarith [hj.1, hj.2, hk.1, hk.2]
  rw [abs_mul] at hwidth
  have hproduct := mul_le_mul_of_nonneg_right hgap (abs_nonneg eta)
  nlinarith


variable {X : Type*} [TopologicalSpace X]

/-- Points at which the integer translate lies inside the moving window. -/
def windowSet (e eta B : X → ℝ) (j : ℤ) : Set X :=
  {x | 0 ≤ e x + (j : ℝ) * eta x ∧ e x + (j : ℝ) * eta x ≤ B x}

/-- Every admissible integer is bounded by a continuous expression in the data. -/
theorem window_label_bound {e eta B : ℝ} {j : ℤ}
    (heta : 0 < |eta|)
    (hj : 0 ≤ e + (j : ℝ) * eta ∧ e + (j : ℝ) * eta ≤ B) :
    |(j : ℝ)| ≤ (|e| + B) / |eta| := by
  apply (le_div_iff₀ heta).2
  rw [← abs_mul]
  have hvalue : |e + (j : ℝ) * eta| ≤ B := by
    simpa only [abs_of_nonneg hj.1] using hj.2
  calc
    |(j : ℝ) * eta| = |(e + (j : ℝ) * eta) - e| := by ring_nf
    _ ≤ |e + (j : ℝ) * eta| + |e| := abs_sub _ _
    _ ≤ |e| + B := by linarith

/-- Nonzero continuous lattice spacing makes the admissibility loci locally finite. -/
theorem windowSets_locallyFinite (e eta B : X → ℝ)
    (he : Continuous e) (heta : Continuous eta) (hB : Continuous B)
    (hpos : ∀ x, 0 < |eta x|) :
    LocallyFinite (windowSet e eta B) := by
  let q : X → ℝ := fun x => (|e x| + B x) / |eta x|
  have hq : Continuous q := (he.abs.add hB).div heta.abs (fun x => ne_of_gt (hpos x))
  intro x
  obtain ⟨N, hN⟩ := exists_nat_gt (q x)
  let U : Set X := {y | q y < (N : ℝ)}
  have hU : U ∈ 𝓝 x := hq.continuousAt.eventually_lt continuousAt_const hN
  refine ⟨U, hU, (Set.finite_Icc (-(N : ℤ)) (N : ℤ)).subset ?_⟩
  intro j hj
  obtain ⟨y, hyj, hyU⟩ := hj
  have habs : |(j : ℝ)| < (N : ℝ) :=
    lt_of_le_of_lt (window_label_bound (hpos y) hyj) hyU
  have hlow : -(N : ℝ) < (j : ℝ) := (abs_lt.mp habs).1
  have hupp : (j : ℝ) < (N : ℝ) := (abs_lt.mp habs).2
  constructor
  · exact_mod_cast le_of_lt hlow
  · exact_mod_cast le_of_lt hupp





/-- A locally finite disjoint closed family covering a dense subset of a connected
space has exactly one member equal to the entire space. -/
private theorem existsUnique_eq_univ_of_locallyFinite_closed_dense_cover
    {X ι : Type*} [TopologicalSpace X] [ConnectedSpace X]
    (A : ι → Set X) (hfinite : LocallyFinite A)
    (hclosed : ∀ j, IsClosed (A j))
    (hunique : ∀ (x : X) (j k : ι), x ∈ A j → x ∈ A k → j = k)
    {D : Set X} (hD : Dense D) (hsub : D ⊆ ⋃ j, A j) :
    ∃! j : ι, A j = Set.univ := by
  classical
  have hcover : (⋃ j, A j) = Set.univ := by
    rw [← (hfinite.isClosed_iUnion hclosed).closure_eq]
    exact (Dense.mono hsub hD).closure_eq
  have hclopen : ∀ j, IsClopen (A j) := by
    intro j
    refine ⟨hclosed j, ?_⟩
    rw [← isClosed_compl_iff]
    have hcompl : (A j)ᶜ = ⋃ k : {k : ι // k ≠ j}, A k := by
      ext x
      constructor
      · intro hx
        have hxcover : x ∈ ⋃ k, A k := by rw [hcover]; trivial
        obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hxcover
        refine Set.mem_iUnion.mpr ⟨⟨k, ?_⟩, hk⟩
        intro hkj
        exact hx (hkj ▸ hk)
      · intro hx
        obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hx
        intro hxj
        exact k.property (hunique x k j hk hxj)
    rw [hcompl]
    exact (hfinite.comp_injective Subtype.val_injective).isClosed_iUnion
      (fun k => hclosed k)
  obtain ⟨x⟩ := (inferInstance : Nonempty X)
  have hxcover : x ∈ ⋃ j, A j := by rw [hcover]; trivial
  obtain ⟨j, hxj⟩ := Set.mem_iUnion.mp hxcover
  refine ⟨j, (hclopen j).eq_univ ⟨x, hxj⟩, ?_⟩
  intro k hk
  exact hunique x k j (by rw [hk]; trivial) hxj


/-- Each fixed integer defines a closed admissibility locus. -/
theorem isClosed_windowSet (e eta B : X → ℝ)
    (he : Continuous e) (heta : Continuous eta) (hB : Continuous B) (j : ℤ) :
    IsClosed (windowSet e eta B j) := by
  have hvalue : Continuous (fun x => e x + (j : ℝ) * eta x) :=
    he.add (continuous_const.mul heta)
  exact (isClosed_le continuous_const hvalue).inter (isClosed_le hvalue hB)

/-- On any topological space, dense existence extends to every point when the
continuous lattice spacing is nonzero. This step needs no connectedness. -/
theorem window_exists_of_dense (e eta B : X → ℝ)
    (he : Continuous e) (heta : Continuous eta) (hB : Continuous B)
    (hpos : ∀ x, 0 < |eta x|) {D : Set X} (hD : Dense D)
    (hspectral : ∀ x ∈ D, ∃ j : ℤ,
      0 ≤ e x + (j : ℝ) * eta x ∧ e x + (j : ℝ) * eta x ≤ B x) :
    ∀ x, ∃ j : ℤ,
      0 ≤ e x + (j : ℝ) * eta x ∧ e x + (j : ℝ) * eta x ≤ B x := by
  have hclosed : IsClosed (⋃ j, windowSet e eta B j) :=
    (windowSets_locallyFinite e eta B he heta hB hpos).isClosed_iUnion
      (isClosed_windowSet e eta B he heta hB)
  have hsub : D ⊆ ⋃ j, windowSet e eta B j := by
    intro x hx
    obtain ⟨j, hj⟩ := hspectral x hx
    exact Set.mem_iUnion.mpr ⟨j, hj⟩
  have hcover : (⋃ j, windowSet e eta B j) = Set.univ := by
    rw [← hclosed.closure_eq]
    exact (Dense.mono hsub hD).closure_eq
  intro x
  have hx : x ∈ ⋃ j, windowSet e eta B j := by rw [hcover]; trivial
  exact Set.mem_iUnion.mp hx

/-- A nonempty connected domain has one and only one admissible integer label.
The dense-set hypothesis supplies existence only; no selected-label function or
continuity assumption is present. A fixed shift `e - ℓ` may be substituted for
`e`, so the statement also covers any fixed integer grading shift. -/
theorem existsUnique_global_window_label [ConnectedSpace X]
    (e eta B : X → ℝ)
    (he : Continuous e) (heta : Continuous eta) (hB : Continuous B)
    (hB_nonneg : ∀ x, 0 ≤ B x) (hgap : ∀ x, B x < |eta x|)
    {D : Set X} (hD : Dense D)
    (hspectral : ∀ x ∈ D, ∃ j : ℤ,
      0 ≤ e x + (j : ℝ) * eta x ∧ e x + (j : ℝ) * eta x ≤ B x) :
    ∃! j : ℤ, ∀ x,
      0 ≤ e x + (j : ℝ) * eta x ∧ e x + (j : ℝ) * eta x ≤ B x := by
  have hpos : ∀ x, 0 < |eta x| := fun x => lt_of_le_of_lt (hB_nonneg x) (hgap x)
  have hsub : D ⊆ ⋃ j, windowSet e eta B j := by
    intro x hx
    obtain ⟨j, hj⟩ := hspectral x hx
    exact Set.mem_iUnion.mpr ⟨j, hj⟩
  have hresult := existsUnique_eq_univ_of_locallyFinite_closed_dense_cover
    (windowSet e eta B)
    (windowSets_locallyFinite e eta B he heta hB hpos)
    (isClosed_windowSet e eta B he heta hB)
    (fun x j k hj hk => window_label_unique (hB_nonneg x) (hgap x) hj hk) hD hsub
  simpa only [Set.eq_univ_iff_forall, windowSet, Set.mem_ofPred_eq] using hresult

omit [TopologicalSpace X]

/-- Once a global integer is fixed, every admissible label at every point equals
it. In particular all labels chosen on the original dense subset coincide. -/
theorem admissible_label_eq_global {e eta B : X → ℝ} {j : ℤ}
    (hB_nonneg : ∀ x, 0 ≤ B x) (hgap : ∀ x, B x < |eta x|)
    (hglobal : ∀ x, 0 ≤ e x + (j : ℝ) * eta x ∧ e x + (j : ℝ) * eta x ≤ B x)
    (x : X) {k : ℤ}
    (hk : 0 ≤ e x + (k : ℝ) * eta x ∧ e x + (k : ℝ) * eta x ≤ B x) :
    k = j :=
  window_label_unique (hB_nonneg x) (hgap x) hk (hglobal x)

end KnotHolonomy

