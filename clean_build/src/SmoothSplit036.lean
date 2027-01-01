import Mathlib.Geometry.Manifold.Algebra.Structures
import Mathlib.Geometry.Manifold.BumpFunction
import LocalPair

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false

namespace Knot036.Tail

open Knot036.Chart
open Set
open Filter
open Topology
open scoped ContDiff Manifold

local notation "eu" => 𝓘(ℝ, Plane)
local notation "realModel" => 𝓘(ℝ, ℝ)

/-- A property of smooth functions holds for the constant one function if it
holds locally on a cover of the compact set and vanishing on the compact set
is sufficient for the property. -/
theorem smooth_split {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
    [IsManifold eu ∞ M] [T2Space M] [SigmaCompactSpace M] {ι : Type*}
    (K : Set M) (hK : IsCompact K) (U : ι → Set M) (hu : ∀ i, IsOpen (U i))
    (hc : ∀ p ∈ K, ∃ i, p ∈ U i) (P : (M → ℝ) → Prop)
    (hz : ∀ f, ContMDiff eu realModel ∞ f → (∀ p ∈ K, f p = 0) → P f)
    (ha : ∀ f g, ContMDiff eu realModel ∞ f → ContMDiff eu realModel ∞ g →
      P f → P g → P (fun p ↦ f p + g p))
    (hl : ∀ i f, ContMDiff eu realModel ∞ f → tsupport f ⊆ U i → P f) :
    P (fun _ ↦ 1) := by
  classical
  have hCut (p : K) :
      ∃ (j : ι) (b : M → ℝ), ContMDiff eu realModel ∞ b ∧
        tsupport b ⊆ U j ∧ ∀ᶠ q in 𝓝 (p : M), b q = 1 := by
    obtain ⟨j, hj⟩ := hc p p.property
    have hjN : U j ∈ 𝓝 (p : M) := (hu j).mem_nhds hj
    obtain ⟨ψ, _, hψ⟩ :=
      (SmoothBumpFunction.nhds_basis_tsupport (I := eu) (c := (p : M))).mem_iff.mp hjN
    exact ⟨j, ψ, ψ.contMDiff, hψ, ψ.eventuallyEq_one⟩
  choose j b hbs hbu hbOne using hCut
  let V (p : K) : Set M := interior {q | b p q = 1}
  have hCover : K ⊆ ⋃ p, V p := by
    intro x hx
    exact mem_iUnion.mpr ⟨⟨x, hx⟩, mem_interior_iff_mem_nhds.mpr (hbOne ⟨x, hx⟩)⟩
  obtain ⟨F, hF⟩ := hK.elim_finite_subcover V (fun _ ↦ isOpen_interior) hCover
  have hOne : ContMDiff eu realModel ∞ (fun _ : M ↦ (1 : ℝ)) := contMDiff_const
  have hSplit (s : Finset K) : ∀ f : M → ℝ, ContMDiff eu realModel ∞ f →
      (∀ p ∈ K, f p = 0 ∨ ∃ q ∈ s, b q p = 1) → P f := by
    induction s using Finset.induction_on with
    | empty =>
        intro f hf h
        refine hz f hf (fun p hp ↦ ?_)
        rcases h p hp with hzero | ⟨q, hq, _⟩
        · exact hzero
        · exact (Finset.notMem_empty q hq).elim
    | @insert q s _ ih =>
        intro f hf h
        let g : M → ℝ := fun p ↦ b q p * f p
        let r : M → ℝ := fun p ↦ (1 - b q p) * f p
        have hg : ContMDiff eu realModel ∞ g := (hbs q).mul hf
        have hr : ContMDiff eu realModel ∞ r := (hOne.sub (hbs q)).mul hf
        have hPg : P g :=
          hl (j q) g hg (tsupport_mul_subset_left.trans (hbu q))
        have hRemain : ∀ p ∈ K, r p = 0 ∨ ∃ q' ∈ s, b q' p = 1 := by
          intro p hp
          rcases h p hp with hzero | ⟨q', hq', hqOne⟩
          · exact Or.inl (by simp [r, hzero])
          · rcases Finset.mem_insert.mp hq' with heq | hs
            · subst q'
              exact Or.inl (by simp [r, hqOne])
            · exact Or.inr ⟨q', hs, hqOne⟩
        have hsum : (fun p ↦ g p + r p) = f := by
          funext p
          change b q p * f p + (1 - b q p) * f p = f p
          ring
        simpa only [hsum] using ha g r hg hr hPg (ih r hr hRemain)
  refine hSplit F (fun _ ↦ 1) hOne (fun p hp ↦ Or.inr ?_)
  obtain ⟨q, hq⟩ := mem_iUnion.mp (hF hp)
  obtain ⟨hqF, hqV⟩ := mem_iUnion.mp hq
  exact ⟨q, hqF, (show p ∈ {y | b q y = 1} from interior_subset hqV)⟩

#print axioms smooth_split

end Knot036.Tail
