import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000

namespace Knot036.Tail

open Set
open Function
open MeasureTheory
open Topology

theorem glue_image {X : Type*} [TopologicalSpace X] [T2Space X]
    [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsFiniteMeasureOnCompacts μ]
    (S : Set X) (hs : IsCompact S) (f : X → X) (hf : Continuous f) (hi : InjOn f S)
    (g : X → ℝ) (hg : Continuous g)
    (hl : ∀ p ∈ S, ∃ U : Set X, IsOpen U ∧ p ∈ U ∧
      ∀ T : Set X, MeasurableSet T → T ⊆ S ∩ U → MeasurableSet (f '' T) →
        (∫ x in T, g (f x) ∂μ) = ∫ x in f '' T, g x ∂μ) :
    (∫ x in S, g (f x) ∂μ) = ∫ x in f '' S, g x ∂μ := by
  classical
  letI : CompactSpace S := isCompact_iff_compactSpace.mp hs
  let fS : S → X := fun p => f p.val
  have hfS : Continuous fS := hf.comp continuous_subtype_val
  have hiS : Injective fS := by
    intro p q hEq
    exact Subtype.ext (hi p.property q.property hEq)
  have hEmbed : MeasurableEmbedding fS := (hfS.isClosedEmbedding hiS).measurableEmbedding
  have hImage (T : Set X) (hT : MeasurableSet T) (hTS : T ⊆ S) : MeasurableSet (f '' T) := by
    have hEq : fS '' ((Subtype.val : S → X) ⁻¹' T) = f '' T := by
      ext y
      constructor
      · rintro ⟨p, hp, rfl⟩
        exact ⟨p.val, hp, rfl⟩
      · rintro ⟨x, hx, rfl⟩
        exact ⟨⟨x, hTS hx⟩, hx, rfl⟩
    rw [← hEq]
    exact hEmbed.measurableSet_image.mpr (hT.preimage continuous_subtype_val.measurable)
  have hInt : IntegrableOn (fun x => g (f x)) S μ :=
    (hg.comp hf).continuousOn.integrableOn_compact hs
  have hImageInt : IntegrableOn g (f '' S) μ :=
    hg.continuousOn.integrableOn_compact (hs.image hf)
  choose U hU hMem hLocal using (fun p : S => hl p.val p.property)
  have hCover : S ⊆ ⋃ p, U p := fun x hx => mem_iUnion.mpr ⟨⟨x, hx⟩, hMem _⟩
  obtain ⟨J, hJ⟩ := hs.elim_finite_subcover U hU hCover
  let covered (I : Finset S) : Set X := S ∩ ⋃ i ∈ I, U i
  have hCoveredSub (I : Finset S) : covered I ⊆ S := inter_subset_left
  have hCovered (I : Finset S) : MeasurableSet (covered I) :=
    hs.isClosed.measurableSet.inter
      ((isOpen_iUnion (fun i => isOpen_iUnion (fun _ => hU i))).measurableSet)
  have hGlue (I : Finset S) :
      (∫ x in covered I, g (f x) ∂μ) = ∫ x in f '' covered I, g x ∂μ := by
    induction I using Finset.induction_on with
    | empty =>
      have hEmpty : covered ∅ = ∅ := by simp [covered]
      simp [hEmpty]
    | @insert p I _ ih =>
      let A := (S ∩ U p) \ covered I
      have hA : MeasurableSet A :=
        (hs.isClosed.measurableSet.inter (hU p).measurableSet).diff (hCovered I)
      have hAS : A ⊆ S := fun _ hx => hx.1.1
      have hDisj : Disjoint (covered I) A :=
        Set.disjoint_left.mpr (fun _ hx hA' => hA'.2 hx)
      have hDisjImage : Disjoint (f '' covered I) (f '' A) := by
        apply Set.disjoint_left.mpr
        rintro y ⟨x, hx, rfl⟩ ⟨z, hz, hEq⟩
        have he : z = x := hi (hAS hz) (hCoveredSub I hx) hEq
        exact (Set.disjoint_left.mp hDisj hx) (he ▸ hz)
      have hSplit : covered (insert p I) = covered I ∪ A := by
        change S ∩ (⋃ i ∈ insert p I, U i) = covered I ∪ ((S ∩ U p) \ covered I)
        rw [Finset.set_biUnion_insert]
        ext x
        simp only [covered, mem_inter_iff, mem_union, mem_diff]
        tauto
      rw [hSplit, Set.image_union]
      calc
        _ = (∫ x in covered I, g (f x) ∂μ) + ∫ x in A, g (f x) ∂μ :=
          setIntegral_union hDisj hA (hInt.mono_set (hCoveredSub I)) (hInt.mono_set hAS)
        _ = (∫ x in f '' covered I, g x ∂μ) + ∫ x in f '' A, g x ∂μ := by
          rw [ih, hLocal p A hA (fun _ hx => hx.1) (hImage A hA hAS)]
        _ = _ := (setIntegral_union hDisjImage (hImage A hA hAS)
          (hImageInt.mono_set (image_mono (hCoveredSub I)))
          (hImageInt.mono_set (image_mono hAS))).symm
  have hCoveredEq : covered J = S := inter_eq_left.mpr hJ
  simpa only [hCoveredEq] using hGlue J

#print axioms glue_image

end Knot036.Tail
end
