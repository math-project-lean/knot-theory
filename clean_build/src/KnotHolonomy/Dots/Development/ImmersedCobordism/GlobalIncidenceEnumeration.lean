import KnotHolonomy.Dots.Development.ImmersedCobordism.GlobalSheetExceptionalIncidence

/-! # Exhaustive finite enumeration of literal intersection pairs -/
noncomputable section
open Set Function
open scoped BigOperators
namespace KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.SharedGeometry

/-- This is the equality predicate for the actual maps, with both parameters retained. -/
def GlobalSurfaceExceptionalIncidence (d : ImmersedDisk K) (y : ActualDoublePoint d) :=
  {p : PuncturedSource d × BlowupSphere // globalProperTransform d p.1 = globalExceptionalMap d y p.2}

def globalIncidencePair (d : ImmersedDisk K) (y : ActualDoublePoint d) (b : Bool) :
    GlobalSurfaceExceptionalIncidence d y :=
  ⟨(globalIncidenceSource d y b, siteExceptionalPole b), globalProperTransform_incidence d y b⟩

theorem globalIncidencePair_bijective (d : ImmersedDisk K) (y : ActualDoublePoint d) :
    Bijective (globalIncidencePair d y) := by
  constructor
  · intro a b h
    exact siteExceptionalPole_injective (congrArg (fun p => p.val.2) h)
  · intro p
    obtain ⟨b, hq, ht⟩ := (globalProperTransform_eq_exceptional_iff d y p.val.1 p.val.2).mp p.property
    refine ⟨b, Subtype.ext ?_⟩
    exact Prod.ext hq.symm ht.symm

def globalIncidenceEquiv (d : ImmersedDisk K) (y : ActualDoublePoint d) :
    Bool ≃ GlobalSurfaceExceptionalIncidence d y :=
  Equiv.ofBijective (globalIncidencePair d y) (globalIncidencePair_bijective d y)

instance globalSurfaceExceptionalIncidenceFintype (d : ImmersedDisk K) (y : ActualDoublePoint d) :
    Fintype (GlobalSurfaceExceptionalIncidence d y) := Fintype.ofEquiv Bool (globalIncidenceEquiv d y)

theorem globalSurfaceExceptionalIncidence_card (d : ImmersedDisk K) (y : ActualDoublePoint d) :
    Fintype.card (GlobalSurfaceExceptionalIncidence d y) = 2 := by
  rw [← Fintype.card_congr (globalIncidenceEquiv d y)]
  decide

abbrev AllGlobalSurfaceExceptionalIncidences (d : ImmersedDisk K) :=
  (y : ActualDoublePoint d) × GlobalSurfaceExceptionalIncidence d y

theorem actualDoublePoint_card (d : ImmersedDisk K) :
    Fintype.card (ActualDoublePoint d) = totalDoublePointCount d := by
  rw [totalDoublePointCount_eq_sum_sites]
  simp only [DoublePointSite.local_total_ncard, Finset.sum_const, Finset.card_univ,
    smul_eq_mul, mul_one]

/-- Exactly two genuine intersection pairs per original image, across every original site. -/
theorem allGlobalSurfaceExceptionalIncidences_card (d : ImmersedDisk K) :
    Fintype.card (AllGlobalSurfaceExceptionalIncidences d) = 2 * totalDoublePointCount d := by
  rw [Fintype.card_sigma]
  simp only [globalSurfaceExceptionalIncidence_card, Finset.sum_const, Finset.card_univ,
    smul_eq_mul, actualDoublePoint_card]
  omega

theorem globalSurfaceExceptional_ranges_inter (d : ImmersedDisk K) (y : ActualDoublePoint d) :
    range (globalProperTransform d) ∩ range (globalExceptionalMap d y) =
      range (fun b : Bool => globalExceptionalMap d y (siteExceptionalPole b)) := by
  ext x
  constructor
  · rintro ⟨⟨q, hq⟩, ⟨t, ht⟩⟩
    obtain ⟨b, _, hb⟩ := (globalProperTransform_eq_exceptional_iff d y q t).mp (hq.trans ht.symm)
    exact ⟨b, (congrArg (globalExceptionalMap d y) hb).symm.trans ht⟩
  · rintro ⟨b, rfl⟩
    exact ⟨⟨globalIncidenceSource d y b, globalProperTransform_incidence d y b⟩,
      ⟨siteExceptionalPole b, rfl⟩⟩

end KnotHolonomy.Dots.Development.ImmersedCobordism
