import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Measure.Restrict

/-!
Measure algebra and local finiteness for a literal three-piece open cover.
Seam equalities are hypotheses of this helper only. The physical SOURCE caller
must prove them for its existing measures and its same compact two-cap space.
No compactness or finite total mass of an open cap ball is assumed.
-/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open Set Filter Topology MeasureTheory
open scoped Topology ENNReal

namespace KnotHolonomy.ContractRevision20261111.SourceThreePieceOpenMeasureGlue001

universe u v
variable {X : Type u} [MeasurableSpace X]

def directThreePieceMeasure (nuP nuM nu0 : Measure X) (UP UM : Set X) : Measure X :=
  nuP + nuM + nu0.restrict (UP ∪ UM)ᶜ

theorem restrict_zero_of_supported_disjoint (nu : Measure X) (U V : Set X)
    (hV : MeasurableSet V) (hsupport : nu.restrict U = nu) (hdisj : Disjoint U V) :
    nu.restrict V = 0 := by
  calc
    nu.restrict V = (nu.restrict U).restrict V := congrArg (fun m : Measure X => m.restrict V) hsupport.symm
    _ = nu.restrict (V ∩ U) := Measure.restrict_restrict hV
    _ = 0 := by rw [Set.disjoint_iff_inter_eq_empty.mp hdisj.symm, Measure.restrict_empty]

theorem directThreePieceMeasure_restrict_left (nuP nuM nu0 : Measure X) (UP UM : Set X)
    (hP : MeasurableSet UP) (hsP : nuP.restrict UP = nuP)
    (hsM : nuM.restrict UM = nuM) (hd : Disjoint UP UM) :
    (directThreePieceMeasure nuP nuM nu0 UP UM).restrict UP = nuP := by
  have hm : nuM.restrict UP = 0 :=
    restrict_zero_of_supported_disjoint nuM UM UP hP hsM hd.symm
  have hempty : UP ∩ (UP ∪ UM)ᶜ = ∅ := by
    ext z
    constructor
    · rintro ⟨hz,hc⟩
      exact hc (Or.inl hz)
    · intro hz
      exact False.elim hz
  have hc : (nu0.restrict (UP ∪ UM)ᶜ).restrict UP = 0 := by
    rw [Measure.restrict_restrict hP, hempty, Measure.restrict_empty]
  simp only [directThreePieceMeasure, Measure.restrict_add, hsP, hm, hc, add_zero]

theorem directThreePieceMeasure_restrict_right (nuP nuM nu0 : Measure X) (UP UM : Set X)
    (hM : MeasurableSet UM) (hsP : nuP.restrict UP = nuP)
    (hsM : nuM.restrict UM = nuM) (hd : Disjoint UP UM) :
    (directThreePieceMeasure nuP nuM nu0 UP UM).restrict UM = nuM := by
  have hp : nuP.restrict UM = 0 :=
    restrict_zero_of_supported_disjoint nuP UP UM hM hsP hd
  have hempty : UM ∩ (UP ∪ UM)ᶜ = ∅ := by
    ext z
    constructor
    · rintro ⟨hz,hc⟩
      exact hc (Or.inr hz)
    · intro hz
      exact False.elim hz
  have hc : (nu0.restrict (UP ∪ UM)ᶜ).restrict UM = 0 := by
    rw [Measure.restrict_restrict hM, hempty, Measure.restrict_empty]
  simp only [directThreePieceMeasure, Measure.restrict_add, hp, hsM, hc, zero_add, add_zero]

theorem directThreePieceMeasure_restrict_middle (nuP nuM nu0 : Measure X) (UP UM U0 : Set X)
    (hP : MeasurableSet UP) (hM : MeasurableSet UM) (h0 : MeasurableSet U0)
    (hd : Disjoint UP UM) (hcover : (UP ∪ UM)ᶜ ⊆ U0)
    (hseamP : nuP.restrict U0 = nu0.restrict UP)
    (hseamM : nuM.restrict U0 = nu0.restrict UM) :
    (directThreePieceMeasure nuP nuM nu0 UP UM).restrict U0 = nu0 := by
  have hc : (nu0.restrict (UP ∪ UM)ᶜ).restrict U0 = nu0.restrict (UP ∪ UM)ᶜ := by
    rw [Measure.restrict_restrict h0, Set.inter_eq_right.mpr hcover]
  rw [directThreePieceMeasure, Measure.restrict_add, Measure.restrict_add, hseamP, hseamM, hc]
  rw [← Measure.restrict_union hd hM, Measure.restrict_add_restrict_compl (hP.union hM)]

section LocalFiniteness
variable {A : Type v} [TopologicalSpace A] [MeasurableSpace A] [BorelSpace A]
variable [TopologicalSpace X] [BorelSpace X]

theorem map_restrict_range (e : A → X) (he : IsOpenEmbedding e) (nu : Measure A) :
    (Measure.map e nu).restrict (range e) = Measure.map e nu := by
  ext S hS
  rw [Measure.restrict_apply hS, he.measurableEmbedding.map_apply, he.measurableEmbedding.map_apply]
  congr 1
  ext a
  constructor
  · exact fun ha => ha.1
  · exact fun ha => ⟨ha, ⟨a,rfl⟩⟩

theorem finiteAtNhds_of_openEmbedding_restriction (e : A → X) (he : IsOpenEmbedding e)
    (nu : Measure A) [IsLocallyFiniteMeasure nu] (mu : Measure X)
    (hrestrict : mu.restrict (range e) = Measure.map e nu) (a : A) :
    mu.FiniteAtFilter (𝓝 (e a)) := by
  obtain ⟨V,ha,hV,hfin⟩ := nu.exists_isOpen_measure_lt_top a
  have hi : IsOpen (e '' V) := he.isOpenMap V hV
  have hsub : e '' V ⊆ range e := by
    rintro z ⟨b,hb,rfl⟩
    exact ⟨b,rfl⟩
  have hpre : e ⁻¹' (e '' V) = V := by
    ext b
    constructor
    · rintro ⟨c,hc,heq⟩
      exact (he.injective heq) ▸ hc
    · intro hb
      exact ⟨b,hb,rfl⟩
  have heq : mu (e '' V) = nu V := by
    calc
      mu (e '' V) = (mu.restrict (range e)) (e '' V) :=
        (Measure.restrict_eq_self mu hsub).symm
      _ = (Measure.map e nu) (e '' V) := congrArg (fun m : Measure X => m (e '' V)) hrestrict
      _ = nu (e ⁻¹' (e '' V)) := he.measurableEmbedding.map_apply nu _
      _ = nu V := congrArg nu hpre
  refine ⟨e '' V, hi.mem_nhds ⟨a,ha,rfl⟩, ?_⟩
  rw [heq]
  exact hfin

theorem finite_of_compact_finiteAtNhds [CompactSpace X] (mu : Measure X)
    (hlocal : ∀ z, mu.FiniteAtFilter (𝓝 z)) : IsFiniteMeasure mu := by
  letI : IsLocallyFiniteMeasure mu := ⟨hlocal⟩
  infer_instance

end LocalFiniteness

#print axioms directThreePieceMeasure_restrict_left
#print axioms directThreePieceMeasure_restrict_right
#print axioms directThreePieceMeasure_restrict_middle
#print axioms finiteAtNhds_of_openEmbedding_restriction
#print axioms finite_of_compact_finiteAtNhds
end KnotHolonomy.ContractRevision20261111.SourceThreePieceOpenMeasureGlue001
