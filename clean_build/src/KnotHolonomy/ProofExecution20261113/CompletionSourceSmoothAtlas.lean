import KnotHolonomy.ProofExecution20261113.InteriorManifoldCharting
import KnotHolonomy.ProofExecution20261113.CompletionSeamTopology
import KnotHolonomy.ProofExecution20261113.CompletionSourceCollarDiffeomorphisms
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Mathlib.Geometry.Manifold.ContMDiff.Atlas

/-! B89 partial draft. Not registered, elaborated, or kernel verified.
The whole proof body is a draft awaiting registration and elaboration. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Set Function Filter Bundle Manifold Module Topology IsManifold
open scoped BigOperators Topology ContDiff Manifold Bundle Matrix
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.ProofExecution20261113.InteriorManifoldCharting
open KnotHolonomy.ProofExecution20261113.CompletionSeamTopology
open KnotHolonomy.ProofExecution20261113.CompletionSourceCollarDiffeomorphisms

namespace KnotHolonomy.ProofExecution20261113.CompletionSourceSmoothAtlas
run_cmd do let e ← IO.getStderr; e.putStrLn "B89:BEGIN:NOT_PASS"; e.flush

def productToModel2 : (Model 1 × ℝ) ≃L[ℝ] Model 2 :=
  ((ContinuousLinearEquiv.refl ℝ (Model 1)).prodCongr
    (PiLp.equivOfUnique 2 ℝ (fun _ : Fin 1 => ℝ)).symm).trans
      (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := 1) (m := 1)).symm

local instance : Fact (Module.finrank ℝ ℂ = 1 + 1) := Complex.finrank_real_complex_fact
variable {K : Representative} (d : ImmersedDisk K)

def interiorToComplement :
    InteriorCarrier 2 (PuncturedSource d) ≃ₜ
      {x : PuncturedSource d // x ∉ Completion.SourceBoundary d} where
  toFun p := ⟨p.val, ((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint p.val).mp p.property⟩
  invFun p := ⟨p.val, ((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint p.val).mpr p.property⟩
  left_inv p := Subtype.ext rfl
  right_inv p := Subtype.ext rfl
  continuous_toFun := continuous_subtype_val.subtype_mk _
  continuous_invFun := continuous_subtype_val.subtype_mk _

def surfaceInteriorMap (p : InteriorCarrier 2 (PuncturedSource d)) : Completion.Surface d :=
  Completion.surfaceCore d p.val

theorem surfaceInteriorMap_open : IsOpenEmbedding (surfaceInteriorMap d) := by
  have h := ((completion_core_embeddings d).2.2.2).comp (interiorToComplement d).isOpenEmbedding
  exact h

def coreInteriorChart (p : InteriorCarrier 2 (PuncturedSource d)) :
    OpenPartialHomeomorph (Completion.Surface d) (Model 2) := by
  letI := (interiorAtlasData 2 (PuncturedSource d)).charts
  exact (chartAt (Model 2) p).lift_openEmbedding (surfaceInteriorMap_open d)

def outerSourceSeamChart (p : Circle × Completion.SeamTime d) :
    OpenPartialHomeomorph (Completion.Surface d) (Model 2) :=
  ((chartAt (ModelProd (Model 1) ℝ) p).trans productToModel2.toHomeomorph.toOpenPartialHomeomorph).lift_openEmbedding
    (completion_seam_open_embeddings d).2.2.1

def innerSourceSeamChart (p : Circle × Completion.SeamTime d) :
    OpenPartialHomeomorph (Completion.Surface d) (Model 2) :=
  ((chartAt (ModelProd (Model 1) ℝ) p).trans productToModel2.toHomeomorph.toOpenPartialHomeomorph).lift_openEmbedding
    (completion_seam_open_embeddings d).2.2.2

run_cmd do let e ← IO.getStderr; e.putStrLn "B89:CHARTS:NOT_PASS"; e.flush

private abbrev ChartIndex := InteriorCarrier 2 (PuncturedSource d) ⊕
  ((Circle × Completion.SeamTime d) ⊕ (Circle × Completion.SeamTime d))
private def indexedChart : ChartIndex d → OpenPartialHomeomorph (Completion.Surface d) (Model 2)
  | .inl p => coreInteriorChart d p
  | .inr (.inl p) => outerSourceSeamChart d p
  | .inr (.inr p) => innerSourceSeamChart d p

private theorem core_mem_chart_source (p : InteriorCarrier 2 (PuncturedSource d)) :
    surfaceInteriorMap d p ∈ (coreInteriorChart d p).source := by
  letI := (interiorAtlasData 2 (PuncturedSource d)).charts
  rw [coreInteriorChart, OpenPartialHomeomorph.lift_openEmbedding_source]
  exact ⟨p, mem_chart_source (Model 2) p, rfl⟩
private theorem outer_mem_chart_source (p : Circle × Completion.SeamTime d) :
    Completion.outerSurfaceSeam d p ∈ (outerSourceSeamChart d p).source := by
  rw [outerSourceSeamChart, OpenPartialHomeomorph.lift_openEmbedding_source]
  refine ⟨p, ?_, rfl⟩
  simp [OpenPartialHomeomorph.trans_source, mem_chart_source]
private theorem inner_mem_chart_source (p : Circle × Completion.SeamTime d) :
    Completion.innerSurfaceSeam d p ∈ (innerSourceSeamChart d p).source := by
  rw [innerSourceSeamChart, OpenPartialHomeomorph.lift_openEmbedding_source]
  refine ⟨p, ?_, rfl⟩
  simp [OpenPartialHomeomorph.trans_source, mem_chart_source]
private theorem chart_cover (q : Completion.Surface d) :
    ∃ i : ChartIndex d, q ∈ (indexedChart d i).source := by
  rcases (completion_chart_cover d).2 q with h | h | h
  · obtain ⟨p, hp, rfl⟩ := h
    let p' : InteriorCarrier 2 (PuncturedSource d) :=
      ⟨p, ((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint p).mpr hp⟩
    exact ⟨.inl p', core_mem_chart_source d p'⟩
  · obtain ⟨p, rfl⟩ := h
    exact ⟨.inr (.inl p), outer_mem_chart_source d p⟩
  · obtain ⟨p, rfl⟩ := h
    exact ⟨.inr (.inr p), inner_mem_chart_source d p⟩
private def chartIndexAt (q : Completion.Surface d) : ChartIndex d :=
  Classical.choose (chart_cover d q)
private def actualCharts : ChartedSpace (Model 2) (Completion.Surface d) where
  atlas := Set.range (indexedChart d)
  chartAt q := indexedChart d (chartIndexAt d q)
  mem_chart_source q := Classical.choose_spec (chart_cover d q)
  chart_mem_atlas q := ⟨chartIndexAt d q, rfl⟩

run_cmd do let e ← IO.getStderr; e.putStrLn "B89:CHARTED_SPACE_DRAFT:NOT_PASS"; e.flush
open KnotHolonomy.ProofExecution20261113.CompletionAttachTopology

/-- Exact quotient normal form, specialized to a core/end comparison. -/
private theorem core_eq_end_iff {M : Type} [TopologicalSpace M] (A : Set M)
    (x : M) (p : A × Completion.EndTime) :
    Completion.core A x = Completion.endMap A p ↔
      x = p.1.val ∧ p.2 = Completion.endTimeZero := by
  constructor
  · intro h
    rcases (seamSetoid_iff M A _ _).mp (Quotient.exact h) with h | h | h
    · cases h
    · rcases h with ⟨a, ha, hp⟩
      have hx : x = a.val := Sum.inl.inj ha
      have hp' : p = (a, Completion.endTimeZero) := Sum.inr.inj hp
      subst p
      exact ⟨hx, rfl⟩
    · rcases h with ⟨a, ha, _⟩; cases ha
  · rintro ⟨hx, ht⟩
    rcases p with ⟨a, t⟩
    dsimp at hx ht
    subst x; subst t
    exact Completion.core_eq_end_zero A a

private theorem end_eq_end_iff {M : Type} [TopologicalSpace M] (A : Set M)
    (x y : A × Completion.EndTime) :
    Completion.endMap A x = Completion.endMap A y ↔ x = y := by
  constructor
  · intro h
    rcases (seamSetoid_iff M A _ _).mp (Quotient.exact h) with h | h | h
    · exact Sum.inr.inj h
    · rcases h with ⟨a, hleft, hright⟩; cases hleft
    · rcases h with ⟨a, hleft, hright⟩; cases hleft
  · rintro rfl; rfl
/-- Both literal source collar images are disjoint by the original collar squares. -/
private theorem source_collar_ranges_disjoint :
    Disjoint (range (restrictedOuterSourceCollar d)) (range (restrictedInnerSourceCollar d)) := by
  apply Set.disjoint_left.mpr
  rintro x ⟨a, rfl⟩ ⟨b, hb⟩
  have he := congrArg (globalProperTransform d) hb
  rw [globalProperTransform_inner_collar, globalProperTransform_outer_collar] at he
  exact (Set.disjoint_left.mp (global_collar_ranges_disjoint d))
    ⟨(K a.1, a.2), rfl⟩ ⟨(unknotRepresentative b.1, b.2), he⟩

private theorem outer_source_collar_boundary_iff_zero
    (p : Circle × CollarTime (globalCollarWidth d)) :
    (𝓡∂ 2).IsBoundaryPoint (restrictedOuterSourceCollar d p) ↔ (p.2 : ℝ) = 0 := by
  have hpre := globalProperTransform_boundary_preimage d
  have hcollar := globalProperTransform_outer_collar d p
  have hb : restrictedOuterSourceCollar d p ∈ Completion.SourceBoundary d ↔
      globalOuterCollar d (K p.1, p.2) ∈ Completion.AmbientBoundary d := by
    change restrictedOuterSourceCollar d p ∈ (𝓡∂ 2).boundary (PuncturedSource d) ↔ _
    rw [← hpre]
    change globalProperTransform d (restrictedOuterSourceCollar d p) ∈ Completion.AmbientBoundary d ↔ _
    rw [hcollar]
  change restrictedOuterSourceCollar d p ∈ Completion.SourceBoundary d ↔ _
  rw [hb]
  change (𝓡∂ 4).IsBoundaryPoint (globalOuterCollar d (K p.1, p.2)) ↔ (p.2 : ℝ) = 0
  exact globalOuterCollar_boundary_iff_zero d (K p.1, p.2)

private theorem inner_source_collar_boundary_iff_zero
    (p : Circle × CollarTime (globalCollarWidth d)) :
    (𝓡∂ 2).IsBoundaryPoint (restrictedInnerSourceCollar d p) ↔ (p.2 : ℝ) = 0 := by
  have hpre := globalProperTransform_boundary_preimage d
  have hcollar := globalProperTransform_inner_collar d p
  have hb : restrictedInnerSourceCollar d p ∈ Completion.SourceBoundary d ↔
      globalInnerCollar d (unknotRepresentative p.1, p.2) ∈ Completion.AmbientBoundary d := by
    change restrictedInnerSourceCollar d p ∈ (𝓡∂ 2).boundary (PuncturedSource d) ↔ _
    rw [← hpre]
    change globalProperTransform d (restrictedInnerSourceCollar d p) ∈ Completion.AmbientBoundary d ↔ _
    rw [hcollar]
  change restrictedInnerSourceCollar d p ∈ Completion.SourceBoundary d ↔ _
  rw [hb]
  change (𝓡∂ 4).IsBoundaryPoint (globalInnerCollar d (unknotRepresentative p.1, p.2)) ↔ (p.2 : ℝ) = 0
  exact globalInnerCollar_boundary_iff_zero d (unknotRepresentative p.1, p.2)

/-- Opposite signed seam images are disjoint, including the two zero slices. -/
private theorem seam_ranges_disjoint :
    Disjoint (range (Completion.outerSurfaceSeam d)) (range (Completion.innerSurfaceSeam d)) := by
  apply Set.disjoint_left.mpr
  rintro x ⟨a, rfl⟩ ⟨b, hab⟩
  by_cases ha : (a.2 : ℝ) ≤ 0
  · by_cases hb : (b.2 : ℝ) ≤ 0
    · simp only [Completion.outerSurfaceSeam, dif_pos ha, Completion.innerSurfaceSeam, dif_pos hb] at hab
      have he := ((completion_core_embeddings d).2.1.injective hab)
      exact (Set.disjoint_left.mp (source_collar_ranges_disjoint d))
        ⟨(a.1, Completion.compactSeamTime d a.2 ha), rfl⟩
        ⟨(b.1, Completion.compactSeamTime d b.2 hb), he⟩
    · simp only [Completion.outerSurfaceSeam, dif_pos ha, Completion.innerSurfaceSeam, dif_neg hb] at hab
      change Completion.endMap (Completion.SourceBoundary d)
        (Completion.innerSourceBoundary d b.1, ⟨(b.2 : ℝ), le_of_lt (lt_of_not_ge hb)⟩) =
        Completion.core (Completion.SourceBoundary d)
          (restrictedOuterSourceCollar d (a.1, Completion.compactSeamTime d a.2 ha)) at hab
      have ht := (core_eq_end_iff (Completion.SourceBoundary d) _ _).mp hab.symm |>.2
      have ht' := congrArg Subtype.val ht
      exact (not_le_of_gt (lt_of_not_ge hb)) (by simpa [Completion.endTimeZero] using le_of_eq ht')
  · by_cases hb : (b.2 : ℝ) ≤ 0
    · simp only [Completion.outerSurfaceSeam, dif_neg ha, Completion.innerSurfaceSeam, dif_pos hb] at hab
      change Completion.core (Completion.SourceBoundary d)
          (restrictedInnerSourceCollar d (b.1, Completion.compactSeamTime d b.2 hb)) =
        Completion.endMap (Completion.SourceBoundary d)
          (Completion.outerSourceBoundary d a.1, ⟨(a.2 : ℝ), le_of_lt (lt_of_not_ge ha)⟩) at hab
      have ht := (core_eq_end_iff (Completion.SourceBoundary d) _ _).mp hab |>.2
      have ht' := congrArg Subtype.val ht
      exact (not_le_of_gt (lt_of_not_ge ha)) (by simpa [Completion.endTimeZero] using le_of_eq ht')
    · simp only [Completion.outerSurfaceSeam, dif_neg ha, Completion.innerSurfaceSeam, dif_neg hb] at hab
      change Completion.endMap (Completion.SourceBoundary d)
          (Completion.innerSourceBoundary d b.1, ⟨(b.2 : ℝ), le_of_lt (lt_of_not_ge hb)⟩) =
        Completion.endMap (Completion.SourceBoundary d)
          (Completion.outerSourceBoundary d a.1, ⟨(a.2 : ℝ), le_of_lt (lt_of_not_ge ha)⟩) at hab
      have he := (end_eq_end_iff (Completion.SourceBoundary d) _ _).mp hab
      have hs := congrArg (fun p : Completion.SourceBoundary d × Completion.EndTime => p.1.val) he
      exact (Set.disjoint_left.mp (source_collar_ranges_disjoint d))
        ⟨(a.1, globalCollarTimeZero d), restrictedOuterSourceCollar_zero d a.1⟩
        ⟨(b.1, globalCollarTimeZero d), by
          simpa [Completion.outerSourceBoundary, Completion.innerSourceBoundary,
            restrictedInnerSourceCollar_zero] using hs⟩
/-- The only core-interior / seam overlaps occur at strictly negative time. -/
private theorem outer_core_overlap_negative
    (u : InteriorCarrier 2 (PuncturedSource d)) (a : Circle × Completion.SeamTime d)
    (h : surfaceInteriorMap d u = Completion.outerSurfaceSeam d a) : (a.2 : ℝ) < 0 := by
  by_cases ht : (a.2 : ℝ) ≤ 0
  · have he : Completion.surfaceCore d u.val = Completion.surfaceCore d
        (restrictedOuterSourceCollar d (a.1, Completion.compactSeamTime d a.2 ht)) := by
      simpa [surfaceInteriorMap, Completion.outerSurfaceSeam, dif_pos ht] using h
    have hv := (completion_core_embeddings d).2.1.injective he
    have hn : ¬(𝓡∂ 2).IsBoundaryPoint u.val :=
      ((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint u.val).mp u.property
    have hz : (a.2 : ℝ) ≠ 0 := by
      intro hzero
      apply hn
      rw [hv, outer_source_collar_boundary_iff_zero]
      simp [Completion.compactSeamTime, hzero]
    exact lt_of_le_of_ne ht hz
  · have he : Completion.core (Completion.SourceBoundary d) u.val =
        Completion.endMap (Completion.SourceBoundary d)
          (Completion.outerSourceBoundary d a.1, ⟨(a.2 : ℝ), le_of_lt (lt_of_not_ge ht)⟩) := by
      simpa [surfaceInteriorMap, Completion.outerSurfaceSeam, dif_neg ht,
        Completion.surfaceCore, Completion.outerSurfaceEnd, Completion.surfaceEnd] using h
    have htzero := (core_eq_end_iff (Completion.SourceBoundary d) _ _).mp he |>.2
    have htzero' := congrArg Subtype.val htzero
    have : (a.2 : ℝ) = 0 := by simpa [Completion.endTimeZero] using htzero'
    exact False.elim (ht (le_of_eq this))

private theorem inner_core_overlap_negative
    (u : InteriorCarrier 2 (PuncturedSource d)) (a : Circle × Completion.SeamTime d)
    (h : surfaceInteriorMap d u = Completion.innerSurfaceSeam d a) : (a.2 : ℝ) < 0 := by
  by_cases ht : (a.2 : ℝ) ≤ 0
  · have he : Completion.surfaceCore d u.val = Completion.surfaceCore d
        (restrictedInnerSourceCollar d (a.1, Completion.compactSeamTime d a.2 ht)) := by
      simpa [surfaceInteriorMap, Completion.innerSurfaceSeam, dif_pos ht] using h
    have hv := (completion_core_embeddings d).2.1.injective he
    have hn : ¬(𝓡∂ 2).IsBoundaryPoint u.val :=
      ((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint u.val).mp u.property
    have hz : (a.2 : ℝ) ≠ 0 := by
      intro hzero
      apply hn
      rw [hv, inner_source_collar_boundary_iff_zero]
      simp [Completion.compactSeamTime, hzero]
    exact lt_of_le_of_ne ht hz
  · have he : Completion.core (Completion.SourceBoundary d) u.val =
        Completion.endMap (Completion.SourceBoundary d)
          (Completion.innerSourceBoundary d a.1, ⟨(a.2 : ℝ), le_of_lt (lt_of_not_ge ht)⟩) := by
      simpa [surfaceInteriorMap, Completion.innerSurfaceSeam, dif_neg ht,
        Completion.surfaceCore, Completion.innerSurfaceEnd, Completion.surfaceEnd] using h
    have htzero := (core_eq_end_iff (Completion.SourceBoundary d) _ _).mp he |>.2
    have htzero' := congrArg Subtype.val htzero
    have : (a.2 : ℝ) = 0 := by simpa [Completion.endTimeZero] using htzero'
    exact False.elim (ht (le_of_eq this))
/-- Actual negative seam domain, with the original signed time unchanged. -/
private abbrev NegativeSeam := {a : Circle × Completion.SeamTime d // (a.2 : ℝ) < 0}

/-- The strict-negative locus is open in the actual whole signed seam. -/
private def negativeSeamOpen : TopologicalSpace.Opens (Circle × Completion.SeamTime d) :=
  ⟨{a | (a.2 : ℝ) < 0},
    (isOpen_Iio : IsOpen (Iio (0 : ℝ))).preimage
      (continuous_subtype_val.comp continuous_snd)⟩

private local instance negativeSeam_chartedSpace :
    ChartedSpace (ModelProd (Model 1) ℝ) (NegativeSeam d) :=
  inferInstanceAs (ChartedSpace (ModelProd (Model 1) ℝ) (negativeSeamOpen d))

private local instance negativeSeam_manifold :
    IsManifold Completion.surfaceEndModel ∞ (NegativeSeam d) :=
  inferInstanceAs (IsManifold Completion.surfaceEndModel ∞ (negativeSeamOpen d))
private def negativeCollarMap (a : NegativeSeam d) :
    Circle × CollarTime (globalCollarWidth d) :=
  (a.val.1, Completion.compactSeamTime d a.val.2 (le_of_lt a.property))

/-- Original width and signed time are retained in this smooth collar map. -/
private theorem negativeCollarMap_smooth :
    ContMDiff Completion.surfaceEndModel sourceCollarModel ∞ (negativeCollarMap d) := by
  have hsub : ContMDiff Completion.surfaceEndModel Completion.surfaceEndModel ∞
      (fun a : NegativeSeam d => a.val) := by
    exact contMDiff_subtype_val (U := negativeSeamOpen d)
  have hs : ContMDiff Completion.surfaceEndModel (𝓡 1) ∞
      (fun a : NegativeSeam d => a.val.1) := hsub.fst
  have hv : ContMDiff Completion.surfaceEndModel 𝓘(ℝ, ℝ) ∞
      (fun a : NegativeSeam d => -(a.val.2 : ℝ)) := by
    have htime : ContMDiff Completion.surfaceEndModel 𝓘(ℝ, ℝ) ∞
        (fun a : NegativeSeam d => (a.val.2 : ℝ)) :=
      (contMDiff_subtype_val (U := Completion.seamTimeOpen d)).comp hsub.snd
    exact htime.neg
  have ht : ContMDiff Completion.surfaceEndModel (𝓡∂ 1) ∞
      (fun a : NegativeSeam d => Completion.compactSeamTime d a.val.2 (le_of_lt a.property)) := by
    rw [ContMDiff.iff_comp_isImmersionOfComplement
      (collarTime_value_isImmersionOfComplement (globalCollarWidth d))]
    constructor
    · apply continuous_induced_rng.mpr
      exact ((continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)).neg)
    · exact hv
  exact hs.prodMk ht

private def outerNegativeCore (a : NegativeSeam d) : InteriorCarrier 2 (PuncturedSource d) :=
  ⟨restrictedOuterSourceCollar d (a.val.1, Completion.compactSeamTime d a.val.2 (le_of_lt a.property)), by
    apply ((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint _).mpr
    rw [outer_source_collar_boundary_iff_zero]
    change -(a.val.2 : ℝ) ≠ 0
    exact neg_ne_zero.mpr (ne_of_lt a.property)⟩

private def innerNegativeCore (a : NegativeSeam d) : InteriorCarrier 2 (PuncturedSource d) :=
  ⟨restrictedInnerSourceCollar d (a.val.1, Completion.compactSeamTime d a.val.2 (le_of_lt a.property)), by
    apply ((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint _).mpr
    rw [inner_source_collar_boundary_iff_zero]
    change -(a.val.2 : ℝ) ≠ 0
    exact neg_ne_zero.mpr (ne_of_lt a.property)⟩

private theorem outer_negative_core_val_smooth :
    ContMDiff Completion.surfaceEndModel (𝓡∂ 2) ∞
      (fun a : NegativeSeam d => (outerNegativeCore d a : PuncturedSource d)) := by
  exact (restrictedOuterSourceCollar_smooth d).comp (negativeCollarMap_smooth d)

private theorem inner_negative_core_val_smooth :
    ContMDiff Completion.surfaceEndModel (𝓡∂ 2) ∞
      (fun a : NegativeSeam d => (innerNegativeCore d a : PuncturedSource d)) := by
  exact (restrictedInnerSourceCollar_smooth d).comp (negativeCollarMap_smooth d)
private theorem outer_negative_identification (a : NegativeSeam d) :
    surfaceInteriorMap d (outerNegativeCore d a) = Completion.outerSurfaceSeam d a.val := by
  simp [surfaceInteriorMap, outerNegativeCore, Completion.outerSurfaceSeam, le_of_lt a.property]

private theorem inner_negative_identification (a : NegativeSeam d) :
    surfaceInteriorMap d (innerNegativeCore d a) = Completion.innerSurfaceSeam d a.val := by
  simp [surfaceInteriorMap, innerNegativeCore, Completion.innerSurfaceSeam, le_of_lt a.property]
/-- The original compact-side collar, including time zero, is exactly the
signed seam at the negated original collar time. -/
private def negativeTime (t : CollarTime (globalCollarWidth d)) : Completion.SeamTime d :=
  ⟨-(t : ℝ), by
    change -globalCollarWidth d < -(t : ℝ)
    linarith [t.property.2]⟩

/-- The negated original collar time is smooth even at its zero boundary. -/
private theorem negativeTime_smooth :
    ContMDiff (𝓡∂ 1) 𝓘(ℝ, ℝ) ∞ (fun t : CollarTime (globalCollarWidth d) =>
      (negativeTime d t : ℝ)) := by
  simpa [negativeTime] using (collarTime_value_smooth (globalCollarWidth d)).neg

private theorem negativeTime_subtype_smooth :
    ContMDiff (𝓡∂ 1) 𝓘(ℝ, ℝ) ∞ (negativeTime d) := by
  apply (ContMDiff.subtypeVal_comp_iff (Completion.seamTimeOpen d) _).mp
  simpa [Function.comp_def] using negativeTime_smooth d

private def collarToSeam (w : Circle × CollarTime (globalCollarWidth d)) :
    Circle × Completion.SeamTime d := (w.1, negativeTime d w.2)

private theorem collarToSeam_smooth :
    ContMDiff sourceCollarModel Completion.surfaceEndModel ∞ (collarToSeam d) := by
  have hs : ContMDiff sourceCollarModel (𝓡 1) ∞
      (fun w : Circle × CollarTime (globalCollarWidth d) => w.1) := contMDiff_fst
  have ht : ContMDiff sourceCollarModel 𝓘(ℝ, ℝ) ∞
      (fun w : Circle × CollarTime (globalCollarWidth d) => negativeTime d w.2) :=
    (negativeTime_subtype_smooth d).comp contMDiff_snd
  exact hs.prodMk ht

private def outerCollarSeamCoordinates (q : outerRestrictedSourceOpen d) :
    Circle × Completion.SeamTime d :=
  collarToSeam d ((outerRestrictedSourceHomeomorph d).symm q)

private def innerCollarSeamCoordinates (q : innerRestrictedSourceOpen d) :
    Circle × Completion.SeamTime d :=
  collarToSeam d ((innerRestrictedSourceHomeomorph d).symm q)

private theorem outerCollarSeamCoordinates_smooth :
    ContMDiff (𝓡∂ 2) Completion.surfaceEndModel ∞ (outerCollarSeamCoordinates d) :=
  (collarToSeam_smooth d).comp (outerRestrictedSource_inverse_smooth d)

private theorem innerCollarSeamCoordinates_smooth :
    ContMDiff (𝓡∂ 2) Completion.surfaceEndModel ∞ (innerCollarSeamCoordinates d) :=
  (collarToSeam_smooth d).comp (innerRestrictedSource_inverse_smooth d)
private theorem outer_collar_in_seam
    (w : Circle × CollarTime (globalCollarWidth d)) :
    Completion.outerSurfaceSeam d (w.1, negativeTime d w.2) =
      Completion.surfaceCore d (restrictedOuterSourceCollar d w) := by
  have ht : -((w.2 : CollarTime (globalCollarWidth d)) : ℝ) ≤ 0 :=
    neg_nonpos.mpr w.2.property.1
  simp [Completion.outerSurfaceSeam, negativeTime, Completion.compactSeamTime, ht]

private theorem inner_collar_in_seam
    (w : Circle × CollarTime (globalCollarWidth d)) :
    Completion.innerSurfaceSeam d (w.1, negativeTime d w.2) =
      Completion.surfaceCore d (restrictedInnerSourceCollar d w) := by
  have ht : -((w.2 : CollarTime (globalCollarWidth d)) : ℝ) ≤ 0 :=
    neg_nonpos.mpr w.2.property.1
  simp [Completion.innerSurfaceSeam, negativeTime, Completion.compactSeamTime, ht]

/-- Every original core point is interior or lies in one of the original
collar opens; in particular no boundary point is omitted. -/
private theorem originalCore_cover (x : PuncturedSource d) :
    (𝓡∂ 2).IsInteriorPoint x ∨ x ∈ outerRestrictedSourceOpen d ∨ x ∈ innerRestrictedSourceOpen d := by
  by_cases hi : (𝓡∂ 2).IsInteriorPoint x
  · exact Or.inl hi
  · have hb : x ∈ (𝓡∂ 2).boundary (PuncturedSource d) := by
      change (𝓡∂ 2).IsBoundaryPoint x
      exact ((𝓡∂ 2).isBoundaryPoint_iff_not_isInteriorPoint x).mpr hi
    rw [← source_boundary_parametrizations] at hb
    rcases hb with ⟨s, hs⟩ | ⟨s, hs⟩
    · exact Or.inr (Or.inl ⟨(s, globalCollarTimeZero d), by simpa [restrictedOuterSourceCollar_zero] using hs⟩)
    · exact Or.inr (Or.inr ⟨(s, globalCollarTimeZero d), by simpa [restrictedInnerSourceCollar_zero] using hs⟩)
private theorem outerCoreCollar_in_seam (q : outerRestrictedSourceOpen d) :
    Completion.outerSurfaceSeam d (outerCollarSeamCoordinates d q) =
      Completion.surfaceCore d q.val := by
  rw [outerCollarSeamCoordinates, collarToSeam, outer_collar_in_seam]
  congr 1
  exact congrArg Subtype.val ((outerRestrictedSourceHomeomorph d).apply_symm_apply q)

private theorem innerCoreCollar_in_seam (q : innerRestrictedSourceOpen d) :
    Completion.innerSurfaceSeam d (innerCollarSeamCoordinates d q) =
      Completion.surfaceCore d q.val := by
  rw [innerCollarSeamCoordinates, collarToSeam, inner_collar_in_seam]
  congr 1
  exact congrArg Subtype.val ((innerRestrictedSourceHomeomorph d).apply_symm_apply q)
/-- Restrict the original collar to the actual B78 interior carrier. -/
private def outerInteriorOpen : TopologicalSpace.Opens (InteriorCarrier 2 (PuncturedSource d)) :=
  ⟨{u | u.val ∈ outerRestrictedSourceOpen d},
    (outerRestrictedSourceOpen d).isOpen.preimage continuous_subtype_val⟩

private def innerInteriorOpen : TopologicalSpace.Opens (InteriorCarrier 2 (PuncturedSource d)) :=
  ⟨{u | u.val ∈ innerRestrictedSourceOpen d},
    (innerRestrictedSourceOpen d).isOpen.preimage continuous_subtype_val⟩

private def outerInteriorToCollar (u : outerInteriorOpen d) : outerRestrictedSourceOpen d :=
  ⟨u.val.val, u.property⟩

private def innerInteriorToCollar (u : innerInteriorOpen d) : innerRestrictedSourceOpen d :=
  ⟨u.val.val, u.property⟩

private theorem outerInteriorToCollar_smooth :
    letI := (interiorAtlasData 2 (PuncturedSource d)).charts
    letI := (interiorAtlasData 2 (PuncturedSource d)).manifold
    ContMDiff (𝓡 2) (𝓡∂ 2) ∞ (outerInteriorToCollar d) := by
  letI := (interiorAtlasData 2 (PuncturedSource d)).charts
  letI := (interiorAtlasData 2 (PuncturedSource d)).manifold
  apply (ContMDiff.subtypeVal_comp_iff (outerRestrictedSourceOpen d) _).mp
  exact (interiorAtlasData 2 (PuncturedSource d)).inclusion_smooth.comp
    (contMDiff_subtype_val (U := outerInteriorOpen d))

private theorem innerInteriorToCollar_smooth :
    letI := (interiorAtlasData 2 (PuncturedSource d)).charts
    letI := (interiorAtlasData 2 (PuncturedSource d)).manifold
    ContMDiff (𝓡 2) (𝓡∂ 2) ∞ (innerInteriorToCollar d) := by
  letI := (interiorAtlasData 2 (PuncturedSource d)).charts
  letI := (interiorAtlasData 2 (PuncturedSource d)).manifold
  apply (ContMDiff.subtypeVal_comp_iff (innerRestrictedSourceOpen d) _).mp
  exact (interiorAtlasData 2 (PuncturedSource d)).inclusion_smooth.comp
    (contMDiff_subtype_val (U := innerInteriorOpen d))

private def outerInteriorSeamCoordinates (u : outerInteriorOpen d) :
    Circle × Completion.SeamTime d := outerCollarSeamCoordinates d (outerInteriorToCollar d u)

private def innerInteriorSeamCoordinates (u : innerInteriorOpen d) :
    Circle × Completion.SeamTime d := innerCollarSeamCoordinates d (innerInteriorToCollar d u)

private theorem outerInteriorSeamCoordinates_smooth :
    letI := (interiorAtlasData 2 (PuncturedSource d)).charts
    letI := (interiorAtlasData 2 (PuncturedSource d)).manifold
    ContMDiff (𝓡 2) Completion.surfaceEndModel ∞ (outerInteriorSeamCoordinates d) := by
  letI := (interiorAtlasData 2 (PuncturedSource d)).charts
  letI := (interiorAtlasData 2 (PuncturedSource d)).manifold
  exact (outerCollarSeamCoordinates_smooth d).comp (outerInteriorToCollar_smooth d)

private theorem innerInteriorSeamCoordinates_smooth :
    letI := (interiorAtlasData 2 (PuncturedSource d)).charts
    letI := (interiorAtlasData 2 (PuncturedSource d)).manifold
    ContMDiff (𝓡 2) Completion.surfaceEndModel ∞ (innerInteriorSeamCoordinates d) := by
  letI := (interiorAtlasData 2 (PuncturedSource d)).charts
  letI := (interiorAtlasData 2 (PuncturedSource d)).manifold
  exact (innerCollarSeamCoordinates_smooth d).comp (innerInteriorToCollar_smooth d)

private theorem outerInteriorSeamCoordinates_identification (u : outerInteriorOpen d) :
    Completion.outerSurfaceSeam d (outerInteriorSeamCoordinates d u) = surfaceInteriorMap d u.val :=
  outerCoreCollar_in_seam d (outerInteriorToCollar d u)

private theorem innerInteriorSeamCoordinates_identification (u : innerInteriorOpen d) :
    Completion.innerSurfaceSeam d (innerInteriorSeamCoordinates d u) = surfaceInteriorMap d u.val :=
  innerCoreCollar_in_seam d (innerInteriorToCollar d u)
/-- On any actual interior/seam overlap, the interior point belongs to the
original corresponding collar open, and its smooth inverse coordinate is the
unique original seam point. -/
private theorem outer_overlap_collar_membership
    (u : InteriorCarrier 2 (PuncturedSource d)) (a : Circle × Completion.SeamTime d)
    (h : surfaceInteriorMap d u = Completion.outerSurfaceSeam d a) : u.val ∈ outerRestrictedSourceOpen d := by
  have ht := outer_core_overlap_negative d u a h
  refine ⟨(a.1, Completion.compactSeamTime d a.2 (le_of_lt ht)), ?_⟩
  have he : Completion.surfaceCore d u.val = Completion.surfaceCore d
      (restrictedOuterSourceCollar d (a.1, Completion.compactSeamTime d a.2 (le_of_lt ht))) := by
    simpa [surfaceInteriorMap, Completion.outerSurfaceSeam, le_of_lt ht] using h
  exact ((completion_core_embeddings d).2.1.injective he).symm

private theorem inner_overlap_collar_membership
    (u : InteriorCarrier 2 (PuncturedSource d)) (a : Circle × Completion.SeamTime d)
    (h : surfaceInteriorMap d u = Completion.innerSurfaceSeam d a) : u.val ∈ innerRestrictedSourceOpen d := by
  have ht := inner_core_overlap_negative d u a h
  refine ⟨(a.1, Completion.compactSeamTime d a.2 (le_of_lt ht)), ?_⟩
  have he : Completion.surfaceCore d u.val = Completion.surfaceCore d
      (restrictedInnerSourceCollar d (a.1, Completion.compactSeamTime d a.2 (le_of_lt ht))) := by
    simpa [surfaceInteriorMap, Completion.innerSurfaceSeam, le_of_lt ht] using h
  exact ((completion_core_embeddings d).2.1.injective he).symm

private theorem outer_overlap_inverse
    (u : InteriorCarrier 2 (PuncturedSource d)) (a : Circle × Completion.SeamTime d)
    (h : surfaceInteriorMap d u = Completion.outerSurfaceSeam d a) :
    outerInteriorSeamCoordinates d ⟨u, outer_overlap_collar_membership d u a h⟩ = a := by
  apply (completion_seam_open_embeddings d).2.2.1.injective
  rw [outerInteriorSeamCoordinates_identification]
  exact h

private theorem inner_overlap_inverse
    (u : InteriorCarrier 2 (PuncturedSource d)) (a : Circle × Completion.SeamTime d)
    (h : surfaceInteriorMap d u = Completion.innerSurfaceSeam d a) :
    innerInteriorSeamCoordinates d ⟨u, inner_overlap_collar_membership d u a h⟩ = a := by
  apply (completion_seam_open_embeddings d).2.2.2.injective
  rw [innerInteriorSeamCoordinates_identification]
  exact h
private def positiveTime (t : Completion.PositiveTime) : Completion.SeamTime d :=
  ⟨(t : ℝ), by
    change -globalCollarWidth d < (t : ℝ)
    have hw := (globalCollarWidth_properties d).1
    have ht : (0 : ℝ) < (t : ℝ) := t.property
    linarith⟩

private theorem positiveTime_open : IsOpenEmbedding (positiveTime d) := by
  apply IsOpenEmbedding.of_comp (positiveTime d)
    ((isOpen_Ioi : IsOpen (Ioi (-globalCollarWidth d))).isOpenEmbedding_subtypeVal)
  change IsOpenEmbedding ((↑) : Completion.PositiveTime → ℝ)
  exact (isOpen_Ioi : IsOpen (Ioi (0 : ℝ))).isOpenEmbedding_subtypeVal

private def positiveSeamInclusion (p : Circle × Completion.PositiveTime) :
    Circle × Completion.SeamTime d := (p.1, positiveTime d p.2)

private theorem positiveSeamInclusion_open : IsOpenEmbedding (positiveSeamInclusion d) :=
  IsOpenEmbedding.id.prodMap (positiveTime_open d)

/-- The positive-end inclusion is smooth for the original product model, with
all strictly positive real times retained. -/
private theorem positiveTime_smooth :
    ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ (positiveTime d) := by
  apply (ContMDiff.subtypeVal_comp_iff (Completion.seamTimeOpen d) _).mp
  change ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ (Subtype.val : Completion.PositiveTime → ℝ)
  exact contMDiff_subtype_val (U := Completion.positiveTimeOpen)

private theorem positiveSeamInclusion_smooth :
    ContMDiff Completion.surfaceEndModel Completion.surfaceEndModel ∞
      (positiveSeamInclusion d) := by
  have hs : ContMDiff Completion.surfaceEndModel (𝓡 1) ∞
      (fun p : Circle × Completion.PositiveTime => p.1) := contMDiff_fst
  have ht : ContMDiff Completion.surfaceEndModel 𝓘(ℝ, ℝ) ∞
      (fun p : Circle × Completion.PositiveTime => positiveTime d p.2) :=
    (positiveTime_smooth d).comp contMDiff_snd
  exact hs.prodMk ht
private theorem outer_positive_in_seam (p : Circle × Completion.PositiveTime) :
    Completion.outerSurfaceSeam d (p.1, positiveTime d p.2) = Completion.outerOpenSurfaceEnd d p := by
  have hp : ¬(p.2 : ℝ) ≤ 0 := not_le_of_gt p.2.property
  simp [Completion.outerSurfaceSeam, Completion.outerOpenSurfaceEnd, positiveTime,
    Completion.positiveTimeToEndTime, hp]

private theorem inner_positive_in_seam (p : Circle × Completion.PositiveTime) :
    Completion.innerSurfaceSeam d (p.1, positiveTime d p.2) = Completion.innerOpenSurfaceEnd d p := by
  have hp : ¬(p.2 : ℝ) ≤ 0 := not_le_of_gt p.2.property
  simp [Completion.innerSurfaceSeam, Completion.innerOpenSurfaceEnd, positiveTime,
    Completion.positiveTimeToEndTime, hp]
/-- Exact forward mixed coordinate formulas in the original half-space chart. -/
private theorem outer_to_core_chart_apply
    (p : InteriorCarrier 2 (PuncturedSource d)) (a : NegativeSeam d) :
    coreInteriorChart d p (Completion.outerSurfaceSeam d a.val) =
      extChartAt (𝓡∂ 2) (p : PuncturedSource d) (outerNegativeCore d a : PuncturedSource d) := by
  rw [← outer_negative_identification d a]
  letI := (interiorAtlasData 2 (PuncturedSource d)).charts
  rw [coreInteriorChart, OpenPartialHomeomorph.lift_openEmbedding_apply]
  exact (interiorAtlasData 2 (PuncturedSource d)).chart_apply p (outerNegativeCore d a)

private theorem inner_to_core_chart_apply
    (p : InteriorCarrier 2 (PuncturedSource d)) (a : NegativeSeam d) :
    coreInteriorChart d p (Completion.innerSurfaceSeam d a.val) =
      extChartAt (𝓡∂ 2) (p : PuncturedSource d) (innerNegativeCore d a : PuncturedSource d) := by
  rw [← inner_negative_identification d a]
  letI := (interiorAtlasData 2 (PuncturedSource d)).charts
  rw [coreInteriorChart, OpenPartialHomeomorph.lift_openEmbedding_apply]
  exact (interiorAtlasData 2 (PuncturedSource d)).chart_apply p (innerNegativeCore d a)

private theorem outer_inner_transition (p q : Circle × Completion.SeamTime d) :
    ContDiffOn ℝ ∞ ((outerSourceSeamChart d p).symm ≫ₕ innerSourceSeamChart d q)
      ((outerSourceSeamChart d p).symm ≫ₕ innerSourceSeamChart d q).source := by
  have hempty : ((outerSourceSeamChart d p).symm ≫ₕ innerSourceSeamChart d q).source = ∅ := by
    ext x
    simp only [Set.mem_empty_iff_false, iff_false]
    intro hx
    have hin : (outerSourceSeamChart d p).symm x ∈ (innerSourceSeamChart d q).source := hx.2
    have hout : (outerSourceSeamChart d p).symm x ∈ range (Completion.outerSurfaceSeam d) := by
      exact ⟨((chartAt (ModelProd (Model 1) ℝ) p).trans productToModel2.toHomeomorph.toOpenPartialHomeomorph).symm x, rfl⟩
    have hin' : (outerSourceSeamChart d p).symm x ∈ range (Completion.innerSurfaceSeam d) := by
      rw [innerSourceSeamChart, OpenPartialHomeomorph.lift_openEmbedding_source] at hin
      rcases hin with ⟨v, hv, he⟩
      exact ⟨v, he⟩
    exact (Set.disjoint_left.mp (seam_ranges_disjoint d)) hout hin'
  rw [hempty]
  exact contDiffOn_empty

private theorem inner_outer_transition (p q : Circle × Completion.SeamTime d) :
    ContDiffOn ℝ ∞ ((innerSourceSeamChart d p).symm ≫ₕ outerSourceSeamChart d q)
      ((innerSourceSeamChart d p).symm ≫ₕ outerSourceSeamChart d q).source := by
  have hempty : ((innerSourceSeamChart d p).symm ≫ₕ outerSourceSeamChart d q).source = ∅ := by
    ext x
    simp only [Set.mem_empty_iff_false, iff_false]
    intro hx
    have hout : (innerSourceSeamChart d p).symm x ∈ (outerSourceSeamChart d q).source := hx.2
    have hin : (innerSourceSeamChart d p).symm x ∈ range (Completion.innerSurfaceSeam d) := by
      exact ⟨((chartAt (ModelProd (Model 1) ℝ) p).trans productToModel2.toHomeomorph.toOpenPartialHomeomorph).symm x, rfl⟩
    have hout' : (innerSourceSeamChart d p).symm x ∈ range (Completion.outerSurfaceSeam d) := by
      rw [outerSourceSeamChart, OpenPartialHomeomorph.lift_openEmbedding_source] at hout
      rcases hout with ⟨v, hv, he⟩
      exact ⟨v, he⟩
    exact (Set.disjoint_left.mp (seam_ranges_disjoint d)) hout' hin
  rw [hempty]
  exact contDiffOn_empty
/-- The actual core-to-outer mixed transition is the chart expression of the
smooth original collar-inverse map on the true overlap. -/
private theorem core_outer_transition_formula
    (p : InteriorCarrier 2 (PuncturedSource d)) (q : Circle × Completion.SeamTime d)
    (x : Model 2) (hx : x ∈ ((coreInteriorChart d p).symm ≫ₕ outerSourceSeamChart d q).source) :
    letI := (interiorAtlasData 2 (PuncturedSource d)).charts
    ∃ v : outerInteriorOpen d,
      v.val = (chartAt (Model 2) p).symm x ∧
      ((coreInteriorChart d p).symm ≫ₕ outerSourceSeamChart d q) x =
        productToModel2 (chartAt (ModelProd (Model 1) ℝ) q (outerInteriorSeamCoordinates d v)) := by
  letI := (interiorAtlasData 2 (PuncturedSource d)).charts
  let u : InteriorCarrier 2 (PuncturedSource d) := (chartAt (Model 2) p).symm x
  have hx' : (coreInteriorChart d p).symm x ∈ (outerSourceSeamChart d q).source := hx.2
  rw [outerSourceSeamChart, OpenPartialHomeomorph.lift_openEmbedding_source] at hx'
  rcases hx' with ⟨a, ha, he⟩
  have he' : surfaceInteriorMap d u = Completion.outerSurfaceSeam d a := by
    simpa [coreInteriorChart, u] using he.symm
  let v : outerInteriorOpen d := ⟨u, outer_overlap_collar_membership d u a he'⟩
  refine ⟨v, rfl, ?_⟩
  have hv : outerInteriorSeamCoordinates d v = a := outer_overlap_inverse d u a he'
  rw [OpenPartialHomeomorph.trans_apply]
  change outerSourceSeamChart d q (surfaceInteriorMap d u) = _
  rw [he', ← hv]
  simp [outerSourceSeamChart, OpenPartialHomeomorph.lift_openEmbedding_apply,
    OpenPartialHomeomorph.trans_apply]

private theorem core_inner_transition_formula
    (p : InteriorCarrier 2 (PuncturedSource d)) (q : Circle × Completion.SeamTime d)
    (x : Model 2) (hx : x ∈ ((coreInteriorChart d p).symm ≫ₕ innerSourceSeamChart d q).source) :
    letI := (interiorAtlasData 2 (PuncturedSource d)).charts
    ∃ v : innerInteriorOpen d,
      v.val = (chartAt (Model 2) p).symm x ∧
      ((coreInteriorChart d p).symm ≫ₕ innerSourceSeamChart d q) x =
        productToModel2 (chartAt (ModelProd (Model 1) ℝ) q (innerInteriorSeamCoordinates d v)) := by
  letI := (interiorAtlasData 2 (PuncturedSource d)).charts
  let u : InteriorCarrier 2 (PuncturedSource d) := (chartAt (Model 2) p).symm x
  have hx' : (coreInteriorChart d p).symm x ∈ (innerSourceSeamChart d q).source := hx.2
  rw [innerSourceSeamChart, OpenPartialHomeomorph.lift_openEmbedding_source] at hx'
  rcases hx' with ⟨a, ha, he⟩
  have he' : surfaceInteriorMap d u = Completion.innerSurfaceSeam d a := by
    simpa [coreInteriorChart, u] using he.symm
  let v : innerInteriorOpen d := ⟨u, inner_overlap_collar_membership d u a he'⟩
  refine ⟨v, rfl, ?_⟩
  have hv : innerInteriorSeamCoordinates d v = a := inner_overlap_inverse d u a he'
  rw [OpenPartialHomeomorph.trans_apply]
  change innerSourceSeamChart d q (surfaceInteriorMap d u) = _
  rw [he', ← hv]
  simp [innerSourceSeamChart, OpenPartialHomeomorph.lift_openEmbedding_apply,
    OpenPartialHomeomorph.trans_apply]
/-- In the reverse direction the overlap is strictly negative and the chart
expression is the original half-space chart of the original global collar. -/
private theorem outer_core_transition_formula
    (p : Circle × Completion.SeamTime d) (q : InteriorCarrier 2 (PuncturedSource d))
    (x : Model 2) (hx : x ∈ ((outerSourceSeamChart d p).symm ≫ₕ coreInteriorChart d q).source) :
    ∃ a : NegativeSeam d,
      a.val = (chartAt (ModelProd (Model 1) ℝ) p).symm (productToModel2.symm x) ∧
      ((outerSourceSeamChart d p).symm ≫ₕ coreInteriorChart d q) x =
        extChartAt (𝓡∂ 2) (q : PuncturedSource d) (outerNegativeCore d a : PuncturedSource d) := by
  let a : Circle × Completion.SeamTime d :=
    (chartAt (ModelProd (Model 1) ℝ) p).symm (productToModel2.symm x)
  have hx' : (outerSourceSeamChart d p).symm x ∈ (coreInteriorChart d q).source := hx.2
  rw [coreInteriorChart, OpenPartialHomeomorph.lift_openEmbedding_source] at hx'
  rcases hx' with ⟨u, hu, he⟩
  have he' : surfaceInteriorMap d u = Completion.outerSurfaceSeam d a := by
    simpa [outerSourceSeamChart, a] using he
  let a' : NegativeSeam d := ⟨a, outer_core_overlap_negative d u a he'⟩
  refine ⟨a', rfl, ?_⟩
  rw [OpenPartialHomeomorph.trans_apply]
  change coreInteriorChart d q (Completion.outerSurfaceSeam d a) = _
  exact outer_to_core_chart_apply d q a'

private theorem inner_core_transition_formula
    (p : Circle × Completion.SeamTime d) (q : InteriorCarrier 2 (PuncturedSource d))
    (x : Model 2) (hx : x ∈ ((innerSourceSeamChart d p).symm ≫ₕ coreInteriorChart d q).source) :
    ∃ a : NegativeSeam d,
      a.val = (chartAt (ModelProd (Model 1) ℝ) p).symm (productToModel2.symm x) ∧
      ((innerSourceSeamChart d p).symm ≫ₕ coreInteriorChart d q) x =
        extChartAt (𝓡∂ 2) (q : PuncturedSource d) (innerNegativeCore d a : PuncturedSource d) := by
  let a : Circle × Completion.SeamTime d :=
    (chartAt (ModelProd (Model 1) ℝ) p).symm (productToModel2.symm x)
  have hx' : (innerSourceSeamChart d p).symm x ∈ (coreInteriorChart d q).source := hx.2
  rw [coreInteriorChart, OpenPartialHomeomorph.lift_openEmbedding_source] at hx'
  rcases hx' with ⟨u, hu, he⟩
  have he' : surfaceInteriorMap d u = Completion.innerSurfaceSeam d a := by
    simpa [innerSourceSeamChart, a] using he
  let a' : NegativeSeam d := ⟨a, inner_core_overlap_negative d u a he'⟩
  refine ⟨a', rfl, ?_⟩
  rw [OpenPartialHomeomorph.trans_apply]
  change coreInteriorChart d q (Completion.innerSurfaceSeam d a) = _
  exact inner_to_core_chart_apply d q a'
/-- Locally regard a map landing in an open subset as a map into that exact
subtype. The fallback is used only away from the point's open neighborhood. -/
private def liftOpenAt {M : Type} [TopologicalSpace M]
    (U : TopologicalSpace.Opens M) (v : U) (f : Model 2 → M) (x : Model 2) : U :=
  by
    classical
    exact if h : f x ∈ U then ⟨f x, h⟩ else v

private theorem liftOpenAt_value {M : Type} [TopologicalSpace M]
    (U : TopologicalSpace.Opens M) (v : U) (f : Model 2 → M) (x : Model 2)
    (hx : f x ∈ U) : (liftOpenAt U v f x : M) = f x := by
  simp [liftOpenAt, hx]

private theorem liftOpenAt_smooth {M : Type} [TopologicalSpace M]
    [ChartedSpace (Model 2) M] [IsManifold (𝓡 2) ∞ M]
    (U : TopologicalSpace.Opens M) (v : U) (f : Model 2 → M) (x : Model 2)
    (hx : f x ∈ U) (hf : ContMDiffAt (𝓡 2) (𝓡 2) ∞ f x) :
    ContMDiffAt (𝓡 2) (𝓡 2) ∞ (liftOpenAt U v f) x := by
  apply (ContMDiffAt.subtypeVal_comp_iff U (liftOpenAt U v f) x).mp
  apply hf.congr_of_eventuallyEq
  filter_upwards [hf.continuousAt (U.isOpen.mem_nhds hx)] with y hy
  exact liftOpenAt_value U v f y hy
/-- The product model and the self model are propositionally equal; the fixed
coordinate map is a continuous linear equivalence, not a norm isometry. -/
private theorem productModel_tag_is_defeq : ModelProd (Model 1) ℝ = (Model 1 × ℝ) := rfl

/-- Product and self charted-space dictionaries are related by Mathlib's
propositional equality; carrier definitional equality alone is not this fact. -/
private theorem productChartedSpace_dictionary :
    prodChartedSpace (Model 1) (Model 1) ℝ ℝ =
      chartedSpaceSelf (ModelProd (Model 1) ℝ) := chartedSpaceSelf_prod

private theorem productToModel2_smooth :
    ContMDiff Completion.surfaceEndModel (𝓡 2) ∞
      (fun z : ModelProd (Model 1) ℝ => productToModel2 z) := by
  rw [Completion.surfaceEndModel, ← modelWithCornersSelf_prod]
  exact productToModel2.contDiff.contMDiff

private theorem core_outer_transition_smooth
    (p : InteriorCarrier 2 (PuncturedSource d)) (q : Circle × Completion.SeamTime d) :
    ContDiffOn ℝ ∞ ((coreInteriorChart d p).symm ≫ₕ outerSourceSeamChart d q)
      ((coreInteriorChart d p).symm ≫ₕ outerSourceSeamChart d q).source := by
  letI := (interiorAtlasData 2 (PuncturedSource d)).charts
  letI := (interiorAtlasData 2 (PuncturedSource d)).manifold
  intro x hx
  let f := (chartAt (Model 2) p).symm
  have hp : x ∈ (chartAt (Model 2) p).target := by
    simpa [coreInteriorChart] using hx.1
  have hf : ContMDiffAt (𝓡 2) (𝓡 2) ∞ f x :=
    contMDiffAt_symm_of_mem_maximalAtlas (chart_mem_maximalAtlas (I := 𝓡 2) p) hp
  obtain ⟨v, hv, hformula⟩ := core_outer_transition_formula d p q x hx
  have hmem : f x ∈ outerInteriorOpen d := by simpa [f, ← hv] using v.property
  let F := liftOpenAt (outerInteriorOpen d) v f
  have hFx : F x = v := by
    apply Subtype.ext
    exact (liftOpenAt_value (outerInteriorOpen d) v f x hmem).trans hv.symm
  have hF : ContMDiffAt (𝓡 2) (𝓡 2) ∞ F x :=
    liftOpenAt_smooth (outerInteriorOpen d) v f x hmem hf
  have hs : ContMDiffAt (𝓡 2) Completion.surfaceEndModel ∞
      (outerInteriorSeamCoordinates d ∘ F) x := by
    have h := (outerInteriorSeamCoordinates_smooth d) v
    have h' := h
    rw [← hFx] at h'
    exact h'.comp x hF
  have htarget : outerInteriorSeamCoordinates d v ∈ (chartAt (ModelProd (Model 1) ℝ) q).source := by
    have hx' : (coreInteriorChart d p).symm x ∈ (outerSourceSeamChart d q).source := hx.2
    rw [outerSourceSeamChart, OpenPartialHomeomorph.lift_openEmbedding_source] at hx'
    rcases hx' with ⟨a, ha, he⟩
    have he' : surfaceInteriorMap d (f x) = Completion.outerSurfaceSeam d a := by
      simpa [coreInteriorChart, f] using he.symm
    have ha' := outer_overlap_inverse d (f x) a he'
    have hv' : v = ⟨f x, outer_overlap_collar_membership d (f x) a he'⟩ := Subtype.ext hv
    rw [hv', ha']
    exact ha.1
  have hc : ContMDiffAt (𝓡 2) Completion.surfaceEndModel ∞
      (fun y => chartAt (ModelProd (Model 1) ℝ) q (outerInteriorSeamCoordinates d (F y))) x := by
    have hc0 := contMDiffAt_of_mem_maximalAtlas
      (chart_mem_maximalAtlas (I := Completion.surfaceEndModel) (n := ∞) q) htarget
    rw [← hFx] at hc0
    exact hc0.comp x hs
  have hL : ContMDiffAt (𝓡 2) (𝓡 2) ∞
      (fun y => productToModel2 (chartAt (ModelProd (Model 1) ℝ) q (outerInteriorSeamCoordinates d (F y)))) x := by
    have hL0 := productToModel2_smooth (chartAt (ModelProd (Model 1) ℝ) q (outerInteriorSeamCoordinates d v))
    rw [← hFx] at hL0
    exact hL0.comp x hc
  have hdiff := hL.contDiffAt
  have heq : ((coreInteriorChart d p).symm ≫ₕ outerSourceSeamChart d q) =ᶠ[𝓝 x]
      (fun y => productToModel2 (chartAt (ModelProd (Model 1) ℝ) q (outerInteriorSeamCoordinates d (F y)))) := by
    filter_upwards [((coreInteriorChart d p).symm ≫ₕ outerSourceSeamChart d q).open_source.mem_nhds hx] with y hy
    obtain ⟨v', hv', hformula'⟩ := core_outer_transition_formula d p q y hy
    have hyU : f y ∈ outerInteriorOpen d := by simpa [f, ← hv'] using v'.property
    have hvF : v' = F y := by
      apply Subtype.ext
      exact hv'.trans (liftOpenAt_value (outerInteriorOpen d) v f y hyU).symm
    simpa [hvF] using hformula'
  exact (hdiff.congr_of_eventuallyEq heq).contDiffWithinAt
private theorem core_inner_transition_smooth
    (p : InteriorCarrier 2 (PuncturedSource d)) (q : Circle × Completion.SeamTime d) :
    ContDiffOn ℝ ∞ ((coreInteriorChart d p).symm ≫ₕ innerSourceSeamChart d q)
      ((coreInteriorChart d p).symm ≫ₕ innerSourceSeamChart d q).source := by
  letI := (interiorAtlasData 2 (PuncturedSource d)).charts
  letI := (interiorAtlasData 2 (PuncturedSource d)).manifold
  intro x hx
  let f := (chartAt (Model 2) p).symm
  have hp : x ∈ (chartAt (Model 2) p).target := by
    simpa [coreInteriorChart] using hx.1
  have hf : ContMDiffAt (𝓡 2) (𝓡 2) ∞ f x :=
    contMDiffAt_symm_of_mem_maximalAtlas (chart_mem_maximalAtlas (I := 𝓡 2) p) hp
  obtain ⟨v, hv, hformula⟩ := core_inner_transition_formula d p q x hx
  have hmem : f x ∈ innerInteriorOpen d := by simpa [f, ← hv] using v.property
  let F := liftOpenAt (innerInteriorOpen d) v f
  have hFx : F x = v := by
    apply Subtype.ext
    exact (liftOpenAt_value (innerInteriorOpen d) v f x hmem).trans hv.symm
  have hF : ContMDiffAt (𝓡 2) (𝓡 2) ∞ F x :=
    liftOpenAt_smooth (innerInteriorOpen d) v f x hmem hf
  have hs : ContMDiffAt (𝓡 2) Completion.surfaceEndModel ∞
      (innerInteriorSeamCoordinates d ∘ F) x := by
    have h := (innerInteriorSeamCoordinates_smooth d) v
    have h' := h
    rw [← hFx] at h'
    exact h'.comp x hF
  have htarget : innerInteriorSeamCoordinates d v ∈ (chartAt (ModelProd (Model 1) ℝ) q).source := by
    have hx' : (coreInteriorChart d p).symm x ∈ (innerSourceSeamChart d q).source := hx.2
    rw [innerSourceSeamChart, OpenPartialHomeomorph.lift_openEmbedding_source] at hx'
    rcases hx' with ⟨a, ha, he⟩
    have he' : surfaceInteriorMap d (f x) = Completion.innerSurfaceSeam d a := by
      simpa [coreInteriorChart, f] using he.symm
    have ha' := inner_overlap_inverse d (f x) a he'
    have hv' : v = ⟨f x, inner_overlap_collar_membership d (f x) a he'⟩ := Subtype.ext hv
    rw [hv', ha']
    exact ha.1
  have hc : ContMDiffAt (𝓡 2) Completion.surfaceEndModel ∞
      (fun y => chartAt (ModelProd (Model 1) ℝ) q (innerInteriorSeamCoordinates d (F y))) x := by
    have hc0 := contMDiffAt_of_mem_maximalAtlas
      (chart_mem_maximalAtlas (I := Completion.surfaceEndModel) (n := ∞) q) htarget
    rw [← hFx] at hc0
    exact hc0.comp x hs
  have hL : ContMDiffAt (𝓡 2) (𝓡 2) ∞
      (fun y => productToModel2 (chartAt (ModelProd (Model 1) ℝ) q (innerInteriorSeamCoordinates d (F y)))) x := by
    have hL0 := productToModel2_smooth (chartAt (ModelProd (Model 1) ℝ) q (innerInteriorSeamCoordinates d v))
    rw [← hFx] at hL0
    exact hL0.comp x hc
  have hdiff := hL.contDiffAt
  have heq : ((coreInteriorChart d p).symm ≫ₕ innerSourceSeamChart d q) =ᶠ[𝓝 x]
      (fun y => productToModel2 (chartAt (ModelProd (Model 1) ℝ) q (innerInteriorSeamCoordinates d (F y)))) := by
    filter_upwards [((coreInteriorChart d p).symm ≫ₕ innerSourceSeamChart d q).open_source.mem_nhds hx] with y hy
    obtain ⟨v', hv', hformula'⟩ := core_inner_transition_formula d p q y hy
    have hyU : f y ∈ innerInteriorOpen d := by simpa [f, ← hv'] using v'.property
    have hvF : v' = F y := by
      apply Subtype.ext
      exact hv'.trans (liftOpenAt_value (innerInteriorOpen d) v f y hyU).symm
    simpa [hvF] using hformula'
  exact (hdiff.congr_of_eventuallyEq heq).contDiffWithinAt
private theorem liftNegativeSeam_smooth
    (v : NegativeSeam d) (f : Model 2 → Circle × Completion.SeamTime d) (x : Model 2)
    (hx : f x ∈ negativeSeamOpen d)
    (hf : ContMDiffAt (𝓡 2) Completion.surfaceEndModel ∞ f x) :
    ContMDiffAt (𝓡 2) Completion.surfaceEndModel ∞ (liftOpenAt (negativeSeamOpen d) v f) x := by
  apply (ContMDiffAt.subtypeVal_comp_iff (negativeSeamOpen d)
    (liftOpenAt (negativeSeamOpen d) v f) x).mp
  apply hf.congr_of_eventuallyEq
  filter_upwards [hf.continuousAt ((negativeSeamOpen d).isOpen.mem_nhds hx)] with y hy
  exact liftOpenAt_value (negativeSeamOpen d) v f y hy

private def productInverseTagged (z : Model 2) : ModelProd (Model 1) ℝ :=
  productToModel2.symm z

private theorem model2ToProduct_smooth :
    @ContMDiff ℝ _ (Model 2) _ _ (Model 2) _ (𝓡 2) (Model 2) _ _
      (Model 1 × ℝ) _ _ (ModelProd (Model 1) ℝ) _ Completion.surfaceEndModel
      (ModelProd (Model 1) ℝ) _ (chartedSpaceSelf (ModelProd (Model 1) ℝ)) ∞
      productInverseTagged := by
  rw [Completion.surfaceEndModel, ← modelWithCornersSelf_prod]
  unfold ModelProd
  change ContMDiff (𝓡 2) 𝓘(ℝ, Model 1 × ℝ) ∞
    (productToModel2.symm : Model 2 → Model 1 × ℝ)
  exact productToModel2.symm.contDiff.contMDiff

private theorem outer_core_transition_smooth
    (p : Circle × Completion.SeamTime d) (q : InteriorCarrier 2 (PuncturedSource d)) :
    ContDiffOn ℝ ∞ ((outerSourceSeamChart d p).symm ≫ₕ coreInteriorChart d q)
      ((outerSourceSeamChart d p).symm ≫ₕ coreInteriorChart d q).source := by
  letI := (interiorAtlasData 2 (PuncturedSource d)).charts
  letI := (interiorAtlasData 2 (PuncturedSource d)).manifold
  intro x hx
  let f : Model 2 → Circle × Completion.SeamTime d :=
    (chartAt (ModelProd (Model 1) ℝ) p).symm ∘ productToModel2.symm
  have hp : productToModel2.symm x ∈ (chartAt (ModelProd (Model 1) ℝ) p).target := by
    simpa [outerSourceSeamChart, OpenPartialHomeomorph.trans_source] using hx.1
  have hfchart := contMDiffAt_symm_of_mem_maximalAtlas
    (chart_mem_maximalAtlas (I := Completion.surfaceEndModel) (n := ∞) p) hp
  have hf : ContMDiffAt (𝓡 2) Completion.surfaceEndModel ∞ f x := by
    exact hfchart.comp x (model2ToProduct_smooth x)
  obtain ⟨a, ha, hformula⟩ := outer_core_transition_formula d p q x hx
  change a.val = f x at ha
  have hmem : f x ∈ negativeSeamOpen d := by
    change ((f x).2 : ℝ) < 0
    rw [← ha]
    exact a.property
  let F := liftOpenAt (negativeSeamOpen d) a f
  have hFx : F x = a := by
    apply Subtype.ext
    exact (liftOpenAt_value (negativeSeamOpen d) a f x hmem).trans ha.symm
  have hF : ContMDiffAt (𝓡 2) Completion.surfaceEndModel ∞ F x :=
    liftNegativeSeam_smooth d a f x hmem hf
  have hc : ContMDiffAt (𝓡 2) (𝓡∂ 2) ∞
      (fun y => (outerNegativeCore d (F y) : PuncturedSource d)) x := by
    have h := (outer_negative_core_val_smooth d) a
    have h' := h
    rw [← hFx] at h'
    change ContMDiffAt (𝓡 2) (𝓡∂ 2) ∞ ((fun a : NegativeSeam d => (outerNegativeCore d a : PuncturedSource d)) ∘ F) x
    exact h'.comp x hF
  have htarget : (outerNegativeCore d a : PuncturedSource d) ∈
      (chartAt (EuclideanHalfSpace 2) (q : PuncturedSource d)).source := by
    have hx' : (outerSourceSeamChart d p).symm x ∈ (coreInteriorChart d q).source := hx.2
    rw [coreInteriorChart, OpenPartialHomeomorph.lift_openEmbedding_source] at hx'
    rcases hx' with ⟨u, hu, he⟩
    have he' : surfaceInteriorMap d u = Completion.outerSurfaceSeam d a.val := by
      change surfaceInteriorMap d u = Completion.outerSurfaceSeam d (f x) at he
      rw [← ha] at he
      exact he
    have hu' : u = outerNegativeCore d a := by
      apply Subtype.ext
      apply (completion_core_embeddings d).2.1.injective
      change surfaceInteriorMap d u = surfaceInteriorMap d (outerNegativeCore d a)
      rw [outer_negative_identification]
      exact he'
    subst u
    rw [(interiorAtlasData 2 (PuncturedSource d)).chart_source q] at hu
    exact hu
  have hchart : ContMDiffAt (𝓡 2) (𝓡 2) ∞
      (fun y => extChartAt (𝓡∂ 2) (q : PuncturedSource d) (outerNegativeCore d (F y) : PuncturedSource d)) x := by
    have hext := contMDiffAt_extChartAt' (I := 𝓡∂ 2) (n := ∞) htarget
    rw [← hFx] at hext
    exact hext.comp x hc
  have hdiff := hchart.contDiffAt
  have heq : ((outerSourceSeamChart d p).symm ≫ₕ coreInteriorChart d q) =ᶠ[𝓝 x]
      (fun y => extChartAt (𝓡∂ 2) (q : PuncturedSource d) (outerNegativeCore d (F y) : PuncturedSource d)) := by
    filter_upwards [((outerSourceSeamChart d p).symm ≫ₕ coreInteriorChart d q).open_source.mem_nhds hx] with y hy
    obtain ⟨a', ha', hformula'⟩ := outer_core_transition_formula d p q y hy
    change a'.val = f y at ha'
    have hyU : f y ∈ negativeSeamOpen d := by
      change ((f y).2 : ℝ) < 0
      rw [← ha']
      exact a'.property
    have haF : a' = F y := by
      apply Subtype.ext
      exact ha'.trans (liftOpenAt_value (negativeSeamOpen d) a f y hyU).symm
    simpa [haF] using hformula'
  exact (hdiff.congr_of_eventuallyEq heq).contDiffWithinAt
private theorem inner_core_transition_smooth
    (p : Circle × Completion.SeamTime d) (q : InteriorCarrier 2 (PuncturedSource d)) :
    ContDiffOn ℝ ∞ ((innerSourceSeamChart d p).symm ≫ₕ coreInteriorChart d q)
      ((innerSourceSeamChart d p).symm ≫ₕ coreInteriorChart d q).source := by
  letI := (interiorAtlasData 2 (PuncturedSource d)).charts
  letI := (interiorAtlasData 2 (PuncturedSource d)).manifold
  intro x hx
  let f : Model 2 → Circle × Completion.SeamTime d :=
    (chartAt (ModelProd (Model 1) ℝ) p).symm ∘ productToModel2.symm
  have hp : productToModel2.symm x ∈ (chartAt (ModelProd (Model 1) ℝ) p).target := by
    simpa [innerSourceSeamChart, OpenPartialHomeomorph.trans_source] using hx.1
  have hfchart := contMDiffAt_symm_of_mem_maximalAtlas
    (chart_mem_maximalAtlas (I := Completion.surfaceEndModel) (n := ∞) p) hp
  have hf : ContMDiffAt (𝓡 2) Completion.surfaceEndModel ∞ f x := by
    exact hfchart.comp x (model2ToProduct_smooth x)
  obtain ⟨a, ha, hformula⟩ := inner_core_transition_formula d p q x hx
  change a.val = f x at ha
  have hmem : f x ∈ negativeSeamOpen d := by
    change ((f x).2 : ℝ) < 0
    rw [← ha]
    exact a.property
  let F := liftOpenAt (negativeSeamOpen d) a f
  have hFx : F x = a := by
    apply Subtype.ext
    exact (liftOpenAt_value (negativeSeamOpen d) a f x hmem).trans ha.symm
  have hF : ContMDiffAt (𝓡 2) Completion.surfaceEndModel ∞ F x :=
    liftNegativeSeam_smooth d a f x hmem hf
  have hc : ContMDiffAt (𝓡 2) (𝓡∂ 2) ∞
      (fun y => (innerNegativeCore d (F y) : PuncturedSource d)) x := by
    have h := (inner_negative_core_val_smooth d) a
    have h' := h
    rw [← hFx] at h'
    change ContMDiffAt (𝓡 2) (𝓡∂ 2) ∞ ((fun a : NegativeSeam d => (innerNegativeCore d a : PuncturedSource d)) ∘ F) x
    exact h'.comp x hF
  have htarget : (innerNegativeCore d a : PuncturedSource d) ∈
      (chartAt (EuclideanHalfSpace 2) (q : PuncturedSource d)).source := by
    have hx' : (innerSourceSeamChart d p).symm x ∈ (coreInteriorChart d q).source := hx.2
    rw [coreInteriorChart, OpenPartialHomeomorph.lift_openEmbedding_source] at hx'
    rcases hx' with ⟨u, hu, he⟩
    have he' : surfaceInteriorMap d u = Completion.innerSurfaceSeam d a.val := by
      change surfaceInteriorMap d u = Completion.innerSurfaceSeam d (f x) at he
      rw [← ha] at he
      exact he
    have hu' : u = innerNegativeCore d a := by
      apply Subtype.ext
      apply (completion_core_embeddings d).2.1.injective
      change surfaceInteriorMap d u = surfaceInteriorMap d (innerNegativeCore d a)
      rw [inner_negative_identification]
      exact he'
    subst u
    rw [(interiorAtlasData 2 (PuncturedSource d)).chart_source q] at hu
    exact hu
  have hchart : ContMDiffAt (𝓡 2) (𝓡 2) ∞
      (fun y => extChartAt (𝓡∂ 2) (q : PuncturedSource d) (innerNegativeCore d (F y) : PuncturedSource d)) x := by
    have hext := contMDiffAt_extChartAt' (I := 𝓡∂ 2) (n := ∞) htarget
    rw [← hFx] at hext
    exact hext.comp x hc
  have hdiff := hchart.contDiffAt
  have heq : ((innerSourceSeamChart d p).symm ≫ₕ coreInteriorChart d q) =ᶠ[𝓝 x]
      (fun y => extChartAt (𝓡∂ 2) (q : PuncturedSource d) (innerNegativeCore d (F y) : PuncturedSource d)) := by
    filter_upwards [((innerSourceSeamChart d p).symm ≫ₕ coreInteriorChart d q).open_source.mem_nhds hx] with y hy
    obtain ⟨a', ha', hformula'⟩ := inner_core_transition_formula d p q y hy
    change a'.val = f y at ha'
    have hyU : f y ∈ negativeSeamOpen d := by
      change ((f y).2 : ℝ) < 0
      rw [← ha']
      exact a'.property
    have haF : a' = F y := by
      apply Subtype.ext
      exact ha'.trans (liftOpenAt_value (negativeSeamOpen d) a f y hyU).symm
    simpa [haF] using hformula'
  exact (hdiff.congr_of_eventuallyEq heq).contDiffWithinAt
/-- A same-side transition cancels the actual seam embedding; the remaining
native product-coordinate change is conjugated by the fixed ordered CLE. -/
private theorem product_chart_transition (p q : Circle × Completion.SeamTime d) :
    ContDiffOn ℝ ∞
      (((chartAt (ModelProd (Model 1) ℝ) p).trans productToModel2.toHomeomorph.toOpenPartialHomeomorph).symm ≫ₕ
        (chartAt (ModelProd (Model 1) ℝ) q).trans productToModel2.toHomeomorph.toOpenPartialHomeomorph)
      ((((chartAt (ModelProd (Model 1) ℝ) p).trans productToModel2.toHomeomorph.toOpenPartialHomeomorph).symm ≫ₕ
        (chartAt (ModelProd (Model 1) ℝ) q).trans productToModel2.toHomeomorph.toOpenPartialHomeomorph).source) := by
  intro x hx
  have hp : productToModel2.symm x ∈ (chartAt (ModelProd (Model 1) ℝ) p).target := by
    simpa [OpenPartialHomeomorph.trans_source] using hx.1
  have hq : (chartAt (ModelProd (Model 1) ℝ) p).symm (productToModel2.symm x) ∈
      (chartAt (ModelProd (Model 1) ℝ) q).source := by
    simpa [OpenPartialHomeomorph.trans_source] using hx.2
  have h1 := (contMDiffAt_symm_of_mem_maximalAtlas
    (chart_mem_maximalAtlas (I := Completion.surfaceEndModel) (n := ∞) p) hp).comp x (model2ToProduct_smooth x)
  have h2 := (contMDiffAt_of_mem_maximalAtlas
    (chart_mem_maximalAtlas (I := Completion.surfaceEndModel) (n := ∞) q) hq).comp x h1
  have h3 := (productToModel2_smooth
    ((chartAt (ModelProd (Model 1) ℝ) q) ((chartAt (ModelProd (Model 1) ℝ) p).symm (productToModel2.symm x)))).comp x h2
  have h4 : ContDiffWithinAt ℝ ∞
      (fun y : Model 2 => productToModel2 ((chartAt (ModelProd (Model 1) ℝ) q)
        ((chartAt (ModelProd (Model 1) ℝ) p).symm (productToModel2.symm y))))
      ((((chartAt (ModelProd (Model 1) ℝ) p).trans productToModel2.toHomeomorph.toOpenPartialHomeomorph).symm ≫ₕ
        (chartAt (ModelProd (Model 1) ℝ) q).trans productToModel2.toHomeomorph.toOpenPartialHomeomorph).source) x :=
    h3.contDiffAt.contDiffWithinAt
  simpa [OpenPartialHomeomorph.trans_apply, Function.comp_def, productInverseTagged] using h4

private theorem outer_outer_transition (p q : Circle × Completion.SeamTime d) :
    ContDiffOn ℝ ∞ ((outerSourceSeamChart d p).symm ≫ₕ outerSourceSeamChart d q)
      ((outerSourceSeamChart d p).symm ≫ₕ outerSourceSeamChart d q).source := by
  simpa [outerSourceSeamChart, OpenPartialHomeomorph.lift_openEmbedding_trans] using
    product_chart_transition d p q

private theorem inner_inner_transition (p q : Circle × Completion.SeamTime d) :
    ContDiffOn ℝ ∞ ((innerSourceSeamChart d p).symm ≫ₕ innerSourceSeamChart d q)
      ((innerSourceSeamChart d p).symm ≫ₕ innerSourceSeamChart d q).source := by
  simpa [innerSourceSeamChart, OpenPartialHomeomorph.lift_openEmbedding_trans] using
    product_chart_transition d p q
/-- Core-core transitions are exactly the B78 native interior transitions. -/
private theorem core_core_transition (p q : InteriorCarrier 2 (PuncturedSource d)) :
    ContDiffOn ℝ ∞ ((coreInteriorChart d p).symm ≫ₕ coreInteriorChart d q)
      ((coreInteriorChart d p).symm ≫ₕ coreInteriorChart d q).source := by
  letI := (interiorAtlasData 2 (PuncturedSource d)).charts
  letI := (interiorAtlasData 2 (PuncturedSource d)).manifold
  have h := contDiffOn_ext_coord_change (I := 𝓡 2) (n := ∞) q p
  simpa [coreInteriorChart, OpenPartialHomeomorph.lift_openEmbedding_trans,
    extChartAt, OpenPartialHomeomorph.extend, modelWithCornersSelf_coe,
    modelWithCornersSelf_coe_symm] using h
/-- Finite atlas assembly; the four mixed proofs remain explicit hypotheses of
this private lemma and do not constitute an actual supplier or a PASS. -/
private theorem manifold_from_mixed
    (hco : ∀ p q, ContDiffOn ℝ ∞ ((coreInteriorChart d p).symm ≫ₕ outerSourceSeamChart d q)
      ((coreInteriorChart d p).symm ≫ₕ outerSourceSeamChart d q).source)
    (hoc : ∀ p q, ContDiffOn ℝ ∞ ((outerSourceSeamChart d p).symm ≫ₕ coreInteriorChart d q)
      ((outerSourceSeamChart d p).symm ≫ₕ coreInteriorChart d q).source)
    (hci : ∀ p q, ContDiffOn ℝ ∞ ((coreInteriorChart d p).symm ≫ₕ innerSourceSeamChart d q)
      ((coreInteriorChart d p).symm ≫ₕ innerSourceSeamChart d q).source)
    (hic : ∀ p q, ContDiffOn ℝ ∞ ((innerSourceSeamChart d p).symm ≫ₕ coreInteriorChart d q)
      ((innerSourceSeamChart d p).symm ≫ₕ coreInteriorChart d q).source) :
    letI := actualCharts d
    IsManifold (𝓡 2) ∞ (Completion.Surface d) := by
  letI := actualCharts d
  apply isManifold_of_contDiffOn (𝓡 2) ∞ (Completion.Surface d)
  intro e e' he he'
  change e ∈ Set.range (indexedChart d) at he
  change e' ∈ Set.range (indexedChart d) at he'
  obtain ⟨a, rfl⟩ := he
  obtain ⟨b, rfl⟩ := he'
  have h : ContDiffOn ℝ ∞ ((indexedChart d a).symm ≫ₕ indexedChart d b)
      ((indexedChart d a).symm ≫ₕ indexedChart d b).source := by
    rcases a with p | (p | p) <;> rcases b with q | (q | q)
    · exact core_core_transition d p q
    · exact hco p q
    · exact hci p q
    · exact hoc p q
    · exact outer_outer_transition d p q
    · exact outer_inner_transition d p q
    · exact hic p q
    · exact inner_outer_transition d p q
    · exact inner_inner_transition d p q
  simpa only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm,
    Set.range_id, Set.inter_univ, Set.preimage_id_eq, Function.id_comp,
    Function.comp_id, id_eq] using h
run_cmd do let e ← IO.getStderr; e.putStrLn "B89:TRANSITIONS:NOT_PASS"; e.flush

/-- The actual quotient, endowed with the three fixed lifted chart families. -/
private theorem actualManifold :
    letI := actualCharts d
    IsManifold (𝓡 2) ∞ (Completion.Surface d) :=
  manifold_from_mixed d (core_outer_transition_smooth d) (outer_core_transition_smooth d)
    (core_inner_transition_smooth d) (inner_core_transition_smooth d)

run_cmd do let e ← IO.getStderr; e.putStrLn "B89:MANIFOLD:NOT_PASS"; e.flush
private theorem core_chart_mem_maximal
    [letI := actualCharts d; IsManifold (𝓡 2) ∞ (Completion.Surface d)]
    (p : InteriorCarrier 2 (PuncturedSource d)) :
    letI := actualCharts d
    coreInteriorChart d p ∈ IsManifold.maximalAtlas (𝓡 2) ∞ (Completion.Surface d) := by
  letI := actualCharts d
  apply IsManifold.subset_maximalAtlas
  exact ⟨.inl p, rfl⟩

private theorem outer_chart_mem_maximal
    [letI := actualCharts d; IsManifold (𝓡 2) ∞ (Completion.Surface d)]
    (p : Circle × Completion.SeamTime d) :
    letI := actualCharts d
    outerSourceSeamChart d p ∈ IsManifold.maximalAtlas (𝓡 2) ∞ (Completion.Surface d) := by
  letI := actualCharts d
  apply IsManifold.subset_maximalAtlas
  exact ⟨.inr (.inl p), rfl⟩

private theorem inner_chart_mem_maximal
    [letI := actualCharts d; IsManifold (𝓡 2) ∞ (Completion.Surface d)]
    (p : Circle × Completion.SeamTime d) :
    letI := actualCharts d
    innerSourceSeamChart d p ∈ IsManifold.maximalAtlas (𝓡 2) ∞ (Completion.Surface d) := by
  letI := actualCharts d
  apply IsManifold.subset_maximalAtlas
  exact ⟨.inr (.inr p), rfl⟩
/-- A lifted native product chart, using exactly the ordered product CLE. -/
private def liftedProductChart {X : Type} [TopologicalSpace X]
    [ChartedSpace (ModelProd (Model 1) ℝ) X] (f : X → Completion.Surface d)
    (hf : IsOpenEmbedding f) (p : X) : OpenPartialHomeomorph (Completion.Surface d) (Model 2) :=
  ((chartAt (ModelProd (Model 1) ℝ) p).trans productToModel2.toHomeomorph.toOpenPartialHomeomorph).lift_openEmbedding hf

/-- The local chart formula proves smoothness of the literal open embedding,
provided its actual lifted charts are members of the constructed atlas. -/
private theorem liftedProductEmbedding_smooth {X : Type} [TopologicalSpace X]
    [ChartedSpace (ModelProd (Model 1) ℝ) X] [IsManifold Completion.surfaceEndModel ∞ X]
    (f : X → Completion.Surface d) (hf : IsOpenEmbedding f)
    (hcharts : letI := actualCharts d
      ∀ p : X, liftedProductChart d f hf p ∈ IsManifold.maximalAtlas (𝓡 2) ∞ (Completion.Surface d)) :
    letI := actualCharts d
    ContMDiff Completion.surfaceEndModel (𝓡 2) ∞ f := by
  letI := actualCharts d
  letI := actualManifold d
  intro p
  let c := chartAt (ModelProd (Model 1) ℝ) p
  let e := liftedProductChart d f hf p
  have hp : p ∈ c.source := mem_chart_source _ p
  have ht : productToModel2 (c p) ∈ e.target := by
    change productToModel2 (c p) ∈ (c.trans productToModel2.toHomeomorph.toOpenPartialHomeomorph).target
    apply (c.trans productToModel2.toHomeomorph.toOpenPartialHomeomorph).map_source
    simpa [OpenPartialHomeomorph.trans_source] using hp
  have hc := contMDiffAt_of_mem_maximalAtlas
    (chart_mem_maximalAtlas (I := Completion.surfaceEndModel) (n := ∞) p) hp
  have hL := (productToModel2_smooth (c p)).comp p hc
  have he := (contMDiffAt_symm_of_mem_maximalAtlas (hcharts p) ht).comp p hL
  apply he.congr_of_eventuallyEq
  filter_upwards [c.open_source.mem_nhds hp] with y hy
  simpa [e, liftedProductChart, OpenPartialHomeomorph.trans_apply,
    OpenPartialHomeomorph.lift_openEmbedding_symm] using congrArg f (c.left_inv hy).symm
private def embeddingPartialHomeomorph {X : Type} [TopologicalSpace X] [Nonempty X]
    (f : X → Completion.Surface d) (hf : IsOpenEmbedding f) :
    OpenPartialHomeomorph X (Completion.Surface d) :=
  ((OpenPartialHomeomorph.refl X).lift_openEmbedding hf).symm

/-- Its inverse is smooth on the actual image, by the inverse lifted chart. -/
private theorem liftedProductEmbedding_inverse_smooth {X : Type} [TopologicalSpace X] [Nonempty X]
    [ChartedSpace (ModelProd (Model 1) ℝ) X] [IsManifold Completion.surfaceEndModel ∞ X]
    (f : X → Completion.Surface d) (hf : IsOpenEmbedding f)
    (hcharts : letI := actualCharts d
      ∀ p : X, liftedProductChart d f hf p ∈ IsManifold.maximalAtlas (𝓡 2) ∞ (Completion.Surface d)) :
    letI := actualCharts d
    ContMDiffOn (𝓡 2) Completion.surfaceEndModel ∞
      (embeddingPartialHomeomorph d f hf).symm (embeddingPartialHomeomorph d f hf).target := by
  letI := actualCharts d
  letI := actualManifold d
  intro y hy
  have hyrange : y ∈ range f := by simpa [embeddingPartialHomeomorph] using hy
  obtain ⟨p, rfl⟩ := hyrange
  let c := chartAt (ModelProd (Model 1) ℝ) p
  let e := liftedProductChart d f hf p
  have hp : p ∈ c.source := mem_chart_source _ p
  have he : f p ∈ e.source := by
    change f p ∈ ((c.trans productToModel2.toHomeomorph.toOpenPartialHomeomorph).lift_openEmbedding hf).source
    rw [OpenPartialHomeomorph.lift_openEmbedding_source]
    refine ⟨p, ?_, rfl⟩
    simpa [OpenPartialHomeomorph.trans_source] using hp
  have hc := contMDiffAt_of_mem_maximalAtlas (hcharts p) he
  have hL := (model2ToProduct_smooth (e (f p))).comp (f p) hc
  have htarget : productToModel2.symm (e (f p)) ∈ c.target := by
    simpa [e, liftedProductChart, OpenPartialHomeomorph.lift_openEmbedding_apply,
      OpenPartialHomeomorph.trans_apply] using c.map_source hp
  have hinv := (contMDiffAt_symm_of_mem_maximalAtlas
    (chart_mem_maximalAtlas (I := Completion.surfaceEndModel) (n := ∞) p) htarget).comp (f p) hL
  have heq : (embeddingPartialHomeomorph d f hf).symm =ᶠ[𝓝 (f p)]
      (fun z => c.symm (productToModel2.symm (e z))) := by
    filter_upwards [e.open_source.mem_nhds he] with z hz
    change z ∈ ((c.trans productToModel2.toHomeomorph.toOpenPartialHomeomorph).lift_openEmbedding hf).source at hz
    rw [OpenPartialHomeomorph.lift_openEmbedding_source] at hz
    rcases hz with ⟨a, ha, rfl⟩
    have ha' : a ∈ c.source := ha.1
    have hleft : (embeddingPartialHomeomorph d f hf).symm (f a) = a := by
      have h := (embeddingPartialHomeomorph d f hf).left_inv (x := a) (by simp [embeddingPartialHomeomorph])
      simpa [embeddingPartialHomeomorph] using h
    simpa [e, liftedProductChart, OpenPartialHomeomorph.lift_openEmbedding_apply,
      OpenPartialHomeomorph.trans_apply, hleft] using (c.left_inv ha').symm
  exact (hinv.congr_of_eventuallyEq heq).contMDiffWithinAt

private theorem outerSeam_smooth :
    letI := actualCharts d
    ContMDiff Completion.surfaceEndModel (𝓡 2) ∞ (Completion.outerSurfaceSeam d) := by
  letI := actualCharts d
  letI := actualManifold d
  apply liftedProductEmbedding_smooth d (Completion.outerSurfaceSeam d) (completion_seam_open_embeddings d).2.2.1
  intro p
  simpa [liftedProductChart, outerSourceSeamChart] using outer_chart_mem_maximal d p

private theorem innerSeam_smooth :
    letI := actualCharts d
    ContMDiff Completion.surfaceEndModel (𝓡 2) ∞ (Completion.innerSurfaceSeam d) := by
  letI := actualCharts d
  letI := actualManifold d
  apply liftedProductEmbedding_smooth d (Completion.innerSurfaceSeam d) (completion_seam_open_embeddings d).2.2.2
  intro p
  simpa [liftedProductChart, innerSourceSeamChart] using inner_chart_mem_maximal d p
/-- The explicit native partial diffeomorphism uses the literal open
embedding and its inverse. The hypotheses are proved from the actual lifted
chart family, not inferred from openness or derivative rank alone. -/
private def productEmbeddingPartialDiffeomorph {X : Type} [TopologicalSpace X] [Nonempty X]
    [ChartedSpace (ModelProd (Model 1) ℝ) X] [IsManifold Completion.surfaceEndModel ∞ X]
    (f : X → Completion.Surface d) (hf : IsOpenEmbedding f)
    (hcharts : letI := actualCharts d
      ∀ p : X, liftedProductChart d f hf p ∈ IsManifold.maximalAtlas (𝓡 2) ∞ (Completion.Surface d)) :
    letI := actualCharts d
    PartialDiffeomorph Completion.surfaceEndModel (𝓡 2) X (Completion.Surface d) ∞ := by
  letI := actualCharts d
  letI := actualManifold d
  let e := embeddingPartialHomeomorph d f hf
  exact {
    toPartialEquiv := e.toPartialEquiv
    open_source := e.open_source
    open_target := e.open_target
    contMDiffOn_toFun := by
      simpa [e, embeddingPartialHomeomorph] using
        (liftedProductEmbedding_smooth d f hf hcharts).contMDiffOn
    contMDiffOn_invFun := liftedProductEmbedding_inverse_smooth d f hf hcharts
  }

private theorem productEmbedding_localDiffeomorph {X : Type} [TopologicalSpace X] [Nonempty X]
    [ChartedSpace (ModelProd (Model 1) ℝ) X] [IsManifold Completion.surfaceEndModel ∞ X]
    (f : X → Completion.Surface d) (hf : IsOpenEmbedding f)
    (hcharts : letI := actualCharts d
      ∀ p : X, liftedProductChart d f hf p ∈ IsManifold.maximalAtlas (𝓡 2) ∞ (Completion.Surface d)) :
    letI := actualCharts d
    IsLocalDiffeomorph Completion.surfaceEndModel (𝓡 2) ∞ f := by
  letI := actualCharts d
  letI := actualManifold d
  intro p
  refine ⟨productEmbeddingPartialDiffeomorph d f hf hcharts, ?_, ?_⟩
  · change p ∈ (embeddingPartialHomeomorph d f hf).source
    simp [embeddingPartialHomeomorph]
  · intro x hx
    rfl

private local instance circle_nonempty : Nonempty Circle := ⟨Circle.exp 0⟩

private theorem outerSeam_localDiffeomorph :
    letI := actualCharts d
    IsLocalDiffeomorph Completion.surfaceEndModel (𝓡 2) ∞ (Completion.outerSurfaceSeam d) := by
  letI := actualCharts d
  letI := actualManifold d
  let t : Completion.SeamTime d := ⟨0, by
    change -globalCollarWidth d < 0
    linarith [(globalCollarWidth_properties d).1]⟩
  letI : Nonempty (Circle × Completion.SeamTime d) := ⟨(Classical.choice inferInstance, t)⟩
  apply productEmbedding_localDiffeomorph d (Completion.outerSurfaceSeam d) (completion_seam_open_embeddings d).2.2.1
  intro p
  simpa [liftedProductChart, outerSourceSeamChart] using outer_chart_mem_maximal d p

private theorem innerSeam_localDiffeomorph :
    letI := actualCharts d
    IsLocalDiffeomorph Completion.surfaceEndModel (𝓡 2) ∞ (Completion.innerSurfaceSeam d) := by
  letI := actualCharts d
  letI := actualManifold d
  let t : Completion.SeamTime d := ⟨0, by
    change -globalCollarWidth d < 0
    linarith [(globalCollarWidth_properties d).1]⟩
  letI : Nonempty (Circle × Completion.SeamTime d) := ⟨(Classical.choice inferInstance, t)⟩
  apply productEmbedding_localDiffeomorph d (Completion.innerSurfaceSeam d) (completion_seam_open_embeddings d).2.2.2
  intro p
  simpa [liftedProductChart, innerSourceSeamChart] using inner_chart_mem_maximal d p
private def positiveSeamOpen : TopologicalSpace.Opens (Circle × Completion.SeamTime d) :=
  ⟨{z | (0 : ℝ) < (z.2 : ℝ)},
    (isOpen_Ioi : IsOpen (Ioi (0 : ℝ))).preimage
      (continuous_subtype_val.comp continuous_snd)⟩

private def positiveSeamInverse (z : positiveSeamOpen d) : Circle × Completion.PositiveTime :=
  (z.val.1, ⟨(z.val.2 : ℝ), z.property⟩)

private theorem positiveSeamInverse_smooth :
    ContMDiff Completion.surfaceEndModel Completion.surfaceEndModel ∞ (positiveSeamInverse d) := by
  have hsub : ContMDiff Completion.surfaceEndModel Completion.surfaceEndModel ∞
      (fun z : positiveSeamOpen d => z.val) := contMDiff_subtype_val
  have hs : ContMDiff Completion.surfaceEndModel (𝓡 1) ∞
      (fun z : positiveSeamOpen d => z.val.1) := hsub.fst
  have hv : ContMDiff Completion.surfaceEndModel 𝓘(ℝ, ℝ) ∞
      (fun z : positiveSeamOpen d => (z.val.2 : ℝ)) :=
    (contMDiff_subtype_val (U := Completion.seamTimeOpen d)).comp hsub.snd
  have ht : ContMDiff Completion.surfaceEndModel 𝓘(ℝ, ℝ) ∞
      (fun z : positiveSeamOpen d => (positiveSeamInverse d z).2) := by
    apply (ContMDiff.subtypeVal_comp_iff Completion.positiveTimeOpen _).mp
    exact hv
  exact hs.prodMk ht

private theorem positiveSeamInverse_roundtrip (z : positiveSeamOpen d) :
    positiveSeamInclusion d (positiveSeamInverse d z) = z.val := by
  apply Prod.ext
  · rfl
  · apply Subtype.ext
    rfl

private def positiveSeamRetraction (q : positiveSeamOpen d)
    (z : Circle × Completion.SeamTime d) : positiveSeamOpen d :=
  by
    classical
    exact if hz : z ∈ positiveSeamOpen d then ⟨z, hz⟩ else q

private theorem positiveSeamRetraction_smooth (q : positiveSeamOpen d) :
    ContMDiffAt Completion.surfaceEndModel Completion.surfaceEndModel ∞
      (positiveSeamRetraction d q) q.val := by
  apply (ContMDiffAt.subtypeVal_comp_iff (positiveSeamOpen d) (positiveSeamRetraction d q) q.val).mp
  apply contMDiffAt_id.congr_of_eventuallyEq
  filter_upwards [(positiveSeamOpen d).isOpen.mem_nhds q.property] with z hz
  change z ∈ positiveSeamOpen d at hz
  simp only [Function.comp_apply, id_eq]
  unfold positiveSeamRetraction
  split
  · rfl
  · contradiction

private local instance positiveEnd_nonempty : Nonempty (Circle × Completion.PositiveTime) :=
  ⟨(Classical.choice (inferInstance : Nonempty Circle), ⟨1, by change (0 : ℝ) < 1; norm_num⟩)⟩

private def positiveInclusionPartialHomeomorph :
    OpenPartialHomeomorph (Circle × Completion.PositiveTime) (Circle × Completion.SeamTime d) :=
  ((OpenPartialHomeomorph.refl (Circle × Completion.PositiveTime)).lift_openEmbedding
    (positiveSeamInclusion_open d)).symm

private theorem positiveInclusion_inverse_smooth :
    ContMDiffOn Completion.surfaceEndModel Completion.surfaceEndModel ∞
      (positiveInclusionPartialHomeomorph d).symm (positiveInclusionPartialHomeomorph d).target := by
  intro z hz
  have hz' : z ∈ range (positiveSeamInclusion d) := by
    simpa [positiveInclusionPartialHomeomorph] using hz
  obtain ⟨p, rfl⟩ := hz'
  let q : positiveSeamOpen d := ⟨positiveSeamInclusion d p, p.2.property⟩
  let F := positiveSeamRetraction d q
  have hF := positiveSeamRetraction_smooth d q
  have hFq : F q.val = q := by apply Subtype.ext; simp [F, positiveSeamRetraction, q.property]
  have hs0 := positiveSeamInverse_smooth d q
  rw [← hFq] at hs0
  have hs := hs0.comp q.val hF
  have heq : (positiveInclusionPartialHomeomorph d).symm =ᶠ[𝓝 q.val]
      (fun z => positiveSeamInverse d (F z)) := by
    filter_upwards [(positiveSeamOpen d).isOpen.mem_nhds q.property] with z hz
    let z' : positiveSeamOpen d := ⟨z, hz⟩
    have hzleft := (positiveInclusionPartialHomeomorph d).left_inv
      (x := positiveSeamInverse d z') (by simp [positiveInclusionPartialHomeomorph])
    have hF : F z = z' := by
      apply Subtype.ext
      change ((positiveSeamRetraction d q z : positiveSeamOpen d) : Circle × Completion.SeamTime d) = z
      unfold positiveSeamRetraction
      split
      · rfl
      · contradiction
    rw [hF]
    have hval : z = positiveSeamInclusion d (positiveSeamInverse d z') :=
      (positiveSeamInverse_roundtrip d z').symm
    rw [hval]
    exact hzleft
  exact (hs.congr_of_eventuallyEq heq).contMDiffWithinAt

private def positiveInclusionPartialDiffeomorph :
    PartialDiffeomorph Completion.surfaceEndModel Completion.surfaceEndModel
      (Circle × Completion.PositiveTime) (Circle × Completion.SeamTime d) ∞ where
  toPartialEquiv := (positiveInclusionPartialHomeomorph d).toPartialEquiv
  open_source := (positiveInclusionPartialHomeomorph d).open_source
  open_target := (positiveInclusionPartialHomeomorph d).open_target
  contMDiffOn_toFun := by
    simpa [positiveInclusionPartialHomeomorph] using (positiveSeamInclusion_smooth d).contMDiffOn
  contMDiffOn_invFun := positiveInclusion_inverse_smooth d
private local instance seam_nonempty : Nonempty (Circle × Completion.SeamTime d) :=
  ⟨(Classical.choice (inferInstance : Nonempty Circle), ⟨0, by
    change -globalCollarWidth d < 0
    linarith [(globalCollarWidth_properties d).1]⟩)⟩

private theorem outerEnd_localDiffeomorph :
    letI := actualCharts d
    IsLocalDiffeomorph Completion.surfaceEndModel (𝓡 2) ∞ (Completion.outerOpenSurfaceEnd d) := by
  letI := actualCharts d
  letI := actualManifold d
  have hcharts : ∀ p : Circle × Completion.SeamTime d,
      liftedProductChart d (Completion.outerSurfaceSeam d) (completion_seam_open_embeddings d).2.2.1 p ∈
        IsManifold.maximalAtlas (𝓡 2) ∞ (Completion.Surface d) := by
    intro p
    simpa [liftedProductChart, outerSourceSeamChart] using outer_chart_mem_maximal d p
  let Φ := (positiveInclusionPartialDiffeomorph d).trans
    (productEmbeddingPartialDiffeomorph d (Completion.outerSurfaceSeam d) (completion_seam_open_embeddings d).2.2.1 hcharts)
  intro p
  refine ⟨Φ, ?_, ?_⟩
  · simp [Φ, positiveInclusionPartialDiffeomorph, positiveInclusionPartialHomeomorph,
      productEmbeddingPartialDiffeomorph, embeddingPartialHomeomorph,
      PartialDiffeomorph.trans, OpenPartialHomeomorph.trans_source]
  · intro z hz
    change Completion.outerOpenSurfaceEnd d z = Completion.outerSurfaceSeam d (positiveSeamInclusion d z)
    exact (outer_positive_in_seam d z).symm

private theorem innerEnd_localDiffeomorph :
    letI := actualCharts d
    IsLocalDiffeomorph Completion.surfaceEndModel (𝓡 2) ∞ (Completion.innerOpenSurfaceEnd d) := by
  letI := actualCharts d
  letI := actualManifold d
  have hcharts : ∀ p : Circle × Completion.SeamTime d,
      liftedProductChart d (Completion.innerSurfaceSeam d) (completion_seam_open_embeddings d).2.2.2 p ∈
        IsManifold.maximalAtlas (𝓡 2) ∞ (Completion.Surface d) := by
    intro p
    simpa [liftedProductChart, innerSourceSeamChart] using inner_chart_mem_maximal d p
  let Φ := (positiveInclusionPartialDiffeomorph d).trans
    (productEmbeddingPartialDiffeomorph d (Completion.innerSurfaceSeam d) (completion_seam_open_embeddings d).2.2.2 hcharts)
  intro p
  refine ⟨Φ, ?_, ?_⟩
  · simp [Φ, positiveInclusionPartialDiffeomorph, positiveInclusionPartialHomeomorph,
      productEmbeddingPartialDiffeomorph, embeddingPartialHomeomorph,
      PartialDiffeomorph.trans, OpenPartialHomeomorph.trans_source]
  · intro z hz
    change Completion.innerOpenSurfaceEnd d z = Completion.innerSurfaceSeam d (positiveSeamInclusion d z)
    exact (inner_positive_in_seam d z).symm

private def coreOpenRetraction (U : TopologicalSpace.Opens (PuncturedSource d))
    (q : U) (x : PuncturedSource d) : U := by
  classical
  exact if hx : x ∈ U then ⟨x, hx⟩ else q

private theorem coreOpenRetraction_smooth (U : TopologicalSpace.Opens (PuncturedSource d)) (q : U) :
    ContMDiffAt (𝓡∂ 2) (𝓡∂ 2) ∞ (coreOpenRetraction d U q) q.val := by
  apply (ContMDiffAt.subtypeVal_comp_iff U (coreOpenRetraction d U q) q.val).mp
  apply contMDiffAt_id.congr_of_eventuallyEq
  filter_upwards [U.isOpen.mem_nhds q.property] with x hx
  change x ∈ U at hx
  simp only [Function.comp_apply, id_eq]
  unfold coreOpenRetraction
  split
  · rfl
  · contradiction

private theorem outerCore_smooth_at_collar (q : outerRestrictedSourceOpen d) :
    letI := actualCharts d
    ContMDiffAt (𝓡∂ 2) (𝓡 2) ∞ (Completion.surfaceCore d) q.val := by
  letI := actualCharts d
  letI := actualManifold d
  let F := coreOpenRetraction d (outerRestrictedSourceOpen d) q
  have hF := coreOpenRetraction_smooth d (outerRestrictedSourceOpen d) q
  have hFq : F q.val = q := by apply Subtype.ext; simp [F, coreOpenRetraction, q.property]
  have hcoord0 := outerCollarSeamCoordinates_smooth d q
  rw [← hFq] at hcoord0
  have hcoord := hcoord0.comp q.val hF
  have hseam0 := outerSeam_smooth d (outerCollarSeamCoordinates d q)
  rw [← hFq] at hseam0
  have hseam := hseam0.comp q.val hcoord
  apply hseam.congr_of_eventuallyEq
  filter_upwards [(outerRestrictedSourceOpen d).isOpen.mem_nhds q.property] with x hx
  have hF : F x = (⟨x, hx⟩ : outerRestrictedSourceOpen d) := by
    apply Subtype.ext
    dsimp [F, coreOpenRetraction]
    split <;> simp_all
  simp only [Function.comp_apply]
  rw [hF]
  exact (outerCoreCollar_in_seam d ⟨x, hx⟩).symm

private theorem innerCore_smooth_at_collar (q : innerRestrictedSourceOpen d) :
    letI := actualCharts d
    ContMDiffAt (𝓡∂ 2) (𝓡 2) ∞ (Completion.surfaceCore d) q.val := by
  letI := actualCharts d
  letI := actualManifold d
  let F := coreOpenRetraction d (innerRestrictedSourceOpen d) q
  have hF := coreOpenRetraction_smooth d (innerRestrictedSourceOpen d) q
  have hFq : F q.val = q := by apply Subtype.ext; simp [F, coreOpenRetraction, q.property]
  have hcoord0 := innerCollarSeamCoordinates_smooth d q
  rw [← hFq] at hcoord0
  have hcoord := hcoord0.comp q.val hF
  have hseam0 := innerSeam_smooth d (innerCollarSeamCoordinates d q)
  rw [← hFq] at hseam0
  have hseam := hseam0.comp q.val hcoord
  apply hseam.congr_of_eventuallyEq
  filter_upwards [(innerRestrictedSourceOpen d).isOpen.mem_nhds q.property] with x hx
  have hF : F x = (⟨x, hx⟩ : innerRestrictedSourceOpen d) := by
    apply Subtype.ext
    dsimp [F, coreOpenRetraction]
    split <;> simp_all
  simp only [Function.comp_apply]
  rw [hF]
  exact (innerCoreCollar_in_seam d ⟨x, hx⟩).symm

private theorem core_smooth_at_interior (x : PuncturedSource d) (hi : (𝓡∂ 2).IsInteriorPoint x) :
    letI := actualCharts d
    ContMDiffAt (𝓡∂ 2) (𝓡 2) ∞ (Completion.surfaceCore d) x := by
  letI := actualCharts d
  letI := actualManifold d
  let P := interiorAtlasData 2 (PuncturedSource d)
  letI := P.charts
  letI := P.manifold
  let p : InteriorCarrier 2 (PuncturedSource d) := ⟨x, hi⟩
  let c := chartAt (Model 2) p
  have hcp : c p = extChartAt (𝓡∂ 2) x x := P.chart_apply p p
  have hcoord : extChartAt (𝓡∂ 2) x x ∈ c.target := by
    rw [← hcp]
    exact mem_chart_target (Model 2) p
  have hsource : x ∈ (chartAt (EuclideanHalfSpace 2) x).source := mem_chart_source _ _
  have htarget : Completion.surfaceCore d x ∈ (coreInteriorChart d p).source :=
    core_mem_chart_source d p
  apply (contMDiffAt_iff_of_mem_maximalAtlas
    (chart_mem_maximalAtlas (I := 𝓡∂ 2) x) (core_chart_mem_maximal d p) hsource htarget).mpr
  refine ⟨(completion_core_embeddings d).2.1.continuous.continuousAt, ?_⟩
  have heq : ((coreInteriorChart d p).extend (𝓡 2) ∘ Completion.surfaceCore d ∘ (extChartAt (𝓡∂ 2) x).symm) =ᶠ[𝓝 (extChartAt (𝓡∂ 2) x x)] id := by
    filter_upwards [c.open_target.mem_nhds hcoord] with y hy
    have hu : (c.symm y : PuncturedSource d) ∈ (chartAt (EuclideanHalfSpace 2) x).source := by
      have h := c.map_target hy
      rw [P.chart_source p] at h
      exact h
    have hold : (extChartAt (𝓡∂ 2) x).symm y = (c.symm y : PuncturedSource d) := by
      calc
        (extChartAt (𝓡∂ 2) x).symm y =
            (extChartAt (𝓡∂ 2) x).symm (c (c.symm y)) := congrArg _ (c.right_inv hy).symm
        _ = (c.symm y : PuncturedSource d) := by
          rw [P.chart_apply p (c.symm y)]
          exact (extChartAt (𝓡∂ 2) x).left_inv (by simpa [extChartAt_source] using hu)
    simp only [Function.comp_apply, id_eq]
    rw [hold]
    simp only [OpenPartialHomeomorph.extend, modelWithCornersSelf_coe, Function.comp_apply]
    change coreInteriorChart d p (surfaceInteriorMap d (c.symm y)) = y
    rw [coreInteriorChart, OpenPartialHomeomorph.lift_openEmbedding_apply]
    exact c.right_inv hy
  exact (contDiff_id.contDiffAt.congr_of_eventuallyEq heq).contDiffWithinAt

private theorem surfaceCore_smooth :
    letI := actualCharts d
    ContMDiff (𝓡∂ 2) (𝓡 2) ∞ (Completion.surfaceCore d) := by
  letI := actualCharts d
  letI := actualManifold d
  intro x
  rcases originalCore_cover d x with hi | ho | hi
  · exact core_smooth_at_interior d x hi
  · exact outerCore_smooth_at_collar d ⟨x, ho⟩
  · exact innerCore_smooth_at_collar d ⟨x, hi⟩

run_cmd do let e ← IO.getStderr; e.putStrLn "B89:CORE:NOT_PASS"; e.flush
run_cmd do let e ← IO.getStderr; e.putStrLn "B89:ENDS:NOT_PASS"; e.flush

/-- The actual dependent data interface on the literal surface. -/
structure SurfaceSmoothAtlasData where
  charts : ChartedSpace (Model 2) (Completion.Surface d)
  manifold : letI := charts; IsManifold (𝓡 2) ∞ (Completion.Surface d)
  core_smooth : letI := charts; ContMDiff (𝓡∂ 2) (𝓡 2) ∞ (Completion.surfaceCore d)
  outer_seam : letI := charts; IsLocalDiffeomorph Completion.surfaceEndModel (𝓡 2) ∞ (Completion.outerSurfaceSeam d)
  inner_seam : letI := charts; IsLocalDiffeomorph Completion.surfaceEndModel (𝓡 2) ∞ (Completion.innerSurfaceSeam d)
  outer_end : letI := charts; IsLocalDiffeomorph Completion.surfaceEndModel (𝓡 2) ∞ (Completion.outerOpenSurfaceEnd d)
  inner_end : letI := charts; IsLocalDiffeomorph Completion.surfaceEndModel (𝓡 2) ∞ (Completion.innerOpenSurfaceEnd d)
  core_charts : letI := charts; ∀ p : InteriorCarrier 2 (PuncturedSource d),
    coreInteriorChart d p ∈ IsManifold.maximalAtlas (𝓡 2) ∞ (Completion.Surface d)
  outer_charts : letI := charts; ∀ p : Circle × Completion.SeamTime d,
    outerSourceSeamChart d p ∈ IsManifold.maximalAtlas (𝓡 2) ∞ (Completion.Surface d)
  inner_charts : letI := charts; ∀ p : Circle × Completion.SeamTime d,
    innerSourceSeamChart d p ∈ IsManifold.maximalAtlas (𝓡 2) ∞ (Completion.Surface d)

def SurfaceSmoothAtlasSpec (P : SurfaceSmoothAtlasData d) : Prop :=
  letI := P.charts
  letI := P.manifold
  ContMDiff (𝓡∂ 2) (𝓡 2) ∞ (Completion.surfaceCore d) ∧
  IsLocalDiffeomorph Completion.surfaceEndModel (𝓡 2) ∞ (Completion.outerSurfaceSeam d) ∧
  IsLocalDiffeomorph Completion.surfaceEndModel (𝓡 2) ∞ (Completion.innerSurfaceSeam d) ∧
  IsLocalDiffeomorph Completion.surfaceEndModel (𝓡 2) ∞ (Completion.outerOpenSurfaceEnd d) ∧
  IsLocalDiffeomorph Completion.surfaceEndModel (𝓡 2) ∞ (Completion.innerOpenSurfaceEnd d) ∧
  (∀ p : InteriorCarrier 2 (PuncturedSource d), coreInteriorChart d p ∈
    IsManifold.maximalAtlas (𝓡 2) ∞ (Completion.Surface d)) ∧
  (∀ p : Circle × Completion.SeamTime d, outerSourceSeamChart d p ∈
    IsManifold.maximalAtlas (𝓡 2) ∞ (Completion.Surface d)) ∧
  (∀ p : Circle × Completion.SeamTime d, innerSourceSeamChart d p ∈
    IsManifold.maximalAtlas (𝓡 2) ∞ (Completion.Surface d))

private theorem atlasData_satisfies_spec (P : SurfaceSmoothAtlasData d) :
    SurfaceSmoothAtlasSpec d P := by
  exact ⟨P.core_smooth, P.outer_seam, P.inner_seam, P.outer_end, P.inner_end,
    P.core_charts, P.outer_charts, P.inner_charts⟩

/-- Concrete witness built from the three literal families and their proofs. -/
def actualData : SurfaceSmoothAtlasData d := by
  letI := actualCharts d
  letI := actualManifold d
  exact {
    charts := actualCharts d
    manifold := actualManifold d
    core_smooth := surfaceCore_smooth d
    outer_seam := outerSeam_localDiffeomorph d
    inner_seam := innerSeam_localDiffeomorph d
    outer_end := outerEnd_localDiffeomorph d
    inner_end := innerEnd_localDiffeomorph d
    core_charts := core_chart_mem_maximal d
    outer_charts := outer_chart_mem_maximal d
    inner_charts := inner_chart_mem_maximal d
  }

/-- Whole literal chart values bind source, target, forward and inverse together. -/
theorem coreInteriorChart_value (p : InteriorCarrier 2 (PuncturedSource d)) :
    letI := (interiorAtlasData 2 (PuncturedSource d)).charts
    coreInteriorChart d p =
      (chartAt (Model 2) p).lift_openEmbedding (surfaceInteriorMap_open d) := by
  rfl

theorem outerSourceSeamChart_value (p : Circle × Completion.SeamTime d) :
    outerSourceSeamChart d p =
      ((chartAt (ModelProd (Model 1) ℝ) p).trans
        productToModel2.toHomeomorph.toOpenPartialHomeomorph).lift_openEmbedding
          (completion_seam_open_embeddings d).2.2.1 := by
  rfl

theorem innerSourceSeamChart_value (p : Circle × Completion.SeamTime d) :
    innerSourceSeamChart d p =
      ((chartAt (ModelProd (Model 1) ℝ) p).trans
        productToModel2.toHomeomorph.toOpenPartialHomeomorph).lift_openEmbedding
          (completion_seam_open_embeddings d).2.2.2 := by
  rfl

/-- The witness's complete dependent constructor, before classical choice. -/
theorem actualData_value :
    actualData d = (by
      letI := actualCharts d
      letI := actualManifold d
      exact {
        charts := actualCharts d
        manifold := actualManifold d
        core_smooth := surfaceCore_smooth d
        outer_seam := outerSeam_localDiffeomorph d
        inner_seam := innerSeam_localDiffeomorph d
        outer_end := outerEnd_localDiffeomorph d
        inner_end := innerEnd_localDiffeomorph d
        core_charts := core_chart_mem_maximal d
        outer_charts := outer_chart_mem_maximal d
        inner_charts := inner_chart_mem_maximal d
      } : SurfaceSmoothAtlasData d) := by
  rfl

theorem surfaceSmoothAtlasExists : ∀ {K : Representative} (d : ImmersedDisk K),
    Nonempty (SurfaceSmoothAtlasData d) := by
  intro K d
  exact ⟨actualData d⟩

def surfaceSmoothAtlasData : ∀ {K : Representative} (d : ImmersedDisk K),
    SurfaceSmoothAtlasData d := fun {K} d => Classical.choice (surfaceSmoothAtlasExists d)

theorem surfaceSmoothAtlas_spec : ∀ {K : Representative} (d : ImmersedDisk K),
    SurfaceSmoothAtlasSpec d (surfaceSmoothAtlasData d) := by
  intro K d
  exact atlasData_satisfies_spec d (surfaceSmoothAtlasData d)

theorem surfaceSmoothAtlas_full_value : ∀ {K : Representative} (d : ImmersedDisk K),
    surfaceSmoothAtlasData d = Classical.choice (surfaceSmoothAtlasExists d) := by
  intro K d
  rfl

run_cmd do let e ← IO.getStderr; e.putStrLn "B89:WHOLE:NOT_PASS"; e.flush
run_cmd do let e ← IO.getStderr; e.putStrLn "B89:SOURCE_EOF:NOT_PASS"; e.flush
end KnotHolonomy.ProofExecution20261113.CompletionSourceSmoothAtlas
