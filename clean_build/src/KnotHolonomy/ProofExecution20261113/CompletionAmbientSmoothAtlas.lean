import KnotHolonomy.ProofExecution20261113.InteriorManifoldCharting
import KnotHolonomy.ProofExecution20261113.CompletionSeamTopology
import KnotHolonomy.Dots.Development.ImmersedCobordism.GlobalCollarDiffeomorphisms
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Mathlib.Geometry.Manifold.ContMDiff.Atlas

/-! Unregistered, uncompiled B79 whole proof-body draft. All apparent proofs
remain unverified; neither Lean kernel success nor qualified B78 supply is claimed. -/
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

namespace KnotHolonomy.ProofExecution20261113.CompletionAmbientSmoothAtlas
run_cmd do let e ← IO.getStderr; e.putStrLn "B79:BEGIN:NOT_PASS"; e.flush

/-- Ordered coordinates, with no assertion that the product norm is Euclidean. -/
def productToModel4 : (Model 3 × ℝ) ≃L[ℝ] Model 4 :=
  ((ContinuousLinearEquiv.refl ℝ (Model 3)).prodCongr
    (PiLp.equivOfUnique 2 ℝ (fun _ : Fin 1 => ℝ)).symm).trans
      (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := 3) (m := 1)).symm

run_cmd do let e ← IO.getStderr; e.putStrLn "B79:COORDINATES:NOT_PASS"; e.flush

local instance : Fact (Module.finrank ℝ E4 = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
variable {K : Representative} (d : ImmersedDisk K)

/-- The underlying point is unchanged; both subtypes retain the original topology. -/
def interiorToComplement :
    InteriorCarrier 4 (GlobalBlowup d) ≃ₜ
      {x : GlobalBlowup d // x ∉ Completion.AmbientBoundary d} where
  toFun p := ⟨p.val, ((𝓡∂ 4).isInteriorPoint_iff_not_isBoundaryPoint p.val).mp p.property⟩
  invFun p := ⟨p.val, ((𝓡∂ 4).isInteriorPoint_iff_not_isBoundaryPoint p.val).mpr p.property⟩
  left_inv p := Subtype.ext rfl
  right_inv p := Subtype.ext rfl
  continuous_toFun := continuous_subtype_val.subtype_mk _
  continuous_invFun := continuous_subtype_val.subtype_mk _

def ambientInteriorMap (p : InteriorCarrier 4 (GlobalBlowup d)) : Completion.Ambient d :=
  Completion.ambientCore d p.val

theorem ambientInteriorMap_open : IsOpenEmbedding (ambientInteriorMap d) := by
  have h := ((completion_core_embeddings d).2.2.1).comp (interiorToComplement d).isOpenEmbedding
  exact h

/-- These charts refer to the fixed B78 package, pending actual qualification. -/
def coreInteriorChart (p : InteriorCarrier 4 (GlobalBlowup d)) :
    OpenPartialHomeomorph (Completion.Ambient d) (Model 4) := by
  letI := (interiorAtlasData 4 (GlobalBlowup d)).charts
  exact (chartAt (Model 4) p).lift_openEmbedding (ambientInteriorMap_open d)

def outerSeamChart (p : UnitS3 × Completion.SeamTime d) :
    OpenPartialHomeomorph (Completion.Ambient d) (Model 4) :=
  ((chartAt (ModelProd (Model 3) ℝ) p).trans productToModel4.toHomeomorph.toOpenPartialHomeomorph).lift_openEmbedding
    (completion_seam_open_embeddings d).1

def innerSeamChart (p : UnitS3 × Completion.SeamTime d) :
    OpenPartialHomeomorph (Completion.Ambient d) (Model 4) :=
  ((chartAt (ModelProd (Model 3) ℝ) p).trans productToModel4.toHomeomorph.toOpenPartialHomeomorph).lift_openEmbedding
    (completion_seam_open_embeddings d).2.1

run_cmd do let e ← IO.getStderr; e.putStrLn "B79:CHARTS:NOT_PASS"; e.flush

/-- The three prescribed families, indexed without choosing a new carrier. -/
private abbrev ChartIndex := InteriorCarrier 4 (GlobalBlowup d) ⊕
  ((UnitS3 × Completion.SeamTime d) ⊕ (UnitS3 × Completion.SeamTime d))

private def indexedChart : ChartIndex d → OpenPartialHomeomorph (Completion.Ambient d) (Model 4)
  | .inl p => coreInteriorChart d p
  | .inr (.inl p) => outerSeamChart d p
  | .inr (.inr p) => innerSeamChart d p

private theorem core_mem_chart_source (p : InteriorCarrier 4 (GlobalBlowup d)) :
    ambientInteriorMap d p ∈ (coreInteriorChart d p).source := by
  letI := (interiorAtlasData 4 (GlobalBlowup d)).charts
  rw [coreInteriorChart, OpenPartialHomeomorph.lift_openEmbedding_source]
  exact ⟨p, mem_chart_source (Model 4) p, rfl⟩

private theorem outer_mem_chart_source (p : UnitS3 × Completion.SeamTime d) :
    Completion.outerSeam d p ∈ (outerSeamChart d p).source := by
  rw [outerSeamChart, OpenPartialHomeomorph.lift_openEmbedding_source]
  refine ⟨p, ?_, rfl⟩
  simp [OpenPartialHomeomorph.trans_source, mem_chart_source]

private theorem inner_mem_chart_source (p : UnitS3 × Completion.SeamTime d) :
    Completion.innerSeam d p ∈ (innerSeamChart d p).source := by
  rw [innerSeamChart, OpenPartialHomeomorph.lift_openEmbedding_source]
  refine ⟨p, ?_, rfl⟩
  simp [OpenPartialHomeomorph.trans_source, mem_chart_source]

private theorem chart_cover (q : Completion.Ambient d) :
    ∃ i : ChartIndex d, q ∈ (indexedChart d i).source := by
  rcases (completion_chart_cover d).1 q with h | h | h
  · obtain ⟨p, hp, rfl⟩ := h
    let p' : InteriorCarrier 4 (GlobalBlowup d) :=
      ⟨p, ((𝓡∂ 4).isInteriorPoint_iff_not_isBoundaryPoint p).mpr hp⟩
    exact ⟨.inl p', core_mem_chart_source d p'⟩
  · obtain ⟨p, rfl⟩ := h
    exact ⟨.inr (.inl p), outer_mem_chart_source d p⟩
  · obtain ⟨p, rfl⟩ := h
    exact ⟨.inr (.inr p), inner_mem_chart_source d p⟩

private def chartIndexAt (q : Completion.Ambient d) : ChartIndex d :=
  Classical.choose (chart_cover d q)

private def ambientCharts : ChartedSpace (Model 4) (Completion.Ambient d) where
  atlas := Set.range (indexedChart d)
  chartAt q := indexedChart d (chartIndexAt d q)
  mem_chart_source q := Classical.choose_spec (chart_cover d q)
  chart_mem_atlas q := ⟨chartIndexAt d q, rfl⟩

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
/-- Opposite signed seam images are disjoint, including the two zero slices. -/
private theorem seam_ranges_disjoint :
    Disjoint (range (Completion.outerSeam d)) (range (Completion.innerSeam d)) := by
  apply Set.disjoint_left.mpr
  rintro x ⟨a, rfl⟩ ⟨b, hab⟩
  by_cases ha : (a.2 : ℝ) ≤ 0
  · by_cases hb : (b.2 : ℝ) ≤ 0
    · simp only [Completion.outerSeam, dif_pos ha, Completion.innerSeam, dif_pos hb] at hab
      have he := ((completion_core_embeddings d).1.injective hab)
      exact (Set.disjoint_left.mp (global_collar_ranges_disjoint d))
        ⟨(a.1, Completion.compactSeamTime d a.2 ha), rfl⟩
        ⟨(b.1, Completion.compactSeamTime d b.2 hb), he⟩
    · simp only [Completion.outerSeam, dif_pos ha, Completion.innerSeam, dif_neg hb] at hab
      change Completion.endMap (Completion.AmbientBoundary d)
        (Completion.innerBoundary d b.1, ⟨(b.2 : ℝ), le_of_lt (lt_of_not_ge hb)⟩) =
        Completion.core (Completion.AmbientBoundary d)
          (globalOuterCollar d (a.1, Completion.compactSeamTime d a.2 ha)) at hab
      have ht := (core_eq_end_iff (Completion.AmbientBoundary d) _ _).mp hab.symm |>.2
      have ht' := congrArg Subtype.val ht
      exact (not_le_of_gt (lt_of_not_ge hb)) (by simpa [Completion.endTimeZero] using le_of_eq ht')
  · by_cases hb : (b.2 : ℝ) ≤ 0
    · simp only [Completion.outerSeam, dif_neg ha, Completion.innerSeam, dif_pos hb] at hab
      change Completion.core (Completion.AmbientBoundary d)
          (globalInnerCollar d (b.1, Completion.compactSeamTime d b.2 hb)) =
        Completion.endMap (Completion.AmbientBoundary d)
          (Completion.outerBoundary d a.1, ⟨(a.2 : ℝ), le_of_lt (lt_of_not_ge ha)⟩) at hab
      have ht := (core_eq_end_iff (Completion.AmbientBoundary d) _ _).mp hab |>.2
      have ht' := congrArg Subtype.val ht
      exact (not_le_of_gt (lt_of_not_ge ha)) (by simpa [Completion.endTimeZero] using le_of_eq ht')
    · simp only [Completion.outerSeam, dif_neg ha, Completion.innerSeam, dif_neg hb] at hab
      change Completion.endMap (Completion.AmbientBoundary d)
          (Completion.innerBoundary d b.1, ⟨(b.2 : ℝ), le_of_lt (lt_of_not_ge hb)⟩) =
        Completion.endMap (Completion.AmbientBoundary d)
          (Completion.outerBoundary d a.1, ⟨(a.2 : ℝ), le_of_lt (lt_of_not_ge ha)⟩) at hab
      have he := (end_eq_end_iff (Completion.AmbientBoundary d) _ _).mp hab
      have hs := congrArg (fun p : Completion.AmbientBoundary d × Completion.EndTime => p.1.val) he
      exact (Set.disjoint_left.mp (global_collar_ranges_disjoint d))
        ⟨(a.1, globalCollarTimeZero d), rfl⟩
        ⟨(b.1, globalCollarTimeZero d), hs⟩
/-- The only core-interior / seam overlaps occur at strictly negative time. -/
private theorem outer_core_overlap_negative
    (u : InteriorCarrier 4 (GlobalBlowup d)) (a : UnitS3 × Completion.SeamTime d)
    (h : ambientInteriorMap d u = Completion.outerSeam d a) : (a.2 : ℝ) < 0 := by
  by_cases ht : (a.2 : ℝ) ≤ 0
  · have he : Completion.ambientCore d u.val = Completion.ambientCore d
        (globalOuterCollar d (a.1, Completion.compactSeamTime d a.2 ht)) := by
      simpa [ambientInteriorMap, Completion.outerSeam, dif_pos ht] using h
    have hv := (completion_core_embeddings d).1.injective he
    have hn : ¬(𝓡∂ 4).IsBoundaryPoint u.val :=
      ((𝓡∂ 4).isInteriorPoint_iff_not_isBoundaryPoint u.val).mp u.property
    have hz : (a.2 : ℝ) ≠ 0 := by
      intro hzero
      apply hn
      rw [hv, globalOuterCollar_boundary_iff_zero]
      simp [Completion.compactSeamTime, hzero]
    exact lt_of_le_of_ne ht hz
  · have he : Completion.core (Completion.AmbientBoundary d) u.val =
        Completion.endMap (Completion.AmbientBoundary d)
          (Completion.outerBoundary d a.1, ⟨(a.2 : ℝ), le_of_lt (lt_of_not_ge ht)⟩) := by
      simpa [ambientInteriorMap, Completion.outerSeam, dif_neg ht,
        Completion.ambientCore, Completion.outerEnd, Completion.ambientEnd] using h
    have htzero := (core_eq_end_iff (Completion.AmbientBoundary d) _ _).mp he |>.2
    have htzero' := congrArg Subtype.val htzero
    have : (a.2 : ℝ) = 0 := by simpa [Completion.endTimeZero] using htzero'
    exact False.elim (ht (le_of_eq this))

private theorem inner_core_overlap_negative
    (u : InteriorCarrier 4 (GlobalBlowup d)) (a : UnitS3 × Completion.SeamTime d)
    (h : ambientInteriorMap d u = Completion.innerSeam d a) : (a.2 : ℝ) < 0 := by
  by_cases ht : (a.2 : ℝ) ≤ 0
  · have he : Completion.ambientCore d u.val = Completion.ambientCore d
        (globalInnerCollar d (a.1, Completion.compactSeamTime d a.2 ht)) := by
      simpa [ambientInteriorMap, Completion.innerSeam, dif_pos ht] using h
    have hv := (completion_core_embeddings d).1.injective he
    have hn : ¬(𝓡∂ 4).IsBoundaryPoint u.val :=
      ((𝓡∂ 4).isInteriorPoint_iff_not_isBoundaryPoint u.val).mp u.property
    have hz : (a.2 : ℝ) ≠ 0 := by
      intro hzero
      apply hn
      rw [hv, globalInnerCollar_boundary_iff_zero]
      simp [Completion.compactSeamTime, hzero]
    exact lt_of_le_of_ne ht hz
  · have he : Completion.core (Completion.AmbientBoundary d) u.val =
        Completion.endMap (Completion.AmbientBoundary d)
          (Completion.innerBoundary d a.1, ⟨(a.2 : ℝ), le_of_lt (lt_of_not_ge ht)⟩) := by
      simpa [ambientInteriorMap, Completion.innerSeam, dif_neg ht,
        Completion.ambientCore, Completion.innerEndMap, Completion.ambientEnd] using h
    have htzero := (core_eq_end_iff (Completion.AmbientBoundary d) _ _).mp he |>.2
    have htzero' := congrArg Subtype.val htzero
    have : (a.2 : ℝ) = 0 := by simpa [Completion.endTimeZero] using htzero'
    exact False.elim (ht (le_of_eq this))
/-- Actual negative seam domain, with the original signed time unchanged. -/
private abbrev NegativeSeam := {a : UnitS3 × Completion.SeamTime d // (a.2 : ℝ) < 0}

/-- The strict-negative locus is open in the actual whole signed seam. -/
private def negativeSeamOpen : TopologicalSpace.Opens (UnitS3 × Completion.SeamTime d) :=
  ⟨{a | (a.2 : ℝ) < 0},
    (isOpen_Iio : IsOpen (Iio (0 : ℝ))).preimage
      (continuous_subtype_val.comp continuous_snd)⟩

private local instance negativeSeam_chartedSpace :
    ChartedSpace (ModelProd (Model 3) ℝ) (NegativeSeam d) :=
  inferInstanceAs (ChartedSpace (ModelProd (Model 3) ℝ) (negativeSeamOpen d))

private local instance negativeSeam_manifold :
    IsManifold Completion.ambientEndModel ∞ (NegativeSeam d) :=
  inferInstanceAs (IsManifold Completion.ambientEndModel ∞ (negativeSeamOpen d))
private def negativeCollarMap (a : NegativeSeam d) :
    UnitS3 × CollarTime (globalCollarWidth d) :=
  (a.val.1, Completion.compactSeamTime d a.val.2 (le_of_lt a.property))

/-- Original width and signed time are retained in this smooth collar map. -/
private theorem negativeCollarMap_smooth :
    ContMDiff Completion.ambientEndModel sphereCollarModel ∞ (negativeCollarMap d) := by
  have hsub : ContMDiff Completion.ambientEndModel Completion.ambientEndModel ∞
      (fun a : NegativeSeam d => a.val) := by
    exact contMDiff_subtype_val (U := negativeSeamOpen d)
  have hs : ContMDiff Completion.ambientEndModel (𝓡 3) ∞
      (fun a : NegativeSeam d => a.val.1) := hsub.fst
  have hv : ContMDiff Completion.ambientEndModel 𝓘(ℝ, ℝ) ∞
      (fun a : NegativeSeam d => -(a.val.2 : ℝ)) := by
    have htime : ContMDiff Completion.ambientEndModel 𝓘(ℝ, ℝ) ∞
        (fun a : NegativeSeam d => (a.val.2 : ℝ)) :=
      (contMDiff_subtype_val (U := Completion.seamTimeOpen d)).comp hsub.snd
    exact htime.neg
  have ht : ContMDiff Completion.ambientEndModel (𝓡∂ 1) ∞
      (fun a : NegativeSeam d => Completion.compactSeamTime d a.val.2 (le_of_lt a.property)) := by
    rw [ContMDiff.iff_comp_isImmersionOfComplement
      (collarTime_value_isImmersionOfComplement (globalCollarWidth d))]
    constructor
    · apply continuous_induced_rng.mpr
      exact ((continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)).neg)
    · exact hv
  exact hs.prodMk ht

private def outerNegativeCore (a : NegativeSeam d) : InteriorCarrier 4 (GlobalBlowup d) :=
  ⟨globalOuterCollar d (a.val.1, Completion.compactSeamTime d a.val.2 (le_of_lt a.property)), by
    apply ((𝓡∂ 4).isInteriorPoint_iff_not_isBoundaryPoint _).mpr
    rw [globalOuterCollar_boundary_iff_zero]
    change -(a.val.2 : ℝ) ≠ 0
    exact neg_ne_zero.mpr (ne_of_lt a.property)⟩

private def innerNegativeCore (a : NegativeSeam d) : InteriorCarrier 4 (GlobalBlowup d) :=
  ⟨globalInnerCollar d (a.val.1, Completion.compactSeamTime d a.val.2 (le_of_lt a.property)), by
    apply ((𝓡∂ 4).isInteriorPoint_iff_not_isBoundaryPoint _).mpr
    rw [globalInnerCollar_boundary_iff_zero]
    change -(a.val.2 : ℝ) ≠ 0
    exact neg_ne_zero.mpr (ne_of_lt a.property)⟩

private theorem outer_negative_core_val_smooth :
    ContMDiff Completion.ambientEndModel (𝓡∂ 4) ∞
      (fun a : NegativeSeam d => (outerNegativeCore d a : GlobalBlowup d)) := by
  exact (globalOuterCollar_smooth d).comp (negativeCollarMap_smooth d)

private theorem inner_negative_core_val_smooth :
    ContMDiff Completion.ambientEndModel (𝓡∂ 4) ∞
      (fun a : NegativeSeam d => (innerNegativeCore d a : GlobalBlowup d)) := by
  exact (globalInnerCollar_smooth d).comp (negativeCollarMap_smooth d)
private theorem outer_negative_identification (a : NegativeSeam d) :
    ambientInteriorMap d (outerNegativeCore d a) = Completion.outerSeam d a.val := by
  simp [ambientInteriorMap, outerNegativeCore, Completion.outerSeam, le_of_lt a.property]

private theorem inner_negative_identification (a : NegativeSeam d) :
    ambientInteriorMap d (innerNegativeCore d a) = Completion.innerSeam d a.val := by
  simp [ambientInteriorMap, innerNegativeCore, Completion.innerSeam, le_of_lt a.property]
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

private def collarToSeam (w : UnitS3 × CollarTime (globalCollarWidth d)) :
    UnitS3 × Completion.SeamTime d := (w.1, negativeTime d w.2)

private theorem collarToSeam_smooth :
    ContMDiff sphereCollarModel Completion.ambientEndModel ∞ (collarToSeam d) := by
  have hs : ContMDiff sphereCollarModel (𝓡 3) ∞
      (fun w : UnitS3 × CollarTime (globalCollarWidth d) => w.1) := contMDiff_fst
  have ht : ContMDiff sphereCollarModel 𝓘(ℝ, ℝ) ∞
      (fun w : UnitS3 × CollarTime (globalCollarWidth d) => negativeTime d w.2) :=
    (negativeTime_subtype_smooth d).comp contMDiff_snd
  exact hs.prodMk ht

private def outerCollarSeamCoordinates (q : globalOuterCollarOpen d) :
    UnitS3 × Completion.SeamTime d :=
  collarToSeam d ((globalOuterCollarHomeomorph d).symm q)

private def innerCollarSeamCoordinates (q : globalInnerCollarOpen d) :
    UnitS3 × Completion.SeamTime d :=
  collarToSeam d ((globalInnerCollarHomeomorph d).symm q)

private theorem outerCollarSeamCoordinates_smooth :
    ContMDiff (𝓡∂ 4) Completion.ambientEndModel ∞ (outerCollarSeamCoordinates d) :=
  (collarToSeam_smooth d).comp (globalOuterCollar_inverse_smooth d)

private theorem innerCollarSeamCoordinates_smooth :
    ContMDiff (𝓡∂ 4) Completion.ambientEndModel ∞ (innerCollarSeamCoordinates d) :=
  (collarToSeam_smooth d).comp (globalInnerCollar_inverse_smooth d)
private theorem outer_collar_in_seam
    (w : UnitS3 × CollarTime (globalCollarWidth d)) :
    Completion.outerSeam d (w.1, negativeTime d w.2) =
      Completion.ambientCore d (globalOuterCollar d w) := by
  have ht : -((w.2 : CollarTime (globalCollarWidth d)) : ℝ) ≤ 0 :=
    neg_nonpos.mpr w.2.property.1
  simp [Completion.outerSeam, negativeTime, Completion.compactSeamTime, ht]

private theorem inner_collar_in_seam
    (w : UnitS3 × CollarTime (globalCollarWidth d)) :
    Completion.innerSeam d (w.1, negativeTime d w.2) =
      Completion.ambientCore d (globalInnerCollar d w) := by
  have ht : -((w.2 : CollarTime (globalCollarWidth d)) : ℝ) ≤ 0 :=
    neg_nonpos.mpr w.2.property.1
  simp [Completion.innerSeam, negativeTime, Completion.compactSeamTime, ht]

/-- Every original core point is interior or lies in one of the original
collar opens; in particular no boundary point is omitted. -/
private theorem originalCore_cover (x : GlobalBlowup d) :
    (𝓡∂ 4).IsInteriorPoint x ∨ x ∈ globalOuterCollarOpen d ∨ x ∈ globalInnerCollarOpen d := by
  by_cases hi : (𝓡∂ 4).IsInteriorPoint x
  · exact Or.inl hi
  · have hb : x ∈ (𝓡∂ 4).boundary (GlobalBlowup d) := by
      change (𝓡∂ 4).IsBoundaryPoint x
      exact ((𝓡∂ 4).isBoundaryPoint_iff_not_isInteriorPoint x).mpr hi
    rw [global_boundary_collar_ends d] at hb
    rcases hb with ⟨s, hs⟩ | ⟨s, hs⟩
    · exact Or.inr (Or.inl ⟨(s, globalCollarTimeZero d), hs⟩)
    · exact Or.inr (Or.inr ⟨(s, globalCollarTimeZero d), hs⟩)
private theorem outerCoreCollar_in_seam (q : globalOuterCollarOpen d) :
    Completion.outerSeam d (outerCollarSeamCoordinates d q) =
      Completion.ambientCore d q.val := by
  rw [outerCollarSeamCoordinates, collarToSeam, outer_collar_in_seam]
  congr 1
  exact congrArg Subtype.val ((globalOuterCollarHomeomorph d).apply_symm_apply q)

private theorem innerCoreCollar_in_seam (q : globalInnerCollarOpen d) :
    Completion.innerSeam d (innerCollarSeamCoordinates d q) =
      Completion.ambientCore d q.val := by
  rw [innerCollarSeamCoordinates, collarToSeam, inner_collar_in_seam]
  congr 1
  exact congrArg Subtype.val ((globalInnerCollarHomeomorph d).apply_symm_apply q)
/-- Restrict the original collar to the actual B78 interior carrier. -/
private def outerInteriorOpen : TopologicalSpace.Opens (InteriorCarrier 4 (GlobalBlowup d)) :=
  ⟨{u | u.val ∈ globalOuterCollarOpen d},
    (globalOuterCollarOpen d).isOpen.preimage continuous_subtype_val⟩

private def innerInteriorOpen : TopologicalSpace.Opens (InteriorCarrier 4 (GlobalBlowup d)) :=
  ⟨{u | u.val ∈ globalInnerCollarOpen d},
    (globalInnerCollarOpen d).isOpen.preimage continuous_subtype_val⟩

private def outerInteriorToCollar (u : outerInteriorOpen d) : globalOuterCollarOpen d :=
  ⟨u.val.val, u.property⟩

private def innerInteriorToCollar (u : innerInteriorOpen d) : globalInnerCollarOpen d :=
  ⟨u.val.val, u.property⟩

private theorem outerInteriorToCollar_smooth :
    letI := (interiorAtlasData 4 (GlobalBlowup d)).charts
    letI := (interiorAtlasData 4 (GlobalBlowup d)).manifold
    ContMDiff (𝓡 4) (𝓡∂ 4) ∞ (outerInteriorToCollar d) := by
  letI := (interiorAtlasData 4 (GlobalBlowup d)).charts
  letI := (interiorAtlasData 4 (GlobalBlowup d)).manifold
  apply (ContMDiff.subtypeVal_comp_iff (globalOuterCollarOpen d) _).mp
  exact (interiorAtlasData 4 (GlobalBlowup d)).inclusion_smooth.comp
    (contMDiff_subtype_val (U := outerInteriorOpen d))

private theorem innerInteriorToCollar_smooth :
    letI := (interiorAtlasData 4 (GlobalBlowup d)).charts
    letI := (interiorAtlasData 4 (GlobalBlowup d)).manifold
    ContMDiff (𝓡 4) (𝓡∂ 4) ∞ (innerInteriorToCollar d) := by
  letI := (interiorAtlasData 4 (GlobalBlowup d)).charts
  letI := (interiorAtlasData 4 (GlobalBlowup d)).manifold
  apply (ContMDiff.subtypeVal_comp_iff (globalInnerCollarOpen d) _).mp
  exact (interiorAtlasData 4 (GlobalBlowup d)).inclusion_smooth.comp
    (contMDiff_subtype_val (U := innerInteriorOpen d))

private def outerInteriorSeamCoordinates (u : outerInteriorOpen d) :
    UnitS3 × Completion.SeamTime d := outerCollarSeamCoordinates d (outerInteriorToCollar d u)

private def innerInteriorSeamCoordinates (u : innerInteriorOpen d) :
    UnitS3 × Completion.SeamTime d := innerCollarSeamCoordinates d (innerInteriorToCollar d u)

private theorem outerInteriorSeamCoordinates_smooth :
    letI := (interiorAtlasData 4 (GlobalBlowup d)).charts
    letI := (interiorAtlasData 4 (GlobalBlowup d)).manifold
    ContMDiff (𝓡 4) Completion.ambientEndModel ∞ (outerInteriorSeamCoordinates d) := by
  letI := (interiorAtlasData 4 (GlobalBlowup d)).charts
  letI := (interiorAtlasData 4 (GlobalBlowup d)).manifold
  exact (outerCollarSeamCoordinates_smooth d).comp (outerInteriorToCollar_smooth d)

private theorem innerInteriorSeamCoordinates_smooth :
    letI := (interiorAtlasData 4 (GlobalBlowup d)).charts
    letI := (interiorAtlasData 4 (GlobalBlowup d)).manifold
    ContMDiff (𝓡 4) Completion.ambientEndModel ∞ (innerInteriorSeamCoordinates d) := by
  letI := (interiorAtlasData 4 (GlobalBlowup d)).charts
  letI := (interiorAtlasData 4 (GlobalBlowup d)).manifold
  exact (innerCollarSeamCoordinates_smooth d).comp (innerInteriorToCollar_smooth d)

private theorem outerInteriorSeamCoordinates_identification (u : outerInteriorOpen d) :
    Completion.outerSeam d (outerInteriorSeamCoordinates d u) = ambientInteriorMap d u.val :=
  outerCoreCollar_in_seam d (outerInteriorToCollar d u)

private theorem innerInteriorSeamCoordinates_identification (u : innerInteriorOpen d) :
    Completion.innerSeam d (innerInteriorSeamCoordinates d u) = ambientInteriorMap d u.val :=
  innerCoreCollar_in_seam d (innerInteriorToCollar d u)
/-- On any actual interior/seam overlap, the interior point belongs to the
original corresponding collar open, and its smooth inverse coordinate is the
unique original seam point. -/
private theorem outer_overlap_collar_membership
    (u : InteriorCarrier 4 (GlobalBlowup d)) (a : UnitS3 × Completion.SeamTime d)
    (h : ambientInteriorMap d u = Completion.outerSeam d a) : u.val ∈ globalOuterCollarOpen d := by
  have ht := outer_core_overlap_negative d u a h
  refine ⟨(a.1, Completion.compactSeamTime d a.2 (le_of_lt ht)), ?_⟩
  have he : Completion.ambientCore d u.val = Completion.ambientCore d
      (globalOuterCollar d (a.1, Completion.compactSeamTime d a.2 (le_of_lt ht))) := by
    simpa [ambientInteriorMap, Completion.outerSeam, le_of_lt ht] using h
  exact ((completion_core_embeddings d).1.injective he).symm

private theorem inner_overlap_collar_membership
    (u : InteriorCarrier 4 (GlobalBlowup d)) (a : UnitS3 × Completion.SeamTime d)
    (h : ambientInteriorMap d u = Completion.innerSeam d a) : u.val ∈ globalInnerCollarOpen d := by
  have ht := inner_core_overlap_negative d u a h
  refine ⟨(a.1, Completion.compactSeamTime d a.2 (le_of_lt ht)), ?_⟩
  have he : Completion.ambientCore d u.val = Completion.ambientCore d
      (globalInnerCollar d (a.1, Completion.compactSeamTime d a.2 (le_of_lt ht))) := by
    simpa [ambientInteriorMap, Completion.innerSeam, le_of_lt ht] using h
  exact ((completion_core_embeddings d).1.injective he).symm

private theorem outer_overlap_inverse
    (u : InteriorCarrier 4 (GlobalBlowup d)) (a : UnitS3 × Completion.SeamTime d)
    (h : ambientInteriorMap d u = Completion.outerSeam d a) :
    outerInteriorSeamCoordinates d ⟨u, outer_overlap_collar_membership d u a h⟩ = a := by
  apply (completion_seam_open_embeddings d).1.injective
  rw [outerInteriorSeamCoordinates_identification]
  exact h

private theorem inner_overlap_inverse
    (u : InteriorCarrier 4 (GlobalBlowup d)) (a : UnitS3 × Completion.SeamTime d)
    (h : ambientInteriorMap d u = Completion.innerSeam d a) :
    innerInteriorSeamCoordinates d ⟨u, inner_overlap_collar_membership d u a h⟩ = a := by
  apply (completion_seam_open_embeddings d).2.1.injective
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

private def positiveSeamInclusion (p : UnitS3 × Completion.PositiveTime) :
    UnitS3 × Completion.SeamTime d := (p.1, positiveTime d p.2)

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
    ContMDiff Completion.ambientEndModel Completion.ambientEndModel ∞
      (positiveSeamInclusion d) := by
  have hs : ContMDiff Completion.ambientEndModel (𝓡 3) ∞
      (fun p : UnitS3 × Completion.PositiveTime => p.1) := contMDiff_fst
  have ht : ContMDiff Completion.ambientEndModel 𝓘(ℝ, ℝ) ∞
      (fun p : UnitS3 × Completion.PositiveTime => positiveTime d p.2) :=
    (positiveTime_smooth d).comp contMDiff_snd
  exact hs.prodMk ht
private theorem outer_positive_in_seam (p : UnitS3 × Completion.PositiveTime) :
    Completion.outerSeam d (p.1, positiveTime d p.2) = Completion.outerOpenEnd d p := by
  have hp : ¬(p.2 : ℝ) ≤ 0 := not_le_of_gt p.2.property
  simp [Completion.outerSeam, Completion.outerOpenEnd, positiveTime,
    Completion.positiveTimeToEndTime, hp]

private theorem inner_positive_in_seam (p : UnitS3 × Completion.PositiveTime) :
    Completion.innerSeam d (p.1, positiveTime d p.2) = Completion.innerOpenEnd d p := by
  have hp : ¬(p.2 : ℝ) ≤ 0 := not_le_of_gt p.2.property
  simp [Completion.innerSeam, Completion.innerOpenEnd, positiveTime,
    Completion.positiveTimeToEndTime, hp]
/-- Exact forward mixed coordinate formulas in the original half-space chart. -/
private theorem outer_to_core_chart_apply
    (p : InteriorCarrier 4 (GlobalBlowup d)) (a : NegativeSeam d) :
    coreInteriorChart d p (Completion.outerSeam d a.val) =
      extChartAt (𝓡∂ 4) (p : GlobalBlowup d) (outerNegativeCore d a : GlobalBlowup d) := by
  rw [← outer_negative_identification d a]
  letI := (interiorAtlasData 4 (GlobalBlowup d)).charts
  rw [coreInteriorChart, OpenPartialHomeomorph.lift_openEmbedding_apply]
  exact (interiorAtlasData 4 (GlobalBlowup d)).chart_apply p (outerNegativeCore d a)

private theorem inner_to_core_chart_apply
    (p : InteriorCarrier 4 (GlobalBlowup d)) (a : NegativeSeam d) :
    coreInteriorChart d p (Completion.innerSeam d a.val) =
      extChartAt (𝓡∂ 4) (p : GlobalBlowup d) (innerNegativeCore d a : GlobalBlowup d) := by
  rw [← inner_negative_identification d a]
  letI := (interiorAtlasData 4 (GlobalBlowup d)).charts
  rw [coreInteriorChart, OpenPartialHomeomorph.lift_openEmbedding_apply]
  exact (interiorAtlasData 4 (GlobalBlowup d)).chart_apply p (innerNegativeCore d a)

private theorem outer_inner_transition (p q : UnitS3 × Completion.SeamTime d) :
    ContDiffOn ℝ ∞ ((outerSeamChart d p).symm ≫ₕ innerSeamChart d q)
      ((outerSeamChart d p).symm ≫ₕ innerSeamChart d q).source := by
  have hempty : ((outerSeamChart d p).symm ≫ₕ innerSeamChart d q).source = ∅ := by
    ext x
    simp only [Set.mem_empty_iff_false, iff_false]
    intro hx
    have hin : (outerSeamChart d p).symm x ∈ (innerSeamChart d q).source := hx.2
    have hout : (outerSeamChart d p).symm x ∈ range (Completion.outerSeam d) := by
      exact ⟨((chartAt (ModelProd (Model 3) ℝ) p).trans productToModel4.toHomeomorph.toOpenPartialHomeomorph).symm x, rfl⟩
    have hin' : (outerSeamChart d p).symm x ∈ range (Completion.innerSeam d) := by
      rw [innerSeamChart, OpenPartialHomeomorph.lift_openEmbedding_source] at hin
      rcases hin with ⟨v, hv, he⟩
      exact ⟨v, he⟩
    exact (Set.disjoint_left.mp (seam_ranges_disjoint d)) hout hin'
  rw [hempty]
  exact contDiffOn_empty

private theorem inner_outer_transition (p q : UnitS3 × Completion.SeamTime d) :
    ContDiffOn ℝ ∞ ((innerSeamChart d p).symm ≫ₕ outerSeamChart d q)
      ((innerSeamChart d p).symm ≫ₕ outerSeamChart d q).source := by
  have hempty : ((innerSeamChart d p).symm ≫ₕ outerSeamChart d q).source = ∅ := by
    ext x
    simp only [Set.mem_empty_iff_false, iff_false]
    intro hx
    have hout : (innerSeamChart d p).symm x ∈ (outerSeamChart d q).source := hx.2
    have hin : (innerSeamChart d p).symm x ∈ range (Completion.innerSeam d) := by
      exact ⟨((chartAt (ModelProd (Model 3) ℝ) p).trans productToModel4.toHomeomorph.toOpenPartialHomeomorph).symm x, rfl⟩
    have hout' : (innerSeamChart d p).symm x ∈ range (Completion.outerSeam d) := by
      rw [outerSeamChart, OpenPartialHomeomorph.lift_openEmbedding_source] at hout
      rcases hout with ⟨v, hv, he⟩
      exact ⟨v, he⟩
    exact (Set.disjoint_left.mp (seam_ranges_disjoint d)) hout' hin
  rw [hempty]
  exact contDiffOn_empty
/-- The actual core-to-outer mixed transition is the chart expression of the
smooth original collar-inverse map on the true overlap. -/
private theorem core_outer_transition_formula
    (p : InteriorCarrier 4 (GlobalBlowup d)) (q : UnitS3 × Completion.SeamTime d)
    (x : Model 4) (hx : x ∈ ((coreInteriorChart d p).symm ≫ₕ outerSeamChart d q).source) :
    letI := (interiorAtlasData 4 (GlobalBlowup d)).charts
    ∃ v : outerInteriorOpen d,
      v.val = (chartAt (Model 4) p).symm x ∧
      ((coreInteriorChart d p).symm ≫ₕ outerSeamChart d q) x =
        productToModel4 (chartAt (ModelProd (Model 3) ℝ) q (outerInteriorSeamCoordinates d v)) := by
  letI := (interiorAtlasData 4 (GlobalBlowup d)).charts
  let u : InteriorCarrier 4 (GlobalBlowup d) := (chartAt (Model 4) p).symm x
  have hx' : (coreInteriorChart d p).symm x ∈ (outerSeamChart d q).source := hx.2
  rw [outerSeamChart, OpenPartialHomeomorph.lift_openEmbedding_source] at hx'
  rcases hx' with ⟨a, ha, he⟩
  have he' : ambientInteriorMap d u = Completion.outerSeam d a := by
    simpa [coreInteriorChart, u] using he.symm
  let v : outerInteriorOpen d := ⟨u, outer_overlap_collar_membership d u a he'⟩
  refine ⟨v, rfl, ?_⟩
  have hv : outerInteriorSeamCoordinates d v = a := outer_overlap_inverse d u a he'
  rw [OpenPartialHomeomorph.trans_apply]
  change outerSeamChart d q (ambientInteriorMap d u) = _
  rw [he', ← hv]
  simp [outerSeamChart, OpenPartialHomeomorph.lift_openEmbedding_apply,
    OpenPartialHomeomorph.trans_apply]

private theorem core_inner_transition_formula
    (p : InteriorCarrier 4 (GlobalBlowup d)) (q : UnitS3 × Completion.SeamTime d)
    (x : Model 4) (hx : x ∈ ((coreInteriorChart d p).symm ≫ₕ innerSeamChart d q).source) :
    letI := (interiorAtlasData 4 (GlobalBlowup d)).charts
    ∃ v : innerInteriorOpen d,
      v.val = (chartAt (Model 4) p).symm x ∧
      ((coreInteriorChart d p).symm ≫ₕ innerSeamChart d q) x =
        productToModel4 (chartAt (ModelProd (Model 3) ℝ) q (innerInteriorSeamCoordinates d v)) := by
  letI := (interiorAtlasData 4 (GlobalBlowup d)).charts
  let u : InteriorCarrier 4 (GlobalBlowup d) := (chartAt (Model 4) p).symm x
  have hx' : (coreInteriorChart d p).symm x ∈ (innerSeamChart d q).source := hx.2
  rw [innerSeamChart, OpenPartialHomeomorph.lift_openEmbedding_source] at hx'
  rcases hx' with ⟨a, ha, he⟩
  have he' : ambientInteriorMap d u = Completion.innerSeam d a := by
    simpa [coreInteriorChart, u] using he.symm
  let v : innerInteriorOpen d := ⟨u, inner_overlap_collar_membership d u a he'⟩
  refine ⟨v, rfl, ?_⟩
  have hv : innerInteriorSeamCoordinates d v = a := inner_overlap_inverse d u a he'
  rw [OpenPartialHomeomorph.trans_apply]
  change innerSeamChart d q (ambientInteriorMap d u) = _
  rw [he', ← hv]
  simp [innerSeamChart, OpenPartialHomeomorph.lift_openEmbedding_apply,
    OpenPartialHomeomorph.trans_apply]
/-- In the reverse direction the overlap is strictly negative and the chart
expression is the original half-space chart of the original global collar. -/
private theorem outer_core_transition_formula
    (p : UnitS3 × Completion.SeamTime d) (q : InteriorCarrier 4 (GlobalBlowup d))
    (x : Model 4) (hx : x ∈ ((outerSeamChart d p).symm ≫ₕ coreInteriorChart d q).source) :
    ∃ a : NegativeSeam d,
      a.val = (chartAt (ModelProd (Model 3) ℝ) p).symm (productToModel4.symm x) ∧
      ((outerSeamChart d p).symm ≫ₕ coreInteriorChart d q) x =
        extChartAt (𝓡∂ 4) (q : GlobalBlowup d) (outerNegativeCore d a : GlobalBlowup d) := by
  let a : UnitS3 × Completion.SeamTime d :=
    (chartAt (ModelProd (Model 3) ℝ) p).symm (productToModel4.symm x)
  have hx' : (outerSeamChart d p).symm x ∈ (coreInteriorChart d q).source := hx.2
  rw [coreInteriorChart, OpenPartialHomeomorph.lift_openEmbedding_source] at hx'
  rcases hx' with ⟨u, hu, he⟩
  have he' : ambientInteriorMap d u = Completion.outerSeam d a := by
    simpa [outerSeamChart, a] using he
  let a' : NegativeSeam d := ⟨a, outer_core_overlap_negative d u a he'⟩
  refine ⟨a', rfl, ?_⟩
  rw [OpenPartialHomeomorph.trans_apply]
  change coreInteriorChart d q (Completion.outerSeam d a) = _
  exact outer_to_core_chart_apply d q a'

private theorem inner_core_transition_formula
    (p : UnitS3 × Completion.SeamTime d) (q : InteriorCarrier 4 (GlobalBlowup d))
    (x : Model 4) (hx : x ∈ ((innerSeamChart d p).symm ≫ₕ coreInteriorChart d q).source) :
    ∃ a : NegativeSeam d,
      a.val = (chartAt (ModelProd (Model 3) ℝ) p).symm (productToModel4.symm x) ∧
      ((innerSeamChart d p).symm ≫ₕ coreInteriorChart d q) x =
        extChartAt (𝓡∂ 4) (q : GlobalBlowup d) (innerNegativeCore d a : GlobalBlowup d) := by
  let a : UnitS3 × Completion.SeamTime d :=
    (chartAt (ModelProd (Model 3) ℝ) p).symm (productToModel4.symm x)
  have hx' : (innerSeamChart d p).symm x ∈ (coreInteriorChart d q).source := hx.2
  rw [coreInteriorChart, OpenPartialHomeomorph.lift_openEmbedding_source] at hx'
  rcases hx' with ⟨u, hu, he⟩
  have he' : ambientInteriorMap d u = Completion.innerSeam d a := by
    simpa [innerSeamChart, a] using he
  let a' : NegativeSeam d := ⟨a, inner_core_overlap_negative d u a he'⟩
  refine ⟨a', rfl, ?_⟩
  rw [OpenPartialHomeomorph.trans_apply]
  change coreInteriorChart d q (Completion.innerSeam d a) = _
  exact inner_to_core_chart_apply d q a'
/-- Locally regard a map landing in an open subset as a map into that exact
subtype. The fallback is used only away from the point's open neighborhood. -/
private def liftOpenAt {M : Type} [TopologicalSpace M]
    (U : TopologicalSpace.Opens M) (v : U) (f : Model 4 → M) (x : Model 4) : U :=
  by
    classical
    exact if h : f x ∈ U then ⟨f x, h⟩ else v

private theorem liftOpenAt_value {M : Type} [TopologicalSpace M]
    (U : TopologicalSpace.Opens M) (v : U) (f : Model 4 → M) (x : Model 4)
    (hx : f x ∈ U) : (liftOpenAt U v f x : M) = f x := by
  simp [liftOpenAt, hx]

private theorem liftOpenAt_smooth {M : Type} [TopologicalSpace M]
    [ChartedSpace (Model 4) M] [IsManifold (𝓡 4) ∞ M]
    (U : TopologicalSpace.Opens M) (v : U) (f : Model 4 → M) (x : Model 4)
    (hx : f x ∈ U) (hf : ContMDiffAt (𝓡 4) (𝓡 4) ∞ f x) :
    ContMDiffAt (𝓡 4) (𝓡 4) ∞ (liftOpenAt U v f) x := by
  apply (ContMDiffAt.subtypeVal_comp_iff U (liftOpenAt U v f) x).mp
  apply hf.congr_of_eventuallyEq
  filter_upwards [hf.continuousAt (U.isOpen.mem_nhds hx)] with y hy
  exact liftOpenAt_value U v f y hy
/-- The product model and the self model are propositionally equal; the fixed
coordinate map is a continuous linear equivalence, not a norm isometry. -/
private theorem productModel_tag_is_defeq : ModelProd (Model 3) ℝ = (Model 3 × ℝ) := rfl

private theorem productToModel4_smooth :
    ContMDiff Completion.ambientEndModel (𝓡 4) ∞
      (fun z : ModelProd (Model 3) ℝ => productToModel4 z) := by
  rw [Completion.ambientEndModel, ← modelWithCornersSelf_prod]
  exact productToModel4.contDiff.contMDiff

private theorem core_outer_transition_smooth
    (p : InteriorCarrier 4 (GlobalBlowup d)) (q : UnitS3 × Completion.SeamTime d) :
    ContDiffOn ℝ ∞ ((coreInteriorChart d p).symm ≫ₕ outerSeamChart d q)
      ((coreInteriorChart d p).symm ≫ₕ outerSeamChart d q).source := by
  letI := (interiorAtlasData 4 (GlobalBlowup d)).charts
  letI := (interiorAtlasData 4 (GlobalBlowup d)).manifold
  intro x hx
  let f := (chartAt (Model 4) p).symm
  have hp : x ∈ (chartAt (Model 4) p).target := by
    simpa [coreInteriorChart] using hx.1
  have hf : ContMDiffAt (𝓡 4) (𝓡 4) ∞ f x :=
    contMDiffAt_symm_of_mem_maximalAtlas (chart_mem_maximalAtlas (I := 𝓡 4) p) hp
  obtain ⟨v, hv, hformula⟩ := core_outer_transition_formula d p q x hx
  have hmem : f x ∈ outerInteriorOpen d := by simpa [f, ← hv] using v.property
  let F := liftOpenAt (outerInteriorOpen d) v f
  have hFx : F x = v := by
    apply Subtype.ext
    exact (liftOpenAt_value (outerInteriorOpen d) v f x hmem).trans hv.symm
  have hF : ContMDiffAt (𝓡 4) (𝓡 4) ∞ F x :=
    liftOpenAt_smooth (outerInteriorOpen d) v f x hmem hf
  have hs : ContMDiffAt (𝓡 4) Completion.ambientEndModel ∞
      (outerInteriorSeamCoordinates d ∘ F) x := by
    have h := (outerInteriorSeamCoordinates_smooth d) v
    have h' := h
    rw [← hFx] at h'
    exact h'.comp x hF
  have htarget : outerInteriorSeamCoordinates d v ∈ (chartAt (ModelProd (Model 3) ℝ) q).source := by
    have hx' : (coreInteriorChart d p).symm x ∈ (outerSeamChart d q).source := hx.2
    rw [outerSeamChart, OpenPartialHomeomorph.lift_openEmbedding_source] at hx'
    rcases hx' with ⟨a, ha, he⟩
    have he' : ambientInteriorMap d (f x) = Completion.outerSeam d a := by
      simpa [coreInteriorChart, f] using he.symm
    have ha' := outer_overlap_inverse d (f x) a he'
    have hv' : v = ⟨f x, outer_overlap_collar_membership d (f x) a he'⟩ := Subtype.ext hv
    rw [hv', ha']
    exact ha.1
  have hc : ContMDiffAt (𝓡 4) Completion.ambientEndModel ∞
      (fun y => chartAt (ModelProd (Model 3) ℝ) q (outerInteriorSeamCoordinates d (F y))) x := by
    have hc0 := contMDiffAt_of_mem_maximalAtlas
      (chart_mem_maximalAtlas (I := Completion.ambientEndModel) (n := ∞) q) htarget
    rw [← hFx] at hc0
    exact hc0.comp x hs
  have hL : ContMDiffAt (𝓡 4) (𝓡 4) ∞
      (fun y => productToModel4 (chartAt (ModelProd (Model 3) ℝ) q (outerInteriorSeamCoordinates d (F y)))) x := by
    have hL0 := productToModel4_smooth (chartAt (ModelProd (Model 3) ℝ) q (outerInteriorSeamCoordinates d v))
    rw [← hFx] at hL0
    exact hL0.comp x hc
  have hdiff := hL.contDiffAt
  have heq : ((coreInteriorChart d p).symm ≫ₕ outerSeamChart d q) =ᶠ[𝓝 x]
      (fun y => productToModel4 (chartAt (ModelProd (Model 3) ℝ) q (outerInteriorSeamCoordinates d (F y)))) := by
    filter_upwards [((coreInteriorChart d p).symm ≫ₕ outerSeamChart d q).open_source.mem_nhds hx] with y hy
    obtain ⟨v', hv', hformula'⟩ := core_outer_transition_formula d p q y hy
    have hyU : f y ∈ outerInteriorOpen d := by simpa [f, ← hv'] using v'.property
    have hvF : v' = F y := by
      apply Subtype.ext
      exact hv'.trans (liftOpenAt_value (outerInteriorOpen d) v f y hyU).symm
    simpa [hvF] using hformula'
  exact (hdiff.congr_of_eventuallyEq heq).contDiffWithinAt
private theorem core_inner_transition_smooth
    (p : InteriorCarrier 4 (GlobalBlowup d)) (q : UnitS3 × Completion.SeamTime d) :
    ContDiffOn ℝ ∞ ((coreInteriorChart d p).symm ≫ₕ innerSeamChart d q)
      ((coreInteriorChart d p).symm ≫ₕ innerSeamChart d q).source := by
  letI := (interiorAtlasData 4 (GlobalBlowup d)).charts
  letI := (interiorAtlasData 4 (GlobalBlowup d)).manifold
  intro x hx
  let f := (chartAt (Model 4) p).symm
  have hp : x ∈ (chartAt (Model 4) p).target := by
    simpa [coreInteriorChart] using hx.1
  have hf : ContMDiffAt (𝓡 4) (𝓡 4) ∞ f x :=
    contMDiffAt_symm_of_mem_maximalAtlas (chart_mem_maximalAtlas (I := 𝓡 4) p) hp
  obtain ⟨v, hv, hformula⟩ := core_inner_transition_formula d p q x hx
  have hmem : f x ∈ innerInteriorOpen d := by simpa [f, ← hv] using v.property
  let F := liftOpenAt (innerInteriorOpen d) v f
  have hFx : F x = v := by
    apply Subtype.ext
    exact (liftOpenAt_value (innerInteriorOpen d) v f x hmem).trans hv.symm
  have hF : ContMDiffAt (𝓡 4) (𝓡 4) ∞ F x :=
    liftOpenAt_smooth (innerInteriorOpen d) v f x hmem hf
  have hs : ContMDiffAt (𝓡 4) Completion.ambientEndModel ∞
      (innerInteriorSeamCoordinates d ∘ F) x := by
    have h := (innerInteriorSeamCoordinates_smooth d) v
    have h' := h
    rw [← hFx] at h'
    exact h'.comp x hF
  have htarget : innerInteriorSeamCoordinates d v ∈ (chartAt (ModelProd (Model 3) ℝ) q).source := by
    have hx' : (coreInteriorChart d p).symm x ∈ (innerSeamChart d q).source := hx.2
    rw [innerSeamChart, OpenPartialHomeomorph.lift_openEmbedding_source] at hx'
    rcases hx' with ⟨a, ha, he⟩
    have he' : ambientInteriorMap d (f x) = Completion.innerSeam d a := by
      simpa [coreInteriorChart, f] using he.symm
    have ha' := inner_overlap_inverse d (f x) a he'
    have hv' : v = ⟨f x, inner_overlap_collar_membership d (f x) a he'⟩ := Subtype.ext hv
    rw [hv', ha']
    exact ha.1
  have hc : ContMDiffAt (𝓡 4) Completion.ambientEndModel ∞
      (fun y => chartAt (ModelProd (Model 3) ℝ) q (innerInteriorSeamCoordinates d (F y))) x := by
    have hc0 := contMDiffAt_of_mem_maximalAtlas
      (chart_mem_maximalAtlas (I := Completion.ambientEndModel) (n := ∞) q) htarget
    rw [← hFx] at hc0
    exact hc0.comp x hs
  have hL : ContMDiffAt (𝓡 4) (𝓡 4) ∞
      (fun y => productToModel4 (chartAt (ModelProd (Model 3) ℝ) q (innerInteriorSeamCoordinates d (F y)))) x := by
    have hL0 := productToModel4_smooth (chartAt (ModelProd (Model 3) ℝ) q (innerInteriorSeamCoordinates d v))
    rw [← hFx] at hL0
    exact hL0.comp x hc
  have hdiff := hL.contDiffAt
  have heq : ((coreInteriorChart d p).symm ≫ₕ innerSeamChart d q) =ᶠ[𝓝 x]
      (fun y => productToModel4 (chartAt (ModelProd (Model 3) ℝ) q (innerInteriorSeamCoordinates d (F y)))) := by
    filter_upwards [((coreInteriorChart d p).symm ≫ₕ innerSeamChart d q).open_source.mem_nhds hx] with y hy
    obtain ⟨v', hv', hformula'⟩ := core_inner_transition_formula d p q y hy
    have hyU : f y ∈ innerInteriorOpen d := by simpa [f, ← hv'] using v'.property
    have hvF : v' = F y := by
      apply Subtype.ext
      exact hv'.trans (liftOpenAt_value (innerInteriorOpen d) v f y hyU).symm
    simpa [hvF] using hformula'
  exact (hdiff.congr_of_eventuallyEq heq).contDiffWithinAt
private theorem liftNegativeSeam_smooth
    (v : NegativeSeam d) (f : Model 4 → UnitS3 × Completion.SeamTime d) (x : Model 4)
    (hx : f x ∈ negativeSeamOpen d)
    (hf : ContMDiffAt (𝓡 4) Completion.ambientEndModel ∞ f x) :
    ContMDiffAt (𝓡 4) Completion.ambientEndModel ∞ (liftOpenAt (negativeSeamOpen d) v f) x := by
  apply (ContMDiffAt.subtypeVal_comp_iff (negativeSeamOpen d)
    (liftOpenAt (negativeSeamOpen d) v f) x).mp
  apply hf.congr_of_eventuallyEq
  filter_upwards [hf.continuousAt ((negativeSeamOpen d).isOpen.mem_nhds hx)] with y hy
  exact liftOpenAt_value (negativeSeamOpen d) v f y hy

private def productInverseTagged (z : Model 4) : ModelProd (Model 3) ℝ :=
  productToModel4.symm z

private theorem model4ToProduct_smooth :
    @ContMDiff ℝ _ (Model 4) _ _ (Model 4) _ (𝓡 4) (Model 4) _ _
      (Model 3 × ℝ) _ _ (ModelProd (Model 3) ℝ) _ Completion.ambientEndModel
      (ModelProd (Model 3) ℝ) _ (chartedSpaceSelf (ModelProd (Model 3) ℝ)) ∞
      productInverseTagged := by
  rw [Completion.ambientEndModel, ← modelWithCornersSelf_prod]
  unfold ModelProd
  change ContMDiff (𝓡 4) 𝓘(ℝ, Model 3 × ℝ) ∞
    (productToModel4.symm : Model 4 → Model 3 × ℝ)
  exact productToModel4.symm.contDiff.contMDiff

private theorem outer_core_transition_smooth
    (p : UnitS3 × Completion.SeamTime d) (q : InteriorCarrier 4 (GlobalBlowup d)) :
    ContDiffOn ℝ ∞ ((outerSeamChart d p).symm ≫ₕ coreInteriorChart d q)
      ((outerSeamChart d p).symm ≫ₕ coreInteriorChart d q).source := by
  letI := (interiorAtlasData 4 (GlobalBlowup d)).charts
  letI := (interiorAtlasData 4 (GlobalBlowup d)).manifold
  intro x hx
  let f : Model 4 → UnitS3 × Completion.SeamTime d :=
    (chartAt (ModelProd (Model 3) ℝ) p).symm ∘ productToModel4.symm
  have hp : productToModel4.symm x ∈ (chartAt (ModelProd (Model 3) ℝ) p).target := by
    simpa [outerSeamChart, OpenPartialHomeomorph.trans_source] using hx.1
  have hfchart := contMDiffAt_symm_of_mem_maximalAtlas
    (chart_mem_maximalAtlas (I := Completion.ambientEndModel) (n := ∞) p) hp
  have hf : ContMDiffAt (𝓡 4) Completion.ambientEndModel ∞ f x := by
    exact hfchart.comp x (model4ToProduct_smooth x)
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
  have hF : ContMDiffAt (𝓡 4) Completion.ambientEndModel ∞ F x :=
    liftNegativeSeam_smooth d a f x hmem hf
  have hc : ContMDiffAt (𝓡 4) (𝓡∂ 4) ∞
      (fun y => (outerNegativeCore d (F y) : GlobalBlowup d)) x := by
    have h := (outer_negative_core_val_smooth d) a
    have h' := h
    rw [← hFx] at h'
    change ContMDiffAt (𝓡 4) (𝓡∂ 4) ∞ ((fun a : NegativeSeam d => (outerNegativeCore d a : GlobalBlowup d)) ∘ F) x
    exact h'.comp x hF
  have htarget : (outerNegativeCore d a : GlobalBlowup d) ∈
      (chartAt (EuclideanHalfSpace 4) (q : GlobalBlowup d)).source := by
    have hx' : (outerSeamChart d p).symm x ∈ (coreInteriorChart d q).source := hx.2
    rw [coreInteriorChart, OpenPartialHomeomorph.lift_openEmbedding_source] at hx'
    rcases hx' with ⟨u, hu, he⟩
    have he' : ambientInteriorMap d u = Completion.outerSeam d a.val := by
      change ambientInteriorMap d u = Completion.outerSeam d (f x) at he
      rw [← ha] at he
      exact he
    have hu' : u = outerNegativeCore d a := by
      apply Subtype.ext
      apply (completion_core_embeddings d).1.injective
      change ambientInteriorMap d u = ambientInteriorMap d (outerNegativeCore d a)
      rw [outer_negative_identification]
      exact he'
    subst u
    rw [(interiorAtlasData 4 (GlobalBlowup d)).chart_source q] at hu
    exact hu
  have hchart : ContMDiffAt (𝓡 4) (𝓡 4) ∞
      (fun y => extChartAt (𝓡∂ 4) (q : GlobalBlowup d) (outerNegativeCore d (F y) : GlobalBlowup d)) x := by
    have hext := contMDiffAt_extChartAt' (I := 𝓡∂ 4) (n := ∞) htarget
    rw [← hFx] at hext
    exact hext.comp x hc
  have hdiff := hchart.contDiffAt
  have heq : ((outerSeamChart d p).symm ≫ₕ coreInteriorChart d q) =ᶠ[𝓝 x]
      (fun y => extChartAt (𝓡∂ 4) (q : GlobalBlowup d) (outerNegativeCore d (F y) : GlobalBlowup d)) := by
    filter_upwards [((outerSeamChart d p).symm ≫ₕ coreInteriorChart d q).open_source.mem_nhds hx] with y hy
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
    (p : UnitS3 × Completion.SeamTime d) (q : InteriorCarrier 4 (GlobalBlowup d)) :
    ContDiffOn ℝ ∞ ((innerSeamChart d p).symm ≫ₕ coreInteriorChart d q)
      ((innerSeamChart d p).symm ≫ₕ coreInteriorChart d q).source := by
  letI := (interiorAtlasData 4 (GlobalBlowup d)).charts
  letI := (interiorAtlasData 4 (GlobalBlowup d)).manifold
  intro x hx
  let f : Model 4 → UnitS3 × Completion.SeamTime d :=
    (chartAt (ModelProd (Model 3) ℝ) p).symm ∘ productToModel4.symm
  have hp : productToModel4.symm x ∈ (chartAt (ModelProd (Model 3) ℝ) p).target := by
    simpa [innerSeamChart, OpenPartialHomeomorph.trans_source] using hx.1
  have hfchart := contMDiffAt_symm_of_mem_maximalAtlas
    (chart_mem_maximalAtlas (I := Completion.ambientEndModel) (n := ∞) p) hp
  have hf : ContMDiffAt (𝓡 4) Completion.ambientEndModel ∞ f x := by
    exact hfchart.comp x (model4ToProduct_smooth x)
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
  have hF : ContMDiffAt (𝓡 4) Completion.ambientEndModel ∞ F x :=
    liftNegativeSeam_smooth d a f x hmem hf
  have hc : ContMDiffAt (𝓡 4) (𝓡∂ 4) ∞
      (fun y => (innerNegativeCore d (F y) : GlobalBlowup d)) x := by
    have h := (inner_negative_core_val_smooth d) a
    have h' := h
    rw [← hFx] at h'
    change ContMDiffAt (𝓡 4) (𝓡∂ 4) ∞ ((fun a : NegativeSeam d => (innerNegativeCore d a : GlobalBlowup d)) ∘ F) x
    exact h'.comp x hF
  have htarget : (innerNegativeCore d a : GlobalBlowup d) ∈
      (chartAt (EuclideanHalfSpace 4) (q : GlobalBlowup d)).source := by
    have hx' : (innerSeamChart d p).symm x ∈ (coreInteriorChart d q).source := hx.2
    rw [coreInteriorChart, OpenPartialHomeomorph.lift_openEmbedding_source] at hx'
    rcases hx' with ⟨u, hu, he⟩
    have he' : ambientInteriorMap d u = Completion.innerSeam d a.val := by
      change ambientInteriorMap d u = Completion.innerSeam d (f x) at he
      rw [← ha] at he
      exact he
    have hu' : u = innerNegativeCore d a := by
      apply Subtype.ext
      apply (completion_core_embeddings d).1.injective
      change ambientInteriorMap d u = ambientInteriorMap d (innerNegativeCore d a)
      rw [inner_negative_identification]
      exact he'
    subst u
    rw [(interiorAtlasData 4 (GlobalBlowup d)).chart_source q] at hu
    exact hu
  have hchart : ContMDiffAt (𝓡 4) (𝓡 4) ∞
      (fun y => extChartAt (𝓡∂ 4) (q : GlobalBlowup d) (innerNegativeCore d (F y) : GlobalBlowup d)) x := by
    have hext := contMDiffAt_extChartAt' (I := 𝓡∂ 4) (n := ∞) htarget
    rw [← hFx] at hext
    exact hext.comp x hc
  have hdiff := hchart.contDiffAt
  have heq : ((innerSeamChart d p).symm ≫ₕ coreInteriorChart d q) =ᶠ[𝓝 x]
      (fun y => extChartAt (𝓡∂ 4) (q : GlobalBlowup d) (innerNegativeCore d (F y) : GlobalBlowup d)) := by
    filter_upwards [((innerSeamChart d p).symm ≫ₕ coreInteriorChart d q).open_source.mem_nhds hx] with y hy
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
private theorem product_chart_transition (p q : UnitS3 × Completion.SeamTime d) :
    ContDiffOn ℝ ∞
      (((chartAt (ModelProd (Model 3) ℝ) p).trans productToModel4.toHomeomorph.toOpenPartialHomeomorph).symm ≫ₕ
        (chartAt (ModelProd (Model 3) ℝ) q).trans productToModel4.toHomeomorph.toOpenPartialHomeomorph)
      ((((chartAt (ModelProd (Model 3) ℝ) p).trans productToModel4.toHomeomorph.toOpenPartialHomeomorph).symm ≫ₕ
        (chartAt (ModelProd (Model 3) ℝ) q).trans productToModel4.toHomeomorph.toOpenPartialHomeomorph).source) := by
  intro x hx
  have hp : productToModel4.symm x ∈ (chartAt (ModelProd (Model 3) ℝ) p).target := by
    simpa [OpenPartialHomeomorph.trans_source] using hx.1
  have hq : (chartAt (ModelProd (Model 3) ℝ) p).symm (productToModel4.symm x) ∈
      (chartAt (ModelProd (Model 3) ℝ) q).source := by
    simpa [OpenPartialHomeomorph.trans_source] using hx.2
  have h1 := (contMDiffAt_symm_of_mem_maximalAtlas
    (chart_mem_maximalAtlas (I := Completion.ambientEndModel) (n := ∞) p) hp).comp x (model4ToProduct_smooth x)
  have h2 := (contMDiffAt_of_mem_maximalAtlas
    (chart_mem_maximalAtlas (I := Completion.ambientEndModel) (n := ∞) q) hq).comp x h1
  have h3 := (productToModel4_smooth
    ((chartAt (ModelProd (Model 3) ℝ) q) ((chartAt (ModelProd (Model 3) ℝ) p).symm (productToModel4.symm x)))).comp x h2
  have h4 : ContDiffWithinAt ℝ ∞
      (fun y : Model 4 => productToModel4 ((chartAt (ModelProd (Model 3) ℝ) q)
        ((chartAt (ModelProd (Model 3) ℝ) p).symm (productToModel4.symm y))))
      ((((chartAt (ModelProd (Model 3) ℝ) p).trans productToModel4.toHomeomorph.toOpenPartialHomeomorph).symm ≫ₕ
        (chartAt (ModelProd (Model 3) ℝ) q).trans productToModel4.toHomeomorph.toOpenPartialHomeomorph).source) x :=
    h3.contDiffAt.contDiffWithinAt
  simpa [OpenPartialHomeomorph.trans_apply, Function.comp_def, productInverseTagged] using h4

private theorem outer_outer_transition (p q : UnitS3 × Completion.SeamTime d) :
    ContDiffOn ℝ ∞ ((outerSeamChart d p).symm ≫ₕ outerSeamChart d q)
      ((outerSeamChart d p).symm ≫ₕ outerSeamChart d q).source := by
  simpa [outerSeamChart, OpenPartialHomeomorph.lift_openEmbedding_trans] using
    product_chart_transition d p q

private theorem inner_inner_transition (p q : UnitS3 × Completion.SeamTime d) :
    ContDiffOn ℝ ∞ ((innerSeamChart d p).symm ≫ₕ innerSeamChart d q)
      ((innerSeamChart d p).symm ≫ₕ innerSeamChart d q).source := by
  simpa [innerSeamChart, OpenPartialHomeomorph.lift_openEmbedding_trans] using
    product_chart_transition d p q
/-- Core-core transitions are exactly the B78 native interior transitions. -/
private theorem core_core_transition (p q : InteriorCarrier 4 (GlobalBlowup d)) :
    ContDiffOn ℝ ∞ ((coreInteriorChart d p).symm ≫ₕ coreInteriorChart d q)
      ((coreInteriorChart d p).symm ≫ₕ coreInteriorChart d q).source := by
  letI := (interiorAtlasData 4 (GlobalBlowup d)).charts
  letI := (interiorAtlasData 4 (GlobalBlowup d)).manifold
  have h := contDiffOn_ext_coord_change (I := 𝓡 4) (n := ∞) q p
  simpa [coreInteriorChart, OpenPartialHomeomorph.lift_openEmbedding_trans,
    extChartAt, OpenPartialHomeomorph.extend, modelWithCornersSelf_coe,
    modelWithCornersSelf_coe_symm] using h
/-- Finite atlas assembly; the four mixed proofs remain explicit hypotheses of
this private lemma and do not constitute an actual supplier or a PASS. -/
private theorem manifold_from_mixed
    (hco : ∀ p q, ContDiffOn ℝ ∞ ((coreInteriorChart d p).symm ≫ₕ outerSeamChart d q)
      ((coreInteriorChart d p).symm ≫ₕ outerSeamChart d q).source)
    (hoc : ∀ p q, ContDiffOn ℝ ∞ ((outerSeamChart d p).symm ≫ₕ coreInteriorChart d q)
      ((outerSeamChart d p).symm ≫ₕ coreInteriorChart d q).source)
    (hci : ∀ p q, ContDiffOn ℝ ∞ ((coreInteriorChart d p).symm ≫ₕ innerSeamChart d q)
      ((coreInteriorChart d p).symm ≫ₕ innerSeamChart d q).source)
    (hic : ∀ p q, ContDiffOn ℝ ∞ ((innerSeamChart d p).symm ≫ₕ coreInteriorChart d q)
      ((innerSeamChart d p).symm ≫ₕ coreInteriorChart d q).source) :
    letI := ambientCharts d
    IsManifold (𝓡 4) ∞ (Completion.Ambient d) := by
  letI := ambientCharts d
  apply isManifold_of_contDiffOn (𝓡 4) ∞ (Completion.Ambient d)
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
run_cmd do let e ← IO.getStderr; e.putStrLn "B79:TRANSITIONS:NOT_PASS"; e.flush

/-- The actual quotient, endowed with the three fixed lifted chart families. -/
private theorem ambientManifold :
    letI := ambientCharts d
    IsManifold (𝓡 4) ∞ (Completion.Ambient d) :=
  manifold_from_mixed d (core_outer_transition_smooth d) (outer_core_transition_smooth d)
    (core_inner_transition_smooth d) (inner_core_transition_smooth d)

run_cmd do let e ← IO.getStderr; e.putStrLn "B79:MANIFOLD:NOT_PASS"; e.flush
private theorem core_chart_mem_maximal
    [letI := ambientCharts d; IsManifold (𝓡 4) ∞ (Completion.Ambient d)]
    (p : InteriorCarrier 4 (GlobalBlowup d)) :
    letI := ambientCharts d
    coreInteriorChart d p ∈ IsManifold.maximalAtlas (𝓡 4) ∞ (Completion.Ambient d) := by
  letI := ambientCharts d
  apply IsManifold.subset_maximalAtlas
  exact ⟨.inl p, rfl⟩

private theorem outer_chart_mem_maximal
    [letI := ambientCharts d; IsManifold (𝓡 4) ∞ (Completion.Ambient d)]
    (p : UnitS3 × Completion.SeamTime d) :
    letI := ambientCharts d
    outerSeamChart d p ∈ IsManifold.maximalAtlas (𝓡 4) ∞ (Completion.Ambient d) := by
  letI := ambientCharts d
  apply IsManifold.subset_maximalAtlas
  exact ⟨.inr (.inl p), rfl⟩

private theorem inner_chart_mem_maximal
    [letI := ambientCharts d; IsManifold (𝓡 4) ∞ (Completion.Ambient d)]
    (p : UnitS3 × Completion.SeamTime d) :
    letI := ambientCharts d
    innerSeamChart d p ∈ IsManifold.maximalAtlas (𝓡 4) ∞ (Completion.Ambient d) := by
  letI := ambientCharts d
  apply IsManifold.subset_maximalAtlas
  exact ⟨.inr (.inr p), rfl⟩
/-- A lifted native product chart, using exactly the ordered product CLE. -/
private def liftedProductChart {X : Type} [TopologicalSpace X]
    [ChartedSpace (ModelProd (Model 3) ℝ) X] (f : X → Completion.Ambient d)
    (hf : IsOpenEmbedding f) (p : X) : OpenPartialHomeomorph (Completion.Ambient d) (Model 4) :=
  ((chartAt (ModelProd (Model 3) ℝ) p).trans productToModel4.toHomeomorph.toOpenPartialHomeomorph).lift_openEmbedding hf

/-- The local chart formula proves smoothness of the literal open embedding,
provided its actual lifted charts are members of the constructed atlas. -/
private theorem liftedProductEmbedding_smooth {X : Type} [TopologicalSpace X]
    [ChartedSpace (ModelProd (Model 3) ℝ) X] [IsManifold Completion.ambientEndModel ∞ X]
    (f : X → Completion.Ambient d) (hf : IsOpenEmbedding f)
    (hcharts : letI := ambientCharts d
      ∀ p : X, liftedProductChart d f hf p ∈ IsManifold.maximalAtlas (𝓡 4) ∞ (Completion.Ambient d)) :
    letI := ambientCharts d
    ContMDiff Completion.ambientEndModel (𝓡 4) ∞ f := by
  letI := ambientCharts d
  letI := ambientManifold d
  intro p
  let c := chartAt (ModelProd (Model 3) ℝ) p
  let e := liftedProductChart d f hf p
  have hp : p ∈ c.source := mem_chart_source _ p
  have ht : productToModel4 (c p) ∈ e.target := by
    change productToModel4 (c p) ∈ (c.trans productToModel4.toHomeomorph.toOpenPartialHomeomorph).target
    apply (c.trans productToModel4.toHomeomorph.toOpenPartialHomeomorph).map_source
    simpa [OpenPartialHomeomorph.trans_source] using hp
  have hc := contMDiffAt_of_mem_maximalAtlas
    (chart_mem_maximalAtlas (I := Completion.ambientEndModel) (n := ∞) p) hp
  have hL := (productToModel4_smooth (c p)).comp p hc
  have he := (contMDiffAt_symm_of_mem_maximalAtlas (hcharts p) ht).comp p hL
  apply he.congr_of_eventuallyEq
  filter_upwards [c.open_source.mem_nhds hp] with y hy
  simpa [e, liftedProductChart, OpenPartialHomeomorph.trans_apply,
    OpenPartialHomeomorph.lift_openEmbedding_symm] using congrArg f (c.left_inv hy).symm
private def embeddingPartialHomeomorph {X : Type} [TopologicalSpace X] [Nonempty X]
    (f : X → Completion.Ambient d) (hf : IsOpenEmbedding f) :
    OpenPartialHomeomorph X (Completion.Ambient d) :=
  ((OpenPartialHomeomorph.refl X).lift_openEmbedding hf).symm

/-- Its inverse is smooth on the actual image, by the inverse lifted chart. -/
private theorem liftedProductEmbedding_inverse_smooth {X : Type} [TopologicalSpace X] [Nonempty X]
    [ChartedSpace (ModelProd (Model 3) ℝ) X] [IsManifold Completion.ambientEndModel ∞ X]
    (f : X → Completion.Ambient d) (hf : IsOpenEmbedding f)
    (hcharts : letI := ambientCharts d
      ∀ p : X, liftedProductChart d f hf p ∈ IsManifold.maximalAtlas (𝓡 4) ∞ (Completion.Ambient d)) :
    letI := ambientCharts d
    ContMDiffOn (𝓡 4) Completion.ambientEndModel ∞
      (embeddingPartialHomeomorph d f hf).symm (embeddingPartialHomeomorph d f hf).target := by
  letI := ambientCharts d
  letI := ambientManifold d
  intro y hy
  have hyrange : y ∈ range f := by simpa [embeddingPartialHomeomorph] using hy
  obtain ⟨p, rfl⟩ := hyrange
  let c := chartAt (ModelProd (Model 3) ℝ) p
  let e := liftedProductChart d f hf p
  have hp : p ∈ c.source := mem_chart_source _ p
  have he : f p ∈ e.source := by
    change f p ∈ ((c.trans productToModel4.toHomeomorph.toOpenPartialHomeomorph).lift_openEmbedding hf).source
    rw [OpenPartialHomeomorph.lift_openEmbedding_source]
    refine ⟨p, ?_, rfl⟩
    simpa [OpenPartialHomeomorph.trans_source] using hp
  have hc := contMDiffAt_of_mem_maximalAtlas (hcharts p) he
  have hL := (model4ToProduct_smooth (e (f p))).comp (f p) hc
  have htarget : productToModel4.symm (e (f p)) ∈ c.target := by
    simpa [e, liftedProductChart, OpenPartialHomeomorph.lift_openEmbedding_apply,
      OpenPartialHomeomorph.trans_apply] using c.map_source hp
  have hinv := (contMDiffAt_symm_of_mem_maximalAtlas
    (chart_mem_maximalAtlas (I := Completion.ambientEndModel) (n := ∞) p) htarget).comp (f p) hL
  have heq : (embeddingPartialHomeomorph d f hf).symm =ᶠ[𝓝 (f p)]
      (fun z => c.symm (productToModel4.symm (e z))) := by
    filter_upwards [e.open_source.mem_nhds he] with z hz
    change z ∈ ((c.trans productToModel4.toHomeomorph.toOpenPartialHomeomorph).lift_openEmbedding hf).source at hz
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
    letI := ambientCharts d
    ContMDiff Completion.ambientEndModel (𝓡 4) ∞ (Completion.outerSeam d) := by
  letI := ambientCharts d
  letI := ambientManifold d
  apply liftedProductEmbedding_smooth d (Completion.outerSeam d) (completion_seam_open_embeddings d).1
  intro p
  simpa [liftedProductChart, outerSeamChart] using outer_chart_mem_maximal d p

private theorem innerSeam_smooth :
    letI := ambientCharts d
    ContMDiff Completion.ambientEndModel (𝓡 4) ∞ (Completion.innerSeam d) := by
  letI := ambientCharts d
  letI := ambientManifold d
  apply liftedProductEmbedding_smooth d (Completion.innerSeam d) (completion_seam_open_embeddings d).2.1
  intro p
  simpa [liftedProductChart, innerSeamChart] using inner_chart_mem_maximal d p
/-- The explicit native partial diffeomorphism uses the literal open
embedding and its inverse. The hypotheses are proved from the actual lifted
chart family, not inferred from openness or derivative rank alone. -/
private def productEmbeddingPartialDiffeomorph {X : Type} [TopologicalSpace X] [Nonempty X]
    [ChartedSpace (ModelProd (Model 3) ℝ) X] [IsManifold Completion.ambientEndModel ∞ X]
    (f : X → Completion.Ambient d) (hf : IsOpenEmbedding f)
    (hcharts : letI := ambientCharts d
      ∀ p : X, liftedProductChart d f hf p ∈ IsManifold.maximalAtlas (𝓡 4) ∞ (Completion.Ambient d)) :
    letI := ambientCharts d
    PartialDiffeomorph Completion.ambientEndModel (𝓡 4) X (Completion.Ambient d) ∞ := by
  letI := ambientCharts d
  letI := ambientManifold d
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
    [ChartedSpace (ModelProd (Model 3) ℝ) X] [IsManifold Completion.ambientEndModel ∞ X]
    (f : X → Completion.Ambient d) (hf : IsOpenEmbedding f)
    (hcharts : letI := ambientCharts d
      ∀ p : X, liftedProductChart d f hf p ∈ IsManifold.maximalAtlas (𝓡 4) ∞ (Completion.Ambient d)) :
    letI := ambientCharts d
    IsLocalDiffeomorph Completion.ambientEndModel (𝓡 4) ∞ f := by
  letI := ambientCharts d
  letI := ambientManifold d
  intro p
  refine ⟨productEmbeddingPartialDiffeomorph d f hf hcharts, ?_, ?_⟩
  · change p ∈ (embeddingPartialHomeomorph d f hf).source
    simp [embeddingPartialHomeomorph]
  · intro x hx
    rfl

private local instance unitS3_nonempty : Nonempty UnitS3 :=
  ((NormedSpace.sphere_nonempty (x := (0 : E4)) (r := 1)).mpr (by norm_num)).coe_sort

private theorem outerSeam_localDiffeomorph :
    letI := ambientCharts d
    IsLocalDiffeomorph Completion.ambientEndModel (𝓡 4) ∞ (Completion.outerSeam d) := by
  letI := ambientCharts d
  letI := ambientManifold d
  let t : Completion.SeamTime d := ⟨0, by
    change -globalCollarWidth d < 0
    linarith [(globalCollarWidth_properties d).1]⟩
  letI : Nonempty (UnitS3 × Completion.SeamTime d) := ⟨(Classical.choice inferInstance, t)⟩
  apply productEmbedding_localDiffeomorph d (Completion.outerSeam d) (completion_seam_open_embeddings d).1
  intro p
  simpa [liftedProductChart, outerSeamChart] using outer_chart_mem_maximal d p

private theorem innerSeam_localDiffeomorph :
    letI := ambientCharts d
    IsLocalDiffeomorph Completion.ambientEndModel (𝓡 4) ∞ (Completion.innerSeam d) := by
  letI := ambientCharts d
  letI := ambientManifold d
  let t : Completion.SeamTime d := ⟨0, by
    change -globalCollarWidth d < 0
    linarith [(globalCollarWidth_properties d).1]⟩
  letI : Nonempty (UnitS3 × Completion.SeamTime d) := ⟨(Classical.choice inferInstance, t)⟩
  apply productEmbedding_localDiffeomorph d (Completion.innerSeam d) (completion_seam_open_embeddings d).2.1
  intro p
  simpa [liftedProductChart, innerSeamChart] using inner_chart_mem_maximal d p
private def positiveSeamOpen : TopologicalSpace.Opens (UnitS3 × Completion.SeamTime d) :=
  ⟨{z | (0 : ℝ) < (z.2 : ℝ)},
    (isOpen_Ioi : IsOpen (Ioi (0 : ℝ))).preimage
      (continuous_subtype_val.comp continuous_snd)⟩

private def positiveSeamInverse (z : positiveSeamOpen d) : UnitS3 × Completion.PositiveTime :=
  (z.val.1, ⟨(z.val.2 : ℝ), z.property⟩)

private theorem positiveSeamInverse_smooth :
    ContMDiff Completion.ambientEndModel Completion.ambientEndModel ∞ (positiveSeamInverse d) := by
  have hsub : ContMDiff Completion.ambientEndModel Completion.ambientEndModel ∞
      (fun z : positiveSeamOpen d => z.val) := contMDiff_subtype_val
  have hs : ContMDiff Completion.ambientEndModel (𝓡 3) ∞
      (fun z : positiveSeamOpen d => z.val.1) := hsub.fst
  have hv : ContMDiff Completion.ambientEndModel 𝓘(ℝ, ℝ) ∞
      (fun z : positiveSeamOpen d => (z.val.2 : ℝ)) :=
    (contMDiff_subtype_val (U := Completion.seamTimeOpen d)).comp hsub.snd
  have ht : ContMDiff Completion.ambientEndModel 𝓘(ℝ, ℝ) ∞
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
    (z : UnitS3 × Completion.SeamTime d) : positiveSeamOpen d :=
  by
    classical
    exact if hz : z ∈ positiveSeamOpen d then ⟨z, hz⟩ else q

private theorem positiveSeamRetraction_smooth (q : positiveSeamOpen d) :
    ContMDiffAt Completion.ambientEndModel Completion.ambientEndModel ∞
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

private local instance positiveEnd_nonempty : Nonempty (UnitS3 × Completion.PositiveTime) :=
  ⟨(Classical.choice (inferInstance : Nonempty UnitS3), ⟨1, by change (0 : ℝ) < 1; norm_num⟩)⟩

private def positiveInclusionPartialHomeomorph :
    OpenPartialHomeomorph (UnitS3 × Completion.PositiveTime) (UnitS3 × Completion.SeamTime d) :=
  ((OpenPartialHomeomorph.refl (UnitS3 × Completion.PositiveTime)).lift_openEmbedding
    (positiveSeamInclusion_open d)).symm

private theorem positiveInclusion_inverse_smooth :
    ContMDiffOn Completion.ambientEndModel Completion.ambientEndModel ∞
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
      change ((positiveSeamRetraction d q z : positiveSeamOpen d) : UnitS3 × Completion.SeamTime d) = z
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
    PartialDiffeomorph Completion.ambientEndModel Completion.ambientEndModel
      (UnitS3 × Completion.PositiveTime) (UnitS3 × Completion.SeamTime d) ∞ where
  toPartialEquiv := (positiveInclusionPartialHomeomorph d).toPartialEquiv
  open_source := (positiveInclusionPartialHomeomorph d).open_source
  open_target := (positiveInclusionPartialHomeomorph d).open_target
  contMDiffOn_toFun := by
    simpa [positiveInclusionPartialHomeomorph] using (positiveSeamInclusion_smooth d).contMDiffOn
  contMDiffOn_invFun := positiveInclusion_inverse_smooth d
private local instance seam_nonempty : Nonempty (UnitS3 × Completion.SeamTime d) :=
  ⟨(Classical.choice (inferInstance : Nonempty UnitS3), ⟨0, by
    change -globalCollarWidth d < 0
    linarith [(globalCollarWidth_properties d).1]⟩)⟩

private theorem outerEnd_localDiffeomorph :
    letI := ambientCharts d
    IsLocalDiffeomorph Completion.ambientEndModel (𝓡 4) ∞ (Completion.outerOpenEnd d) := by
  letI := ambientCharts d
  letI := ambientManifold d
  have hcharts : ∀ p : UnitS3 × Completion.SeamTime d,
      liftedProductChart d (Completion.outerSeam d) (completion_seam_open_embeddings d).1 p ∈
        IsManifold.maximalAtlas (𝓡 4) ∞ (Completion.Ambient d) := by
    intro p
    simpa [liftedProductChart, outerSeamChart] using outer_chart_mem_maximal d p
  let Φ := (positiveInclusionPartialDiffeomorph d).trans
    (productEmbeddingPartialDiffeomorph d (Completion.outerSeam d) (completion_seam_open_embeddings d).1 hcharts)
  intro p
  refine ⟨Φ, ?_, ?_⟩
  · simp [Φ, positiveInclusionPartialDiffeomorph, positiveInclusionPartialHomeomorph,
      productEmbeddingPartialDiffeomorph, embeddingPartialHomeomorph,
      PartialDiffeomorph.trans, OpenPartialHomeomorph.trans_source]
  · intro z hz
    change Completion.outerOpenEnd d z = Completion.outerSeam d (positiveSeamInclusion d z)
    exact (outer_positive_in_seam d z).symm

private theorem innerEnd_localDiffeomorph :
    letI := ambientCharts d
    IsLocalDiffeomorph Completion.ambientEndModel (𝓡 4) ∞ (Completion.innerOpenEnd d) := by
  letI := ambientCharts d
  letI := ambientManifold d
  have hcharts : ∀ p : UnitS3 × Completion.SeamTime d,
      liftedProductChart d (Completion.innerSeam d) (completion_seam_open_embeddings d).2.1 p ∈
        IsManifold.maximalAtlas (𝓡 4) ∞ (Completion.Ambient d) := by
    intro p
    simpa [liftedProductChart, innerSeamChart] using inner_chart_mem_maximal d p
  let Φ := (positiveInclusionPartialDiffeomorph d).trans
    (productEmbeddingPartialDiffeomorph d (Completion.innerSeam d) (completion_seam_open_embeddings d).2.1 hcharts)
  intro p
  refine ⟨Φ, ?_, ?_⟩
  · simp [Φ, positiveInclusionPartialDiffeomorph, positiveInclusionPartialHomeomorph,
      productEmbeddingPartialDiffeomorph, embeddingPartialHomeomorph,
      PartialDiffeomorph.trans, OpenPartialHomeomorph.trans_source]
  · intro z hz
    change Completion.innerOpenEnd d z = Completion.innerSeam d (positiveSeamInclusion d z)
    exact (inner_positive_in_seam d z).symm

private def coreOpenRetraction (U : TopologicalSpace.Opens (GlobalBlowup d))
    (q : U) (x : GlobalBlowup d) : U := by
  classical
  exact if hx : x ∈ U then ⟨x, hx⟩ else q

private theorem coreOpenRetraction_smooth (U : TopologicalSpace.Opens (GlobalBlowup d)) (q : U) :
    ContMDiffAt (𝓡∂ 4) (𝓡∂ 4) ∞ (coreOpenRetraction d U q) q.val := by
  apply (ContMDiffAt.subtypeVal_comp_iff U (coreOpenRetraction d U q) q.val).mp
  apply contMDiffAt_id.congr_of_eventuallyEq
  filter_upwards [U.isOpen.mem_nhds q.property] with x hx
  change x ∈ U at hx
  simp only [Function.comp_apply, id_eq]
  unfold coreOpenRetraction
  split
  · rfl
  · contradiction

private theorem outerCore_smooth_at_collar (q : globalOuterCollarOpen d) :
    letI := ambientCharts d
    ContMDiffAt (𝓡∂ 4) (𝓡 4) ∞ (Completion.ambientCore d) q.val := by
  letI := ambientCharts d
  letI := ambientManifold d
  let F := coreOpenRetraction d (globalOuterCollarOpen d) q
  have hF := coreOpenRetraction_smooth d (globalOuterCollarOpen d) q
  have hFq : F q.val = q := by apply Subtype.ext; simp [F, coreOpenRetraction, q.property]
  have hcoord0 := outerCollarSeamCoordinates_smooth d q
  rw [← hFq] at hcoord0
  have hcoord := hcoord0.comp q.val hF
  have hseam0 := outerSeam_smooth d (outerCollarSeamCoordinates d q)
  rw [← hFq] at hseam0
  have hseam := hseam0.comp q.val hcoord
  apply hseam.congr_of_eventuallyEq
  filter_upwards [(globalOuterCollarOpen d).isOpen.mem_nhds q.property] with x hx
  have hF : F x = (⟨x, hx⟩ : globalOuterCollarOpen d) := by
    apply Subtype.ext
    dsimp [F, coreOpenRetraction]
    split <;> simp_all
  simp only [Function.comp_apply]
  rw [hF]
  exact (outerCoreCollar_in_seam d ⟨x, hx⟩).symm

private theorem innerCore_smooth_at_collar (q : globalInnerCollarOpen d) :
    letI := ambientCharts d
    ContMDiffAt (𝓡∂ 4) (𝓡 4) ∞ (Completion.ambientCore d) q.val := by
  letI := ambientCharts d
  letI := ambientManifold d
  let F := coreOpenRetraction d (globalInnerCollarOpen d) q
  have hF := coreOpenRetraction_smooth d (globalInnerCollarOpen d) q
  have hFq : F q.val = q := by apply Subtype.ext; simp [F, coreOpenRetraction, q.property]
  have hcoord0 := innerCollarSeamCoordinates_smooth d q
  rw [← hFq] at hcoord0
  have hcoord := hcoord0.comp q.val hF
  have hseam0 := innerSeam_smooth d (innerCollarSeamCoordinates d q)
  rw [← hFq] at hseam0
  have hseam := hseam0.comp q.val hcoord
  apply hseam.congr_of_eventuallyEq
  filter_upwards [(globalInnerCollarOpen d).isOpen.mem_nhds q.property] with x hx
  have hF : F x = (⟨x, hx⟩ : globalInnerCollarOpen d) := by
    apply Subtype.ext
    dsimp [F, coreOpenRetraction]
    split <;> simp_all
  simp only [Function.comp_apply]
  rw [hF]
  exact (innerCoreCollar_in_seam d ⟨x, hx⟩).symm

private theorem core_smooth_at_interior (x : GlobalBlowup d) (hi : (𝓡∂ 4).IsInteriorPoint x) :
    letI := ambientCharts d
    ContMDiffAt (𝓡∂ 4) (𝓡 4) ∞ (Completion.ambientCore d) x := by
  letI := ambientCharts d
  letI := ambientManifold d
  let P := interiorAtlasData 4 (GlobalBlowup d)
  letI := P.charts
  letI := P.manifold
  let p : InteriorCarrier 4 (GlobalBlowup d) := ⟨x, hi⟩
  let c := chartAt (Model 4) p
  have hcp : c p = extChartAt (𝓡∂ 4) x x := P.chart_apply p p
  have hcoord : extChartAt (𝓡∂ 4) x x ∈ c.target := by
    rw [← hcp]
    exact mem_chart_target (Model 4) p
  have hsource : x ∈ (chartAt (EuclideanHalfSpace 4) x).source := mem_chart_source _ _
  have htarget : Completion.ambientCore d x ∈ (coreInteriorChart d p).source :=
    core_mem_chart_source d p
  apply (contMDiffAt_iff_of_mem_maximalAtlas
    (chart_mem_maximalAtlas (I := 𝓡∂ 4) x) (core_chart_mem_maximal d p) hsource htarget).mpr
  refine ⟨(completion_core_embeddings d).1.continuous.continuousAt, ?_⟩
  have heq : ((coreInteriorChart d p).extend (𝓡 4) ∘ Completion.ambientCore d ∘ (extChartAt (𝓡∂ 4) x).symm) =ᶠ[𝓝 (extChartAt (𝓡∂ 4) x x)] id := by
    filter_upwards [c.open_target.mem_nhds hcoord] with y hy
    have hu : (c.symm y : GlobalBlowup d) ∈ (chartAt (EuclideanHalfSpace 4) x).source := by
      have h := c.map_target hy
      rw [P.chart_source p] at h
      exact h
    have hold : (extChartAt (𝓡∂ 4) x).symm y = (c.symm y : GlobalBlowup d) := by
      calc
        (extChartAt (𝓡∂ 4) x).symm y =
            (extChartAt (𝓡∂ 4) x).symm (c (c.symm y)) := congrArg _ (c.right_inv hy).symm
        _ = (c.symm y : GlobalBlowup d) := by
          rw [P.chart_apply p (c.symm y)]
          exact (extChartAt (𝓡∂ 4) x).left_inv (by simpa [extChartAt_source] using hu)
    simp only [Function.comp_apply, id_eq]
    rw [hold]
    simp only [OpenPartialHomeomorph.extend, modelWithCornersSelf_coe, Function.comp_apply]
    change coreInteriorChart d p (ambientInteriorMap d (c.symm y)) = y
    rw [coreInteriorChart, OpenPartialHomeomorph.lift_openEmbedding_apply]
    exact c.right_inv hy
  exact (contDiff_id.contDiffAt.congr_of_eventuallyEq heq).contDiffWithinAt

private theorem ambientCore_smooth :
    letI := ambientCharts d
    ContMDiff (𝓡∂ 4) (𝓡 4) ∞ (Completion.ambientCore d) := by
  letI := ambientCharts d
  letI := ambientManifold d
  intro x
  rcases originalCore_cover d x with hi | ho | hi
  · exact core_smooth_at_interior d x hi
  · exact outerCore_smooth_at_collar d ⟨x, ho⟩
  · exact innerCore_smooth_at_collar d ⟨x, hi⟩

run_cmd do let e ← IO.getStderr; e.putStrLn "B79:CORE:NOT_PASS"; e.flush
run_cmd do let e ← IO.getStderr; e.putStrLn "B79:ENDS:NOT_PASS"; e.flush
/-- One package retains the exact three chart families in its chosen atlas. -/
structure AmbientSmoothAtlasData where
  charts : ChartedSpace (Model 4) (Completion.Ambient d)
  manifold : letI := charts; IsManifold (𝓡 4) ∞ (Completion.Ambient d)
  core_smooth : letI := charts
    ContMDiff (𝓡∂ 4) (𝓡 4) ∞ (Completion.ambientCore d)
  outer_seam : letI := charts
    IsLocalDiffeomorph Completion.ambientEndModel (𝓡 4) ∞ (Completion.outerSeam d)
  inner_seam : letI := charts
    IsLocalDiffeomorph Completion.ambientEndModel (𝓡 4) ∞ (Completion.innerSeam d)
  outer_end : letI := charts
    IsLocalDiffeomorph Completion.ambientEndModel (𝓡 4) ∞ (Completion.outerOpenEnd d)
  inner_end : letI := charts
    IsLocalDiffeomorph Completion.ambientEndModel (𝓡 4) ∞ (Completion.innerOpenEnd d)
  core_charts : letI := charts
    ∀ p : InteriorCarrier 4 (GlobalBlowup d), coreInteriorChart d p ∈
      IsManifold.maximalAtlas (𝓡 4) ∞ (Completion.Ambient d)
  outer_charts : letI := charts
    ∀ p : UnitS3 × Completion.SeamTime d, outerSeamChart d p ∈
      IsManifold.maximalAtlas (𝓡 4) ∞ (Completion.Ambient d)
  inner_charts : letI := charts
    ∀ p : UnitS3 × Completion.SeamTime d, innerSeamChart d p ∈
      IsManifold.maximalAtlas (𝓡 4) ∞ (Completion.Ambient d)

def AmbientSmoothAtlasSpec (P : AmbientSmoothAtlasData d) : Prop :=
  letI := P.charts
  letI := P.manifold
  ContMDiff (𝓡∂ 4) (𝓡 4) ∞ (Completion.ambientCore d) ∧
  IsLocalDiffeomorph Completion.ambientEndModel (𝓡 4) ∞ (Completion.outerSeam d) ∧
  IsLocalDiffeomorph Completion.ambientEndModel (𝓡 4) ∞ (Completion.innerSeam d) ∧
  IsLocalDiffeomorph Completion.ambientEndModel (𝓡 4) ∞ (Completion.outerOpenEnd d) ∧
  IsLocalDiffeomorph Completion.ambientEndModel (𝓡 4) ∞ (Completion.innerOpenEnd d) ∧
  (∀ p : InteriorCarrier 4 (GlobalBlowup d), coreInteriorChart d p ∈
    IsManifold.maximalAtlas (𝓡 4) ∞ (Completion.Ambient d)) ∧
  (∀ p : UnitS3 × Completion.SeamTime d, outerSeamChart d p ∈
    IsManifold.maximalAtlas (𝓡 4) ∞ (Completion.Ambient d)) ∧
  (∀ p : UnitS3 × Completion.SeamTime d, innerSeamChart d p ∈
    IsManifold.maximalAtlas (𝓡 4) ∞ (Completion.Ambient d))

private theorem atlasData_satisfies_spec (P : AmbientSmoothAtlasData d) :
    AmbientSmoothAtlasSpec d P := by
  exact ⟨P.core_smooth, P.outer_seam, P.inner_seam, P.outer_end, P.inner_end,
    P.core_charts, P.outer_charts, P.inner_charts⟩
theorem ambientSmoothAtlasExists : ∀ {K : Representative} (d : ImmersedDisk K), Nonempty (AmbientSmoothAtlasData d) := by
  intro K d
  letI := ambientCharts d
  letI := ambientManifold d
  exact ⟨{
    charts := ambientCharts d
    manifold := ambientManifold d
    core_smooth := ambientCore_smooth d
    outer_seam := outerSeam_localDiffeomorph d
    inner_seam := innerSeam_localDiffeomorph d
    outer_end := outerEnd_localDiffeomorph d
    inner_end := innerEnd_localDiffeomorph d
    core_charts := core_chart_mem_maximal d
    outer_charts := outer_chart_mem_maximal d
    inner_charts := inner_chart_mem_maximal d
  }⟩

def ambientSmoothAtlasData : ∀ {K : Representative} (d : ImmersedDisk K), AmbientSmoothAtlasData d :=
  fun {K} d => Classical.choice (ambientSmoothAtlasExists d)

theorem ambientSmoothAtlas_spec : ∀ {K : Representative} (d : ImmersedDisk K), AmbientSmoothAtlasSpec d (ambientSmoothAtlasData d) := by
  intro K d
  exact atlasData_satisfies_spec d (ambientSmoothAtlasData d)

theorem ambientSmoothAtlas_full_value : ∀ {K : Representative} (d : ImmersedDisk K), ambientSmoothAtlasData d = Classical.choice (ambientSmoothAtlasExists d) := by
  intro K d
  rfl

run_cmd do let e ← IO.getStderr; e.putStrLn "B79:WHOLE:NOT_PASS"; e.flush
run_cmd do let e ← IO.getStderr; e.putStrLn "B79:SOURCE_EOF:NOT_PASS"; e.flush
-- Unregistered, uncompiled draft. No Lean execution or proof PASS is claimed.
end KnotHolonomy.ProofExecution20261113.CompletionAmbientSmoothAtlas

