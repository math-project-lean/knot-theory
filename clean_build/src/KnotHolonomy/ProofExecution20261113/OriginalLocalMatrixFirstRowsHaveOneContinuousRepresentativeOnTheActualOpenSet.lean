import KnotHolonomy.ProofExecution20261113.OriginalCoulombOverlapHasItsActualRelativeGauge
import KnotHolonomy.ProofExecution20261113.OriginalRelativeCoulombOverlapKeepsItsActualLimit
import KnotHolonomy.ProofExecution20261113.OriginalCoulombOverlapWindowsShareTheirActualSubsequence
import KnotHolonomy.ProofExecution20261113.OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Set Filter MeasureTheory Matrix
open scoped _root_.Topology ContDiff NNReal ENNReal BigOperators Matrix Matrix.Norms.Elementwise Pointwise
open KnotHolonomy.Analysis.SU2AngularConnection (Matrix2)
open KnotHolonomy.Analysis.SU2BoundaryPlane (SU2)
open KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofExecution20261113
open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (E4 Ball V)
open OriginalCoulombOverlapHasItsActualRelativeGauge
open OriginalSmoothDilationGaugeHasItsActualUniformMatrixJets (direction)
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (matrixRead)
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 900000
set_option maxHeartbeats 15000000
open OriginalUnitBallSecondWeakJetsHaveTheirActualSymmetry (μ)
open OriginalH1GaugeHasItsActualWeakSecondJet (GaugeSecondJet weakMatrixSecond)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 20000000
open scoped BoundedContinuousFunction
open OriginalRelativeCoulombOverlapKeepsItsActualLimit
open OriginalCoulombOverlapWindowsShareTheirActualSubsequence
open OriginalGoodBallCoulombHasItsSameHolderFields (WholeWeakRow)
set_option maxHeartbeats 34000000
set_option maxRecDepth 18000
set_option maxHeartbeats 48000000

namespace KnotHolonomy.ProofExecution20261113.OriginalLocalMatrixFirstRowsHaveOneContinuousRepresentativeOnTheActualOpenSet

open private slot_memLp_norm_bound rebuildBCF rebuildBCF_rep mem_closed_on_open_of_ae from
  KnotHolonomy.ProofExecution20261113.OriginalRelativeCoulombOverlapKeepsItsActualLimit

/-- Each real coordinate uses the same bound, obtained by adding the
matrix norms of the value and the four first derivatives. -/
private theorem scalar_rows_and_budget
    (O : Set E4) (hO : IsOpen O)
    (f : E4 → Matrix2) (P : Fin 4 → E4 → Matrix2)
    (hf : MemLp f 6 ((volume : Measure E4).restrict O))
    (hP : ∀ j, MemLp (P j) 6 ((volume : Measure E4).restrict O) ∧
      overlapWeakDerivative O f (P j) j)
    (c : MatrixSlot) :
    let ν := (volume : Measure E4).restrict O
    let u := fun x => slotRead c (f x)
    let v := fun j x => slotRead c (P j x)
    MemLp u 6 ν ∧
      (∀ j, MemLp (v j) 6 ν ∧ WholeWeakRow O j u (v j)) ∧
      (eLpNorm u 6 ν).toReal + ∑ j, (eLpNorm (v j) 6 ν).toReal ≤
        (eLpNorm f 6 ν).toReal + ∑ j, (eLpNorm (P j) 6 ν).toReal := by
  intro ν u v
  have hvalue :
      MemLp u 6 ν ∧
      (eLpNorm u 6 ν).toReal ≤ (eLpNorm f 6 ν).toReal :=
    slot_memLp_norm_bound hf c
  have hderivative (j : Fin 4) :
      MemLp (v j) 6 ν ∧
      (eLpNorm (v j) 6 ν).toReal ≤ (eLpNorm (P j) 6 ν).toReal :=
    slot_memLp_norm_bound (hP j).1 c
  have hrow (j : Fin 4) : WholeWeakRow O j u (v j) :=
    the_actual_matrix_weak_row_gives_its_scalar_overlaps
      O hO f (P j) j hf.aestronglyMeasurable
      (hP j).1.aestronglyMeasurable (hP j).2 c
  refine ⟨hvalue.1, fun j => ⟨(hderivative j).1, hrow j⟩, ?_⟩
  exact add_le_add hvalue.2 (Finset.sum_le_sum fun j _ => (hderivative j).2)

/-- Apply the finite scalar extraction to a constant sequence of first
rows. The representative at index zero already represents the given f. -/
private theorem matrix_on_compact_window
    (O : Set E4) (hO : IsOpen O)
    (f : E4 → Matrix2) (P : Fin 4 → E4 → Matrix2)
    (hf : MemLp f 6 ((volume : Measure E4).restrict O))
    (hP : ∀ j, MemLp (P j) 6 ((volume : Measure E4).restrict O) ∧
      overlapWeakDerivative O f (P j) j)
    (K : Set E4) (hK : IsCompact K) (hKO : K ⊆ O) :
    ∃ g : K →ᵇ Matrix2, MatrixRep K f g := by
  classical
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
  obtain ⟨χ, W, _, hKW, _, hχ, hχc, hχO, hχ1⟩ :=
    the_actual_compact_overlap_has_its_common_supported_cutoff K O hK hO hKO
  have hone : ∀ x ∈ K, χ x = 1 := fun x hx => hχ1 x (hKW hx)
  obtain ⟨C, _, extract⟩ :=
    FourCoordinateLocalWeakL6FiniteHolderExtraction.original_local_w16_finite_collection_common_holder_subsequence
      O hO χ hχ hχc hχO
  let ν := (volume : Measure E4).restrict O
  let M := (eLpNorm f 6 ν).toReal + ∑ j, (eLpNorm (P j) 6 ν).toReal
  have hM : 0 ≤ M :=
    add_nonneg ENNReal.toReal_nonneg
      (Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg)
  let e : MatrixSlot ≃ Fin (Fintype.card MatrixSlot) := Fintype.equivFin MatrixSlot
  let u (k : Fin (Fintype.card MatrixSlot)) (x : E4) :=
    slotRead (e.symm k) (f x)
  let v (k : Fin (Fintype.card MatrixSlot)) (j : Fin 4) (x : E4) :=
    slotRead (e.symm k) (P j x)
  have hdata (k : Fin (Fintype.card MatrixSlot)) :
      MemLp (u k) 6 ν ∧
      (∀ j, MemLp (v k j) 6 ν ∧ WholeWeakRow O j (u k) (v k j)) ∧
      (eLpNorm (u k) 6 ν).toReal + ∑ j, (eLpNorm (v k j) 6 ν).toReal ≤ M :=
    scalar_rows_and_budget O hO f P hf hP (e.symm k)
  let values : ℕ → Fin (Fintype.card MatrixSlot) → E4 → ℝ :=
    fun _ => u
  let derivatives : ℕ → Fin (Fintype.card MatrixSlot) → Fin 4 → E4 → ℝ :=
    fun _ => v
  have hvalues (n : ℕ) (k : Fin (Fintype.card MatrixSlot)) :
      MemLp (values n k) 6 ν :=
    (hdata k).1
  have hderivatives (n : ℕ) (k : Fin (Fintype.card MatrixSlot)) (j : Fin 4) :
      MemLp (derivatives n k j) 6 ν ∧
        WholeWeakRow O j (values n k) (derivatives n k j) :=
    (hdata k).2.1 j
  have hbound (n : ℕ) (k : Fin (Fintype.card MatrixSlot)) :
      (eLpNorm (values n k) 6 ν).toReal +
        ∑ j, (eLpNorm (derivatives n k j) 6 ν).toReal ≤ M :=
    (hdata k).2.2
  obtain ⟨w, s, l, _, hRep, _⟩ :=
    extract K hK hone (Fintype.card MatrixSlot)
      values derivatives M hM hvalues hderivatives hbound
  let w₀ : MatrixSlot → (K →ᵇ ℝ) := fun c => w 0 (e c)
  have hread (c : MatrixSlot) :
      ∀ᵐ x ∂(volume : Measure E4).restrict K,
        ∀ hx : x ∈ K, w₀ c ⟨x,hx⟩ = slotRead c (f x) := by
    simpa only [w₀, values, u, Equiv.symm_apply_apply] using hRep 0 (e c)
  exact ⟨rebuildBCF w₀, rebuildBCF_rep f w₀ hread⟩

/-- Index windows by their centers in O. Their interiors contain the
centers, and the enclosing compact balls lie entirely inside O. -/
private theorem open_windows_with_values
    (O : Set E4) (hO : IsOpen O) (f : E4 → Matrix2)
    (hwindow : ∀ K : Set E4, IsCompact K → K ⊆ O →
      ∃ g : K →ᵇ Matrix2, MatrixRep K f g) :
    ∃ (U : O → Set E4) (H : O → E4 → Matrix2),
      (∀ i, IsOpen (U i)) ∧
      (∀ i, (i : E4) ∈ U i) ∧
      (∀ i, U i ⊆ O) ∧
      (∀ i, ContinuousOn (H i) (U i)) ∧
      ∀ i, H i =ᵐ[(volume : Measure E4).restrict (U i)] f := by
  classical
  have hradius (i : O) :
      ∃ r : ℝ, 0 < r ∧ Metric.closedBall (i : E4) r ⊆ O :=
    Metric.nhds_basis_closedBall.mem_iff.mp (hO.mem_nhds i.property)
  choose r hr hsub using hradius
  let K (i : O) := Metric.closedBall (i : E4) (r i)
  let U (i : O) := Metric.ball (i : E4) (r i)
  have hcompact (i : O) : IsCompact (K i) :=
    isCompact_closedBall (i : E4) (r i)
  have hUK (i : O) : U i ⊆ K i :=
    Metric.ball_subset_closedBall
  have hrep (i : O) : ∃ g : K i →ᵇ Matrix2, MatrixRep (K i) f g :=
    hwindow (K i) (hcompact i) (hsub i)
  choose g hg using hrep
  let H (i : O) := onAmbient (g i)
  have hrestrict (i : O) :
      (H i =ᵐ[(volume : Measure E4).restrict (U i)] f) ∧
      ContinuousOn (H i) (U i) :=
    the_actual_window_matrix_representatives_restrict_to_the_same_values
      (K i) (U i) f (g i) (hcompact i).isClosed.measurableSet.nullMeasurableSet
      (hUK i) (hg i)
  have hopen (i : O) : IsOpen (U i) :=
    Metric.isOpen_ball
  have hcenter (i : O) : (i : E4) ∈ U i :=
    Metric.mem_ball_self (hr i)
  have hinside (i : O) : U i ⊆ O :=
    (hUK i).trans (hsub i)
  have hcont (i : O) : ContinuousOn (H i) (U i) :=
    (hrestrict i).2
  have hae (i : O) : H i =ᵐ[(volume : Measure E4).restrict (U i)] f :=
    (hrestrict i).1
  exact ⟨U, H, hopen, hcenter, hinside, hcont, hae⟩

/-- On each intersection, both restrictions represent the original
matrix. Openness upgrades this equality to equality at every point. -/
private theorem agree_on_open_intersections
    (O : Set E4) (f : E4 → Matrix2)
    (U : O → Set E4) (H : O → E4 → Matrix2)
    (hopen : ∀ i, IsOpen (U i))
    (hcontinuous : ∀ i, ContinuousOn (H i) (U i))
    (hae : ∀ i, H i =ᵐ[(volume : Measure E4).restrict (U i)] f)
    (i j : O) :
    EqOn (H i) (H j) (U i ∩ U j) := by
  let D := U i ∩ U j
  have hi : D ⊆ U i := inter_subset_left
  have hj : D ⊆ U j := inter_subset_right
  have hleft : H i =ᵐ[(volume : Measure E4).restrict D] f :=
    ae_mono (Measure.restrict_mono hi le_rfl) (hae i)
  have hright : H j =ᵐ[(volume : Measure E4).restrict D] f :=
    ae_mono (Measure.restrict_mono hj le_rfl) (hae j)
  exact the_actual_open_overlap_matrix_values_are_determined_by_their_ae_values
    D (H i) (H j) ((hopen i).inter (hopen j))
    ((hcontinuous i).mono hi) ((hcontinuous j).mono hj)
    (hleft.trans hright.symm)

/-- Read at the window centered at the argument. A countable subcover
is needed only when combining the exceptional null sets. -/
private theorem patch_centered_values
    (O : Set E4) (f : E4 → Matrix2)
    (U : O → Set E4) (H : O → E4 → Matrix2)
    (hopen : ∀ i, IsOpen (U i))
    (hcenter : ∀ i, (i : E4) ∈ U i)
    (hsub : ∀ i, U i ⊆ O)
    (hcontinuous : ∀ i, ContinuousOn (H i) (U i))
    (hae : ∀ i, H i =ᵐ[(volume : Measure E4).restrict (U i)] f) :
    ∃ F : E4 → Matrix2, ContinuousOn F O ∧
      F =ᵐ[(volume : Measure E4).restrict O] f := by
  classical
  let F (x : E4) := if hx : x ∈ O then H ⟨x,hx⟩ x else 0
  have hlocal (i : O) : EqOn F (H i) (U i) := by
    intro x hx
    have hxO : x ∈ O := hsub i hx
    let j : O := ⟨x,hxO⟩
    have hxj : x ∈ U j := hcenter j
    have heq : H j x = H i x :=
      agree_on_open_intersections O f U H hopen hcontinuous hae j i ⟨hxj,hx⟩
    dsimp only [F]
    rw [dite_eq_left hxO]
    exact heq
  have hF : ContinuousOn F O := by
    intro x hx
    let i : O := ⟨x,hx⟩
    have hFi : ContinuousOn F (U i) :=
      (hcontinuous i).congr (hlocal i)
    have hn : U i ∈ 𝓝 x := (hopen i).mem_nhds (hcenter i)
    exact (hFi.continuousAt hn).continuousWithinAt
  have hFa (i : O) :
      F =ᵐ[(volume : Measure E4).restrict (U i)] f := by
    filter_upwards [ae_restrict_mem (hopen i).measurableSet, hae i] with x hx hfx
    exact (hlocal i hx).trans hfx
  have hcover : O ⊆ ⋃ i, U i := by
    intro x hx
    exact mem_iUnion.mpr ⟨⟨x,hx⟩, hcenter ⟨x,hx⟩⟩
  obtain ⟨t, ht, hcount⟩ :=
    (HereditarilyLindelofSpace.isLindelof O).elim_countable_subcover U hopen hcover
  letI : Countable t := ht.to_subtype
  let Vt (i : t) := U i.val
  have hforward : O ⊆ ⋃ i : t, Vt i := by
    intro x hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hcount hx)
    obtain ⟨hit, hxi⟩ := mem_iUnion.mp hi
    exact mem_iUnion.mpr ⟨⟨i,hit⟩, hxi⟩
  have hback : (⋃ i : t, Vt i) ⊆ O := by
    intro x hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx
    exact hsub i.val hi
  have hcoverEq : (⋃ i : t, Vt i) = O :=
    Subset.antisymm hback hforward
  have hrestricted (i : t) :
      F =ᵐ[(volume : Measure E4).restrict (Vt i)] f :=
    hFa i.val
  have hcountAE :
      F =ᵐ[(volume : Measure E4).restrict (⋃ i : t, Vt i)] f :=
    (ae_eq_restrict_iUnion_iff Vt F f).2 hrestricted
  rw [hcoverEq] at hcountAE
  exact ⟨F, hF, hcountAE⟩

theorem the_first_weak_matrix_rows_in_sixth_power_have_one_continuous_value_on_the_whole_open_set :
  ∀ (O : Set E4) (f : E4 → Matrix2) (P : Fin 4 → E4 → Matrix2),
    let η := (volume : Measure E4).restrict O
    IsOpen O → MemLp f 6 η →
    (∀ j, MemLp (P j) 6 η ∧ overlapWeakDerivative O f (P j) j) →
    ∃ F : E4 → Matrix2, ContinuousOn F O ∧ (F =ᵐ[η] f) ∧
      (∀ G : E4 → Matrix2, ContinuousOn G O → G =ᵐ[η] f → EqOn G F O) ∧
      ∀ Z : Set Matrix2, IsClosed Z → (∀ᵐ x ∂η, f x ∈ Z) → MapsTo F O Z := by
  intro O f P η hO hf hP
  have hwindows (K : Set E4) (hK : IsCompact K) (hKO : K ⊆ O) :
      ∃ g : K →ᵇ Matrix2, MatrixRep K f g :=
    matrix_on_compact_window O hO f P hf hP K hK hKO
  obtain ⟨U, H, hopen, hcenter, hsub, hcontinuous, hae⟩ :=
    open_windows_with_values O hO f hwindows
  obtain ⟨F, hF, hFae⟩ :=
    patch_centered_values O f U H hopen hcenter hsub hcontinuous hae
  refine ⟨F, hF, hFae, ?_, ?_⟩
  · intro G hG hGae
    have hGF : G =ᵐ[η] F := hGae.trans hFae.symm
    exact the_actual_open_overlap_matrix_values_are_determined_by_their_ae_values
      O G F hO hG hF hGF
  · intro Z hZ hfZ
    have hFZ : ∀ᵐ x ∂η, F x ∈ Z := by
      filter_upwards [hFae, hfZ] with x hx hxZ
      rw [hx]
      exact hxZ
    intro x hx
    exact mem_closed_on_open_of_ae hO hF hZ hFZ x hx

end KnotHolonomy.ProofExecution20261113.OriginalLocalMatrixFirstRowsHaveOneContinuousRepresentativeOnTheActualOpenSet
