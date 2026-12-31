import KnotHolonomy.ProofExecution20261113.OriginalMovingAnnularAtomsAreRecapturedOnTheirMaximalPhysicalClock
import KnotHolonomy.ProofExecution20261113.OriginalMaximalRetainedDisksRealizeTheirJointPhysicalDefect
import KnotHolonomy.ProofExecution20261113.OriginalMaximalRetainedChargesControlAllFurtherSynchronizedClocks
import KnotHolonomy.ProofExecution20261113.OriginalSynchronizedRetainedBubblesAreQuantizedByTheirRelativeCentres
import KnotHolonomy.ProofExecution20261113.OriginalJointPhysicalBubbleChargesControlRelativeScales
import KnotHolonomy.ProofExecution20261113.OriginalRetainedPhysicalChildHasItsActualProtectedClassicalASD

noncomputable section
open Set Filter MeasureTheory Matrix KnotHolonomy.FullContracts20261013
open scoped _root_.Topology ENNReal NNReal ContDiff BigOperators Matrix Matrix.Norms.Elementwise
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

namespace KnotHolonomy.ProofExecution20261113.OriginalMaximalPhysicalClockHasItsFiniteSeparatorTree
open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (E4 V MetricField)
open OriginalAffineWeakConnectionEntersItsActualCoulombGraph (OriginalNativeAffineWeakRows)
open OriginalNativeCurvatureObservationsFeedTheirActualInnerPlateau
  (nativeObservedEnergyDensity nativeCutoffEnergyDensity)
open OriginalSelectedPhysicalLogNeckHasItsNativeProjectedForcingBound (ActualB2150NativeProjectedEnvelope)
open OriginalLargeWeakPhysicalLogCellHasItsActualPositiveSignedRescaledLimit
  (actualLargeWeakLogInverseDilation actualLargeWeakLogClosedSupport actualLargeWeakLogNormalizedClip)
open OriginalRetainedPhysicalChildHasItsActualProtectedClassicalASD
open OriginalRetainedQuantumIsChargedToItsOwnParentAtom
open OriginalEveryPositiveInteriorAtomHasItsActualQuantizedDescendant
open OriginalRetainedChargeDeterminesItsPhysicalAnnularDefect
open OriginalJointPhysicalBubbleChargesControlRelativeScales
open OriginalSynchronizedRetainedBubblesAreQuantizedByTheirRelativeCentres
open OriginalMaximalRetainedChargesControlAllFurtherSynchronizedClocks
open OriginalMaximalRetainedDisksRealizeTheirJointPhysicalDefect
open private oldClock from KnotHolonomy.ProofExecution20261113.OriginalMovingAnnularAtomsAreRecapturedOnTheirMaximalPhysicalClock
open private d231_closed_eventual_upper d231_finite_open_eventual_lower from
  KnotHolonomy.ProofExecution20261113.OriginalBufferedSeparatorResidualHasItsActualWeakMeasureDefect

/-- The diameter is measured in the original physical coordinates.  Before
the last collision we use the larger of that diameter and the leaf radii. -/
def bodyRadius (X : ℕ → ℕ → E4) (d : ℕ → ℕ → ℝ) (Q : Finset ℕ) (j : ℕ) : ℝ :=
  if h : Q.Nonempty then
    (Q ×ˢ Q).sup' (h.product h) (fun p => max (d p.1 j) (dist (X p.1 j) (X p.2 j)))
  else 0

def bodyMean (X : ℕ → ℕ → E4) (Q : Finset ℕ) (j : ℕ) : E4 :=
  (Q.card : ℝ)⁻¹ • ∑ r ∈ Q, X r j

def bodyOffset (X : ℕ → ℕ → E4) (d : ℕ → ℕ → ℝ) (Q : Finset ℕ) (r j : ℕ) : E4 :=
  (bodyRadius X d Q j)⁻¹ • (X r j - bodyMean X Q j)

def splitKids (z : Finset ℕ → ℕ → E4) (Q : Finset ℕ) : Finset (Finset ℕ) := by
  classical
  exact if 1 < Q.card then Q.image (fun r => Q.filter (fun q => z Q q = z Q r)) else ∅

def onPhysicalEdge (n : ℕ) (X : ℕ → ℕ → E4) (d : ℕ → ℕ → ℝ)
    (forest : Finset (Finset ℕ)) (z : Finset ℕ → ℕ → E4) (Q : Finset ℕ) (B : ℕ → ℝ) : Prop :=
  Q ∈ forest ∧ ((Q = Finset.range n ∧ B = fun _ => 1) ∨
    ∃ P ∈ forest, Q ∈ splitKids z P ∧ B = bodyRadius X d P)

/-- All subsets are normalized on one clock.  Only the clusters enter the
tree; branching vertices do not create additional signed charges. -/
def actualSeparatorTree (x₀ : E4) (n : ℕ) (X : ℕ → ℕ → E4) (d : ℕ → ℕ → ℝ)
    (ν : ℕ → Measure E4) (k : ℕ → ℤ) (forest : Finset (Finset ℕ))
    (z : Finset ℕ → ℕ → E4) : Prop :=
  (∀ r < n, k r < 0 ∧ jointCharge (k r) = (ν r Set.univ).toReal ∧
    4 * Real.pi ^ 2 ≤ jointCharge (k r) ∧ {r} ∈ forest ∧
    bodyMean X {r} = X r ∧ bodyRadius X d {r} = d r ∧ splitKids z {r} = ∅) ∧
  (n = 0 → forest = ∅) ∧ (0 < n → Finset.range n ∈ forest) ∧
  (forest.filter (fun Q => 1 < Q.card)).card ≤ n - 1 ∧
  (∀ Q ∈ forest, Q.Nonempty ∧ Q ⊆ Finset.range n ∧
    (Q ≠ Finset.range n → ∃! P, P ∈ forest ∧ Q ∈ splitKids z P)) ∧
  (∀ Q ∈ forest, ∀ P ∈ forest, Q ⊆ P ∨ P ⊆ Q ∨ Disjoint Q P) ∧
  (∀ Q : Finset ℕ, Q.Nonempty → Q ⊆ Finset.range n →
    (∀ j, 0 < bodyRadius X d Q j) ∧ Tendsto (bodyMean X Q) atTop (𝓝 x₀) ∧
    Tendsto (bodyRadius X d Q) atTop (𝓝 0) ∧
    (∀ r ∈ Q, Tendsto (bodyOffset X d Q r) atTop (𝓝 (z Q r))) ∧
    (1 < Q.card →
      (∀ᶠ j in atTop, ∃ r ∈ Q, ∃ s ∈ Q, bodyRadius X d Q j = dist (X r j) (X s j)) ∧
      (∃ r ∈ Q, ∃ s ∈ Q, dist (z Q r) (z Q s) = 1) ∧
      (∀ r ∈ Q, Tendsto (fun j => d r j / bodyRadius X d Q j) atTop (𝓝 0)) ∧
      2 ≤ (splitKids z Q).card ∧
      (↑(splitKids z Q) : Set (Finset ℕ)).PairwiseDisjoint id ∧
      (splitKids z Q).biUnion id = Q ∧
      (∑ C ∈ splitKids z Q, ∑ i ∈ C, k i) = ∑ i ∈ Q, k i ∧
      (∑ C ∈ splitKids z Q, ∑ i ∈ C, jointCharge (k i)) = ∑ i ∈ Q, jointCharge (k i) ∧
      ∀ C ∈ splitKids z Q, C.Nonempty ∧ C ⊂ Q ∧ (Q ∈ forest → C ∈ forest) ∧
        Tendsto (fun j => bodyRadius X d C j / bodyRadius X d Q j) atTop (𝓝 0) ∧
        ∀ r ∈ C, (∀ s ∈ Q, s ∈ C ↔ z Q s = z Q r) ∧
          Tendsto (fun j => (bodyRadius X d Q j)⁻¹ • (bodyMean X C j - bodyMean X Q j))
            atTop (𝓝 (z Q r)) ∧
          ∀ C' ∈ splitKids z Q, C' ≠ C → ∀ s ∈ C', 0 < dist (z Q r) (z Q s)))

section Scales
variable {X : ℕ → ℕ → E4} {d : ℕ → ℕ → ℝ} {Q P : Finset ℕ} {i l : ℕ}
    {A : Finset ℕ} {x₀ : E4} {z : Finset ℕ → ℕ → E4}

private theorem attained (hQ : Q.Nonempty) (X : ℕ → ℕ → E4) (d : ℕ → ℕ → ℝ) (j : ℕ) :
    ∃ i ∈ Q, ∃ l ∈ Q, bodyRadius X d Q j = max (d i j) (dist (X i j) (X l j)) := by
  unfold bodyRadius
  rw [dif_pos hQ]
  obtain ⟨⟨i,l⟩,h,e⟩ := Finset.exists_mem_eq_sup' (s := Q ×ˢ Q) (hQ.product hQ)
    (fun p : ℕ × ℕ => max (d p.1 j) (dist (X p.1 j) (X p.2 j)))
  exact ⟨i,(Finset.mem_product.mp h).1,l,(Finset.mem_product.mp h).2,e⟩

private theorem controls (hi : i ∈ Q) (hl : l ∈ Q) (j : ℕ) :
    d i j ≤ bodyRadius X d Q j ∧ dist (X i j) (X l j) ≤ bodyRadius X d Q j := by
  rw [← max_le_iff]
  unfold bodyRadius
  rw [dif_pos (show Q.Nonempty from ⟨i,hi⟩)]
  exact Finset.le_sup' (fun p : ℕ × ℕ => max (d p.1 j) (dist (X p.1 j) (X p.2 j)))
    (show (i,l) ∈ Q ×ˢ Q from Finset.mem_product.mpr ⟨hi,hl⟩)

private theorem radPos (hd : ∀ i ∈ A, ∀ j, 0 < d i j) (hQ : Q.Nonempty) (hQA : Q ⊆ A)
    (X : ℕ → ℕ → E4) (j : ℕ) : 0 < bodyRadius X d Q j := by
  obtain ⟨i,hi⟩ := hQ
  exact lt_of_lt_of_le (hd i (hQA hi) j) (controls hi hi j).1

private theorem baryBound (hi : i ∈ Q) (j : ℕ) :
    dist (X i j) (bodyMean X Q j) ≤ bodyRadius X d Q j := by
  have hpos : (0 : ℝ) < Q.card := by exact_mod_cast Finset.card_pos.mpr ⟨i,hi⟩
  have he : X i j - bodyMean X Q j =
      (Q.card : ℝ)⁻¹ • ∑ l ∈ Q, (X i j - X l j) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℝ,smul_sub,
      inv_smul_smul₀ hpos.ne']
    rfl
  rw [dist_eq_norm,he,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hpos),
    inv_mul_le_iff₀ hpos]
  refine (norm_sum_le _ _).trans ?_
  simpa only [Finset.sum_const,nsmul_eq_mul] using
    Finset.sum_le_sum (s := Q) (f := fun l => ‖X i j - X l j‖)
      (g := fun _ => bodyRadius X d Q j) (fun l hl => by
        rw [← dist_eq_norm]; exact (controls hi hl j).2)

private theorem scaledDist (hi : i ∈ Q) (hl : l ∈ Q) (hd : ∀ j, 0 < d i j) (j : ℕ) :
    dist (bodyOffset X d Q i j) (bodyOffset X d Q l j) =
      dist (X i j) (X l j) / bodyRadius X d Q j := by
  have hR : 0 < bodyRadius X d Q j := lt_of_lt_of_le (hd j) (controls hi hi j).1
  rw [dist_eq_norm,bodyOffset,bodyOffset,← smul_sub,sub_sub_sub_cancel_right,
    norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hR),← dist_eq_norm,div_eq_mul_inv,mul_comm]

private theorem chooseClock (A : Finset ℕ) (X : ℕ → ℕ → E4)
    (hd : ∀ i ∈ A, ∀ j, 0 < d i j) :
    ∃ (u : ℕ → ℕ) (z : Finset ℕ → ℕ → E4), StrictMono u ∧
      ∀ Q : Finset ℕ, Q ⊆ A → ∀ i ∈ Q,
        Tendsto (bodyOffset (fun r => X r ∘ u) (fun r => d r ∘ u) Q i) atTop (𝓝 (z Q i)) := by
  classical
  let f : ℕ → Finset ℕ × ℕ → E4 := fun j p =>
    if p.1 ⊆ A ∧ p.2 ∈ p.1 then bodyOffset X d p.1 p.2 j else 0
  have hc : IsCompact (Set.univ.pi fun _ : Finset ℕ × ℕ => Metric.closedBall (0 : E4) 1) :=
    isCompact_univ_pi fun _ => isCompact_closedBall _ _
  have ht (j : ℕ) : f j ∈ Set.univ.pi (fun _ => Metric.closedBall (0 : E4) 1) := by
    rintro ⟨Q,i⟩ _
    rw [Metric.mem_closedBall,dist_zero_right]
    dsimp only [f]
    split
    · rename_i h
      have hr := radPos hd ⟨i,h.2⟩ h.1 X j
      rw [bodyOffset,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hr),
          inv_mul_le_iff₀ hr,mul_one,← dist_eq_norm]
      exact baryBound h.2 j
    · simp
  obtain ⟨l,_,u,hu,hl⟩ := hc.isSeqCompact (x := f) ht
  refine ⟨u,(fun Q i => l (Q,i)),hu,?_⟩
  intro Q hQ i hi
  refine ((tendsto_pi_nhds.mp hl) (Q,i)).congr ?_
  intro j
  change (if Q ⊆ A ∧ i ∈ Q then bodyOffset X d Q i (u j) else 0) = _
  rw [if_pos ⟨hQ,hi⟩]
  rfl

private theorem limitsOfBody (hQ : Q.Nonempty) (hQA : Q ⊆ A)
    (hx : ∀ i ∈ A, Tendsto (X i) atTop (𝓝 x₀)) (hd : ∀ i ∈ A, ∀ j, 0 < d i j)
    (h0 : ∀ i ∈ A, Tendsto (d i) atTop (𝓝 0)) :
    Tendsto (bodyMean X Q) atTop (𝓝 x₀) ∧ Tendsto (bodyRadius X d Q) atTop (𝓝 0) := by
  have hpos : (0 : ℝ) < Q.card := by exact_mod_cast Finset.card_pos.mpr hQ
  constructor
  · have h := tendsto_finsetSum Q (fun i hi => hx i (hQA hi))
    have hh := (tendsto_const_nhds (x := (Q.card : ℝ)⁻¹)).smul h
    rw [Finset.sum_const,← Nat.cast_smul_eq_nsmul ℝ,inv_smul_smul₀ hpos.ne'] at hh
    exact hh
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have H (i : ℕ) (hi : i ∈ Q) (l : ℕ) (hl : l ∈ Q) :
      ∀ᶠ j in atTop, max (d i j) (dist (X i j) (X l j)) < ε := by
    have ht := (h0 i (hQA hi)).max ((hx i (hQA hi)).dist (hx l (hQA hl)))
    rw [dist_self,max_self] at ht
    exact ht.eventually (gt_mem_nhds hε)
  filter_upwards [(eventually_all_finset Q).mpr (fun i hi =>
    (eventually_all_finset Q).mpr (H i hi))] with j hj
  obtain ⟨i,hi,l,hl,e⟩ := attained hQ X d j
  rw [Real.dist_eq,sub_zero,abs_of_pos (radPos hd hQ hQA X j),e]
  exact hj i hi l hl

private theorem smallLeaves (hQA : Q ⊆ A) (h : 1 < Q.card)
    (hd : ∀ i ∈ A, ∀ j, 0 < d i j)
    (hsep : ∀ i ∈ A, ∀ l ∈ A, i ≠ l →
      Tendsto (fun j => dist (X i j) (X l j) / (d i j + d l j)) atTop atTop)
    (hi : i ∈ Q) :
    Tendsto (fun j => d i j / bodyRadius X d Q j) atTop (𝓝 0) := by
  obtain ⟨l,hl,hil⟩ : ∃ l ∈ Q, i ≠ l := by
    by_contra! h'
    exact (not_le.mpr h) (Finset.card_le_one.mpr (fun r hr s hs => (h' r hr).symm.trans (h' s hs)))
  have hu := hsep i (hQA hi) l (hQA hl) hil
  have hv : Tendsto (fun j => bodyRadius X d Q j / d i j) atTop atTop := by
    refine tendsto_atTop_mono (fun j => ?_) hu
    exact div_le_div₀ (radPos hd ⟨i,hi⟩ hQA X j).le (controls hi hl j).2
      (hd i (hQA hi) j) (le_add_of_nonneg_right (hd l (hQA hl) j).le)
  simpa only [Function.comp_def,inv_div] using tendsto_inv_atTop_zero.comp hv

/-- No label can realize the diameter by its radius at late times.
A pair realizing it along infinitely many times realizes distance one in the limit. -/
private theorem diameter (h : 1 < Q.card)
    (hd : ∀ i ∈ Q, ∀ j, 0 < d i j)
    (hs : ∀ i ∈ Q, Tendsto (fun j => d i j / bodyRadius X d Q j) atTop (𝓝 0))
    (hz : ∀ i ∈ Q, Tendsto (bodyOffset X d Q i) atTop (𝓝 (z Q i))) :
    (∀ᶠ j in atTop, ∃ r ∈ Q, ∃ s ∈ Q, bodyRadius X d Q j = dist (X r j) (X s j)) ∧
    ∃ r ∈ Q, ∃ s ∈ Q, dist (z Q r) (z Q s) = 1 := by
  have hQ : Q.Nonempty := Finset.card_pos.mp (by omega)
  have hp := radPos hd hQ (Finset.Subset.refl Q) X
  have H : ∀ᶠ j in atTop, ∃ r ∈ Q, ∃ s ∈ Q, bodyRadius X d Q j = dist (X r j) (X s j) := by
    filter_upwards [(eventually_all_finset Q).mpr (fun i hi =>
      (hs i hi).eventually (gt_mem_nhds zero_lt_one))] with j hj
    obtain ⟨i,hi,l,hl,e⟩ := attained hQ X d j
    have hi' := (div_lt_one₀ (hp j)).mp (hj i hi)
    refine ⟨i,hi,l,hl,e.trans (max_eq_right ?_)⟩
    by_contra! hlt
    rw [max_eq_left hlt.le] at e
    exact hi'.ne e.symm
  refine ⟨H,?_⟩
  by_contra! hn
  have ha (i : ℕ) (hi : i ∈ Q) (l : ℕ) (hl : l ∈ Q) :
      ∀ᶠ j in atTop, dist (bodyOffset X d Q i j) (bodyOffset X d Q l j) ≠ 1 :=
    ((hz i hi).dist (hz l hl)).eventually (eventually_ne_nhds (hn i hi l hl))
  obtain ⟨j,⟨i,hi,l,hl,he⟩,hu⟩ := (H.and ((eventually_all_finset Q).mpr (fun i hi =>
    (eventually_all_finset Q).mpr (ha i hi)))).exists
  apply hu i hi l hl
  rw [scaledDist hi hl (hd i hi), ← he,div_self (hp j).ne']

private theorem smallCluster (hQ : Q.Nonempty)
    (hd : ∀ i ∈ Q, ∀ j, 0 < d i j)
    {B : ℕ → ℝ} (hB : ∀ j, 0 < B j)
    (hs : ∀ i ∈ Q, Tendsto (fun j => d i j / B j) atTop (𝓝 0))
    (hx : ∀ i ∈ Q, ∀ l ∈ Q,
      Tendsto (fun j => dist (X i j) (X l j) / B j) atTop (𝓝 0)) :
    Tendsto (fun j => bodyRadius X d Q j / B j) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have H (i : ℕ) (hi : i ∈ Q) (l : ℕ) (hl : l ∈ Q) :
      ∀ᶠ j in atTop, d i j / B j < ε ∧ dist (X i j) (X l j) / B j < ε :=
    ((hs i hi).eventually (gt_mem_nhds hε)).and ((hx i hi l hl).eventually (gt_mem_nhds hε))
  filter_upwards [(eventually_all_finset Q).mpr (fun i hi =>
    (eventually_all_finset Q).mpr (H i hi))] with j hj
  obtain ⟨i,hi,l,hl,e⟩ := attained hQ X d j
  rw [Real.dist_eq,sub_zero,abs_of_pos (div_pos (radPos hd hQ (Finset.Subset.refl Q) X j)
    (hB j)),e,div_lt_iff₀ (hB j)]
  exact max_lt ((div_lt_iff₀ (hB j)).mp (hj i hi l hl).1)
    ((div_lt_iff₀ (hB j)).mp (hj i hi l hl).2)

open scoped Classical

private theorem belongs (h : 1 < P.card) (hi : i ∈ P) :
    P.filter (fun q => z P q = z P i) ∈ splitKids z P := by
  classical
  unfold splitKids
  rw [if_pos h]
  exact Finset.mem_image.mpr ⟨i,hi,rfl⟩

private theorem describe (h : Q ∈ splitKids z P) :
    1 < P.card ∧ Q.Nonempty ∧ Q ⊆ P ∧ ∀ i ∈ Q, ∀ l ∈ P, l ∈ Q ↔ z P l = z P i := by
  classical
  unfold splitKids at h
  split at h
  · rename_i hh
    obtain ⟨r,hr,rfl⟩ := Finset.mem_image.mp h
    refine ⟨hh,⟨r,Finset.mem_filter.mpr ⟨hr,rfl⟩⟩,Finset.filter_subset _ _,?_⟩
    intro i hi l hl
    rw [Finset.mem_filter,and_iff_right hl,(Finset.mem_filter.mp hi).2]
  · simp at h

private theorem disjointParts (z : Finset ℕ → ℕ → E4) (P : Finset ℕ) :
    (↑(splitKids z P) : Set (Finset ℕ)).PairwiseDisjoint id := by
  intro Q hQ C hC hne
  refine Finset.disjoint_left.mpr ?_
  intro i hi hc
  obtain ⟨_,_,hs,ha⟩ := describe hQ
  obtain ⟨_,_,ht,hb⟩ := describe hC
  apply hne
  ext r
  by_cases h : r ∈ P
  · exact (ha i hi r h).trans (hb i hc r h).symm
  · exact iff_of_false (fun hh => h (hs hh)) (fun hh => h (ht hh))

private theorem partition (h : 1 < P.card) (z : Finset ℕ → ℕ → E4) :
    (splitKids z P).biUnion id = P := by
  classical
  ext i
  rw [Finset.mem_biUnion]
  constructor
  · rintro ⟨Q,hQ,hi⟩
    exact (describe hQ).2.2.1 hi
  · intro hi
    exact ⟨_,belongs (z := z) h hi,Finset.mem_filter.mpr ⟨hi,rfl⟩⟩

private theorem branching (h : 1 < P.card)
    (hy : ∃ r ∈ P, ∃ s ∈ P, dist (z P r) (z P s) = 1) :
    2 ≤ (splitKids z P).card ∧ ∀ Q ∈ splitKids z P, Q ⊂ P := by
  classical
  obtain ⟨i,hi,l,hl,e⟩ := hy
  have hne : z P i ≠ z P l := by
    intro ht; rw [ht,dist_self] at e; exact zero_ne_one e
  constructor
  · by_contra! ht
    have he := Finset.card_le_one.mp (show (splitKids z P).card ≤ 1 by omega)
      _ (belongs h hi) _ (belongs h hl)
    have hi' : i ∈ P.filter (fun q => z P q = z P l) :=
      he ▸ (show i ∈ P.filter (fun q => z P q = z P i) from Finset.mem_filter.mpr ⟨hi,rfl⟩)
    exact hne (Finset.mem_filter.mp hi').2
  · intro Q hQ
    obtain ⟨_,_,hs,ha⟩ := describe hQ
    exact ⟨hs,fun ht => hne ((ha l (ht hl) i hi).mp (ht hi))⟩

private def IsBody (A : Finset ℕ) (X : ℕ → ℕ → E4) (d : ℕ → ℕ → ℝ) (P : Finset ℕ) : Prop :=
  P.Nonempty ∧ P ⊆ A ∧ ∀ i ∈ P, ∀ r ∈ A, r ∉ P →
    Tendsto (fun j => dist (X i j) (X r j) / bodyRadius X d P j) atTop atTop

private theorem nested (hd : ∀ i ∈ A, ∀ j, 0 < d i j)
    (hQ : IsBody A X d Q) (hP : IsBody A X d P) :
    Q ⊆ P ∨ P ⊆ Q ∨ Disjoint Q P := by
  by_cases h : Q ⊆ P
  · exact Or.inl h
  right
  by_cases e : P ⊆ Q
  · exact Or.inl e
  right
  obtain ⟨l,hl,hln⟩ := Finset.not_subset.mp h
  obtain ⟨r,hr,hrn⟩ := Finset.not_subset.mp e
  refine Finset.disjoint_left.mpr ?_
  intro i hi hi'
  obtain ⟨j,h₁,h₂⟩ := (((hQ.2.2 i hi r (hP.2.1 hr) hrn).eventually_gt_atTop 1).and
    ((hP.2.2 i hi' l (hQ.2.1 hl) hln).eventually_gt_atTop 1)).exists
  have u := (one_lt_div₀ (radPos hd hQ.1 hQ.2.1 X j)).mp h₁
  have v := (one_lt_div₀ (radPos hd hP.1 hP.2.1 X j)).mp h₂
  exact (lt_irrefl _) (((u.trans_le (controls hi' hr j).2).trans v).trans_le (controls hi hl j).2)

private theorem lowerToFar {B s D : ℕ → ℝ}
    (hB : ∀ j, 0 < B j) (hs : ∀ j, 0 < s j)
    (ht : Tendsto (fun j => s j / B j) atTop (𝓝 0))
    (he : ∃ a : ℝ, 0 < a ∧ ∀ᶠ j in atTop, a ≤ D j / B j) :
    Tendsto (fun j => D j / s j) atTop atTop := by
  obtain ⟨a,ha,he⟩ := he
  refine tendsto_atTop.2 fun b => ?_
  filter_upwards [he, ht.eventually (gt_mem_nhds (div_pos ha
    (show 0 < max b 1 by exact zero_lt_one.trans_le (le_max_right _ _))))] with j hu hv
  apply (le_div_iff₀ (hs j)).mpr
  have h := (lt_div_iff₀ (zero_lt_one.trans_le (le_max_right b 1))).mp hv
  have hh := (le_div_iff₀ (hB j)).mp hu
  calc
    b * s j ≤ max b 1 * s j := mul_le_mul_of_nonneg_right (le_max_left _ _) (hs j).le
    _ ≤ a * B j := by
      apply le_of_lt
      rw [← div_lt_iff₀ (hB j),mul_div_assoc,mul_comm]; exact h
    _ ≤ D j := hh

private theorem linkSmall (hd : ∀ i ∈ A, ∀ j, 0 < d i j)
    (hPA : P ⊆ A) (hm : Q ∈ splitKids z P)
    (hs : ∀ i ∈ P, Tendsto (fun j => d i j / bodyRadius X d P j) atTop (𝓝 0))
    (hz : ∀ i ∈ P, Tendsto (bodyOffset X d P i) atTop (𝓝 (z P i))) :
    Tendsto (fun j => bodyRadius X d Q j / bodyRadius X d P j) atTop (𝓝 0) := by
  obtain ⟨_,hQ,hsu,he⟩ := describe hm
  refine smallCluster hQ (fun i hi => hd i (hPA (hsu hi)))
    (radPos hd (hQ.mono hsu) hPA X) (fun i hi => hs i (hsu hi)) ?_
  intro i hi l hl
  have h := (hz i (hsu hi)).dist (hz l (hsu hl))
  rw [(he i hi l (hsu hl)).mp hl,dist_self] at h
  exact h.congr (scaledDist (hsu hi) (hsu hl) (hd i (hPA (hsu hi))))

private theorem linkGap (hd : ∀ i ∈ A, ∀ j, 0 < d i j)
    (hP : IsBody A X d P) (hm : Q ∈ splitKids z P)
    (hz : ∀ i ∈ P, Tendsto (bodyOffset X d P i) atTop (𝓝 (z P i)))
    (hi : i ∈ Q) (hl : l ∈ A) (ho : l ∉ Q) :
    ∃ a : ℝ, 0 < a ∧ ∀ᶠ j in atTop, a ≤ dist (X i j) (X l j) / bodyRadius X d P j := by
  obtain ⟨_,_,hs,he⟩ := describe hm
  by_cases h : l ∈ P
  · have hne : z P i ≠ z P l := fun eq => ho ((he i hi l h).mpr eq.symm)
    have ht := ((hz i (hs hi)).dist (hz l h)).congr
      (scaledDist (hs hi) h (hd i (hP.2.1 (hs hi))))
    exact ⟨_,half_pos (dist_pos.mpr hne),ht.eventually
      (le_mem_nhds (half_lt_self (dist_pos.mpr hne)))⟩
  · exact ⟨1,one_pos,(hP.2.2 i (hs hi) l hl h).eventually (eventually_ge_atTop 1)⟩

private theorem linkMean (hd : ∀ i ∈ A, ∀ j, 0 < d i j) (hPA : P ⊆ A)
    (hm : Q ∈ splitKids z P)
    (ht : Tendsto (fun j => bodyRadius X d Q j / bodyRadius X d P j) atTop (𝓝 0))
    (hi : i ∈ Q) (hz : Tendsto (bodyOffset X d P i) atTop (𝓝 (z P i))) :
    Tendsto (fun j => (bodyRadius X d P j)⁻¹ • (bodyMean X Q j - bodyMean X P j))
      atTop (𝓝 (z P i)) := by
  obtain ⟨_,hQ,hs,_⟩ := describe hm
  have hr := radPos hd (hQ.mono hs) hPA X
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [ht.eventually (gt_mem_nhds (half_pos hε)),
    Metric.tendsto_nhds.mp hz _ (half_pos hε)] with j hu hv
  have hR : dist ((bodyRadius X d P j)⁻¹ • (bodyMean X Q j - bodyMean X P j))
      (bodyOffset X d P i j) ≤ bodyRadius X d Q j / bodyRadius X d P j := by
    rw [bodyOffset,dist_eq_norm,← smul_sub,sub_sub_sub_cancel_right,
      norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (hr j)),← dist_eq_norm,dist_comm,
      div_eq_mul_inv,mul_comm]
    exact mul_le_mul_of_nonneg_right (baryBound hi j) (inv_pos.mpr (hr j)).le
  exact (dist_triangle _ (bodyOffset X d P i j) _).trans_lt
    ((add_lt_add (hR.trans_lt hu) hv).trans_eq (add_halves ε))

/-- A proper cluster inside P occupies a single offset class. -/
private theorem confined (hd : ∀ i ∈ A, ∀ j, 0 < d i j)
    (hQ : IsBody A X d Q) (hP : P ⊆ A) (hs : Q ⊂ P)
    (hz : ∀ i ∈ P, Tendsto (bodyOffset X d P i) atTop (𝓝 (z P i)))
    (hi : i ∈ Q) (hl : l ∈ Q) : z P i = z P l := by
  obtain ⟨r,hr,hrn⟩ := (Finset.ssubset_iff_of_subset hs.1).mp hs
  have ht := hQ.2.2 i hi r (hP hr) hrn
  have hrP := radPos hd (hQ.1.mono hs.1) hP X
  have hrQ := radPos hd hQ.1 hQ.2.1 X
  have ho : Tendsto (fun j => bodyRadius X d P j / bodyRadius X d Q j) atTop atTop :=
    tendsto_atTop_mono (fun j => div_le_div_of_nonneg_right (controls (hs.1 hi) hr j).2
      (hrQ j).le) ht
  have hf : Tendsto (fun j => bodyRadius X d Q j / bodyRadius X d P j) atTop (𝓝 0) := by
    simpa only [Function.comp_def,inv_div] using tendsto_inv_atTop_zero.comp ho
  have he : Tendsto (fun j => dist (X i j) (X l j) / bodyRadius X d P j) atTop (𝓝 0) :=
    squeeze_zero (fun j => div_nonneg dist_nonneg (hrP j).le)
      (fun j => div_le_div_of_nonneg_right (controls hi hl j).2 (hrP j).le) hf
  exact dist_eq_zero.mp (tendsto_nhds_unique
    (((hz i (hs.1 hi)).dist (hz l (hs.1 hl))).congr
      (scaledDist (hs.1 hi) (hs.1 hl) (hd i (hP (hs.1 hi))))) he)

private theorem noMiddle (hd : ∀ i ∈ A, ∀ j, 0 < d i j)
    (hz : ∀ Q : Finset ℕ, Q ⊆ A → ∀ i ∈ Q, Tendsto (bodyOffset X d Q i) atTop (𝓝 (z Q i)))
    (hC : IsBody A X d Q) (hP : IsBody A X d P) (hs : Q ⊂ P)
    {T : Finset ℕ} (ht : T ∈ splitKids z P) (htu : T ⊆ Q) : Q ⊆ T := by
  obtain ⟨_,⟨i,hi⟩,_,he⟩ := describe ht
  intro l hl
  exact (he i hi l (hs.1 hl)).mpr (confined hd hC hP.2.1 hs (hz P hP.2.1) hl (htu hi))

private theorem uniqueMother (hd : ∀ i ∈ A, ∀ j, 0 < d i j)
    (hz : ∀ Q : Finset ℕ, Q ⊆ A → ∀ i ∈ Q, Tendsto (bodyOffset X d Q i) atTop (𝓝 (z Q i)))
    (hp : ∀ Q : Finset ℕ, IsBody A X d Q → ∀ C ∈ splitKids z Q, C ⊂ Q)
    {C : Finset ℕ} (hQ : IsBody A X d Q) (hP : IsBody A X d P)
    (hc : C ∈ splitKids z Q) (hc' : C ∈ splitKids z P) : Q = P := by
  by_contra hne
  rcases nested hd hQ hP with h|h|h
  · exact (hp Q hQ C hc).2 (noMiddle hd hz hQ hP (Finset.ssubset_iff_subset_ne.mpr ⟨h,hne⟩)
      hc' (hp Q hQ C hc).1)
  · exact (hp P hP C hc').2 (noMiddle hd hz hP hQ (Finset.ssubset_iff_subset_ne.mpr ⟨h,Ne.symm hne⟩)
      hc (hp P hP C hc').1)
  · obtain ⟨i,hi⟩ := (describe hc).2.1
    exact Finset.disjoint_left.mp h ((hp Q hQ C hc).1 hi) ((hp P hP C hc').1 hi)

private theorem treeCounts (F : Finset (Finset ℕ))
    (hf : ∀ Q, Q ∈ F ↔ IsBody A X d Q)
    (hd : ∀ i ∈ A, ∀ j, 0 < d i j)
    (hz : ∀ Q : Finset ℕ, Q ⊆ A → ∀ i ∈ Q, Tendsto (bodyOffset X d Q i) atTop (𝓝 (z Q i)))
    (hp : ∀ Q : Finset ℕ, IsBody A X d Q → ∀ C ∈ splitKids z Q, C ⊂ Q)
    (hk : ∀ Q : Finset ℕ, IsBody A X d Q → ∀ C ∈ splitKids z Q, IsBody A X d C)
    (hbr : ∀ Q : Finset ℕ, IsBody A X d Q → 1 < Q.card → 2 ≤ (splitKids z Q).card) :
    (F.filter (fun Q => 1 < Q.card)).card ≤ A.card - 1 ∧
    ∀ Q ∈ F, Q.Nonempty ∧ Q ⊆ A ∧ (Q ≠ A → ∃! P, P ∈ F ∧ Q ∈ splitKids z P) := by
  have hroot (hA : A.Nonempty) : A ∈ F :=
    (hf _).mpr ⟨hA,Finset.Subset.refl _,fun _ _ _ hi hn => (hn hi).elim⟩
  constructor
  · let I := F.filter (fun Q => 1 < Q.card)
    let L := F.filter (fun Q => ¬ 1 < Q.card)
    have hl : L ⊆ A.image (fun r => ({r} : Finset ℕ)) := by
      intro Q hQ
      obtain ⟨hQ,h1⟩ := Finset.mem_filter.mp hQ
      obtain ⟨⟨r,hr⟩,hs,_⟩ := (hf _).mp hQ
      refine Finset.mem_image.mpr ⟨r,hs hr,?_⟩
      ext i
      rw [Finset.mem_singleton]
      exact ⟨fun h => h.symm ▸ hr, fun hi => Finset.card_le_one.mp (not_lt.mp h1) i hi r hr⟩
    have hLc := (Finset.card_le_card hl).trans Finset.card_image_le
    have hadd : I.card + L.card = F.card :=
      Finset.card_filter_add_card_filter_not (s := F) (fun Q : Finset ℕ => 1 < Q.card)
    by_cases hA : A.Nonempty
    · have hdis : (↑I : Set (Finset ℕ)).PairwiseDisjoint (splitKids z) := by
        intro Q hQ P hP hne
        apply Finset.disjoint_left.mpr
        intro C hC hC'
        exact hne (uniqueMother hd hz hp ((hf _).mp (Finset.mem_filter.mp hQ).1)
          ((hf _).mp (Finset.mem_filter.mp hP).1) hC hC')
      have hsub : I.biUnion (splitKids z) ⊆ F.erase A := by
        intro C hC
        obtain ⟨Q,hQ,hC⟩ := Finset.mem_biUnion.mp hC
        have H := (hf Q).mp (Finset.mem_filter.mp hQ).1
        refine Finset.mem_erase.mpr ⟨?_,(hf C).mpr (hk Q H C hC)⟩
        intro h; subst C
        exact (hp Q H A hC).2 H.2.1
      have hle : I.card * 2 ≤ (F.erase A).card := by
        refine le_trans ?_ (Finset.card_le_card hsub)
        rw [Finset.card_biUnion hdis]
        simpa only [Finset.sum_const,nsmul_eq_mul,Nat.cast_id] using
          Finset.sum_le_sum (s := I) (f := fun _ => (2 : ℕ)) (g := fun Q => (splitKids z Q).card)
            (fun Q hQ => hbr Q ((hf Q).mp (Finset.mem_filter.mp hQ).1)
              (Finset.mem_filter.mp hQ).2)
      rw [Finset.card_erase_of_mem (hroot hA)] at hle
      change I.card ≤ _
      have ha := Finset.card_pos.mpr hA
      omega
    · have hE : F = ∅ := Finset.eq_empty_of_forall_notMem (fun Q hQ =>
        hA (((hf Q).mp hQ).1.mono ((hf Q).mp hQ).2.1))
      simp [hE]
  · intro Q hQ
    have H := (hf Q).mp hQ
    refine ⟨H.1,H.2.1,?_⟩
    intro hne
    obtain ⟨P,hP,hmin⟩ := Finset.exists_min_image (F.filter (fun T => Q ⊂ T))
      (fun T => T.card) ⟨A,Finset.mem_filter.mpr
        ⟨hroot (H.1.mono H.2.1),Finset.ssubset_iff_subset_ne.mpr ⟨H.2.1,hne⟩⟩⟩
    obtain ⟨hP,hsub⟩ := Finset.mem_filter.mp hP
    have HP := (hf P).mp hP
    obtain ⟨i,hi⟩ := H.1
    have hh : 1 < P.card := lt_of_le_of_lt (Finset.card_pos.mpr H.1)
      (Finset.card_lt_card hsub)
    let C := P.filter (fun l => z P l = z P i)
    have hC : C ∈ splitKids z P := belongs hh (hsub.1 hi)
    have hle : Q ⊆ C := fun l hl => Finset.mem_filter.mpr
      ⟨hsub.1 hl,confined hd H HP.2.1 hsub (hz P HP.2.1) hl hi⟩
    have hEq : Q = C := by
      by_contra hn
      have hl := hmin C (Finset.mem_filter.mpr ⟨(hf _).mpr (hk P HP C hC),
        Finset.ssubset_iff_subset_ne.mpr ⟨hle,hn⟩⟩)
      exact (not_le.mpr (Finset.card_lt_card (hp P HP C hC))) hl
    have hqc : Q ∈ splitKids z P := hEq.symm ▸ hC
    exact ⟨P,⟨hP,hqc⟩,fun T hT => uniqueMother hd hz hp ((hf _).mp hT.1) HP hT.2 hqc⟩

private theorem makeTree (n : ℕ) (ν : ℕ → Measure E4) (k : ℕ → ℤ)
    (hA : A = Finset.range n)
    (hch : ∀ i ∈ A, k i < 0 ∧ jointCharge (k i) = (ν i Set.univ).toReal ∧
      4 * Real.pi ^ 2 ≤ jointCharge (k i))
    (hx : ∀ i ∈ A, Tendsto (X i) atTop (𝓝 x₀))
    (hd : ∀ i ∈ A, ∀ j, 0 < d i j)
    (h0 : ∀ i ∈ A, Tendsto (d i) atTop (𝓝 0))
    (hsep : ∀ i ∈ A, ∀ l ∈ A, i ≠ l →
      Tendsto (fun j => dist (X i j) (X l j) / (d i j + d l j)) atTop atTop)
    (hz : ∀ Q : Finset ℕ, Q ⊆ A → ∀ i ∈ Q, Tendsto (bodyOffset X d Q i) atTop (𝓝 (z Q i))) :
    ∃ F : Finset (Finset ℕ), actualSeparatorTree x₀ n X d ν k F z ∧
      ∀ Q, Q ∈ F ↔ IsBody A X d Q := by
  let F := A.powerset.filter (IsBody A X d)
  have hf (Q : Finset ℕ) : Q ∈ F ↔ IsBody A X d Q := by
    unfold F
    rw [Finset.mem_filter,Finset.mem_powerset]
    exact ⟨And.right,fun h => ⟨h.2.1,h⟩⟩
  have hdd (P : Finset ℕ) (hP : P ⊆ A) (hh : 1 < P.card) :=
    diameter hh (fun i hi => hd i (hP hi))
      (fun _ hi => smallLeaves hP hh hd hsep hi) (hz P hP)
  have hbr (P : Finset ℕ) (hp : IsBody A X d P) (hh : 1 < P.card) :=
    (branching hh (hdd P hp.2.1 hh).2).1
  have hpr (P : Finset ℕ) (hp : IsBody A X d P) (Q : Finset ℕ) (hm : Q ∈ splitKids z P) :=
    (branching (describe hm).1 (hdd P hp.2.1 (describe hm).1).2).2 Q hm
  have hl (P : Finset ℕ) (hp : P ⊆ A) (Q : Finset ℕ) (hm : Q ∈ splitKids z P) :=
    linkSmall hd hp hm (fun _ hi => smallLeaves hp (describe hm).1 hd hsep hi) (hz P hp)
  have hk (P : Finset ℕ) (hp : IsBody A X d P) (Q : Finset ℕ) (hm : Q ∈ splitKids z P) :
      IsBody A X d Q := by
    have hQ := (describe hm).2.1
    have hs := (hpr P hp Q hm).1.trans hp.2.1
    refine ⟨hQ,hs,?_⟩
    intro i hi l hr ho
    exact lowerToFar (radPos hd hp.1 hp.2.1 X) (radPos hd hQ hs X)
      (hl P hp.2.1 Q hm) (linkGap hd hp hm (hz P hp.2.1) hi hr ho)
  obtain ⟨hcount,ht⟩ := treeCounts F hf hd hz hpr hk hbr
  refine ⟨F,?_,hf⟩
  subst A
  refine ⟨?_,?_,?_,by simpa only [Finset.card_range] using hcount,ht,
    fun Q hQ P hP => nested hd ((hf Q).mp hQ) ((hf P).mp hP),?_⟩
  · intro i hi
    have hem := Finset.mem_range.mpr hi
    obtain ⟨hk₀,hν,he⟩ := hch i hem
    have heq : bodyRadius X d {i} = d i := by
      funext j
      obtain ⟨a,ha,b,hb,e⟩ := attained (Finset.singleton_nonempty i) X d j
      rw [Finset.mem_singleton.mp ha, Finset.mem_singleton.mp hb,dist_self,
        max_eq_left (hd i hem j).le] at e
      exact e
    refine ⟨hk₀,hν,he,(hf _).mpr ?_,by funext j; simp [bodyMean],heq,by simp [splitKids]⟩
    refine ⟨Finset.singleton_nonempty _,Finset.singleton_subset_iff.mpr hem,?_⟩
    intro r hr s hs hne
    rw [Finset.mem_singleton.mp hr,heq]
    exact tendsto_atTop_mono (fun j => div_le_div₀ dist_nonneg le_rfl (hd i hem j)
      (le_add_of_nonneg_right (hd s hs j).le))
      (hsep i hem s hs (fun e => hne (Finset.mem_singleton.mpr e.symm)))
  · intro hn
    apply Finset.eq_empty_of_forall_notMem
    intro Q hQ
    have hn' := ((hf Q).mp hQ).1.mono ((hf Q).mp hQ).2.1
    simpa [hn] using hn'
  · intro hn
    exact (hf _).mpr ⟨Finset.nonempty_range_iff.mpr (by omega), Finset.Subset.refl _,
      fun _ _ _ hi ho => (ho hi).elim⟩
  · intro P hP hp
    obtain ⟨hm,hR⟩ := limitsOfBody hP hp hx hd h0
    refine ⟨radPos hd hP hp X,hm,hR,hz P hp,?_⟩
    intro hh
    obtain ⟨hmax,hpair⟩ := hdd P hp hh
    have hu := partition hh z
    have hdis := disjointParts z P
    refine ⟨hmax,hpair,fun _ hi => smallLeaves hp hh hd hsep hi,
      (branching hh hpair).1,hdis,hu,?_,?_,?_⟩
    · simpa only [hu,id_eq] using (Finset.sum_biUnion hdis (f := k)).symm
    · simpa only [hu,id_eq] using (Finset.sum_biUnion hdis (f := fun i => jointCharge (k i))).symm
    intro Q hQ
    obtain ⟨_,hQn,hs,he⟩ := describe hQ
    have hlim := hl P hp Q hQ
    refine ⟨hQn,(branching hh hpair).2 Q hQ, fun h =>
      (hf _).mpr (hk P ((hf _).mp h) Q hQ), hlim,?_⟩
    intro i hi
    refine ⟨he i hi,linkMean hd hp hQ hlim hi (hz P hp i (hs hi)),?_⟩
    intro T hT hne r hr
    apply dist_pos.mpr
    intro heq
    have hrQ := (he i hi r ((describe hT).2.2.1 hr)).mpr heq.symm
    exact Finset.disjoint_left.mp (hdis hT hQ hne) hr hrQ

private theorem openNeck {B s : ℕ → ℝ} {τ : ℕ → ℕ}
    (hQ : IsBody A X d Q)
    (hg : ∀ i ∈ Q, ∀ l ∈ A, l ∉ Q →
      ∃ a : ℝ, 0 < a ∧ ∀ᶠ j in atTop, a ≤ dist (X i j) (X l j) / B j)
    (hB : ∀ j, 0 < B j) (hτ : StrictMono τ) (hs : ∀ j, 0 < s j)
    (hl : Tendsto (fun j => bodyRadius X d Q (τ j) / s j) atTop (𝓝 0))
    (hu : Tendsto (fun j => s j / B (τ j)) atTop (𝓝 0)) :
    (∀ i ∈ Q, Tendsto (fun j => dist (X i (τ j)) (bodyMean X Q (τ j)) / s j) atTop (𝓝 0)) ∧
    ∀ l ∈ A, l ∉ Q →
      Tendsto (fun j => dist (X l (τ j)) (bodyMean X Q (τ j)) / s j) atTop atTop := by
  have hi (i : ℕ) (hi : i ∈ Q) :
      Tendsto (fun j => dist (X i (τ j)) (bodyMean X Q (τ j)) / s j) atTop (𝓝 0) :=
    squeeze_zero (fun j => div_nonneg dist_nonneg (hs j).le)
      (fun j => div_le_div_of_nonneg_right (baryBound hi (τ j)) (hs j).le) hl
  refine ⟨hi,?_⟩
  intro l hL ho
  obtain ⟨i,hiQ⟩ := hQ.1
  obtain ⟨a,ha,he⟩ := hg i hiQ l hL ho
  have ht : Tendsto (fun j => dist (X i (τ j)) (X l (τ j)) / s j) atTop atTop :=
    lowerToFar (fun j => hB (τ j)) hs hu ⟨a,ha,hτ.tendsto_atTop.eventually he⟩
  refine tendsto_atTop.2 fun c => ?_
  filter_upwards [ht.eventually_gt_atTop (c+1),
    (hi i hiQ).eventually (gt_mem_nhds zero_lt_one)] with j hj hj'
  have htri := div_le_div_of_nonneg_right (dist_triangle (X i (τ j))
    (bodyMean X Q (τ j)) (X l (τ j))) (hs j).le
  rw [add_div,dist_comm (bodyMean X Q (τ j))] at htri
  linarith only [hj,hj',htri]

end Scales

/-- With a positive parent atom choose a diagonal seeing a fixed positive
mass in a ball that is little-oh of the new radius, not at scale one. -/
private theorem detectAtZero (phys : ℕ → FiniteMeasure E4) (x : E4) (R : ℝ)
    (Λ : FiniteMeasure E4) (hR : 0 < R)
    (hlim : let p : ℕ → FiniteMeasure E4 := fun j =>
              ⟨(phys j : Measure E4).restrict (Metric.closedBall x R), inferInstance⟩
            Tendsto p atTop (𝓝 Λ))
    (h0 : 0 < (Λ : Measure E4) {x}) :
    let K := Metric.closedBall (0 : E4) 1
    ∃ (τ : ℕ → ℕ) (s : ℕ → ℝ) (P : ℕ → FiniteMeasure E4) (L : FiniteMeasure E4),
      StrictMono τ ∧ Tendsto s atTop (𝓝 0) ∧ (∀ j, 0 < s j) ∧
      (∀ j, (P j : Measure E4) = (Measure.map (actualLargeWeakLogInverseDilation x (s j))
          (phys (τ j) : Measure E4)).restrict K) ∧
      Tendsto P atTop (𝓝 L) ∧ 0 < (L : Measure E4) {0} := by
  intro K
  let W := Metric.closedBall x R
  let pad : ℕ → FiniteMeasure E4 := fun j => ⟨(phys j : Measure E4).restrict W, inferInstance⟩
  change Tendsto pad atTop (𝓝 Λ) at hlim
  obtain ⟨c,hc,hc'⟩ := exists_between h0
  let E := ((Λ : Measure E4) Set.univ).toReal + 1
  have hE : (Λ : Measure E4) Set.univ < ENNReal.ofReal E :=
    (ENNReal.lt_ofReal_iff_toReal_lt (measure_ne_top _ _)).mpr (lt_add_one _)
  let t : ℕ → ℝ := fun j => 1 / ((j : ℝ)+1)
  have ht (j : ℕ) : 0 < t j := by unfold t; positivity
  have ht0 : Tendsto t atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  let s := fun j => min R (t j)
  have hs (j : ℕ) : 0 < s j := lt_min hR (ht j)
  have hz : Tendsto s atTop (𝓝 0) :=
    squeeze_zero (fun j => (hs j).le) (fun j => min_le_right _ _) ht0
  have hm (j : ℕ) : ∃ a : ℕ, j ≤ a ∧ (pad a : Measure E4) Set.univ < ENNReal.ofReal E ∧
      c < (pad a : Measure E4) (Metric.ball x (s j * t j)) := by
    have hlow : c < (Λ : Measure E4) (Metric.ball x (s j * t j)) :=
      hc'.trans_le (measure_mono (Set.singleton_subset_iff.mpr
        (Metric.mem_ball_self (mul_pos (hs j) (ht j)))))
    exact ((eventually_ge_atTop j).and ((d231_closed_eventual_upper hlim isClosed_univ hE).and
      (d231_finite_open_eventual_lower hlim Metric.isOpen_ball hlow))).exists
  choose a ha using hm
  obtain ⟨σ,hσ,hτ⟩ := strictMono_subseq_of_id_le (u := a) (fun j => (ha j).1)
  let f := fun j => actualLargeWeakLogInverseDilation x (s j)
  have hf (j : ℕ) : Measurable (f j) := by
    change Measurable (fun y : E4 => (s j)⁻¹ • (y - x)); fun_prop
  have he (j : ℕ) (y : E4) : dist (f j y) 0 = (s j)⁻¹ * dist y x := by
    change dist ((s j)⁻¹ • (y - x)) 0 = _
    rw [dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (hs j)),dist_eq_norm]
  let N : ℕ → FiniteMeasure E4 := fun j =>
    ⟨(Measure.map (f j) (phys (a j) : Measure E4)).restrict K,inferInstance⟩
  have hK : IsCompact K := isCompact_closedBall _ _
  have hk : MeasurableSet K := hK.isClosed.measurableSet
  have hp (j : ℕ) : (N j : Measure E4) Set.univ ≤ ENNReal.ofReal E := by
    change ((Measure.map (f j) (phys (a j) : Measure E4)).restrict K) Set.univ ≤ _
    rw [Measure.restrict_apply_univ,Measure.map_apply (hf j) hk]
    refine le_trans ?_ (ha j).2.1.le
    change _ ≤ ((phys (a j) : Measure E4).restrict W) Set.univ
    rw [Measure.restrict_apply_univ]
    apply measure_mono
    intro y hy
    have hi := Metric.mem_closedBall.mp (show f j y ∈ K from hy)
    rw [he,inv_mul_le_iff₀ (hs j),mul_one] at hi
    exact Metric.mem_closedBall.mpr (hi.trans (min_le_left _ _))
  have hsup (j : ℕ) : (N j : Measure E4) Kᶜ = 0 := by
    change ((Measure.map (f j) (phys (a j) : Measure E4)).restrict K) Kᶜ = _
    rw [Measure.restrict_apply hk.compl]; simp
  obtain ⟨u,L,hu,hL⟩ := oldClock K hK (N ∘ σ) E (fun j => hp (σ j)) (fun j => hsup (σ j))
  let v := σ ∘ u
  refine ⟨(a ∘ σ) ∘ u,s ∘ v,N ∘ v,L,hτ.comp hu,
    hz.comp (hσ.comp hu).tendsto_atTop,fun j => hs _,fun j => rfl,hL,?_⟩
  let C := fun n => Metric.closedBall (0 : E4) (t n)
  have hC (n : ℕ) : c ≤ (L : Measure E4) (C n) := by
    by_contra! hlt
    obtain ⟨j,hj,hj'⟩ := ((d231_closed_eventual_upper hL Metric.isClosed_closedBall hlt).and
      ((ht0.comp (hσ.comp hu).tendsto_atTop).eventually
        (gt_mem_nhds (lt_min (ht n) zero_lt_one)))).exists
    let l := v j
    change ((Measure.map (f l) (phys (a l) : Measure E4)).restrict K) (C n) < c at hj
    rw [Measure.restrict_apply Metric.isClosed_closedBall.measurableSet,
      Measure.map_apply (hf l) (Metric.isClosed_closedBall.measurableSet.inter hk)] at hj
    have hle : (pad (a l) : Measure E4) (Metric.ball x (s l * t l)) ≤
        (phys (a l) : Measure E4) ((f l) ⁻¹' (C n ∩ K)) := by
      refine (Measure.restrict_apply_le _ _).trans (measure_mono ?_)
      intro y hy
      have hd : dist (f l y) 0 < t l := by
        rw [he,inv_mul_lt_iff₀ (hs l)]
        exact Metric.mem_ball.mp hy
      have e : t l < min (t n) 1 := hj'
      exact ⟨Metric.mem_closedBall.mpr (hd.trans_le ((le_min_iff.mp e.le).1)).le,
        Metric.mem_closedBall.mpr (hd.trans_le ((le_min_iff.mp e.le).2)).le⟩
    exact (not_lt_of_ge ((ha l).2.2.le.trans hle)) hj
  have hanti : Antitone C := by
    intro i j hij
    exact Metric.closedBall_subset_closedBall
      (one_div_le_one_div_of_le (by positivity) (by gcongr))
  have heq : (⋂ n, C n) = ({0} : Set E4) := by
    ext y
    rw [Set.mem_iInter,Set.mem_singleton_iff]
    constructor
    · intro h
      by_contra hne
      obtain ⟨j,hj⟩ := (ht0.eventually (gt_mem_nhds (dist_pos.mpr hne))).exists
      exact (not_lt_of_ge (Metric.mem_closedBall.mp (h j))) hj
    · rintro rfl j
      exact Metric.mem_closedBall_self (ht j).le
  have hLc := tendsto_measure_iInter_atTop (μ := (L : Measure E4))
    (fun _ => Metric.isClosed_closedBall.measurableSet.nullMeasurableSet) hanti
    ⟨0,measure_ne_top _ _⟩
  rw [heq] at hLc
  exact hc.trans_le (ge_of_tendsto hLc (Eventually.of_forall hC))

theorem the_same_maximal_physical_clock_has_its_finite_tree_and_all_its_atom_free_open_edges :
    ∀ (m : ℕ) (basis : OrthonormalBasis (Fin m) ℝ V)
    (x₀ : E4) (K₀ O U : Set E4) (θ : E4 → ℝ) (g : MetricField)
    (A : ℕ → Fin 4 → E4 → V) (J : ℕ → Fin 4 → Fin 4 → E4 → V)
    (M E₀ R : ℝ) (source : ℕ → ℕ) (phys : ℕ → FiniteMeasure E4),
    let raw := fun n => nativeObservedEnergyDensity g (A (source n)) (J (source n))
    let e := fun n => nativeCutoffEnergyDensity K₀ θ g (A n) (J n)
    let W := Metric.closedBall x₀ R
    let pad : ℕ → FiniteMeasure E4 := fun n => ⟨(phys n : Measure E4).restrict W, inferInstance⟩
    IsCompact K₀ → IsOpen O → IsOpen U → U ⊆ O → O ⊆ K₀ → x₀ ∈ U →
    Continuous θ → (∀ x ∈ K₀, 0 ≤ θ x ∧ θ x ≤ 1) → (∀ x ∈ U, θ x = 1) →
    g x₀ = 1 → Measurable g →
    (∀ i j : Fin 4, ContinuousOn (fun x => g x i j) K₀) →
    (∀ i j : Fin 4, ContDiffOn ℝ ∞ (fun x => g x i j) U) →
    (∀ x ∈ K₀, (g x).PosDef) →
    (∀ n, OriginalNativeAffineWeakRows K₀ O (A n) (J n)) →
    (∀ n i, MemLp (A n i) 4 ((volume : Measure E4).restrict K₀)) →
    0 ≤ M → ActualB2150NativeProjectedEnvelope g U A J M →
    0 ≤ E₀ → (∀ n, (∫ x in K₀, raw n x) ≤ E₀) →
    0 < R → W ⊆ U →
    (∀ n, (phys n : Measure E4) = (volume : Measure E4).withDensity
      (fun x => ENNReal.ofReal (e (source n) x))) →
    ∃ (clock a : ℕ → ℕ) (Λ : FiniteMeasure E4) (n : ℕ)
      (c : ℕ → B2895NativeRetainedChildParameters) (i : ℕ → ℕ → ℕ)
      (ν : ℕ → Measure E4) (k : ℕ → ℤ),
      let h := clock ∘ a
      let Δ := ((Λ : Measure E4) {x₀}).toReal - ∑ r ∈ Finset.range n, jointCharge (k r)
      StrictMono clock ∧ Tendsto (pad ∘ clock) atTop (𝓝 Λ) ∧
      maximalPhysicalRoster source id e raw (fun _ => 0) (fun _ => 1)
        x₀ U W pad Λ x₀ clock a n c i ν k ∧
      0 ≤ Δ ∧ physicalRosterLaw id (fun _ => 0) (fun _ => 1) raw pad W U x₀ h n c i Δ ∧
      ∃ (u : ℕ → ℕ) (forest : Finset (Finset ℕ)) (z : Finset ℕ → ℕ → E4),
        let X := fun r m => (c r).inheritedCenters (i r (u m))
        let d := fun r m => 8 * (c r).inheritedScales (i r (u m))
        StrictMono u ∧ (n = 0 → (Λ : Measure E4) {x₀} = 0) ∧
        actualSeparatorTree x₀ n X d ν k forest z ∧
        ∀ (Q : Finset ℕ) (B : ℕ → ℝ), onPhysicalEdge n X d forest z Q B →
          (∀ j, 0 < B j) ∧ Tendsto (bodyMean X Q) atTop (𝓝 x₀) ∧
          Tendsto (fun j => bodyRadius X d Q j / B j) atTop (𝓝 0) ∧
          ∀ (τ : ℕ → ℕ) (s : ℕ → ℝ),
            StrictMono τ → (∀ j, 0 < s j) →
            Tendsto (fun j => bodyRadius X d Q (τ j) / s j) atTop (𝓝 0) →
            Tendsto (fun j => s j / B (τ j)) atTop (𝓝 0) →
            let Y := bodyMean X Q ∘ τ
            Tendsto s atTop (𝓝 0) ∧
            (∀ r ∈ Q, Tendsto (fun j => dist (X r (τ j)) (Y j) / s j) atTop (𝓝 0)) ∧
            (∀ r < n, r ∉ Q → Tendsto (fun j => dist (X r (τ j)) (Y j) / s j) atTop atTop) ∧
            ∀ (K : Set E4) (P : ℕ → FiniteMeasure E4) (L : FiniteMeasure E4),
              IsCompact K → (∀ j, (P j : Measure E4) =
                (Measure.map (actualLargeWeakLogInverseDilation (Y j) (s j))
                  (phys (h (u (τ j))) : Measure E4)).restrict K) →
              Tendsto P atTop (𝓝 L) →
              ∀ p ∈ interior K, p ≠ 0 → (L : Measure E4) {p} = 0 := by
  classical
  intro m basis x₀ K₀ O U θ g A J M E₀ R source phys raw e W pad
    hK₀ hO hU hUO hOK hx₀ hθ hθK hθU hg₀ hgm hgc hgs hgp hweak hA hM hforce
    hE₀ hbudget hR hW hphys
  obtain ⟨clock,a,Λ,n,c,i,ν,k,hclock,hlim,hmax,hΔ,hlaw,hcap⟩ :=
    @KnotHolonomy.ProofExecution20261113.OriginalMovingAnnularAtomsAreRecapturedOnTheirMaximalPhysicalClock.every_actual_moving_annular_atom_is_paid_by_the_fixed_maximal_roster_on_a_subsequence
      m basis x₀ K₀ O U θ g A J M E₀ R source phys hK₀ hO hU hUO hOK hx₀ hθ hθK hθU
      hg₀ hgm hgc hgs hgp hweak hA hM hforce hE₀ hbudget hR hW hphys
  refine ⟨clock,a,Λ,n,c,i,ν,k,hclock,hlim,hmax,hΔ,hlaw,?_⟩
  let h := clock ∘ a
  have hmiss (hn : n = 0) : (Λ : Measure E4) {x₀} = 0 := by
    by_contra hnz
    have ht : Tendsto (pad ∘ h) atTop (𝓝 Λ) := hlim.comp hmax.1.tendsto_atTop
    obtain ⟨τ,s,P,L,hτ,hs,hp,hP,hL,h0⟩ :=
      detectAtZero (phys ∘ h) x₀ R Λ hR ht (pos_of_ne_zero hnz)
    have he := (hcap τ (fun _ => x₀) s (Metric.closedBall 0 1) P L hτ
      tendsto_const_nhds hs hp (isCompact_closedBall _ _) hP hL).1
    have hint : (0 : E4) ∈ interior (Metric.closedBall (0 : E4) 1) :=
      interior_maximal Metric.ball_subset_closedBall Metric.isOpen_ball
        (Metric.mem_ball_self zero_lt_one)
    obtain ⟨r,b,l,β,u,μ,z,D,C,hr,_⟩ := he 0 hint h0
    exact Nat.not_lt_zero r (hn ▸ hr)
  let Aₙ := Finset.range n
  let X₀ := fun r j => (c r).inheritedCenters (i r j)
  let d₀ := fun r j => 8 * (c r).inheritedScales (i r j)
  have hs (r : ℕ) (hr : r ∈ Aₙ) :
      (∀ j, 0 < d₀ r j) ∧ Tendsto (X₀ r) atTop (𝓝 x₀) ∧ Tendsto (d₀ r) atTop (𝓝 0) ∧
      (k r < 0 ∧ jointCharge (k r) = (ν r Set.univ).toReal ∧ 4 * Real.pi ^ 2 ≤ jointCharge (k r)) := by
    obtain ⟨seq,b,hj,hb,he,_⟩ := hmax.2.1.1 r (Finset.mem_range.mp hr)
    obtain ⟨hq,_,_,hp,hk,hν,hmin,_,_,_,_,m',basis',Z,δ,E,Q,C₃,C₆,Csec,M',E₀',d,δp,g',A',J',
      w,t,hw,_⟩ := hj
    have hi : StrictMono (i r) := he ▸ hq.comp hb
    have hu : Tendsto (c r).inheritedCenters atTop (𝓝 x₀) := hw ▸ w.parent_center_limit
    have hv : Tendsto (c r).inheritedScales atTop (𝓝 0) := hw ▸ w.parent_scale_limit
    refine ⟨?_,hu.comp hi.tendsto_atTop,?_,hk,hν,hmin.trans_eq hν.symm⟩
    · intro j
      dsimp only [d₀]
      rw [← he]
      exact mul_pos (by norm_num) (hp (b j))
    · simpa only [mul_zero,Function.comp_def] using
        (tendsto_const_nhds (x := (8 : ℝ))).mul (hv.comp hi.tendsto_atTop)
  obtain ⟨u,z,hu,hz⟩ := chooseClock Aₙ X₀ (d := d₀) (fun r hr => (hs r hr).1)
  let X := fun r => X₀ r ∘ u
  let d := fun r => d₀ r ∘ u
  have hd (r : ℕ) (hr : r ∈ Aₙ) (j : ℕ) : 0 < d r j := (hs r hr).1 _
  have hx (r : ℕ) (hr : r ∈ Aₙ) : Tendsto (X r) atTop (𝓝 x₀) :=
    (hs r hr).2.1.comp hu.tendsto_atTop
  have hl (r : ℕ) (hr : r ∈ Aₙ) : Tendsto (d r) atTop (𝓝 0) :=
    (hs r hr).2.2.1.comp hu.tendsto_atTop
  have hsep (r : ℕ) (hr : r ∈ Aₙ) (l : ℕ) (hh : l ∈ Aₙ) (hne : r ≠ l) :
      Tendsto (fun j => dist (X r j) (X l j) / (d r j + d l j)) atTop atTop := by
    have hdist := hmax.2.1.2 r (Finset.mem_range.mp hr) l (Finset.mem_range.mp hh) hne
    refine ((hdist.comp hu.tendsto_atTop).atTop_div_const (show (0 : ℝ) < 8 by norm_num)).congr ?_
    intro j
    dsimp only [Function.comp_apply,centreRate,X,d,X₀,d₀]
    rw [div_div,← mul_add,mul_comm _ (8 : ℝ)]
  obtain ⟨F,hF,hf⟩ := makeTree n ν k (show Aₙ = Finset.range n from rfl)
    (fun r hr => (hs r hr).2.2.2) hx hd hl hsep hz
  refine ⟨u,F,z,hu,hmiss,hF,?_⟩
  intro Q B hedge
  have hQ := (hf Q).mp hedge.1
  obtain ⟨hy,hq⟩ := limitsOfBody hQ.1 hQ.2.1 hx hd hl
  have edge :
      (∀ j, 0 < B j) ∧ Tendsto (fun j => bodyRadius X d Q j / B j) atTop (𝓝 0) ∧
      (∃ b, Tendsto B atTop (𝓝 b)) ∧
      ∀ r ∈ Q, ∀ l ∈ Aₙ, l ∉ Q →
        ∃ e : ℝ, 0 < e ∧ ∀ᶠ j in atTop, e ≤ dist (X r j) (X l j) / B j := by
    rcases hedge.2 with ⟨he,rfl⟩ | ⟨P,hP,hm,rfl⟩
    · exact ⟨fun _ => one_pos,by simpa only [div_one] using hq,⟨1,tendsto_const_nhds⟩,
        fun _ _ _ h hn => (hn (he.symm ▸ h)).elim⟩
    · have hp := (hf P).mp hP
      exact ⟨radPos hd hp.1 hp.2.1 X,linkSmall hd hp.2.1 hm
        (fun _ hi => smallLeaves hp.2.1 (describe hm).1 hd hsep hi) (hz P hp.2.1),
        ⟨0,(limitsOfBody hp.1 hp.2.1 hx hd hl).2⟩,fun _ hi _ h hn =>
        linkGap hd hp hm (hz P hp.2.1) hi h hn⟩
  obtain ⟨hb,hg,⟨b,hb'⟩,he⟩ := edge
  refine ⟨hb,hy,hg,?_⟩
  intro τ s hτ hp hlow hup Y
  have ht : Tendsto s atTop (𝓝 0) := by
    have hm := hup.mul (hb'.comp hτ.tendsto_atTop)
    rw [zero_mul] at hm
    exact hm.congr (fun j => div_mul_cancel₀ _ (hb (τ j)).ne')
  obtain ⟨hin,hout⟩ := openNeck hQ he hb hτ hp hlow hup
  refine ⟨ht,hin,fun l h => hout l (Finset.mem_range.mpr h),?_⟩
  intro K P L hK hP hL
  have hall := (hcap (u ∘ τ) Y s K P L (hu.comp hτ)
    (hy.comp hτ.tendsto_atTop) ht hp hK hP hL).2
  apply hall
  intro r hr
  by_cases e : r ∈ Q
  · exact Or.inl (hin r e)
  · exact Or.inr (Or.inr (hout r (Finset.mem_range.mpr hr) e))

end KnotHolonomy.ProofExecution20261113.OriginalMaximalPhysicalClockHasItsFiniteSeparatorTree
