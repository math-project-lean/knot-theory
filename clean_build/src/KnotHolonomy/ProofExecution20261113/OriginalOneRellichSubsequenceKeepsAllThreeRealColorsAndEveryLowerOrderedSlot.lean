import KnotHolonomy.ProofExecution20261113.OriginalTheSameCompactThirdJetControlsAllLowerReflectedQuaternionReadings
import KnotHolonomy.ProofExecution20261113.OriginalTheThreeActualComplexDerivativesGiveEveryOrderedLocalRow

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 16384
set_option synthInstance.maxHeartbeats 500000
set_option synthInstance.maxSize 8100
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 8000000

open KnotHolonomy.ProofExecution20261113
open OriginalCoulombSameFieldHasItsActualHigherWeakJets (E4 C4 firstWeakJet)
open Set Filter MeasureTheory
open scoped ContDiff InnerProductSpace _root_.Topology ENNReal
open OriginalASDRegularSourcePRO002HigherFixedReadWeakJets (Flat OrderedWeakJets)
local notation "C" => EuclideanSpace ℝ (Fin 3 × Fin 4)
open OriginalTheSameCompactThirdJetControlsAllLowerReflectedQuaternionReadings
open OriginalTheThreeActualComplexDerivativesGiveEveryOrderedLocalRow

namespace KnotHolonomy.ProofExecution20261113.OriginalOneRellichSubsequenceKeepsAllThreeRealColorsAndEveryLowerOrderedSlot


/-- The color label is passive. Each of the three real rows uses
the same component of the original quaternion reading. -/
private def repeatReal (coord : (Fin 2 × Fin 2) ≃ Fin 4) :
    C4 →ₗ[ℝ] C where
  toFun v := WithLp.toLp 2 fun p : Fin 3 × Fin 4 =>
    (v.ofLp (coord.symm p.2)).re
  map_add' v w := by
    ext p
    rfl
  map_smul' s v := by
    ext p
    exact Complex.smul_re s (v.ofLp (coord.symm p.2))

private def colorMap (coord : (Fin 2 × Fin 2) ≃ Fin 4) :
    C4 →L[ℝ] C :=
  (repeatReal coord).toContinuousLinearMap

private theorem colorMap_value (coord : (Fin 2 × Fin 2) ≃ Fin 4)
    (v : C4) (p : Fin 3 × Fin 4) :
    (colorMap coord v).ofLp p = (v.ofLp (coord.symm p.2)).re :=
  rfl

/-- Restriction does not depend on any choice of a representative. -/
private def restrictColor (O : Set E4) :
    Lp C 2 (volume : Measure E4) →L[ℝ] Lp C 2 (Flat O) :=
  Lp.LpToLpOfMeasureLeSMul (c := 1) (by simp)
    (by simpa only [one_smul] using
      (Measure.restrict_le_self : Flat O ≤ (volume : Measure E4)))

private theorem restrictColor_value (O : Set E4)
    (a : Lp C 2 (volume : Measure E4)) :
    ⇑(restrictColor O a) =ᵐ[Flat O] ⇑a := by
  exact Lp.coeFn_LpToLpOfMeasureLeSMul (c := 1) (by simp)
    (by simpa only [one_smul] using
      (Measure.restrict_le_self : Flat O ≤ (volume : Measure E4))) a

private def localColor (O : Set E4) (L : C4 →L[ℝ] C) :
    Lp C4 2 (volume : Measure E4) →L[ℝ] Lp C 2 (Flat O) :=
  (restrictColor O).comp (L.compLpL 2 (volume : Measure E4))

private theorem localColor_value
    (O : Set E4) (L : C4 →L[ℝ] C)
    (F : Lp C4 2 (volume : Measure E4)) (v : E4 → C4)
    (hv : (fun z => F z) =ᵐ[volume] v) :
    ⇑(localColor O L F) =ᵐ[Flat O] fun z => L (v z) := by
  refine (restrictColor_value O (L.compLpL 2 volume F)).trans ?_
  apply ae_restrict_of_ae
  filter_upwards [L.coeFn_compLpL F, hv] with z hz he
  exact hz.trans (congrArg L he)

/-- One comparison for all lower orders. In particular the jets supplied
by the local weak-derivative theorem need not have been chosen compatibly
on different domains. Their classes are fixed by their actual values. -/
private theorem localSlotCauchy
    (O : Set E4) (L : C4 →L[ℝ] C)
    (v : ℕ → E4 → C4)
    (hv : ∃ F : ℕ → Lp C4 2 (volume : Measure E4),
      (∀ n, (fun z => F n z) =ᵐ[volume] v n) ∧ CauchySeq F)
    (a : ℕ → Lp C 2 (Flat O))
    (ha : ∀ n, ⇑(a n) =ᵐ[Flat O] fun z => L (v n z)) :
    CauchySeq a := by
  obtain ⟨F, hF, hc⟩ := hv
  have he : a = fun n => localColor O L (F n) := by
    funext n
    apply Lp.ext
    exact (ha n).trans (localColor_value O L (F n) (v n) (hF n)).symm
  rw [he]
  exact (localColor O L).uniformContinuous.comp_cauchySeq hc

private def hasStrongRow (v : ℕ → E4 → C4) : Prop :=
  ∃ F : ℕ → Lp C4 2 (volume : Measure E4),
    (∀ n, (fun z => F n z) =ᵐ[volume] v n) ∧ CauchySeq F

/-- The weak derivative in direction k is prepended to the word [j].
The second-order compact row therefore supplies the word [k,j]. -/
private theorem allLowerSlots
    (O : Set E4) (L : C4 →L[ℝ] C)
    (v : ℕ → E4 → C4)
    (U : ℕ → Fin 4 → E4 → C4)
    (D : ℕ → Fin 4 → Fin 4 → E4 → C4)
    (hv : hasStrongRow v)
    (hU : ∀ j, hasStrongRow (fun n => U n j))
    (hD : ∀ j k, hasStrongRow (fun n => D n j k))
    (a : ℕ → List (Fin 4) → Lp C 2 (Flat O))
    (hzero : ∀ n, ⇑(a n []) =ᵐ[Flat O] fun z => L (v n z))
    (hone : ∀ n j, ⇑(a n [j]) =ᵐ[Flat O] fun z => L (U n j z))
    (htwo : ∀ n j k, ⇑(a n [k, j]) =ᵐ[Flat O] fun z => L (D n j k z)) :
    ∀ u : List (Fin 4), u.length ≤ 2 → CauchySeq (fun n => a n u) := by
  intro u hu
  rcases u with _ | ⟨k, u⟩
  · exact localSlotCauchy O L v hv (fun n => a n []) hzero
  rcases u with _ | ⟨j, u⟩
  · exact localSlotCauchy O L (fun n => U n k) (hU k)
      (fun n => a n [k]) (fun n => hone n k)
  rcases u with _ | ⟨i, u⟩
  · exact localSlotCauchy O L (fun n => D n j k) (hD j k)
      (fun n => a n [k, j]) (fun n => htwo n j k)
  · simp only [List.length_cons] at hu
    omega

/-- Package a single row before choosing representatives in the sequence.
The compact support is used by Rellich. The ordered local jet construction
uses only the global L² bounds and the three weak-derivative identities. -/
private theorem oneLocalRow
    (O : Set E4) (hO : IsOpen O)
    (K : Set E4) (B : ℝ) (hB : 0 ≤ B)
    (L : C4 →L[ℝ] C)
    (v : E4 → C4)
    (U : Fin 4 → E4 → C4)
    (D : Fin 4 → Fin 4 → E4 → C4)
    (Q : Fin 4 → Fin 4 → Fin 4 → E4 → C4) :
    let good := fun f : E4 → C4 =>
      Function.support f ⊆ K ∧ MemLp f 2 volume ∧ (eLpNorm f 2 volume).toReal ≤ B
    good v →
    (∀ j, good (U j) ∧ firstWeakJet v (U j) j) →
    (∀ j k, good (D j k) ∧ firstWeakJet (U j) (D j k) k) →
    (∀ j k i, good (Q j k i) ∧ firstWeakJet (D j k) (Q j k i) i) →
    ∃ a : List (Fin 4) → Lp C 2 (Flat O),
      OrderedWeakJets O 3 a ∧
      (∀ u : List (Fin 4), u.length ≤ 3 → ‖a u‖ ≤ ‖L‖ * B) ∧
      (⇑(a []) =ᵐ[Flat O] fun z => L (v z)) ∧
      (∀ j, ⇑(a [j]) =ᵐ[Flat O] fun z => L (U j z)) ∧
      (∀ j k, ⇑(a [k, j]) =ᵐ[Flat O] fun z => L (D j k z)) := by
  intro _good hv hU hD hQ
  obtain ⟨a, ha, hzero, hb, hone, htwo, _⟩ :=
    the_three_actual_complex_derivatives_give_every_ordered_local_row
      O hO v U D Q B hB hv.2
      (fun j => ⟨(hU j).1.2.1, (hU j).2, (hU j).1.2.2⟩)
      (fun j k => ⟨(hD j k).1.2.1, (hD j k).2, (hD j k).1.2.2⟩)
      (fun j k i => ⟨(hQ j k i).1.2.1, (hQ j k i).2, (hQ j k i).1.2.2⟩)
      C L
  exact ⟨a, ha, hb, hzero, hone, htwo⟩

private theorem sequenceOnOpen
    (O : Set E4) (hO : IsOpen O)
    (K : Set E4) (B : ℝ) (hB : 0 ≤ B)
    (L : C4 →L[ℝ] C)
    (v : ℕ → E4 → C4)
    (U : ℕ → Fin 4 → E4 → C4)
    (D : ℕ → Fin 4 → Fin 4 → E4 → C4)
    (Q : ℕ → Fin 4 → Fin 4 → Fin 4 → E4 → C4) :
    let good := fun f : E4 → C4 =>
      Function.support f ⊆ K ∧ MemLp f 2 volume ∧ (eLpNorm f 2 volume).toReal ≤ B
    (∀ n, good (v n)) →
    (∀ n j, good (U n j) ∧ firstWeakJet (v n) (U n j) j) →
    (∀ n j k, good (D n j k) ∧ firstWeakJet (U n j) (D n j k) k) →
    (∀ n j k i, good (Q n j k i) ∧ firstWeakJet (D n j k) (Q n j k i) i) →
    hasStrongRow v →
    (∀ j, hasStrongRow (fun n => U n j)) →
    (∀ j k, hasStrongRow (fun n => D n j k)) →
    ∃ jets : ℕ → List (Fin 4) → Lp C 2 (Flat O),
      (∀ n, OrderedWeakJets O 3 (jets n) ∧
        (∀ u : List (Fin 4), u.length ≤ 3 → ‖jets n u‖ ≤ ‖L‖ * B) ∧
        (⇑(jets n []) =ᵐ[Flat O] fun z => L (v n z)) ∧
        (∀ j, ⇑(jets n [j]) =ᵐ[Flat O] fun z => L (U n j z))) ∧
      (∀ u : List (Fin 4), u.length ≤ 2 → CauchySeq (fun n => jets n u)) := by
  intro _good hv hU hD hQ cv cU cD
  have supply (n : ℕ) :=
    oneLocalRow O hO K B hB L (v n) (U n) (D n) (Q n)
      (hv n) (hU n) (hD n) (hQ n)
  choose jets hj using supply
  have zeroSlot (n : ℕ) :
      ⇑(jets n []) =ᵐ[Flat O] fun z => L (v n z) :=
    (hj n).2.2.1
  have firstSlot (n : ℕ) (j : Fin 4) :
      ⇑(jets n [j]) =ᵐ[Flat O] fun z => L (U n j z) :=
    (hj n).2.2.2.1 j
  have secondSlot (n : ℕ) (j k : Fin 4) :
      ⇑(jets n [k, j]) =ᵐ[Flat O] fun z => L (D n j k z) :=
    (hj n).2.2.2.2 j k
  refine ⟨jets, ?_, ?_⟩
  · intro n
    exact ⟨(hj n).1, (hj n).2.1, zeroSlot n, firstSlot n⟩
  · exact allLowerSlots O L v U D cv cU cD jets zeroSlot firstSlot secondSlot

/-- Extraction precedes the choice of the open set. There is no
diagonal selection over the open subsets or over the colors. -/
theorem one_rellich_subsequence_keeps_all_three_real_colors_and_every_lower_ordered_slot :
∀ (_split : E4 ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin 2) × ℂ))
    (K : Set E4) (B : ℝ), IsCompact K → 0 ≤ B →
  ∀ (w : ℕ → Fin 4 → E4 → C4)
    (U₁ : ℕ → Fin 4 → Fin 4 → E4 → C4)
    (D₂ : ℕ → Fin 4 → Fin 4 → Fin 4 → E4 → C4)
    (Q : ℕ → Fin 4 → Fin 4 → Fin 4 → Fin 4 → E4 → C4),
  let good := fun v : E4 → C4 =>
    Function.support v ⊆ K ∧ MemLp v 2 volume ∧ (eLpNorm v 2 volume).toReal ≤ B
  (∀ n l, good (w n l)) →
  (∀ n l j, good (U₁ n l j) ∧ firstWeakJet (w n l) (U₁ n l j) j) →
  (∀ n l j k, good (D₂ n l j k) ∧ firstWeakJet (U₁ n l j) (D₂ n l j k) k) →
  (∀ n l j k i, good (Q n l j k i) ∧ firstWeakJet (D₂ n l j k) (Q n l j k i) i) →
  ∀ coord : (Fin 2 × Fin 2) ≃ Fin 4,
  ∃ L : C4 →L[ℝ] C,
    (∀ (v : C4) (p : Fin 3 × Fin 4),
      (L v).ofLp p = (v.ofLp (coord.symm p.2)).re) ∧
    ∃ σ : ℕ → ℕ, StrictMono σ ∧
    ∀ O : Set E4, IsOpen O →
      ∀ l : Fin 4, ∃ jets : ℕ → List (Fin 4) → Lp C 2 (Flat O),
        (∀ n, OrderedWeakJets O 3 (jets n) ∧
          (∀ u : List (Fin 4), u.length ≤ 3 → ‖jets n u‖ ≤ ‖L‖ * B) ∧
          (⇑(jets n []) =ᵐ[Flat O] fun x => L (w (σ n) l x)) ∧
          (∀ j, ⇑(jets n [j]) =ᵐ[Flat O] fun x => L (U₁ (σ n) l j x))) ∧
        (∀ u : List (Fin 4), u.length ≤ 2 → CauchySeq (fun n => jets n u)) ∧
        ∀ᵐ x ∂(volume : Measure E4), CauchySeq (fun n => w (σ n) l x) := by
  intro split K B hK hB w U₁ D₂ Q good hw hU hD hQ coord
  obtain ⟨σ, hs, hall⟩ :=
    the_same_compact_third_jet_controls_all_lower_reflected_quaternion_readings
      split K B hK hB w U₁ D₂ Q hw hU hD hQ
  let L := colorMap coord
  refine ⟨L, colorMap_value coord, σ, hs, ?_⟩
  intro O hO l
  have cw := hall.1 l
  have cU (j : Fin 4) := hall.2.1 l j
  have cD (j k : Fin 4) := hall.2.2 l j k
  obtain ⟨jets, hj, hc⟩ :=
    sequenceOnOpen O hO K B hB L
      (fun n => w (σ n) l)
      (fun n => U₁ (σ n) l)
      (fun n => D₂ (σ n) l)
      (fun n => Q (σ n) l)
      (fun n => hw (σ n) l)
      (fun n => hU (σ n) l)
      (fun n => hD (σ n) l)
      (fun n => hQ (σ n) l)
      cw.1 (fun j => (cU j).1) (fun j k => (cD j k).1)
  exact ⟨jets, hj, hc, cw.2⟩

private theorem checkedExpected :
  ∀ (_split : E4 ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin 2) × ℂ))
    (K : Set E4) (B : ℝ), IsCompact K → 0 ≤ B →
  ∀ (w : ℕ → Fin 4 → E4 → C4)
    (U₁ : ℕ → Fin 4 → Fin 4 → E4 → C4)
    (D₂ : ℕ → Fin 4 → Fin 4 → Fin 4 → E4 → C4)
    (Q : ℕ → Fin 4 → Fin 4 → Fin 4 → Fin 4 → E4 → C4),
  let good := fun v : E4 → C4 =>
    Function.support v ⊆ K ∧ MemLp v 2 volume ∧ (eLpNorm v 2 volume).toReal ≤ B
  (∀ n l, good (w n l)) →
  (∀ n l j, good (U₁ n l j) ∧ firstWeakJet (w n l) (U₁ n l j) j) →
  (∀ n l j k, good (D₂ n l j k) ∧ firstWeakJet (U₁ n l j) (D₂ n l j k) k) →
  (∀ n l j k i, good (Q n l j k i) ∧ firstWeakJet (D₂ n l j k) (Q n l j k i) i) →
  ∀ coord : (Fin 2 × Fin 2) ≃ Fin 4,
  ∃ L : C4 →L[ℝ] C,
    (∀ (v : C4) (p : Fin 3 × Fin 4),
      (L v).ofLp p = (v.ofLp (coord.symm p.2)).re) ∧
    ∃ σ : ℕ → ℕ, StrictMono σ ∧
    ∀ O : Set E4, IsOpen O →
      ∀ l : Fin 4, ∃ jets : ℕ → List (Fin 4) → Lp C 2 (Flat O),
        (∀ n, OrderedWeakJets O 3 (jets n) ∧
          (∀ u : List (Fin 4), u.length ≤ 3 → ‖jets n u‖ ≤ ‖L‖ * B) ∧
          (⇑(jets n []) =ᵐ[Flat O] fun x => L (w (σ n) l x)) ∧
          (∀ j, ⇑(jets n [j]) =ᵐ[Flat O] fun x => L (U₁ (σ n) l j x))) ∧
        (∀ u : List (Fin 4), u.length ≤ 2 → CauchySeq (fun n => jets n u)) ∧
        ∀ᵐ x ∂(volume : Measure E4), CauchySeq (fun n => w (σ n) l x) := one_rellich_subsequence_keeps_all_three_real_colors_and_every_lower_ordered_slot

end KnotHolonomy.ProofExecution20261113.OriginalOneRellichSubsequenceKeepsAllThreeRealColorsAndEveryLowerOrderedSlot
