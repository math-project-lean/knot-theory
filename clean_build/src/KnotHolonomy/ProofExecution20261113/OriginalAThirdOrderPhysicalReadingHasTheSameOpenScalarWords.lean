import KnotHolonomy.ProofExecution20261113.OriginalLocalStrongPhysicalWordsAreAnAlgebraAtEveryOrderOnNormalizedGaugeWindows
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherFixedReadWeakJets
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherOrdinaryWeakJetAlgebra
import KnotHolonomy.ProofExecution20261113.OriginalLocalWeakSixJetsHaveTheirActualSupportedApproximation

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 60000000
set_option maxRecDepth 32000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Set Filter MeasureTheory
open scoped _root_.Topology ContDiff InnerProductSpace
open KnotHolonomy.ProofExecution20261113
open OriginalUnitBallSecondWeakJetsHaveTheirActualSmoothCriticalCore (E4 Ball D)
open OriginalLocalWeakSixJetsHaveTheirActualSupportedApproximation (weakSixLocalDirection)
open OriginalLocalStrongPhysicalWordsAreAnAlgebraAtEveryOrderOnNormalizedGaugeWindows (StrongColorAt)
open OriginalASDRegularSourcePRO002HigherOrdinaryWeakJetAlgebra
  (C Slots physicalRestriction same_physical_restriction_has_the_literal_read
    same_actual_ordered_weak_jets_restrict_to_the_smaller_patch)
open OriginalASDRegularSourcePRO002HigherFixedReadWeakJets
  (OrderedWeakJets same_fixed_linear_read_preserves_every_actual_ordered_weak_jet)

namespace KnotHolonomy.ProofExecution20261113.OriginalAThirdOrderPhysicalReadingHasTheSameOpenScalarWords

/- The pointwise reading is made before passing to equivalence classes. In
particular the bound on the physical window also bounds the actual scalar
values everywhere, including points outside the chosen full-measure set. -/

private def coordinate : C →L[ℝ] ℝ :=
  EuclideanSpace.proj (0, 0)

private def axis : C :=
  EuclideanSpace.single (0, 0) 1

private theorem read_axis (t : ℝ) :
    coordinate (t • axis) = t := by
  have h : coordinate axis = 1 := by
    change (EuclideanSpace.single (0, 0) (1 : ℝ) : C) (0, 0) = 1
    simp
  rw [map_smul, h, smul_eq_mul, mul_one]

private theorem norm_on_axis (t : ℝ) :
    ‖t • axis‖ = |t| := by
  have h : ‖axis‖ = 1 := by simp [axis]
  rw [norm_smul, h, mul_one, Real.norm_eq_abs]

private theorem read_continuous {U : Set E4} (f : E4 → ℝ)
    (hc : ContinuousOn (fun z => f z • axis) U) :
    ContinuousOn f U := by
  have he : coordinate ∘ (fun z => f z • axis) = f := by
    funext z
    exact read_axis (f z)
  have h := coordinate.continuous.comp_continuousOn hc
  rw [he] at h
  exact h

private theorem read_cauchy (s : ℕ → ℝ)
    (hc : CauchySeq (fun n => s n • axis)) :
    CauchySeq s := by
  have he : coordinate ∘ (fun n => s n • axis) = s := by
    funext n
    exact read_axis (s n)
  have h : CauchySeq (coordinate ∘ (fun n => s n • axis)) :=
    coordinate.uniformContinuous.comp_cauchySeq hc
  rw [he] at h
  exact h

private theorem read_values (U : Set E4) (f : ℕ → E4 → ℝ) (B : ℝ)
    (hc : ∀ n, ContinuousOn (fun z => f n z • axis) U)
    (hb : ∀ n, ∀ z ∈ U, ‖f n z • axis‖ ≤ B)
    (hs : ∀ z ∈ U, CauchySeq (fun n => f n z • axis)) :
    (∀ n, ContinuousOn (f n) U) ∧
    (∀ n z, z ∈ U → |f n z| ≤ B) ∧
    (∀ z, z ∈ U → CauchySeq (fun n => f n z)) := by
  refine ⟨fun n => read_continuous (f n) (hc n), ?_, ?_⟩
  · intro n z hz
    rw [← norm_on_axis]
    exact hb n z hz
  · intro z hz
    exact read_cauchy (fun n => f n z) (hs z hz)

/- Restrict first in the physical Hilbert space. This makes the existing
restriction theorem applicable to every word. The projection then acts on
the restricted L² space and has the same pointwise reading a.e. -/

private def readWord (U O : Set E4) (hOU : O ⊆ U) :
    Lp C 2 (volume.restrict U) →L[ℝ] Lp ℝ 2 (volume.restrict O) :=
  (coordinate.compLpL 2 (volume.restrict O)).comp
    (physicalRestriction U O hOU)

private theorem readWord_ae (U O : Set E4) (hOU : O ⊆ U)
    (w : Lp C 2 (volume.restrict U)) :
    ⇑(readWord U O hOU w) =ᵐ[volume.restrict O]
      fun z => coordinate (w z) := by
  have h₁ : ⇑(readWord U O hOU w) =ᵐ[volume.restrict O]
      fun z => coordinate (physicalRestriction U O hOU w z) :=
    coordinate.coeFn_compLpL (physicalRestriction U O hOU w)
  have h₂ := same_physical_restriction_has_the_literal_read U O hOU w
  filter_upwards [h₁, h₂] with z hz₁ hz₂
  exact hz₁.trans (congrArg coordinate hz₂)

private theorem readWord_zero (U O : Set E4) (hOU : O ⊆ U)
    (w : Lp C 2 (volume.restrict U)) (f : E4 → ℝ)
    (hw : ⇑w =ᵐ[volume.restrict U] fun z => f z • axis) :
    ⇑(readWord U O hOU w) =ᵐ[volume.restrict O] f := by
  have hs : ⇑w =ᵐ[volume.restrict O] fun z => f z • axis :=
    ae_mono (Measure.restrict_mono hOU le_rfl) hw
  filter_upwards [readWord_ae U O hOU w, hs] with z hz hs'
  exact hz.trans ((congrArg coordinate hs').trans (read_axis (f z)))

private theorem readWord_ordered (U O : Set E4) (hOU : O ⊆ U)
    (w : Slots U) (hw : OrderedWeakJets U 3 w) :
    OrderedWeakJets O 3 (fun l => readWord U O hOU (w l)) := by
  have hrest := same_actual_ordered_weak_jets_restrict_to_the_smaller_patch
    U O hOU 3 w hw
  exact same_fixed_linear_read_preserves_every_actual_ordered_weak_jet
    coordinate O 3 (fun l => physicalRestriction U O hOU (w l)) hrest

private theorem read_family (U O : Set E4) (hOU : O ⊆ U)
    (f : ℕ → E4 → ℝ) (w : ℕ → Slots U)
    (hw : ∀ n, OrderedWeakJets U 3 (w n) ∧
      ⇑(w n []) =ᵐ[volume.restrict U] fun z => f n z • axis)
    (hs : ∀ l : List (Fin 4), l.length ≤ 3 → CauchySeq (fun n => w n l)) :
    ∃ a : ℕ → List (Fin 4) → Lp ℝ 2 (volume.restrict O),
      (∀ n, OrderedWeakJets O 3 (a n) ∧
        ⇑(a n []) =ᵐ[volume.restrict O] f n) ∧
      (∀ l : List (Fin 4), l.length ≤ 3 → CauchySeq (fun n => a n l)) := by
  refine ⟨fun n l => readWord U O hOU (w n l), ?_, ?_⟩
  · intro n
    exact ⟨readWord_ordered U O hOU (w n) (hw n).1,
      readWord_zero U O hOU (w n []) (f n) (hw n).2⟩
  · intro l hl
    exact (readWord U O hOU).uniformContinuous.comp_cauchySeq (hs l hl)

/- A real compact test has the same pairing in both conventions. The
directional derivative here is exactly the one used by OrderedWeakJets. -/

private theorem real_pair (s t : ℝ) :
    inner ℝ s t = t • s := by
  rw [Real.inner_apply, smul_eq_mul, mul_comm]

private theorem scalar_direction (O : Set E4)
    (a : List (Fin 4) → Lp ℝ 2 (volume.restrict O))
    (ha : OrderedWeakJets O 3 a)
    (l : List (Fin 4)) (i : Fin 4) (hl : l.length < 3) :
    weakSixLocalDirection O (⇑(a l)) (⇑(a (i :: l))) i := by
  intro φ hφ hc ht
  have h := ha l i hl φ hφ hc ht
  simp only [real_pair] at h
  exact h

/- To change both representatives on a smaller open set, it suffices to
move each tested integral separately. Only the original representative
is used on the larger set. This avoids requiring anything of the new
representatives away from the smaller set. -/

private theorem tested_integral (U : Set E4) (φ f : E4 → ℝ)
    (ht : tsupport φ ⊆ U) :
    (∫ z in U, φ z • f z) = ∫ z, φ z • f z := by
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro z hz
  have he : φ z = 0 :=
    image_eq_zero_of_notMem_tsupport (fun h => hz (ht h))
  rw [he, zero_smul]

private theorem tested_replacement (O V : Set E4) (hVO : V ⊆ O)
    (φ f g : E4 → ℝ) (ht : tsupport φ ⊆ V)
    (he : f =ᵐ[volume.restrict V] g) :
    (∫ z in V, φ z • g z) = ∫ z in O, φ z • f z := by
  calc
    (∫ z in V, φ z • g z) = ∫ z in V, φ z • f z := by
      apply integral_congr_ae
      filter_upwards [he] with z hz
      rw [hz]
    _ = ∫ z, φ z • f z := tested_integral V φ f ht
    _ = ∫ z in O, φ z • f z := (tested_integral O φ f (ht.trans hVO)).symm

private theorem replace_direction (O V : Set E4) (hVO : V ⊆ O)
    (f df g dg : E4 → ℝ) (i : Fin 4)
    (hw : weakSixLocalDirection O f df i)
    (he : f =ᵐ[volume.restrict V] g)
    (hd : df =ᵐ[volume.restrict V] dg) :
    weakSixLocalDirection V g dg i := by
  intro φ hφ hc ht
  have hdφ : tsupport (D φ i) ⊆ tsupport φ :=
    tsupport_fderiv_apply_subset ℝ (S4StereographicMetric.basis i)
  have h₁ := tested_replacement O V hVO φ df dg ht hd
  have h₂ := tested_replacement O V hVO (D φ i) f g (hdφ.trans ht) he
  calc
    (∫ z in V, φ z • dg z) = ∫ z in O, φ z • df z := h₁
    _ = -(∫ z in O, D φ i z • f z) := hw φ hφ hc (ht.trans hVO)
    _ = -(∫ z in V, D φ i z • g z) := congrArg Neg.neg h₂.symm

private theorem directions_on_subsets (O : Set E4)
    (a : List (Fin 4) → Lp ℝ 2 (volume.restrict O))
    (ha : OrderedWeakJets O 3 a) (l : List (Fin 4)) (i : Fin 4)
    (hl : l.length < 3) :
    weakSixLocalDirection O (⇑(a l)) (⇑(a (i :: l))) i ∧
    ∀ V : Set E4, IsOpen V → V ⊆ O → ∀ g h : E4 → ℝ,
      ⇑(a l) =ᵐ[volume.restrict V] g →
      ⇑(a (i :: l)) =ᵐ[volume.restrict V] h →
      weakSixLocalDirection V g h i := by
  have hd := scalar_direction O a ha l i hl
  refine ⟨hd, ?_⟩
  intro V _ hVO g h hg hh
  exact replace_direction O V hVO (⇑(a l)) (⇑(a (i :: l))) g h i hd hg hh

/-- One radius and bound work before selecting the open subset. On each
subset the ordered identities, Cauchy estimates and all changes of the two
representatives refer to a single family of real L² words. -/
theorem a_third_order_physical_reading_has_the_same_open_scalar_words :
∀ (x : E4) (f : ℕ → E4 → ℝ),
  StrongColorAt 3 x (fun n z => f n z • (EuclideanSpace.single (0, 0) 1 : C)) →
  ∃ R : ℝ, 0 < R ∧ Metric.closedBall x R ⊆ Ball ∧
  ∃ B : ℝ, 0 ≤ B ∧
  ∀ O : Set E4, IsOpen O → O ⊆ Metric.ball x R →
    (∀ n, ContinuousOn (f n) O) ∧
    (∀ n z, z ∈ O → |f n z| ≤ B) ∧
    (∀ z, z ∈ O → CauchySeq (fun n => f n z)) ∧
    ∃ a : ℕ → List (Fin 4) → Lp ℝ 2 (volume.restrict O),
      (∀ n, OrderedWeakJets O 3 (a n) ∧
        ⇑(a n []) =ᵐ[volume.restrict O] f n) ∧
      (∀ l : List (Fin 4), l.length ≤ 3 → CauchySeq (fun n => a n l)) ∧
      ∀ (n : ℕ) (l : List (Fin 4)) (i : Fin 4), l.length < 3 →
        weakSixLocalDirection O (⇑(a n l)) (⇑(a n (i :: l))) i ∧
        ∀ V : Set E4, IsOpen V → V ⊆ O → ∀ g h : E4 → ℝ,
          ⇑(a n l) =ᵐ[volume.restrict V] g →
          ⇑(a n (i :: l)) =ᵐ[volume.restrict V] h →
          weakSixLocalDirection V g h i := by
  intro x f hf
  obtain ⟨R, hR, hBall, hc, ⟨B, hB, hb⟩, hs, w, hw, hcw⟩ := hf
  let U := Metric.ball x R
  obtain ⟨hcont, hbound, hcauchy⟩ := read_values U f B hc hb hs
  refine ⟨R, hR, hBall, B, hB, ?_⟩
  intro O _ hOU
  obtain ⟨a, ha, hca⟩ := read_family U O hOU f w hw hcw
  refine ⟨?_, ?_, ?_, a, ha, hca, ?_⟩
  · intro n
    exact (hcont n).mono hOU
  · intro n z hz
    exact hbound n z (hOU hz)
  · intro z hz
    exact hcauchy z (hOU hz)
  · intro n l i hl
    exact directions_on_subsets O (a n) (ha n).1 l i hl

private theorem checkedExpected :
  ∀ (x : E4) (f : ℕ → E4 → ℝ),
  StrongColorAt 3 x (fun n z => f n z • (EuclideanSpace.single (0, 0) 1 : C)) →
  ∃ R : ℝ, 0 < R ∧ Metric.closedBall x R ⊆ Ball ∧
  ∃ B : ℝ, 0 ≤ B ∧
  ∀ O : Set E4, IsOpen O → O ⊆ Metric.ball x R →
    (∀ n, ContinuousOn (f n) O) ∧
    (∀ n z, z ∈ O → |f n z| ≤ B) ∧
    (∀ z, z ∈ O → CauchySeq (fun n => f n z)) ∧
    ∃ a : ℕ → List (Fin 4) → Lp ℝ 2 (volume.restrict O),
      (∀ n, OrderedWeakJets O 3 (a n) ∧
        ⇑(a n []) =ᵐ[volume.restrict O] f n) ∧
      (∀ l : List (Fin 4), l.length ≤ 3 → CauchySeq (fun n => a n l)) ∧
      ∀ (n : ℕ) (l : List (Fin 4)) (i : Fin 4), l.length < 3 →
        weakSixLocalDirection O (⇑(a n l)) (⇑(a n (i :: l))) i ∧
        ∀ V : Set E4, IsOpen V → V ⊆ O → ∀ g h : E4 → ℝ,
          ⇑(a n l) =ᵐ[volume.restrict V] g →
          ⇑(a n (i :: l)) =ᵐ[volume.restrict V] h →
          weakSixLocalDirection V g h i := a_third_order_physical_reading_has_the_same_open_scalar_words

end KnotHolonomy.ProofExecution20261113.OriginalAThirdOrderPhysicalReadingHasTheSameOpenScalarWords
