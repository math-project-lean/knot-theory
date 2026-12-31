import KnotHolonomy.ProofExecution20261113.OriginalOneSubsequenceControlsAllSeamRatiosWithOnlyAlmostEverywhereCommonInput

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 580000000
set_option maxRecDepth 134000
set_option synthInstance.maxHeartbeats 4700000
set_option synthInstance.maxSize 6000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open MeasureTheory Set Filter Function
open scoped _root_.Topology ContDiff BigOperators Classical Matrix Matrix.Norms.Elementwise
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.Analysis.SU2AngularConnection (Matrix2)
open OriginalASDRegularSourcePRO002HigherOrdinaryWeakJetAlgebra (V)
open OriginalFiniteDimensionalGaugeReadingsKeepEveryStrongLocalWordUnderTheActualSmoothProducts
open OriginalTheLocalStrongMatrixAlgebraKeepsOneMoreDerivativeThroughPositiveNormalization
open OriginalOneSubsequenceControlsAllSeamRatiosWithOnlyAlmostEverywhereCommonInput

namespace KnotHolonomy.ProofExecution20261113.OriginalFinitePhysicalSeamsNeedOnlyOneRawRowOnTheQuarterBall

theorem finite_physical_seams_need_only_one_raw_row_on_the_quarter_ball :
  ∀ {I : Type} [Fintype I] (O K D : I → Set V)
    (Y Z : I → ℕ → V → Matrix2) (b c f g : I → Fin 4 → ℕ → V → Matrix2),
    (∀ i, IsOpen (O i) ∧ O i ⊆ Metric.ball (0 : V) (1 / 8) ∧
      IsCompact (K i) ∧ K i ⊆ O i) →
    (∀ i, D i ⊆ interior (K i)) →
    (∀ i, ∀ z ∈ O i, ∀ j, StrongReadAt 3 z (b i j) ∧ StrongReadAt 3 z (c i j)) →
    (∀ i n, ∀ z ∈ O i, StrongWithRowsAt 3 z (fun _ => Y i n) ∧
      StrongWithRowsAt 3 z (fun _ => Z i n)) →
    (∀ i n, ∀ z ∈ O i, Y i n z ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ ∧
      Z i n z ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) →
    (∀ i n, ∀ z ∈ O i, ∀ j,
      fderiv ℝ (Y i n) z (EuclideanSpace.single j (1 : ℝ)) + b i j n z * Y i n z =
        Y i n z * f i j n z ∧
      fderiv ℝ (Z i n) z (EuclideanSpace.single j (1 : ℝ)) + c i j n z * Z i n z =
        Z i n z * g i j n z) →
    ∀ raw : I → ℕ → Fin 4 → V → Matrix2,
    (∀ i n, ∀ᵐ z ∂(volume : Measure V).restrict (Metric.closedBall (0 : V) (1 / 4)),
      ∀ j, f i j n z = raw i n j z) →
    (∀ i n, ∀ᵐ z ∂(volume : Measure V).restrict (Metric.closedBall (0 : V) (1 / 4)),
      ∀ j, g i j n z = raw i n j z) →
    let A := fun i n z => Z i n z * star (Y i n z)
    (∀ i n, ∀ z ∈ O i, ∀ j, f i j n z = g i j n z) ∧
    ∀ s : ℕ → ℕ, StrictMono s → ∃ r : ℕ → ℕ, StrictMono r ∧
    ∀ τ : ℕ → ℕ, Tendsto τ atTop atTop →
      let v := s ∘ r ∘ τ
      (∀ i, ∀ z ∈ interior (K i), StrongWithRowsAt 3 z (A i ∘ v)) ∧
      (∀ i, ∀ z ∈ D i, StrongWithRowsAt 3 z (A i ∘ v)) ∧
      ∀ ε : ℝ, 0 < ε → ∃ N, ∀ m ≥ N, ∀ n ≥ N, ∀ i,
        (∀ z ∈ K i,
          ‖A i (v m) z - A i (v n) z‖ < ε ∧
          ‖A i (v m) z * star (A i (v n) z) - 1‖ < ε) ∧
        (∀ z ∈ D i,
          ‖A i (v m) z - A i (v n) z‖ < ε ∧
          ‖A i (v m) z * star (A i (v n) z) - 1‖ < ε) := by
  intro I inst O K D Y Z b c f g hwin hD hread hfix hu hrow raw hf hg A
  have hsub : ∀ i, O i ⊆ Metric.closedBall (0 : V) (1 / 4) := by
    intro i
    exact (hwin i).2.1.trans
      ((Metric.ball_subset_ball (by norm_num : (1 : ℝ) / 8 ≤ 1 / 4)).trans
        Metric.ball_subset_closedBall)
  have hwin' : ∀ i, IsOpen (O i) ∧ O i ⊆ Metric.ball (0 : V) 1 ∧
      IsCompact (K i) ∧ K i ⊆ O i := by
    intro i
    exact ⟨(hwin i).1, (hwin i).2.1.trans (Metric.ball_subset_ball (by norm_num)),
      (hwin i).2.2⟩
  have hae : ∀ i n, ∀ᵐ z ∂(volume : Measure V).restrict (O i),
      ∀ j, f i j n z = g i j n z := by
    intro i n
    apply ae_restrict_of_ae_restrict_of_subset (hsub i)
    filter_upwards [hf i n, hg i n] with z hz hz'
    exact fun j => (hz j).trans (hz' j).symm
  obtain ⟨hsame, hsel⟩ :=
    one_subsequence_controls_all_seam_ratios_with_only_almost_everywhere_common_input
      (I := I) O K Y Z b c f g hwin' hread hfix hu hrow hae
  refine ⟨hsame, ?_⟩
  intro s hs
  obtain ⟨r, hr, htail⟩ := hsel s hs
  refine ⟨r, hr, ?_⟩
  intro τ hτ v
  obtain ⟨hstrong, hunif⟩ := htail τ hτ
  refine ⟨hstrong, fun i z hz => hstrong i z (hD i hz), ?_⟩
  intro ε hε
  obtain ⟨N, hN⟩ := hunif ε hε
  refine ⟨N, ?_⟩
  intro m hm n hn i
  have h := hN m hm n hn i
  exact ⟨h, fun z hz => h z (interior_subset (hD i hz))⟩

private theorem checkedExpected :
  ∀ {I : Type} [Fintype I] (O K D : I → Set V)
    (Y Z : I → ℕ → V → Matrix2) (b c f g : I → Fin 4 → ℕ → V → Matrix2),
    (∀ i, IsOpen (O i) ∧ O i ⊆ Metric.ball (0 : V) (1 / 8) ∧
      IsCompact (K i) ∧ K i ⊆ O i) →
    (∀ i, D i ⊆ interior (K i)) →
    (∀ i, ∀ z ∈ O i, ∀ j, StrongReadAt 3 z (b i j) ∧ StrongReadAt 3 z (c i j)) →
    (∀ i n, ∀ z ∈ O i, StrongWithRowsAt 3 z (fun _ => Y i n) ∧
      StrongWithRowsAt 3 z (fun _ => Z i n)) →
    (∀ i n, ∀ z ∈ O i, Y i n z ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ ∧
      Z i n z ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) →
    (∀ i n, ∀ z ∈ O i, ∀ j,
      fderiv ℝ (Y i n) z (EuclideanSpace.single j (1 : ℝ)) + b i j n z * Y i n z =
        Y i n z * f i j n z ∧
      fderiv ℝ (Z i n) z (EuclideanSpace.single j (1 : ℝ)) + c i j n z * Z i n z =
        Z i n z * g i j n z) →
    ∀ raw : I → ℕ → Fin 4 → V → Matrix2,
    (∀ i n, ∀ᵐ z ∂(volume : Measure V).restrict (Metric.closedBall (0 : V) (1 / 4)),
      ∀ j, f i j n z = raw i n j z) →
    (∀ i n, ∀ᵐ z ∂(volume : Measure V).restrict (Metric.closedBall (0 : V) (1 / 4)),
      ∀ j, g i j n z = raw i n j z) →
    let A := fun i n z => Z i n z * star (Y i n z)
    (∀ i n, ∀ z ∈ O i, ∀ j, f i j n z = g i j n z) ∧
    ∀ s : ℕ → ℕ, StrictMono s → ∃ r : ℕ → ℕ, StrictMono r ∧
    ∀ τ : ℕ → ℕ, Tendsto τ atTop atTop →
      let v := s ∘ r ∘ τ
      (∀ i, ∀ z ∈ interior (K i), StrongWithRowsAt 3 z (A i ∘ v)) ∧
      (∀ i, ∀ z ∈ D i, StrongWithRowsAt 3 z (A i ∘ v)) ∧
      ∀ ε : ℝ, 0 < ε → ∃ N, ∀ m ≥ N, ∀ n ≥ N, ∀ i,
        (∀ z ∈ K i,
          ‖A i (v m) z - A i (v n) z‖ < ε ∧
          ‖A i (v m) z * star (A i (v n) z) - 1‖ < ε) ∧
        (∀ z ∈ D i,
          ‖A i (v m) z - A i (v n) z‖ < ε ∧
          ‖A i (v m) z * star (A i (v n) z) - 1‖ < ε) := finite_physical_seams_need_only_one_raw_row_on_the_quarter_ball

end KnotHolonomy.ProofExecution20261113.OriginalFinitePhysicalSeamsNeedOnlyOneRawRowOnTheQuarterBall
