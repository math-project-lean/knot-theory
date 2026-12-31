import KnotHolonomy.ProofExecution20261113.OriginalAllRelativeSeamMatricesHaveOneUniformCompactSelection
import KnotHolonomy.ProofExecution20261113.OriginalTwoLocalReadingsOfOneConnectionHaveAStrongRelativeTransition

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
open OriginalASDRegularSourcePRO002HigherOrdinaryWeakJetAlgebra (V C)
open OriginalFiniteDimensionalGaugeReadingsKeepEveryStrongLocalWordUnderTheActualSmoothProducts
open OriginalTheLocalStrongMatrixAlgebraKeepsOneMoreDerivativeThroughPositiveNormalization
open OriginalAllRelativeSeamMatricesHaveOneUniformCompactSelection
open OriginalTwoLocalReadingsOfOneConnectionHaveAStrongRelativeTransition

namespace KnotHolonomy.ProofExecution20261113.OriginalOneSubsequenceControlsAllSeamRatiosWithOnlyAlmostEverywhereCommonInput

/-- A single scalar coordinate can be tested in the colour space, without
using any continuity of the original input row. -/
private theorem continuousCoordinate {ι : Type} (d : Module.Basis ι ℝ Matrix2)
    (i : ι) {x : V} {b : ℕ → V → Matrix2} (hb : StrongReadAt 3 x b) (n : ℕ) :
    ContinuousAt (fun y => d.repr (b n y) i) x := by
  let e : C := EuclideanSpace.single (0, 0) 1
  let p : C →L[ℝ] ℝ := EuclideanSpace.proj (0, 0)
  let L : Matrix2 →L[ℝ] C := (d.coord i).toContinuousLinearMap.smulRight e
  have he : p e = 1 := by
    change (EuclideanSpace.single (0, 0) (1 : ℝ) : C) (0, 0) = 1
    simp
  have hread : (fun y => d.repr (b n y) i) = (fun y => p (L (b n y))) := by
    funext y
    dsimp only [L]
    rw [ContinuousLinearMap.smulRight_apply, map_smul, he, smul_eq_mul, mul_one]
    rfl
  obtain ⟨r, hr, _, hc, _⟩ := hb L
  rw [hread]
  exact p.continuous.continuousAt.comp ((hc n).continuousAt (Metric.ball_mem_nhds x hr))

private theorem continuousCoefficient {O : Set V} {b : ℕ → V → Matrix2}
    (hb : ∀ x ∈ O, StrongReadAt 3 x b) (n : ℕ) :
    ContinuousOn (b n) O := by
  let d := Module.finBasis ℝ Matrix2
  intro x hx
  apply ContinuousAt.continuousWithinAt
  have he : b n = fun y => ∑ i, d.repr (b n y) i • d i :=
    funext fun y => (d.sum_repr (b n y)).symm
  rw [he]
  exact tendsto_finsetSum Finset.univ fun i _ =>
    ((continuousCoordinate d i (hb x hx) n).smul (continuousAt_const (y := d i))).tendsto

/-- Solve the transport equation on the left by the actual unitary lift.
Only first derivatives of the fixed sample are needed here. -/
private theorem continuousInput {O : Set V} (ho : IsOpen O)
    (U B F : V → Matrix2) (v : V)
    (hfix : ∀ z ∈ O, StrongWithRowsAt 3 z (fun _ => U))
    (hu : ∀ z ∈ O, U z ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ)
    (hb : ContinuousOn B O)
    (heq : ∀ z ∈ O, fderiv ℝ U z v + B z * U z = U z * F z) :
    ContinuousOn F O := by
  have hs : ContDiffOn ℝ 1 U O := by
    intro z hz
    obtain ⟨W, hw, hzw, hU⟩ := (hfix z hz).1
    exact ((hU 0).contDiffAt (hw.mem_nhds hzw)).contDiffWithinAt
  have hd : ContinuousOn (fun z => fderiv ℝ U z v) O :=
    (hs.continuousOn_fderiv_of_isOpen ho le_rfl).clm_apply continuousOn_const
  have hc := hs.continuousOn
  have hrep : ContinuousOn
      (fun z => star (U z) * (fderiv ℝ U z v + B z * U z)) O :=
    hc.star.mul (hd.add (hb.mul hc))
  apply hrep.congr
  intro z hz
  change F z = star (U z) * (fderiv ℝ U z v + B z * U z)
  rw [heq z hz, ← mul_assoc, Unitary.star_mul_self_of_mem (hu z hz).1, one_mul]

/-- Equality is upgraded on the open overlap before either the compact
window or its interior is used. The compact set itself may be null. -/
private theorem commonRows {O : Set V} (ho : IsOpen O)
    (Y Z : ℕ → V → Matrix2) (b c f g : Fin 4 → ℕ → V → Matrix2)
    (hr : ∀ z ∈ O, ∀ j, StrongReadAt 3 z (b j) ∧ StrongReadAt 3 z (c j))
    (hf : ∀ n, ∀ z ∈ O, StrongWithRowsAt 3 z (fun _ => Y n) ∧
      StrongWithRowsAt 3 z (fun _ => Z n))
    (hu : ∀ n, ∀ z ∈ O, Y n z ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ ∧
      Z n z ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ)
    (heq : ∀ n, ∀ z ∈ O, ∀ j,
      fderiv ℝ (Y n) z (EuclideanSpace.single j (1 : ℝ)) + b j n z * Y n z =
        Y n z * f j n z ∧
      fderiv ℝ (Z n) z (EuclideanSpace.single j (1 : ℝ)) + c j n z * Z n z =
        Z n z * g j n z)
    (hae : ∀ n, ∀ᵐ z ∂(volume : Measure V).restrict O, ∀ j, f j n z = g j n z) :
    ∀ n, ∀ z ∈ O, ∀ j, f j n z = g j n z := by
  intro n z hz j
  have hleft : ContinuousOn (f j n) O :=
    continuousInput ho (Y n) (b j n) (f j n) (EuclideanSpace.single j (1 : ℝ))
      (fun x hx => (hf n x hx).1) (fun x hx => (hu n x hx).1)
      (continuousCoefficient (b := b j) (fun x hx => (hr x hx j).1) n)
      (fun x hx => (heq n x hx j).1)
  have hright : ContinuousOn (g j n) O :=
    continuousInput ho (Z n) (c j n) (g j n) (EuclideanSpace.single j (1 : ℝ))
      (fun x hx => (hf n x hx).2) (fun x hx => (hu n x hx).2)
      (continuousCoefficient (b := c j) (fun x hx => (hr x hx j).2) n)
      (fun x hx => (heq n x hx j).2)
  have hj : f j n =ᵐ[(volume : Measure V).restrict O] g j n :=
    (hae n).mono fun _ h => h j
  exact Measure.eqOn_open_of_ae_eq hj ho hleft hright hz

theorem one_subsequence_controls_all_seam_ratios_with_only_almost_everywhere_common_input :
  ∀ {I : Type} [Fintype I] (O K : I → Set V)
    (Y Z : I → ℕ → V → Matrix2) (b c f g : I → Fin 4 → ℕ → V → Matrix2),
    (∀ i, IsOpen (O i) ∧ O i ⊆ Metric.ball (0 : V) 1 ∧
      IsCompact (K i) ∧ K i ⊆ O i) →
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
    (∀ i n, ∀ᵐ z ∂(volume : Measure V).restrict (O i), ∀ j, f i j n z = g i j n z) →
    let A := fun i n z => Z i n z * star (Y i n z)
    (∀ i n, ∀ z ∈ O i, ∀ j, f i j n z = g i j n z) ∧
    ∀ s : ℕ → ℕ, StrictMono s → ∃ r : ℕ → ℕ, StrictMono r ∧
    ∀ τ : ℕ → ℕ, Tendsto τ atTop atTop →
      let v := s ∘ r ∘ τ
      (∀ i, ∀ z ∈ interior (K i), StrongWithRowsAt 3 z (A i ∘ v)) ∧
      ∀ ε : ℝ, 0 < ε → ∃ N, ∀ m ≥ N, ∀ n ≥ N, ∀ i, ∀ z ∈ K i,
        ‖A i (v m) z - A i (v n) z‖ < ε ∧
        ‖A i (v m) z * star (A i (v n) z) - 1‖ < ε := by
  intro I inst O K Y Z b c f g hwin hread hfix hu hrow hae A
  have hsame : ∀ i n, ∀ z ∈ O i, ∀ j, f i j n z = g i j n z :=
    fun i => commonRows (hwin i).1 (Y i) (Z i) (b i) (c i) (f i) (g i)
      (hread i) (hfix i) (hu i) (hrow i) (hae i)
  refine ⟨hsame, ?_⟩
  intro s hs
  have hpair : ∀ i n, ∀ z ∈ O i, ∀ j,
      fderiv ℝ (Y i n) z (EuclideanSpace.single j (1 : ℝ)) + b i j n z * Y i n z =
        Y i n z * f i j n z ∧
      fderiv ℝ (Z i n) z (EuclideanSpace.single j (1 : ℝ)) + c i j n z * Z i n z =
        Z i n z * f i j n z := by
    intro i n z hz j
    obtain ⟨hy, hz'⟩ := hrow i n z hz j
    refine ⟨hy, ?_⟩
    rw [hsame i n z hz j]
    exact hz'
  have hrel := fun i =>
    two_local_readings_of_one_connection_have_a_strong_relative_transition
      (O i) (hwin i).1 (hwin i).2.1 (Y i) (Z i) (b i) (c i) (f i)
      (hread i) (hfix i) (hu i) (hpair i)
  obtain ⟨r, hr, hpoint, huniform⟩ :=
    all_relative_seam_matrices_have_one_uniform_compact_selection
      (I := I) O K A b c (fun i => ⟨(hwin i).1, (hwin i).2.2⟩)
      (fun i => (hrel i).1)
      (fun i n z hz => ((hrel i).2.1 n z hz).1)
      hread (fun i => (hrel i).2.2.1) s hs
  refine ⟨r, hr, ?_⟩
  intro τ hτ v
  constructor
  · intro i
    have hi : interior (K i) ⊆ O i := interior_subset.trans (hwin i).2.2.2
    obtain ⟨_, _, _, _, hstrong⟩ :=
      two_local_readings_of_one_connection_have_a_strong_relative_transition
        (interior (K i)) isOpen_interior (hi.trans (hwin i).2.1)
        (Y i) (Z i) (b i) (c i) (f i)
        (fun z hz => hread i z (hi hz))
        (fun n z hz => hfix i n z (hi hz))
        (fun n z hz => hu i n z (hi hz))
        (fun n z hz => hpair i n z (hi hz))
    exact hstrong v ((hs.comp hr).tendsto_atTop.comp hτ)
      (fun z hz => (hpoint i z (interior_subset hz)).comp_tendsto hτ)
  · intro ε hε
    obtain ⟨N, hN⟩ := huniform ε hε
    obtain ⟨L, hL⟩ := eventually_atTop.1 (hτ.eventually (eventually_ge_atTop N))
    exact ⟨L, fun m hm n hn => hN (τ m) (hL m hm) (τ n) (hL n hn)⟩

private theorem checkedExpected :
  ∀ {I : Type} [Fintype I] (O K : I → Set V)
    (Y Z : I → ℕ → V → Matrix2) (b c f g : I → Fin 4 → ℕ → V → Matrix2),
    (∀ i, IsOpen (O i) ∧ O i ⊆ Metric.ball (0 : V) 1 ∧
      IsCompact (K i) ∧ K i ⊆ O i) →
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
    (∀ i n, ∀ᵐ z ∂(volume : Measure V).restrict (O i), ∀ j, f i j n z = g i j n z) →
    let A := fun i n z => Z i n z * star (Y i n z)
    (∀ i n, ∀ z ∈ O i, ∀ j, f i j n z = g i j n z) ∧
    ∀ s : ℕ → ℕ, StrictMono s → ∃ r : ℕ → ℕ, StrictMono r ∧
    ∀ τ : ℕ → ℕ, Tendsto τ atTop atTop →
      let v := s ∘ r ∘ τ
      (∀ i, ∀ z ∈ interior (K i), StrongWithRowsAt 3 z (A i ∘ v)) ∧
      ∀ ε : ℝ, 0 < ε → ∃ N, ∀ m ≥ N, ∀ n ≥ N, ∀ i, ∀ z ∈ K i,
        ‖A i (v m) z - A i (v n) z‖ < ε ∧
        ‖A i (v m) z * star (A i (v n) z) - 1‖ < ε := one_subsequence_controls_all_seam_ratios_with_only_almost_everywhere_common_input

end KnotHolonomy.ProofExecution20261113.OriginalOneSubsequenceControlsAllSeamRatiosWithOnlyAlmostEverywhereCommonInput
