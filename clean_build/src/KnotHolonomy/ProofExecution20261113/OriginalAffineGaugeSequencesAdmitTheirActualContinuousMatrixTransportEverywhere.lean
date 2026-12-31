import KnotHolonomy.ProofExecution20261113.OriginalAffinePhysicalChartsHaveOneActualCoherentRelativeGauge
import KnotHolonomy.ProofExecution20261113.OriginalUniformAffineFieldsControlTheirActualRelativeGaugeAndOrderedLimit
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
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (bracket)
private abbrev relativeOperatorSpace : NormedAddCommGroup (Matrix2 →L[ℝ] Matrix2) :=
  ContinuousLinearMap.toNormedAddCommGroup
attribute [local instance] relativeOperatorSpace
open OriginalAffinePhysicalChartsHaveOneActualCoherentRelativeGauge
open OriginalUniformAffineFieldsControlTheirActualRelativeGaugeAndOrderedLimit
set_option maxHeartbeats 32000000

namespace KnotHolonomy.ProofExecution20261113.OriginalAffineGaugeSequencesAdmitTheirActualContinuousMatrixTransportEverywhere

open private mem_closed_on_open_of_ae isClosed_SU2 from
  KnotHolonomy.ProofExecution20261113.OriginalRelativeCoulombOverlapKeepsItsActualLimit

-- Fix a single input before passing from a.e. membership to membership on O.
-- No intersection indexed by SU2 is needed.
private theorem continuous_transport_preserves_unitaries
    {O : Set E4} (hO : IsOpen O)
    {T : E4 → Matrix2 →L[ℝ] Matrix2} (hT : ContinuousOn T O)
    {Ψ₀ : E4 → SU2 → SU2}
    (hact : ∀ᵐ x ∂(volume : Measure E4).restrict O,
      ∀ w : SU2, T x (w : Matrix2) = (Ψ₀ x w : Matrix2)) :
    ∀ x ∈ O, ∀ w : SU2,
      T x (w : Matrix2) ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := by
  intro x hx w
  have hc : ContinuousOn (fun y => T y (w : Matrix2)) O :=
    hT.clm_apply continuousOn_const
  have hmem : ∀ᵐ y ∂(volume : Measure E4).restrict O,
      T y (w : Matrix2) ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := by
    filter_upwards [hact] with y hy
    rw [hy w]
    exact (Ψ₀ y w).property
  exact mem_closed_on_open_of_ae hO hc isClosed_SU2 hmem x hx

private theorem continuous_transport_preserves_ordered_products
    {O : Set E4} (hO : IsOpen O)
    {T : E4 → Matrix2 →L[ℝ] Matrix2} (hT : ContinuousOn T O)
    (hmul : ∀ᵐ x ∂(volume : Measure E4).restrict O,
      ∀ M N : Matrix2, T x (M * N) = T x M * T x N) :
    ∀ x ∈ O, ∀ M N : Matrix2, T x (M * N) = T x M * T x N := by
  intro x hx M N
  have hc (P : Matrix2) : ContinuousOn (fun y => T y P) O :=
    hT.clm_apply continuousOn_const
  have hl : ContinuousOn (fun y => T y (M * N)) O :=
    hc (M * N)
  have hr : ContinuousOn (fun y => T y M * T y N) O :=
    (hc M).mul (hc N)
  have heq : (fun y => T y (M * N)) =ᵐ[(volume : Measure E4).restrict O]
      (fun y => T y M * T y N) := by
    filter_upwards [hmul] with y hy
    exact hy M N
  exact Measure.eqOn_open_of_ae_eq heq hO hl hr hx

-- Use the same exceptional set for every input, including inputs depending
-- on the base point. The old action supplies values away from the overlap.
private theorem lift_transport_to_the_group
    {O : Set E4} (hO : IsOpen O)
    {T : E4 → Matrix2 →L[ℝ] Matrix2} (hT : ContinuousOn T O)
    (Ψ₀ : E4 → SU2 → SU2)
    (hact : ∀ᵐ x ∂(volume : Measure E4).restrict O,
      ∀ w : SU2, T x (w : Matrix2) = (Ψ₀ x w : Matrix2)) :
    ∃ Ψ : E4 → SU2 → SU2,
      (∀ x ∈ O, ∀ w : SU2, T x (w : Matrix2) = (Ψ x w : Matrix2)) ∧
      (∀ᵐ x ∂(volume : Measure E4).restrict O, ∀ w, Ψ₀ x w = Ψ x w) := by
  classical
  have hmem := continuous_transport_preserves_unitaries hO hT hact
  let Ψ : E4 → SU2 → SU2 := fun x w =>
    if hx : x ∈ O then
      ⟨T x (w : Matrix2), hmem x hx w⟩
    else
      Ψ₀ x w
  have hval : ∀ x ∈ O, ∀ w : SU2, T x (w : Matrix2) = (Ψ x w : Matrix2) := by
    intro x hx w
    dsimp only [Ψ]
    rw [dite_eq_left hx]
  -- The equality of subtypes follows from equality of the matrix entries.
  refine ⟨Ψ, hval, ?_⟩
  filter_upwards [hact, ae_restrict_mem hO.measurableSet] with x he hx
  intro w
  exact Subtype.ext ((he w).symm.trans (hval x hx w))

private theorem transport_weak_row_across_ae_eq
    {O : Set E4} {i : Fin 4}
    {f g D E : E4 → Matrix2}
    (hf : f =ᵐ[(volume : Measure E4).restrict O] g)
    (hD : D =ᵐ[(volume : Measure E4).restrict O] E)
    (h : overlapWeakDerivative O f D i) :
    overlapWeakDerivative O g E i := by
  intro φ hs hc ho
  obtain ⟨h₁, h₂, htest⟩ := h φ hs hc ho
  let ν := (volume : Measure E4).restrict O
  have hleft : (fun x => φ x • D x) =ᵐ[ν] (fun x => φ x • E x) := by
    filter_upwards [hD] with x hx
    exact congrArg (fun M : Matrix2 => φ x • M) hx
  have hright : (fun x => direction φ i x • f x) =ᵐ[ν]
      (fun x => direction φ i x • g x) := by
    filter_upwards [hf] with x hx
    exact congrArg (fun M : Matrix2 => direction φ i x • M) hx
  have hleftNorm : (fun x => ‖φ x • D x‖) =ᵐ[ν]
      (fun x => ‖φ x • E x‖) := by
    filter_upwards [hleft] with x hx
    exact congrArg (fun M : Matrix2 => ‖M‖) hx
  have hrightNorm : (fun x => ‖direction φ i x • f x‖) =ᵐ[ν]
      (fun x => ‖direction φ i x • g x‖) := by
    filter_upwards [hright] with x hx
    exact congrArg (fun M : Matrix2 => ‖M‖) hx
  refine ⟨h₁.congr hleftNorm, h₂.congr hrightNorm, ?_⟩
  calc
    (∫ x, φ x • E x ∂ν) = (∫ x, φ x • D x ∂ν) :=
        integral_congr_ae hleft.symm
    _ = -(∫ x, direction φ i x • f x ∂ν) := htest
    _ = -(∫ x, direction φ i x • g x ∂ν) :=
        congrArg Neg.neg (integral_congr_ae hright)

private theorem replace_action_in_relative_equation
    {O : Set E4}
    {Ψ₀ Ψ : E4 → SU2 → SU2}
    (he : ∀ᵐ x ∂(volume : Measure E4).restrict O, ∀ w, Ψ₀ x w = Ψ x w)
    (U W : E4 → SU2) (a c : Fin 4 → E4 → V) :
    let ν := (volume : Measure E4).restrict O
    let f := overlapGaugeValue U (fun x => Ψ₀ x (W x))
    let g := overlapGaugeValue U (fun x => Ψ x (W x))
    let D := overlapRelativeRow f a c
    let E := overlapRelativeRow g a c
    MemLp f ⊤ ν →
    (∀ i, MemLp (D i) ⊤ ν ∧ overlapWeakDerivative O f (D i) i) →
    MemLp g ⊤ ν ∧
      ∀ i, MemLp (E i) ⊤ ν ∧ overlapWeakDerivative O g (E i) i := by
  intro ν f g D E hf hD
  have hfg : f =ᵐ[ν] g := by
    filter_upwards [he] with x hx
    exact congrArg (fun w : SU2 => ((U x * w⁻¹ : SU2) : Matrix2)) (hx (W x))
  have hg : MemLp g ⊤ ν :=
    (memLp_congr_ae hfg).mp hf
  refine ⟨hg, ?_⟩
  intro i
  have hDE : D i =ᵐ[ν] E i := by
    filter_upwards [hfg] with x hx
    exact congrArg
      (fun M : Matrix2 => M * matrixRead (c i x) - matrixRead (a i x) * M) hx
  obtain ⟨hmem, hw⟩ := hD i
  have hE : MemLp (E i) ⊤ ν :=
    (memLp_congr_ae hDE).mp hmem
  exact ⟨hE, transport_weak_row_across_ae_eq hfg hDE hw⟩

theorem one_actual_smooth_matrix_transport_and_pointwise_unitary_action_give_all_the_weak_relative_rows :
  ∀ (F : OpenPartialHomeomorph E4 E4) (O : Set E4)
    (τ : E4 → V ≃ₗᵢ[ℝ] V) (r : Fin 4 → E4 → V)
    (U Z : ℕ → E4 → SU2) (G G' : ℕ → GaugeSecondJet)
    (A B a b : ℕ → Fin 4 → E4 → V),
    let J := closure O
    let D := F '' J
    let ν := (volume : Measure E4).restrict O
    let L := fun x => (τ x).toContinuousLinearEquiv.toContinuousLinearMap
    let e := S4StereographicMetric.basis
    let P := fun (i j : Fin 4) (x : E4) => (fderiv ℝ (fun z => F z) x (e i)).ofLp j
    let Y := fun (t : Fin 4 → E4 → V) (i : Fin 4) (x : E4) =>
      τ x (∑ j : Fin 4, P i j x • t j (F x)) + r i x
    let gauge := fun (g : GaugeSecondJet) (z : E4 → SU2) (f u : Fin 4 → E4 → V) =>
      weakMatrixSecond g ∧ ((fun x => g.1 x) =ᵐ[μ] fun x => (z x : Matrix2)) ∧
        ∀ᵐ x ∂μ, ∀ i, g.2.1 i x =
          (z x : Matrix2) * matrixRead (f i x) - matrixRead (u i x) * (z x : Matrix2)
    ContDiffOn ℝ ∞ F F.source → ContDiffOn ℝ ∞ F.symm F.target →
    IsOpen O → O ⊆ Ball → J ⊆ F.source → D ⊆ Ball →
    ContDiffOn ℝ ∞ L F.source → (∀ i, ContinuousOn (r i) J) →
    (∀ᵐ x ∂ν, ∃ M : Matrix2, star M * M = 1 ∧ M * star M = 1 ∧
      ∀ v : V, matrixRead (τ x v) = M * matrixRead v * star M) →
    (∀ᵐ x ∂ν, ∀ i v, (fderiv ℝ L x (e i)) v = bracket (τ x v) (r i x)) →
    (∀ n, ∀ᵐ x ∂ν, ∀ i, A n i x = Y (B n) i x) →
    (∀ n, gauge (G n) (U n) (A n) (a n)) →
    (∀ n, gauge (G' n) (Z n) (B n) (b n)) →
    ∀ (u : ℕ → Fin 4 → (J →ᵇ V)) (v : ℕ → Fin 4 → (D →ᵇ V))
      (p : Fin 4 → (J →ᵇ V)) (q : Fin 4 → (D →ᵇ V)),
      (∀ n i, ∀ᵐ x ∂(volume : Measure E4).restrict J,
        ∀ hx : x ∈ J, u n i ⟨x,hx⟩ = a n i x) →
      (∀ n i, ∀ᵐ x ∂(volume : Measure E4).restrict D,
        ∀ hx : x ∈ D, v n i ⟨x,hx⟩ = b n i x) →
      (∀ i, Tendsto (fun n => u n i) atTop (𝓝 (p i))) →
      (∀ i, Tendsto (fun n => v n i) atTop (𝓝 (q i))) →
      ∃ (T : E4 → Matrix2 →L[ℝ] Matrix2) (Ψ : E4 → SU2 → SU2),
        let h := fun n => overlapGaugeValue (U n) (fun x => Ψ x (Z n (F x)))
        let R := fun n => overlapRelativeRow (h n) (a n) (Y (b n))
        ContDiffOn ℝ ∞ T F.source ∧
        (∀ x v, T x (matrixRead v) = matrixRead (τ x v)) ∧
        (∀ x ∈ O, (∀ w : SU2, T x (w : Matrix2) = (Ψ x w : Matrix2)) ∧
          ∀ M N : Matrix2, T x (M * N) = T x M * T x N) ∧
        (∀ n x, h n x ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) ∧
        ∀ n, MemLp (h n) ⊤ ν ∧
          ∀ i, MemLp (R n i) ⊤ ν ∧ overlapWeakDerivative O (h n) (R n i) i := by
  intro F O τ r U Z G G' A B a b
    J D ν L e P Y gauge
    hF hFinv hO hBall hJ hD hL hr hinner hdiff hAB hG hG'
    u v p q hu hv hup hvq

  -- Both bounds use the same two continuous representatives on the closures.
  have hLJ : ContinuousOn L J :=
    hL.continuousOn.mono hJ
  have hbounded : ∀ n i, MemLp (a n i) ⊤ ν ∧ MemLp (Y (b n) i) ⊤ ν :=
    (the_same_uniform_affine_field_limits_identify_every_ordered_relative_gauge_limit_on_a_smaller_window
      F O τ r b hF hFinv hO hBall hJ hLJ hr
      v q hv hvq a u p hu hup).1

  -- The transport depends only on the coordinate change and affine law.
  -- Obtain it once, before specializing either of the two sequences of jets.
  obtain ⟨T, Ψ₀, hT, hread, hcoherent, hweak⟩ :=
    one_actual_transport_cancels_on_triples_and_gives_every_ordered_relative_equation_in_the_changed_coordinates
      F O τ r hF hFinv hO hBall hJ hD hL hinner hdiff
  have hTO : ContinuousOn T O :=
    hT.continuousOn.mono (show O ⊆ F.source from subset_closure.trans hJ)
  have hact : ∀ᵐ x ∂ν, ∀ w : SU2, T x (w : Matrix2) = (Ψ₀ x w : Matrix2) := by
    filter_upwards [hcoherent] with x hx
    exact hx.1
  have hmul : ∀ᵐ x ∂ν, ∀ M N : Matrix2, T x (M * N) = T x M * T x N := by
    filter_upwards [hcoherent] with x hx
    exact hx.2.1
  obtain ⟨Ψ, hΨ, he⟩ := lift_transport_to_the_group hO hTO Ψ₀ hact
  have hall := continuous_transport_preserves_ordered_products hO hTO hmul
  have hpoint : ∀ x ∈ O,
      (∀ w : SU2, T x (w : Matrix2) = (Ψ x w : Matrix2)) ∧
      ∀ M N : Matrix2, T x (M * N) = T x M * T x N := by
    intro x hx
    exact ⟨hΨ x hx, hall x hx⟩

  let W := fun n x => Z n (F x)
  let h₀ := fun n => overlapGaugeValue (U n) (fun x => Ψ₀ x (W n x))
  let R₀ := fun n => overlapRelativeRow (h₀ n) (a n) (Y (b n))
  have hrows₀ (n : ℕ) :
      MemLp (h₀ n) ⊤ ν ∧
      ∀ i, MemLp (R₀ n i) ⊤ ν ∧ overlapWeakDerivative O (h₀ n) (R₀ n i) i := by
    have hsecond : weakMatrixSecond (G n) := (hG n).1
    have hvalue : (fun x => (G n).1 x) =ᵐ[μ] fun x => (U n x : Matrix2) :=
      (hG n).2.1
    have hfirst : ∀ᵐ x ∂μ, ∀ i, (G n).2.1 i x =
        (U n x : Matrix2) * matrixRead (A n i x) -
        matrixRead (a n i x) * (U n x : Matrix2) :=
      (hG n).2.2
    have hsecond' : weakMatrixSecond (G' n) := (hG' n).1
    have hvalue' : (fun x => (G' n).1 x) =ᵐ[μ] fun x => (Z n x : Matrix2) :=
      (hG' n).2.1
    have hfirst' : ∀ᵐ x ∂μ, ∀ i, (G' n).2.1 i x =
        (Z n x : Matrix2) * matrixRead (B n i x) -
        matrixRead (b n i x) * (Z n x : Matrix2) :=
      (hG' n).2.2
    have hrow := hweak
      (G n) (G' n) (U n) (Z n) (A n) (B n) (a n) (b n)
      (hAB n)
      hsecond hvalue hfirst
      hsecond' hvalue' hfirst'
      (hbounded n)
    exact hrow.2

  let h := fun n => overlapGaugeValue (U n) (fun x => Ψ x (W n x))
  let R := fun n => overlapRelativeRow (h n) (a n) (Y (b n))
  have hgroup (n : ℕ) (x : E4) :
      h n x ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ :=
    (U n x * (Ψ x (W n x))⁻¹ : SU2).property
  have hrows (n : ℕ) :
      MemLp (h n) ⊤ ν ∧
      ∀ i, MemLp (R n i) ⊤ ν ∧ overlapWeakDerivative O (h n) (R n i) i := by
    obtain ⟨hmem, hderiv⟩ := hrows₀ n
    exact replace_action_in_relative_equation he
      (U n) (W n) (a n) (Y (b n)) hmem hderiv
  exact ⟨T, Ψ, hT, hread, hpoint, hgroup, hrows⟩

end KnotHolonomy.ProofExecution20261113.OriginalAffineGaugeSequencesAdmitTheirActualContinuousMatrixTransportEverywhere
