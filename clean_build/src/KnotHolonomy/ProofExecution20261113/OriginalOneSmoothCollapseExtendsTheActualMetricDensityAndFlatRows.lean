import KnotHolonomy.ProofExecution20261113.OriginalASDBodyChartParametrix
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Quaternion

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 159000
set_option synthInstance.maxHeartbeats 5000000
set_option synthInstance.maxSize 8100
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 380000000

open KnotHolonomy.ProofExecution20261113
open FourCoordinatePhysicalHodgeCoefficients (physicalHodgeCoefficient)
open Set Filter Metric
open scoped ContDiff InnerProductSpace Classical _root_.Topology Matrix Matrix.Norms.Elementwise
open private smooth_inverse smooth_hodge from
  KnotHolonomy.ProofExecution20261113.OriginalASDBodyChartParametrix

namespace KnotHolonomy.ProofExecution20261113.OriginalOneSmoothCollapseExtendsTheActualMetricDensityAndFlatRows

private abbrev X := EuclideanSpace ℝ (Fin 4)
private abbrev G4 := Matrix (Fin 4) (Fin 4) ℝ
private abbrev Q := Quaternion ℝ

/- Choose a single map before any of the local data are known.  In particular,
   its cutoff only depends on the chart domain and the marked point. -/
private def collapse {x₀ : X} (χ : ContDiffBump x₀) (x : X) : X :=
  x₀ + χ x • (x - x₀)

private theorem collapse_smooth {x₀ : X} (χ : ContDiffBump x₀) :
    ContDiff ℝ ∞ (collapse χ) := by
  have hcenter : ContDiff ℝ ∞ (fun _ : X => x₀) :=
    contDiff_const
  have hshift : ContDiff ℝ ∞ (fun x : X => x - x₀) :=
    contDiff_id.sub hcenter
  have hχ : ContDiff ℝ ∞ (fun x : X => χ x) :=
    χ.contDiff
  exact hcenter.add (hχ.smul hshift)

private theorem collapse_fixes_inner {x₀ : X} (χ : ContDiffBump x₀) :
    EqOn (collapse χ) id (ball x₀ χ.rIn) := by
  intro x hx
  have hχ : χ x = 1 :=
    χ.one_of_mem_closedBall (ball_subset_closedBall hx)
  change x₀ + χ x • (x - x₀) = x
  rw [hχ, one_smul, add_comm x₀ (x - x₀), sub_add_cancel]

/- In the transition annulus the image is on the segment from x₀ to x.
   Its distance to x₀ is controlled before using any information about U. -/
private theorem collapse_distance {x₀ : X} (χ : ContDiffBump x₀) (x : X) :
    dist (collapse χ x) x₀ ≤ dist x x₀ := by
  have hχ : ‖χ x‖ ≤ 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg χ.nonneg]
    exact χ.le_one
  calc
    dist (collapse χ x) x₀ = ‖collapse χ x - x₀‖ :=
      dist_eq_norm _ _
    _ = ‖χ x • (x - x₀)‖ := by
      rw [collapse, add_sub_cancel_left]
    _ = ‖χ x‖ * ‖x - x₀‖ := norm_smul _ _
    _ ≤ 1 * ‖x - x₀‖ :=
      mul_le_mul_of_nonneg_right hχ (norm_nonneg _)
    _ = dist x x₀ := by rw [one_mul, dist_eq_norm]

private theorem collapse_image {x₀ : X} (χ : ContDiffBump x₀) (x : X) :
    collapse χ x ∈ ball x₀ χ.rOut := by
  by_cases hx : dist x x₀ < χ.rOut
  · exact mem_ball.mpr (lt_of_le_of_lt (collapse_distance χ x) hx)
  · have hzero : χ x = 0 :=
      χ.zero_of_le_dist (le_of_not_gt hx)
    have hcenter : collapse χ x = x₀ := by
      rw [collapse, hzero, zero_smul, add_zero]
    rw [hcenter]
    exact mem_ball_self χ.rOut_pos

private theorem choose_collapse (U : Set X) (hU : IsOpen U)
    (x₀ : X) (hx₀ : x₀ ∈ U) :
    ∃ s : ℝ, 0 < s ∧ closedBall x₀ s ⊆ U ∧
    ∃ p : X → X, ContDiff ℝ ∞ p ∧
      (∀ x, p x ∈ U) ∧ EqOn p id (ball x₀ s) := by
  obtain ⟨R, hR, hRU⟩ := Metric.isOpen_iff.mp hU x₀ hx₀
  let r := R / 2
  have hr : 0 < r := half_pos hR
  have hrR : r < R := half_lt_self hR
  let χ : ContDiffBump x₀ := ⟨r / 2, r, half_pos hr, half_lt_self hr⟩
  have hout : closedBall x₀ χ.rOut ⊆ U :=
    (closedBall_subset_ball hrR).trans hRU
  have hinner : closedBall x₀ χ.rIn ⊆ U :=
    (closedBall_subset_closedBall χ.rIn_lt_rOut.le).trans hout
  have himage : ∀ x, collapse χ x ∈ U := by
    intro x
    exact hout (ball_subset_closedBall (collapse_image χ x))
  exact ⟨χ.rIn, χ.rIn_pos, hinner, collapse χ, collapse_smooth χ,
    himage, collapse_fixes_inner χ⟩

/- Only the germ of p is used to identify derivatives.  This works for
   the actual outside values of each input, without smoothness there. -/
private theorem unchanged_jet
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {x₀ : X} {s : ℝ} {p : X → X}
    (hfix : EqOn p id (ball x₀ s))
    (f : X → F) {x : X} (hx : x ∈ ball x₀ s) :
    (f ∘ p) x = f x ∧ fderiv ℝ (f ∘ p) x = fderiv ℝ f x := by
  have hlocal : (f ∘ p) =ᶠ[𝓝 x] f := by
    filter_upwards [isOpen_ball.mem_nhds hx] with y hy
    exact congrArg f (hfix hy)
  exact ⟨hlocal.eq_of_nhds, hlocal.fderiv_eq⟩

/- The density multiplies the j,i entry.  Projecting on U first avoids
   any condition on the inverse of the original matrix outside U. -/
private theorem weighted_entry_on_chart
    {U : Set X} {G : X → G4} {ρ : X → ℝ}
    (hinv : ContDiffOn ℝ ∞ (fun x => (G x)⁻¹) U)
    (hρ : ContDiffOn ℝ ∞ ρ U)
    (i j : Fin 4) :
    ContDiffOn ℝ ∞ (fun x => ρ x * (G x)⁻¹ j i) U := by
  have hrow : ContDiffOn ℝ ∞ (fun x => (G x)⁻¹ j) U :=
    contDiffOn_pi.mp hinv j
  have hentry : ContDiffOn ℝ ∞ (fun x => (G x)⁻¹ j i) U :=
    contDiffOn_pi.mp hrow i
  exact hρ.mul hentry

/- The original connection is only required to be smooth in the chart.
   Its flatness equation, when supplied, is preserved on the inner ball
   by the simultaneous equalities for all four first derivatives. -/
private theorem extend_rows
    {U : Set X} {x₀ : X} {s : ℝ}
    {p : X → X} (hp : ContDiff ℝ ∞ p)
    (himage : ∀ x, p x ∈ U)
    (hfix : EqOn p id (ball x₀ s))
    (B : Fin 4 → X → Q)
    (hB : ∀ i, ContDiffOn ℝ ∞ (B i) U) :
    let B' := fun i => B i ∘ p
    (∀ i, ContDiff ℝ ∞ (B' i)) ∧
    ∀ x ∈ ball x₀ s, ∀ i,
      B' i x = B i x ∧ fderiv ℝ (B' i) x = fderiv ℝ (B i) x := by
  intro B'
  constructor
  · intro i
    exact (hB i).comp_contDiff hp himage
  · intro x hx i
    exact unchanged_jet hfix (B i) hx

theorem one_smooth_collapse_extends_the_actual_metric_density_and_flat_rows :
∀ (U : Set (EuclideanSpace ℝ (Fin 4))), IsOpen U → ∀ x₀ ∈ U,
  ∃ s : ℝ, 0 < s ∧ closedBall x₀ s ⊆ U ∧
  ∃ p : (EuclideanSpace ℝ (Fin 4)) → (EuclideanSpace ℝ (Fin 4)),
    ContDiff ℝ ∞ p ∧ (∀ x, p x ∈ U) ∧ EqOn p id (ball x₀ s) ∧
  ∀ (G : (EuclideanSpace ℝ (Fin 4)) → Matrix (Fin 4) (Fin 4) ℝ)
    (ρ : (EuclideanSpace ℝ (Fin 4)) → ℝ)
    (B : Fin 4 → (EuclideanSpace ℝ (Fin 4)) → Quaternion ℝ),
  ContDiffOn ℝ ∞ G U → (∀ x ∈ U, (G x).PosDef) →
  ContDiffOn ℝ ∞ ρ U → (∀ i, ContDiffOn ℝ ∞ (B i) U) →
  let G' := G ∘ p
  let ρ' := ρ ∘ p
  let B' := fun i => B i ∘ p
  (∀ x, (G' x).PosDef) ∧
  ContDiff ℝ ∞ G' ∧
  ContDiff ℝ ∞ ρ' ∧
  (∀ q k : Fin 6, ContDiff ℝ ∞
    (fun x => physicalHodgeCoefficient (G' x) k q)) ∧
  (∀ i j, ContDiff ℝ ∞ (fun x => ρ' x * (G' x)⁻¹ j i)) ∧
  (∀ i, ContDiff ℝ ∞ (B' i)) ∧
  ∀ x ∈ ball x₀ s,
    G' x = G x ∧ ρ' x = ρ x ∧
    (∀ i, B' i x = B i x ∧ fderiv ℝ (B' i) x = fderiv ℝ (B i) x) ∧
    fderiv ℝ G' x = fderiv ℝ G x ∧ fderiv ℝ ρ' x = fderiv ℝ ρ x := by
  intro U hU x₀ hx₀
  obtain ⟨s, hs, hsub, p, hp, himage, hfix⟩ :=
    choose_collapse U hU x₀ hx₀
  refine ⟨s, hs, hsub, p, hp, himage, hfix, ?_⟩
  intro G ρ B hG hpos hρ hB G' ρ' B'

  have hpos' : ∀ x, (G' x).PosDef := by
    intro x
    exact hpos (p x) (himage x)
  have hG' : ContDiff ℝ ∞ G' :=
    hG.comp_contDiff hp himage
  have hρ' : ContDiff ℝ ∞ ρ' :=
    hρ.comp_contDiff hp himage

  have hH : ∀ q k : Fin 6, ContDiff ℝ ∞
      (fun x => physicalHodgeCoefficient (G' x) k q) := by
    intro q k
    have hlocal : ContDiffOn ℝ ∞
        (fun x => physicalHodgeCoefficient (G x) k q) U :=
      smooth_hodge hG hpos k q
    exact hlocal.comp_contDiff hp himage

  have hinv : ContDiffOn ℝ ∞ (fun x => (G x)⁻¹) U :=
    smooth_inverse hG hpos
  have hg : ∀ i j, ContDiff ℝ ∞ (fun x => ρ' x * (G' x)⁻¹ j i) := by
    intro i j
    have hlocal := weighted_entry_on_chart (G := G) hinv hρ i j
    exact hlocal.comp_contDiff hp himage

  obtain ⟨hB', hBjet⟩ := extend_rows hp himage hfix B hB
  refine ⟨hpos', hG', hρ', hH, hg, hB', ?_⟩
  intro x hx
  obtain ⟨hGval, hGder⟩ := unchanged_jet hfix G hx
  obtain ⟨hρval, hρder⟩ := unchanged_jet hfix ρ hx
  exact ⟨hGval, hρval, hBjet x hx, hGder, hρder⟩

private theorem checkedExpected :
  ∀ (U : Set (EuclideanSpace ℝ (Fin 4))), IsOpen U → ∀ x₀ ∈ U,
  ∃ s : ℝ, 0 < s ∧ closedBall x₀ s ⊆ U ∧
  ∃ p : (EuclideanSpace ℝ (Fin 4)) → (EuclideanSpace ℝ (Fin 4)),
    ContDiff ℝ ∞ p ∧ (∀ x, p x ∈ U) ∧ EqOn p id (ball x₀ s) ∧
  ∀ (G : (EuclideanSpace ℝ (Fin 4)) → Matrix (Fin 4) (Fin 4) ℝ)
    (ρ : (EuclideanSpace ℝ (Fin 4)) → ℝ)
    (B : Fin 4 → (EuclideanSpace ℝ (Fin 4)) → Quaternion ℝ),
  ContDiffOn ℝ ∞ G U → (∀ x ∈ U, (G x).PosDef) →
  ContDiffOn ℝ ∞ ρ U → (∀ i, ContDiffOn ℝ ∞ (B i) U) →
  let G' := G ∘ p
  let ρ' := ρ ∘ p
  let B' := fun i => B i ∘ p
  (∀ x, (G' x).PosDef) ∧
  ContDiff ℝ ∞ G' ∧
  ContDiff ℝ ∞ ρ' ∧
  (∀ q k : Fin 6, ContDiff ℝ ∞
    (fun x => physicalHodgeCoefficient (G' x) k q)) ∧
  (∀ i j, ContDiff ℝ ∞ (fun x => ρ' x * (G' x)⁻¹ j i)) ∧
  (∀ i, ContDiff ℝ ∞ (B' i)) ∧
  ∀ x ∈ ball x₀ s,
    G' x = G x ∧ ρ' x = ρ x ∧
    (∀ i, B' i x = B i x ∧ fderiv ℝ (B' i) x = fderiv ℝ (B i) x) ∧
    fderiv ℝ G' x = fderiv ℝ G x ∧ fderiv ℝ ρ' x = fderiv ℝ ρ x := one_smooth_collapse_extends_the_actual_metric_density_and_flat_rows

end KnotHolonomy.ProofExecution20261113.OriginalOneSmoothCollapseExtendsTheActualMetricDensityAndFlatRows
