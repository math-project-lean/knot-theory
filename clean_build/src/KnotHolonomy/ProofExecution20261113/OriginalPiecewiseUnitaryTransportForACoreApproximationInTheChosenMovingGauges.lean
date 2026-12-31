import KnotHolonomy.Dots.Development.HolonomyPerturbation.GaugeTransport
import KnotHolonomy.Dots.Development.HolonomyPerturbation.FirstVariation
import Mathlib.Analysis.Calculus.MeanValue
import KnotHolonomy.ProofExecution20261113.OriginalBoundaryHolonomyAtomHasItsActualPhysicalMixedL2Hessian

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Set Filter Topology
open scoped Matrix Matrix.Norms.Elementwise ContDiff
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development.BoundaryTransport
open KnotHolonomy.Dots.Development.FlatCorrespondence
open KnotHolonomy.Dots.Development.ManifoldConnections
open KnotHolonomy.Dots.Development.HolonomyPerturbation
attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology
set_option maxRecDepth 30000
set_option maxHeartbeats 53000000
set_option synthInstance.maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open KnotHolonomy.ProofExecution20261113
open private actual_su2_norm_le_one from
  KnotHolonomy.ProofExecution20261113.OriginalBoundaryIntrinsicGeneratorHasItsActualAmbientClassDerivative
set_option maxHeartbeats 155000000
set_option maxRecDepth 43000
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 181000000
set_option maxRecDepth 59000

namespace KnotHolonomy.ProofExecution20261113.OriginalPiecewiseUnitaryTransportForACoreApproximationInTheChosenMovingGauges

/-- In the elementwise norm, each multiplication costs the operator
norm of the bilinear multiplication map. -/
private theorem product_bound
    {k : ℝ} (hk : ‖matrixLeftMultiplication‖ ≤ k)
    {X Y : Matrix2} {x y : ℝ} (hx : ‖X‖ ≤ x) (hy : ‖Y‖ ≤ y) :
    ‖X * Y‖ ≤ k * x * y := by
  have hk0 : 0 ≤ k := (norm_nonneg matrixLeftMultiplication).trans hk
  have hx0 : 0 ≤ x := (norm_nonneg X).trans hx
  have hop : ‖matrixLeftMultiplication X‖ ≤ k * x :=
    (matrixLeftMultiplication.le_opNorm X).trans
      (mul_le_mul hk hx (norm_nonneg _) hk0)
  calc
    ‖X * Y‖ = ‖matrixLeftMultiplication X Y‖ := by
      rw [matrixLeftMultiplication_apply]
    _ ≤ ‖matrixLeftMultiplication X‖ * ‖Y‖ :=
      (matrixLeftMultiplication X).le_opNorm Y
    _ ≤ k * x * y :=
      mul_le_mul hop hy (norm_nonneg _) (mul_nonneg hk0 hx0)

/-- The speed is a contraction, including when the segment collapses.
The two frame factors both have elementwise norm at most one. -/
private theorem corrected_bound
    {k : ℝ} (hk : ‖matrixLeftMultiplication‖ ≤ k)
    (A P R g : Matrix2) (hg : g ∈ SU2)
    {v δ : ℝ} (hv : 0 ≤ v) (hv' : v ≤ 1)
    (hδ : 0 ≤ δ) (hPR : ‖P - R‖ ≤ δ) :
    ‖(A + g * (v • (P - R)) * star g) - A‖ ≤ k * k * δ := by
  let F : SU2 := ⟨g, hg⟩
  have hf : ‖g‖ ≤ 1 := actual_su2_norm_le_one F
  have hs : ‖star g‖ ≤ 1 := actual_su2_norm_le_one (star F)
  have he : ‖v • (P - R)‖ ≤ δ := by
    calc
      ‖v • (P - R)‖ = v * ‖P - R‖ := by
        rw [norm_smul, Real.norm_of_nonneg hv]
      _ ≤ v * δ := mul_le_mul_of_nonneg_left hPR hv
      _ ≤ 1 * δ := mul_le_mul_of_nonneg_right hv' hδ
      _ = δ := one_mul δ
  have hleft : ‖g * (v • (P - R))‖ ≤ k * 1 * δ :=
    product_bound hk hf he
  rw [add_sub_cancel_left]
  calc
    ‖g * (v • (P - R)) * star g‖ ≤ k * (k * 1 * δ) * 1 :=
      product_bound hk hleft hs
    _ = k * k * δ := by ring

/-- At a fixed time, the correction acts on the left of the transported
matrix. Its adjoint factor cancels the moving frame, leaving the
difference between the two generators in the original frame. -/
private theorem corrected_velocity
    (g A R P U b : Matrix2) (v : ℝ) (hg : star g * g = 1) :
    ((g * (v • R) - A * g) * U + g * (v • (-(P * U)))) * b +
        (g * U) * 0 =
      -((A + g * (v • (P - R)) * star g) * (g * U * b)) := by
  have cancel : star g * (g * U * b) = U * b := by
    rw [← mul_assoc, ← mul_assoc, hg, one_mul]
  have corr :
      (g * (v • (P - R)) * star g) * (g * U * b) =
        (g * (v • P) - g * (v • R)) * (U * b) := by
    rw [mul_assoc (g * (v • (P - R))) (star g), cancel,
      smul_sub, mul_sub]
  have dU : v • (-(P * U)) = -((v • P) * U) := by
    rw [smul_neg, smul_mul_assoc]
  rw [add_mul A, corr, dU, mul_zero, add_zero]
  simp only [sub_mul, mul_neg, neg_mul, mul_assoc, add_mul]
  abel

/-- Pull the solution back along a single time map. Both derivatives
are taken within the closed interval, so the chain rule applies to a
constant time map and to points mapping to either endpoint. -/
private theorem segment_solution
    (I : Set ℝ) (s : ℝ → ℝ) (v : ℝ)
    (hs : MapsTo s I I) (ds : ∀ r, HasDerivAt s v r)
    (g U R A P : ℝ → Matrix2) (B : SU2)
    (hg : ∀ r, g r ∈ SU2)
    (dg : ∀ r ∈ I, HasDerivWithinAt g
      (g r * (v • R (s r)) - A r * g r) I r)
    (hU : ∀ u ∈ I, U u ∈ SU2 ∧
      HasDerivWithinAt U (-(P u * U u)) I u) :
    let V := fun r => g r * U (s r) * star (B : Matrix2)
    let H := fun r => A r + g r * (v • (P (s r) - R (s r))) * star (g r)
    (∀ r ∈ I, V r ∈ SU2) ∧
      ∀ r ∈ I, HasDerivWithinAt V (-(H r * V r)) I r := by
  intro V H
  constructor
  · intro r hr
    let F : SU2 := ⟨g r, hg r⟩
    let T : SU2 := ⟨U (s r), (hU _ (hs hr)).1⟩
    exact (F * T * star B).property
  · intro r hr
    have du : HasDerivWithinAt U (-(P (s r) * U (s r))) I (s r) :=
      (hU _ (hs hr)).2
    have ds' : HasDerivWithinAt s v I r :=
      (ds r).hasDerivWithinAt
    have pull : HasDerivWithinAt (fun a => U (s a))
        (v • (-(P (s r) * U (s r)))) I r :=
      du.scomp r ds' hs
    have left := matrix_hasDerivWithinAt_mul (dg r hr) pull
    have right := hasDerivWithinAt_const r I (star (B : Matrix2))
    have full := matrix_hasDerivWithinAt_mul left right
    have cancel : star (g r) * g r = 1 := (hg r).1.1
    exact full.congr_deriv
      (corrected_velocity (g r) (A r) (R (s r)) (P (s r))
        (U (s r)) (star (B : Matrix2)) v cancel)

/-- A change of frame at a common physical time preserves the transported
factor and the fixed right frame. This also covers the final transition
to the specified output frame. -/
private theorem change_frame
    (g f : Matrix2) (hg : g ∈ SU2) (hf : f ∈ SU2)
    (U : ℝ → Matrix2) (b : Matrix2) (u w : ℝ) (h : u = w) :
    f * star g ∈ SU2 ∧
      f * U w * b = (f * star g) * (g * U u * b) := by
  let G : SU2 := ⟨g, hg⟩
  let F : SU2 := ⟨f, hf⟩
  constructor
  · exact (F * star G).property
  · have inv : star g * g = 1 := G.property.1.1
    have cancel : (f * star g) * g = f := by
      rw [mul_assoc, inv, mul_one]
    rw [← mul_assoc (f * star g) (g * U u) b,
      ← mul_assoc (f * star g) g (U u), cancel, h]

theorem the_true_rescaled_transport_has_the_actual_jumps_and_one_error_bound_for_every_corrected_coefficient :
  ∀ {E : Type} (N : ℕ), ∃ C : ℝ, 0 < C ∧
    ∀ (K : Set E) (t : ℕ → ℝ),
    let I₀ := Icc (0 : ℝ) 1
    let speed := fun j => t (j+1) - t j
    let s := fun (j : ℕ) (r : ℝ) => t j + r * speed j
    t 0 = 0 → t (N+1) = 1 →
    (∀ j ≤ N, 0 ≤ speed j ∧ speed j ≤ 1 ∧ s j 0 = t j ∧ s j 1 = t (j+1) ∧
      MapsTo (s j) I₀ I₀ ∧ (∀ r, HasDerivAt (s j) (speed j) r)) →
    ∀ (B D : E → SU2) (F : ℕ → E → ℝ → SU2)
      (R : E → ℝ → Matrix2) (A : ℕ → E → ℝ → Matrix2),
    let g := fun j x r => (F j x r : Matrix2)
    let Q := fun x => g 0 x 0 * star (B x : Matrix2)
    let G := fun j x => (if j < N then g (j+1) x 0 else (D x : Matrix2)) * star (g j x 1)
    (∀ j ≤ N, ∀ x ∈ K, ∀ r ∈ I₀, HasDerivWithinAt (g j x)
      (g j x r * (speed j • R x (s j r)) - A j x r * g j x r) I₀ r) →
    ∀ (δ : ℝ), 0 ≤ δ → ∀ (P U : E → ℝ → Matrix2),
    (∀ x ∈ K, U x 0 = 1 ∧ ∀ r ∈ I₀, U x r ∈ SU2 ∧
      HasDerivWithinAt (U x) (-(P x r * U x r)) I₀ r) →
    (∀ x ∈ K, ∀ r ∈ I₀, ‖P x r - R x r‖ ≤ δ) →
    let V := fun j x r => g j x r * U x (s j r) * star (B x : Matrix2)
    let Y := fun x => (D x : Matrix2) * U x 1 * star (B x : Matrix2)
    let H := fun j x r => A j x r +
      g j x r * (speed j • (P x (s j r) - R x (s j r))) * star (g j x r)
    (∀ j ≤ N, ∀ x ∈ K, ∀ r ∈ I₀, ‖H j x r - A j x r‖ ≤ C * δ) ∧
    ∀ x ∈ K, (∀ j ≤ N,
      ((∀ r ∈ I₀, V j x r ∈ SU2) ∧
       ∀ r ∈ I₀, HasDerivWithinAt (V j x) (-(H j x r * V j x r)) I₀ r) ∧
      G j x ∈ SU2) ∧
      V 0 x 0 = Q x ∧ (∀ j < N, V (j+1) x 0 = G j x * V j x 1) ∧
      Y x = G N x * V N x 1 := by
  intro E N
  let k := ‖matrixLeftMultiplication‖ + 1
  have hk : ‖matrixLeftMultiplication‖ ≤ k :=
    le_add_of_nonneg_right zero_le_one
  have hkpos : 0 < k :=
    add_pos_of_nonneg_of_pos (norm_nonneg matrixLeftMultiplication) zero_lt_one
  refine ⟨k * k, mul_pos hkpos hkpos, ?_⟩
  intro K t I₀ speed s hstart hend ht B D F R A g Q G dg δ hδ P U hU hPR V Y H
  have hg : ∀ j x r, g j x r ∈ SU2 := by
    intro j x r
    exact (F j x r).property
  constructor
  · intro j hj x hx r hr
    obtain ⟨hv, hv', _, _, hs, _⟩ := ht j hj
    have htime : s j r ∈ I₀ := hs hr
    have herr : ‖P x (s j r) - R x (s j r)‖ ≤ δ :=
      hPR x hx _ htime
    exact corrected_bound hk (A j x r) (P x (s j r)) (R x (s j r))
      (g j x r) (hg j x r) hv hv' hδ herr
  intro x hx
  obtain ⟨hinit, hsol⟩ := hU x hx
  -- First pin the common physical time of each pair of adjacent ends.
  have adjacent : ∀ j < N, s j 1 = s (j+1) 0 := by
    intro j hj
    have right : s j 1 = t (j+1) :=
      (ht j hj.le).2.2.2.1
    have left : s (j+1) 0 = t (j+1) :=
      (ht (j+1) hj).2.2.1
    exact right.trans left.symm
  have interior : ∀ j < N,
      G j x ∈ SU2 ∧ V (j+1) x 0 = G j x * V j x 1 := by
    intro j hj
    have transition :
        G j x = g (j+1) x 0 * star (g j x 1) := by
      dsimp only [G]
      rw [ite_eq_left hj]
    rw [transition]
    exact change_frame (g j x 1) (g (j+1) x 0)
      (hg j x 1) (hg (j+1) x 0)
      (U x) (star (B x : Matrix2)) (s j 1) (s (j+1) 0)
      (adjacent j hj)
  -- At the last end the new frame is D, while B remains on the right.
  have terminal : G N x ∈ SU2 ∧ Y x = G N x * V N x 1 := by
    have lastTime : s N 1 = 1 :=
      (ht N le_rfl).2.2.2.1.trans hend
    have transition :
        G N x = (D x : Matrix2) * star (g N x 1) := by
      dsimp only [G]
      rw [ite_eq_right (lt_irrefl N)]
    rw [transition]
    exact change_frame (g N x 1) (D x : Matrix2)
      (hg N x 1) (D x).property
      (U x) (star (B x : Matrix2)) (s N 1) 1 lastTime
  refine ⟨?_, ?_, ?_, terminal.2⟩
  · intro j hj
    obtain ⟨_, _, _, _, hs, ds⟩ := ht j hj
    constructor
    · exact segment_solution I₀ (s j) (speed j) hs ds
        (g j x) (U x) (R x) (A j x) (P x) (B x)
        (hg j x) (dg j hj x hx) hsol
    · rcases lt_or_eq_of_le hj with hlt | heq
      · exact (interior j hlt).1
      · rw [heq]
        exact terminal.1
  · have firstTime : s 0 0 = 0 :=
      (ht 0 (Nat.zero_le N)).2.2.1.trans hstart
    dsimp only [V, Q]
    rw [firstTime, hinit, mul_one]
  · intro j hj
    exact (interior j hj).2

end KnotHolonomy.ProofExecution20261113.OriginalPiecewiseUnitaryTransportForACoreApproximationInTheChosenMovingGauges
