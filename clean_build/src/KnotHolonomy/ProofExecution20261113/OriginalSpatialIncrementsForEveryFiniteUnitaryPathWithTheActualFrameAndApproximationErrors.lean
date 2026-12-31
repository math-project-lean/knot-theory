import KnotHolonomy.ProofExecution20261113.OriginalFiniteChangesOfUnitaryFramesPreserveRectangularMixedIncrementsOfTheActualPath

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
open OriginalFiniteChangesOfUnitaryFramesPreserveRectangularMixedIncrementsOfTheActualPath
set_option maxHeartbeats 165000000
set_option maxRecDepth 47000
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 148000000
set_option maxRecDepth 44000

namespace KnotHolonomy.ProofExecution20261113.OriginalSpatialIncrementsForEveryFiniteUnitaryPathWithTheActualFrameAndApproximationErrors

private def corners (L r s d : ℝ) (a b c e : Matrix2) : Prop :=
  ‖b - a‖ ≤ L * r ∧ ‖e - c‖ ≤ L * r ∧
  ‖c - a‖ ≤ L * s ∧ ‖e - b‖ ≤ L * s ∧
  ‖(e - c) - (b - a)‖ ≤ L * d

-- The spatial data enter only through a predicate on fields. The constant is
-- chosen before that predicate, the set, and the four evaluation points.
private theorem transport_of_four_evaluations
    (E : Type) (N : ℕ) (L : ℝ) (hL : 0 ≤ L) :
    ∃ M : ℝ, 0 < M ∧
    ∀ (K : Set E) (good : (E → Matrix2) → Prop),
      let I₀ := Icc (0 : ℝ) 1
      let solve := fun (U A : ℝ → Matrix2) =>
        (∀ t ∈ I₀, U t ∈ SU2) ∧
        ∀ t ∈ I₀, HasDerivWithinAt U (-(A t * U t)) I₀ t
      ∀ (Y Q : E → Matrix2) (G : ℕ → E → Matrix2)
        (U A : ℕ → E → ℝ → Matrix2),
      good Q → (∀ j ≤ N, good (G j)) →
      (∀ j ≤ N, ∀ t ∈ I₀, good (fun x => A j x t)) →
      (∀ x ∈ K, (∀ j ≤ N, solve (U j x) (A j x) ∧ G j x ∈ SU2) ∧
        U 0 x 0 = Q x ∧ (∀ j < N, U (j+1) x 0 = G j x * U j x 1) ∧
        Y x = G N x * U N x 1) →
      (∀ x ∈ K, Y x ∈ SU2) ∧
      ∀ a ∈ K, ∀ b ∈ K, ∀ c ∈ K, ∀ e ∈ K,
        ∀ r s d : ℝ, 0 ≤ r → 0 ≤ s → r * s ≤ d →
        (∀ f, good f → corners L r s d (f a) (f b) (f c) (f e)) →
        corners M r s d (Y a) (Y b) (Y c) (Y e) := by
  obtain ⟨M, hM, finitePath⟩ :=
    one_constant_controls_every_segment_and_the_actual_final_frame_of_a_finite_unitary_transport
      N L hL
  refine ⟨M, hM, ?_⟩
  intro K good I₀ solve Y Q G U A hQ hG hA hpath
  constructor
  · intro x hx
    have last := (hpath x hx).1 N le_rfl
    have ht : (1 : ℝ) ∈ I₀ := ⟨zero_le_one, le_rfl⟩
    rw [(hpath x hx).2.2.2]
    exact SU2.mul_mem last.2 (last.1.1 1 ht)
  intro a ha b hb c hc e he r s d hr hs hd test
  obtain ⟨pa, qa, ga, ya⟩ := hpath a ha
  obtain ⟨pb, qb, gb, yb⟩ := hpath b hb
  obtain ⟨pc, qc, gc, yc⟩ := hpath c hc
  obtain ⟨pe, qe, ge, ye⟩ := hpath e he
  -- The same frame estimate is used for both internal changes (j < N)
  -- and the last multiplication (j = N).
  have frames : ∀ j ≤ N,
      G j a ∈ SU2 ∧ G j b ∈ SU2 ∧ G j c ∈ SU2 ∧ G j e ∈ SU2 ∧
      corners L r s d (G j a) (G j b) (G j c) (G j e) := by
    intro j hj
    exact ⟨(pa j hj).2, (pb j hj).2, (pc j hj).2, (pe j hj).2,
      test (G j) (hG j hj)⟩
  -- Evaluate the equations at fixed spatial arguments. In particular,
  -- the hypothesis on A is used at a common time on each segment.
  have data : ∀ j ≤ N,
      solve (U j a) (A j a) ∧ solve (U j b) (A j b) ∧
      solve (U j c) (A j c) ∧ solve (U j e) (A j e) ∧
      ∀ t ∈ I₀, corners L r s d (A j a t) (A j b t) (A j c t) (A j e t) := by
    intro j hj
    refine ⟨(pa j hj).1, (pb j hj).1, (pc j hj).1, (pe j hj).1, ?_⟩
    intro t ht
    exact test (fun x => A j x t) (hA j hj t ht)
  -- Only the first initial conditions come from Q. All later ones
  -- are given by the matching equations at times 1 and 0.
  have initial : corners L r s d (U 0 a 0) (U 0 b 0) (U 0 c 0) (U 0 e 0) := by
    rw [qa, qb, qc, qe]
    exact test Q hQ
  have result := finitePath r s d hr hs hd
    (fun j => U j a) (fun j => U j b) (fun j => U j c) (fun j => U j e)
    (fun j => A j a) (fun j => A j b) (fun j => A j c) (fun j => A j e)
    data initial
    (fun j hj => ⟨G j a, G j b, G j c, G j e, frames j hj.le,
      ga j hj, gb j hj, gc j hj, ge j hj⟩)
  rw [ya, yb, yc, ye]
  exact result.2 (G N a) (G N b) (G N c) (G N e) (frames N le_rfl)

-- Repeating the lower edge makes both vertical differences and the
-- difference between horizontal increments exactly zero.
private theorem repeat_edge
    (L r : ℝ) (u v : Matrix2) (h : ‖v - u‖ ≤ L * r) :
    corners L r 0 0 u v u v := by
  refine ⟨h, h, ?_, ?_, ?_⟩
  · simp
  · simp
  · simp

private theorem transfer_edge
    {E : Type} [NormedAddCommGroup E]
    (K : Set E) (good : (E → Matrix2) → Prop) (Y : E → Matrix2)
    (L M : ℝ)
    (transport : ∀ a ∈ K, ∀ b ∈ K, ∀ c ∈ K, ∀ e ∈ K,
      ∀ r s d : ℝ, 0 ≤ r → 0 ≤ s → r * s ≤ d →
      (∀ f, good f → corners L r s d (f a) (f b) (f c) (f e)) →
      corners M r s d (Y a) (Y b) (Y c) (Y e))
    (radius : E → ℝ) (hr : ∀ h, 0 ≤ radius h)
    (edge : ∀ f, good f → ∀ x ∈ K, ∀ h : E, x + h ∈ K →
      ‖f (x + h) - f x‖ ≤ L * radius h) :
    ∀ x ∈ K, ∀ h : E, x + h ∈ K →
      ‖Y (x + h) - Y x‖ ≤ M * radius h := by
  intro x hx h hxh
  have test : ∀ f, good f →
      corners L (radius h) 0 0 (f x) (f (x + h)) (f x) (f (x + h)) := by
    intro f hf
    exact repeat_edge L (radius h) _ _ (edge f hf x hx h hxh)
  have hd : radius h * 0 ≤ 0 := by rw [mul_zero]
  have out := transport x hx (x + h) hxh x hx (x + h) hxh
    (radius h) 0 0 (hr h) le_rfl hd test
  obtain ⟨lower, _, _, _, _⟩ := out
  exact lower

-- At the upper right vertex the horizontal and vertical increments use
-- different presentations of the same point. The mixed bound uses the
-- horizontal presentation from the original input.
private theorem spatial_rectangle
    {E : Type} [NormedAddCommGroup E]
    (K : Set E) (L p ε : ℝ) (hL : 0 ≤ L) (hε : 0 ≤ ε)
    (f : E → Matrix2)
    (holder : ∀ x ∈ K, ∀ k : E, x + k ∈ K →
      ‖f (x + k) - f x‖ ≤ L * (‖k‖ ^ p + ε))
    (linear : ∀ x ∈ K, ∀ h : E, x + h ∈ K →
      ‖f (x + h) - f x‖ ≤ L * (‖h‖ + ε))
    (mixed : ∀ x ∈ K, ∀ h k : E, x + h ∈ K → x + k ∈ K → (x + k) + h ∈ K →
      ‖(f ((x + k) + h) - f (x + k)) - (f (x + h) - f x)‖ ≤
        L * (‖h‖ * ‖k‖ ^ p + ε))
    (x : E) (hx : x ∈ K) (h k : E)
    (hh : x + h ∈ K) (hk : x + k ∈ K) (hkh : (x + k) + h ∈ K) :
    corners L (‖h‖ + ε) (‖k‖ ^ p + ε) ((‖h‖ + ε) * (‖k‖ ^ p + ε) + ε)
      (f x) (f (x + h)) (f (x + k)) (f ((x + k) + h)) := by
  have right : ‖f ((x + k) + h) - f (x + h)‖ ≤ L * (‖k‖ ^ p + ε) := by
    have eq : (x + k) + h = (x + h) + k := add_right_comm x k h
    rw [eq]
    exact holder (x + h) hh k (eq ▸ hkh)
  refine ⟨linear x hx h hh, linear (x + k) hk h hkh,
    holder x hx k hk, right, ?_⟩
  have hp : 0 ≤ ‖k‖ ^ p := Real.rpow_nonneg (norm_nonneg k) p
  have enlarge : ‖h‖ * ‖k‖ ^ p ≤ (‖h‖ + ε) * (‖k‖ ^ p + ε) :=
    mul_le_mul (le_add_of_nonneg_right hε) (le_add_of_nonneg_right hε)
      hp (add_nonneg (norm_nonneg h) hε)
  exact (mixed x hx h k hh hk hkh).trans
    (mul_le_mul_of_nonneg_left (add_le_add enlarge (le_refl ε)) hL)

theorem the_same_spatial_increments_reach_the_actual_final_unitary_frame_with_all_approximation_errors :
  ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E],
    ∀ (N : ℕ) (L : ℝ), 0 ≤ L → ∃ M : ℝ, 0 < M ∧
    ∀ (p : ℝ) (K : Set E) (nextStep : Prop),
      let I₀ := Icc (0 : ℝ) 1
      let solve := fun (U A : ℝ → Matrix2) =>
        (∀ t ∈ I₀, U t ∈ SU2) ∧
        ∀ t ∈ I₀, HasDerivWithinAt U (-(A t * U t)) I₀ t
      let input := fun (ε : ℝ) (f : E → Matrix2) =>
        (∀ x ∈ K, ∀ h : E, x + h ∈ K →
          ‖f (x + h) - f x‖ ≤ L * (‖h‖ ^ p + ε)) ∧
        (nextStep →
          (∀ x ∈ K, ∀ h : E, x + h ∈ K →
            ‖f (x + h) - f x‖ ≤ L * (‖h‖ + ε)) ∧
          ∀ x ∈ K, ∀ h k : E, x + h ∈ K → x + k ∈ K → (x + k) + h ∈ K →
            ‖(f ((x + k) + h) - f (x + k)) - (f (x + h) - f x)‖ ≤
              L * (‖h‖ * ‖k‖ ^ p + ε))
      let packet := fun (ε : ℝ) (Y : E → Matrix2) =>
        ∃ (Q : E → Matrix2) (G : ℕ → E → Matrix2) (U A : ℕ → E → ℝ → Matrix2),
        input ε Q ∧ (∀ j ≤ N, input ε (G j)) ∧
        (∀ j ≤ N, ∀ t ∈ I₀, input ε (fun x => A j x t)) ∧
        ∀ x ∈ K, (∀ j ≤ N, solve (U j x) (A j x) ∧ G j x ∈ SU2) ∧
          U 0 x 0 = Q x ∧ (∀ j < N, U (j+1) x 0 = G j x * U j x 1) ∧
          Y x = G N x * U N x 1
      ∀ ε : ℝ, 0 ≤ ε → ∀ Y : E → Matrix2, packet ε Y →
        (∀ x ∈ K, Y x ∈ SU2) ∧
        (∀ x ∈ K, ∀ h : E, x + h ∈ K →
          ‖Y (x + h) - Y x‖ ≤ M * (‖h‖ ^ p + ε)) ∧
        (nextStep →
          (∀ x ∈ K, ∀ h : E, x + h ∈ K →
            ‖Y (x + h) - Y x‖ ≤ M * (‖h‖ + ε)) ∧
          ∀ x ∈ K, ∀ h k : E, x + h ∈ K → x + k ∈ K → (x + k) + h ∈ K →
            ‖(Y ((x + k) + h) - Y (x + k)) - (Y (x + h) - Y x)‖ ≤
              M * ((‖h‖ + ε) * (‖k‖ ^ p + ε) + ε)) := by
  intro E _ _ N L hL
  obtain ⟨M, hM, applyPath⟩ := transport_of_four_evaluations E N L hL
  refine ⟨M, hM, ?_⟩
  intro p K nextStep I₀ solve input packet ε hε Y hpacket
  obtain ⟨Q, G, U, A, hQ, hG, hA, hpath⟩ := hpacket
  obtain ⟨unitary, transport⟩ :=
    applyPath K (input ε) Y Q G U A hQ hG hA hpath
  have powerRadius : ∀ k : E, 0 ≤ ‖k‖ ^ p + ε := by
    intro k
    exact add_nonneg (Real.rpow_nonneg (norm_nonneg k) p) hε
  refine ⟨unitary, ?_, ?_⟩
  · exact transfer_edge K (input ε) Y L M transport
      (fun k => ‖k‖ ^ p + ε) powerRadius (fun _ hf => hf.1)
  intro step
  have linearRadius : ∀ h : E, 0 ≤ ‖h‖ + ε := by
    intro h
    exact add_nonneg (norm_nonneg h) hε
  constructor
  · exact transfer_edge K (input ε) Y L M transport
      (fun h => ‖h‖ + ε) linearRadius (fun _ hf => (hf.2 step).1)
  intro x hx h k hh hk hkh
  let r := ‖h‖ + ε
  let s := ‖k‖ ^ p + ε
  let d := r * s + ε
  have hd : r * s ≤ d := le_add_of_nonneg_right hε
  have test : ∀ f, input ε f →
      corners L r s d (f x) (f (x + h)) (f (x + k)) (f ((x + k) + h)) := by
    intro f hf
    obtain ⟨linear, mixed⟩ := hf.2 step
    exact spatial_rectangle K L p ε hL hε f hf.1 linear mixed x hx h k hh hk hkh
  have out := transport x hx (x + h) hh (x + k) hk ((x + k) + h) hkh
    r s d (linearRadius h) (powerRadius k) hd test
  obtain ⟨_, _, _, _, mixed⟩ := out
  exact mixed

end KnotHolonomy.ProofExecution20261113.OriginalSpatialIncrementsForEveryFiniteUnitaryPathWithTheActualFrameAndApproximationErrors
