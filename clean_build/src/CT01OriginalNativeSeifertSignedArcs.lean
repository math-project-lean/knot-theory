import CT01NativeAffineCutGerm
import CT01NativeTwoBoxFiber
import CT01NativeBandClockGap
noncomputable section
set_option autoImplicit false
open Set Function Manifold
open KnotHolonomy.Geometry.SeifertPositiveSurfaceSpine
open KnotHolonomy.Topology.FiniteMultigraphRealization
open KnotHolonomy.Family.DoubleTwistSeifertPositiveBandSurface
open KnotHolonomy.Family.DoubleTwistLayout
open CT01NativeActualBoxPhase CT01NativeActualPhaseAffine
open CT01NativeBandClockGap CT01NativeTwoBoxFiber
open CT01NativeCirclePhaseSectors CT01NativeAffineCutGerm CT01ActualBouquetSignedCutLift

namespace CT01OriginalNativeSeifertSignedArcs

def actualBoundaryGraph (m : ℕ) (hm : 0 < m) : C(Circle,Graph) :=
  (surfaceRho m hm).comp
    ⟨positiveBoundaryCircle m hm,positiveBoundaryCircle_continuous m hm⟩

private def K (m : ℕ) (hm : 0 < m) (p i : Fin 2) : ℝ :=
  rawSlope m hm p i (nativeSideWidth i)
private def A (m : ℕ) (hm : 0 < m) (p i : Fin 2) : ℝ :=
  rawBandPhase m hm p i (nativeSideWidth i) 0

theorem raw_physical_phase_on_each_actual_side (m : ℕ) (hm : 0 < m) (p i : Fin 2) (v : unitInterval) :
    phase (period m) (A m hm p i + K m hm p i * v.val) = nativePhaseCircle m hm p i v :=
  congrArg (phase (period m))
    (actual_raw_phase_affine m hm p i (nativeSideWidth i) v).symm

private theorem sided_slopes (m : ℕ) (hm : 0 < m) (p : Fin 2) :
    (0 < K m hm p 0 ∧ K m hm p 1 < 0) ∨ (0 < K m hm p 1 ∧ K m hm p 0 < 0) := by
  have h := endpoint_gap_same_sign m hm
  change (0 < gap m hm (nativeSideWidth 1) ∧ 0 < gap m hm (nativeSideWidth 0)) ∨
    (gap m hm (nativeSideWidth 1) < 0 ∧ gap m hm (nativeSideWidth 0) < 0) at h
  fin_cases p
  · change (0 < 1 * gap m hm (nativeSideWidth 0) ∧ (-1) * gap m hm (nativeSideWidth 1) < 0) ∨
      (0 < (-1) * gap m hm (nativeSideWidth 1) ∧ 1 * gap m hm (nativeSideWidth 0) < 0)
    rcases h with ⟨hl,hr⟩ | ⟨hl,hr⟩
    · exact Or.inl ⟨by linarith,by linarith⟩
    · exact Or.inr ⟨by linarith,by linarith⟩
  · change (0 < (-1) * gap m hm (nativeSideWidth 0) ∧ 1 * gap m hm (nativeSideWidth 1) < 0) ∨
      (0 < 1 * gap m hm (nativeSideWidth 1) ∧ (-1) * gap m hm (nativeSideWidth 0) < 0)
    rcases h with ⟨hl,hr⟩ | ⟨hl,hr⟩
    · exact Or.inr ⟨by linarith,by linarith⟩
    · exact Or.inl ⟨by linarith,by linarith⟩

private theorem pos_affine_lt {A k : ℝ} (hk : 0 < k) (x y : ℝ) :
    A+k*x < A+k*y ↔ x<y := by
  constructor
  · intro hh
    by_contra! hn
    linarith [mul_le_mul_of_nonneg_left hn hk.le]
  · intro hh
    linarith [mul_lt_mul_of_pos_left hh hk]

private theorem neg_affine_lt {A k : ℝ} (hk : k < 0) (x y : ℝ) :
    A+k*x < A+k*y ↔ y<x := by
  constructor
  · intro hh
    by_contra! hn
    linarith [mul_le_mul_of_nonpos_left hn hk.le]
  · intro hh
    linarith [mul_lt_mul_of_neg_left hh hk]

private theorem native_phase_distinct (m : ℕ) (hm : 0 < m) (p : Fin 2) (u : unitInterval) :
    nativePhaseCircle m hm p 0 u ≠ nativePhaseCircle m hm p 1 u := by
  intro h
  have hp := (nativePhase_point m hm p 0 u).symm.trans
     ((congrArg (positiveBoundaryCircleMap m hm) h).trans (nativePhase_point m hm p 1 u))
  have hw := congrArg (fun q : Rect => q.2.val) (bandSquare_injective m hm p hp)
  change (1:ℝ)=(-1) at hw
  norm_num at hw

/-- Actual raw phase alignments supply both opposite germs. Apart from the
actual two-band bowl, only the native graph and period-circle sectors enter. -/
private theorem make_native_signed_arcs (m : ℕ) (hm : 0 < m) (p : Fin 2)
    (u : unitInterval) (hu : 0 < u.val ∧ u.val < 1)
    (i j : Fin 2) (perm : (i=0 ∧ j=1) ∨ (i=1 ∧ j=0))
    (hi : 0 < K m hm p i) (hj : K m hm p j < 0) :
    Nonempty (SignedArcs (actualBoundaryGraph m hm) p u) := by
  let P := period m
  let f := actualBoundaryGraph m hm
  let a := A m hm p i + K m hm p i * u.val
  let b₀ := A m hm p j + K m hm p j * u.val
  have hP : 0 < P := period_pos m
  have eqA : phase P a = nativePhaseCircle m hm p i u :=
    raw_physical_phase_on_each_actual_side m hm p i u
  have eq0 : phase P b₀ = nativePhaseCircle m hm p j u :=
    raw_physical_phase_on_each_actual_side m hm p j u
  have hx : phase P b₀ ≠ phase P a := by
    intro e
    have ep := eq0.symm.trans (e.trans eqA)
    rcases perm with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact native_phase_distinct m hm p u ep.symm
    · exact native_phase_distinct m hm p u ep
  obtain ⟨b,hab,hba,hb⟩ := second_representative P hP a (phase P b₀) hx
  obtain ⟨n,hn⟩ := (phase_eq_period_shift P hP b b₀).1 hb
  let B := A m hm p j + (n:ℝ)*P
  have hb' : b = B + K m hm p j * u.val := by
    change b = A m hm p j + (n:ℝ)*P + K m hm p j * u.val
    change b = A m hm p j + K m hm p j * u.val + (n:ℝ)*P at hn
    linarith
  have read (l : Fin 2) (v : unitInterval) :
      f (phase P (A m hm p l + K m hm p l * v.val)) = edgeMap source target p v := by
    exact (congrArg f (raw_physical_phase_on_each_actual_side m hm p l v)).trans
      (actual_ribbon_phase_retract m hm p l (nativeSideWidth l) v (nativeSideWidth_val l))
  have read' (v : unitInterval) :
      f (phase P (B + K m hm p j * v.val)) = edgeMap source target p v := by
    have h : phase P (B+K m hm p j*v.val) = phase P (A m hm p j+K m hm p j*v.val) := by
      apply (phase_eq_period_shift P hP _ _).2
      refine ⟨n,?_⟩
      change A m hm p j + (n:ℝ)*P + K m hm p j*v.val =
        A m hm p j + K m hm p j*v.val + (n:ℝ)*P
      ring
    rw [h]
    exact read j v
  refine ⟨signedArcsOfTwoPhases P a b hP hab hba f p u ?_ ?_ ?_⟩
  · intro z
    refine (finalized_boundary_exact_phase_fiber m hm p u hu.1 hu.2 z).trans ?_
    have eqB := hb.trans eq0
    rw [eqA,eqB]
    rcases perm with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · rfl
    · exact or_comm
  · obtain ⟨W,s,hW,ha,cs,he,ht⟩ := actual_affine_cut_germ P hP f p (A m hm p i)
      (K m hm p i) (b-P) b hi.ne' u hu (by change b-P<a; linarith) hab (read i)
    refine ⟨W,s,hW,ha,cs,he,?_⟩
    intro z hz
    obtain ⟨t,hz',hL,hU,hT⟩ := ht z hz
    refine ⟨t,hz',hL,hU,?_,?_⟩
    · rw [hT]
      exact pos_affine_lt hi u.val (s z).val
    · rw [hT]
      exact pos_affine_lt hi (s z).val u.val
  · have hL : a < B+K m hm p j*u.val := hb' ▸ hab
    have hU : B+K m hm p j*u.val < a+P := hb' ▸ hba
    obtain ⟨W,s,hW,ha,cs,he,ht⟩ := actual_affine_cut_germ P hP f p B
      (K m hm p j) a (a+P) hj.ne u hu hL hU read'
    refine ⟨W,s,hW,hb'.symm ▸ ha,cs,he,?_⟩
    intro z hz
    obtain ⟨t,hz',hL',hU',hT⟩ := ht z hz
    refine ⟨t,hz',hL',hU',?_,?_⟩
    · rw [hT,hb']
      exact neg_affine_lt hj (s z).val u.val
    · rw [hT,hb']
      exact neg_affine_lt hj u.val (s z).val

theorem original_actual_native_boundary_signed_arcs (m : ℕ) (hm : 0 < m) (p : Fin 2)
    (u : unitInterval) (hu : 0 < u.val ∧ u.val < 1) :
    Nonempty (SignedArcs (actualBoundaryGraph m hm) p u) := by
  rcases sided_slopes m hm p with ⟨h0,h1⟩ | ⟨h1,h0⟩
  · exact make_native_signed_arcs m hm p u hu 0 1 (Or.inl ⟨rfl,rfl⟩) h0 h1
  · exact make_native_signed_arcs m hm p u hu 1 0 (Or.inr ⟨rfl,rfl⟩) h1 h0

#print axioms raw_physical_phase_on_each_actual_side
#print axioms original_actual_native_boundary_signed_arcs
end CT01OriginalNativeSeifertSignedArcs
