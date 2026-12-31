import KnotHolonomy.ProofExecution20261018.Task0302BowlSlitBinding
import KnotHolonomy.Family.DoubleTwistSeifertPositivePortMotion

/-!
# Simultaneous supported straightening of the actual signed fold collars

The pointwise inverse of the original native positive-port diffeotopy starts at
identity, has the original fixed compact support, and straightens all four actual
signed folds at time one. A positive width is chosen inside both physical-one end
radii, the G1 slit width, and the original two-sided fold plateau. The two collars
for original diagonal zero therefore have literal left/right product coordinates.
Their smoothness, rank, Bowl-side membership, and separation are derived from the
actual geometry; none is supplied as a desired-certificate premise.

This bridge does not assert that the ambient motion fixes the whole Bowl, that
its trajectories remain below height zero, or that a global reference annulus
has already been glued or has Gauss class zero.
-/

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology Manifold
open scoped Manifold ContDiff

namespace KnotHolonomy.ProofExecution20261018.Task0302.ActualFoldStraightening

open KnotHolonomy.Geometry KnotHolonomy.Family
open SmoothTwistBox DoubleTwistLayout DoubleTwistCrossingIndex
open DoubleTwistSeifertOuterPlanarCarrier
open DoubleTwistSeifertCarrierEndTrimming
open DoubleTwistSeifertNegativeBowl
open DoubleTwistSeifertPositivePortMotion
open DoubleTwistSeifertGlobalPortSources (portGraph frame)
open DoubleTwistSeifertGlobalPortSeparation (reservedTube)
open BowlSlitBinding

abbrev E3 := Fin 3 → ℝ

variable (m : ℕ) (hm : 0 < m)

/-- The radius is generated inside the actual common two-sided cap plateau. -/
def collarHalfWidth : ℝ := min (slitHalfWidth m hm) (commonFoldWidth m hm)

theorem collarHalfWidth_pos : 0 < collarHalfWidth m hm :=
  lt_min (slitHalfWidth_pos m hm) (commonFoldWidth_spec m hm).1

theorem collarHalfWidth_le_slit : collarHalfWidth m hm ≤ slitHalfWidth m hm :=
  min_le_left _ _

theorem collarHalfWidth_le_fold : collarHalfWidth m hm ≤ commonFoldWidth m hm :=
  min_le_right _ _

theorem collarHalfWidth_le_first :
    collarHalfWidth m hm ≤ endRadius m hm (firstCapIndex (1 : Fin 2)) :=
  (collarHalfWidth_le_slit m hm).trans ((min_le_right _ _).trans (min_le_left _ _))

theorem collarHalfWidth_le_last :
    collarHalfWidth m hm ≤ endRadius m hm (lastCapIndex (1 : Fin 2)) :=
  (collarHalfWidth_le_slit m hm).trans ((min_le_right _ _).trans (min_le_right _ _))

theorem collarHalfWidth_le_sixteenth : collarHalfWidth m hm ≤ (1 : ℝ) / 16 := by
  have h := (collarHalfWidth_le_fold m hm).trans (commonFoldWidth_spec m hm).2.2.1
  linarith

/-- Same-time inversion of the original level-preserving total diffeomorphism. -/
def actualFoldDiffeotopy : TauCeti.Diffeotopy 𝓘(ℝ, E3) ∞ E3 :=
  (positivePortMotion m hm).symm

@[simp] theorem actualFoldDiffeotopy_apply (q : unitInterval × E3) :
    actualFoldDiffeotopy m hm q = positivePortInverse m hm ((q.1 : ℝ), q.2) := rfl

@[simp] theorem actualFoldDiffeotopy_zero (p : E3) :
    actualFoldDiffeotopy m hm (0, p) = p :=
  (actualFoldDiffeotopy m hm).apply_zero p

theorem actualFoldDiffeotopy_off_support (t : unitInterval) (p : E3)
    (hp : p ∉ portSupport m hm) : actualFoldDiffeotopy m hm (t, p) = p :=
  (positivePort_off_support m hm (t : ℝ) p hp).2

/-- A single genuine compact support works for the whole native inverse movie. -/
theorem actualFoldDiffeotopy_uniform_compact_support :
    ∃ K : Set E3, IsCompact K ∧
      ∀ t : unitInterval, ∀ p : E3, p ∉ K → actualFoldDiffeotopy m hm (t, p) = p :=
  ⟨portSupport m hm, portSupport_isCompact m hm, actualFoldDiffeotopy_off_support m hm⟩

/-- Both signs of the genuine original closed fold chart are straightened. -/
theorem inverse_one_actual_signedFold (a : Fin 4) (y ρ : ℝ)
    (hy : |y| ≤ 3 * endRadius m hm a / 2)
    (hρ : |ρ| ≤ commonFoldWidth m hm) :
    positivePortInverse m hm (1, portFoldAmbient m hm a (y, ρ)) =
      frame m hm a (attachingSides a) ![y, ρ, 0] := by
  rw [← independent_final_signedCap m hm a y ρ hy hρ]
  exact independent_inverse_left m hm (fun _ => 1) _

theorem actualFoldDiffeotopy_one_signedFold (a : Fin 4) (y ρ : ℝ)
    (hy : |y| ≤ 3 * endRadius m hm a / 2)
    (hρ : |ρ| ≤ commonFoldWidth m hm) :
    actualFoldDiffeotopy m hm (1, portFoldAmbient m hm a (y, ρ)) =
      frame m hm a (attachingSides a) ![y, ρ, 0] :=
  inverse_one_actual_signedFold m hm a y ρ hy hρ

/-- First physical-one product collar, with the original negative physical-x sign. -/
theorem physical1_first_inverse_one (y ρ : ℝ)
    (hy : |y| ≤ collarHalfWidth m hm) (hρ : |ρ| ≤ collarHalfWidth m hm) :
    positivePortInverse m hm (1, portFoldAmbient m hm (firstCapIndex (1 : Fin 2)) (y, ρ)) =
      ![lLeft m hm (y - 2) - ρ, y - 2, 0] := by
  have hR := endRadius_pos m hm (firstCapIndex (1 : Fin 2))
  have hyR := hy.trans (collarHalfWidth_le_first m hm)
  have haxis := physical1_first_portGraph m hm y (by linarith)
  rw [inverse_one_actual_signedFold m hm _ y ρ (by linarith)
    (hρ.trans (collarHalfWidth_le_fold m hm))]
  ext i
  fin_cases i
  · simpa [frame, firstCapIndex, attachingSides, strandSign, portGraph,
      sub_eq_add_neg] using congrArg (fun r : ℝ => r - ρ) (congrFun haxis 0)
  · simpa [frame, portGraph] using congrFun haxis 1
  · rfl

/-- Last physical-one product collar has the original positive physical-x sign. -/
theorem physical1_last_inverse_one (y ρ : ℝ)
    (hy : |y| ≤ collarHalfWidth m hm) (hρ : |ρ| ≤ collarHalfWidth m hm) :
    positivePortInverse m hm (1, portFoldAmbient m hm (lastCapIndex (1 : Fin 2)) (y, ρ)) =
      ![lRight m hm (y - 2) + ρ, y - 2, 0] := by
  have hR := endRadius_pos m hm (lastCapIndex (1 : Fin 2))
  have hyR := hy.trans (collarHalfWidth_le_last m hm)
  have haxis := physical1_last_portGraph m hm y (by linarith)
  rw [inverse_one_actual_signedFold m hm _ y ρ (by linarith)
    (hρ.trans (collarHalfWidth_le_fold m hm))]
  ext i
  fin_cases i
  · simpa [frame, lastCapIndex, attachingSides, strandSign, portGraph] using
      congrArg (fun r : ℝ => r + ρ) (congrFun haxis 0)
  · simpa [frame, portGraph] using congrFun haxis 1
  · rfl

/-- The original diagonal index remains `Fin.rev 0`, and one map handles both ends. -/
theorem originalZero_simultaneous_straightening (y ρ : ℝ)
    (hy : |y| ≤ collarHalfWidth m hm) (hρ : |ρ| ≤ collarHalfWidth m hm) :
    actualFoldDiffeotopy m hm
        (1, portFoldAmbient m hm (firstCapIndex (Fin.rev (0 : Fin 2))) (y, ρ)) =
      ![lLeft m hm (y - 2) - ρ, y - 2, 0] ∧
    actualFoldDiffeotopy m hm
        (1, portFoldAmbient m hm (lastCapIndex (Fin.rev (0 : Fin 2))) (y, ρ)) =
      ![lRight m hm (y - 2) + ρ, y - 2, 0] := by
  constructor
  · exact physical1_first_inverse_one m hm y ρ hy hρ
  · exact physical1_last_inverse_one m hm y ρ hy hρ

/-- Actual collar images at arbitrary real times of the same ambient inverse. -/
def movedPortFold (a : Fin 4) (τ : ℝ) (q : ℝ × ℝ) : E3 :=
  positivePortInverse m hm (τ, portFoldAmbient m hm a q)

def movedPortFoldRecovery (a : Fin 4) (τ : ℝ) (p : E3) : ℝ × ℝ :=
  portFoldInverse m hm a (positivePortMap m hm (τ, p))

theorem movedPortFold_smooth (a : Fin 4) (τ : ℝ) :
    ContDiff ℝ ∞ (movedPortFold m hm a τ) :=
  (positivePortInverse_joint_smooth m hm).comp
    (contDiff_const.prodMk (portFoldAmbient_smooth m hm a))

theorem movedPortFoldRecovery_smooth (a : Fin 4) (τ : ℝ) :
    ContDiff ℝ ∞ (movedPortFoldRecovery m hm a τ) :=
  (portFoldInverse_smooth m hm a).comp
    ((positivePort_joint_smooth m hm).comp (contDiff_const.prodMk contDiff_id))

@[simp] theorem movedPortFoldRecovery_fold (a : Fin 4) (τ : ℝ) (q : ℝ × ℝ) :
    movedPortFoldRecovery m hm a τ (movedPortFold m hm a τ q) = q := by
  rw [movedPortFoldRecovery, movedPortFold, positivePort_inverse_right, portFoldInverse_fold]

theorem movedPortFold_injective (a : Fin 4) (τ : ℝ) :
    Injective (movedPortFold m hm a τ) :=
  Function.LeftInverse.injective (movedPortFoldRecovery_fold m hm a τ)

/-- Rank two at every point and every time, including the actual attaching axis. -/
theorem movedPortFold_fderiv_injective (a : Fin 4) (τ : ℝ) (q : ℝ × ℝ) :
    Injective (fderiv ℝ (movedPortFold m hm a τ) q) := by
  have hf := (movedPortFold_smooth m hm a τ).differentiable (by simp) q
  have hi := (movedPortFoldRecovery_smooth m hm a τ).differentiable (by simp)
    (movedPortFold m hm a τ q)
  have hD := hi.hasFDerivAt.comp q hf.hasFDerivAt
  have he : (fun v : ℝ × ℝ => v) =ᶠ[𝓝 q]
      movedPortFoldRecovery m hm a τ ∘ movedPortFold m hm a τ :=
    Filter.Eventually.of_forall (fun v => (movedPortFoldRecovery_fold m hm a τ v).symm)
  have hL := (hD.congr_of_eventuallyEq he).unique (hasFDerivAt_id q)
  intro v w hvw
  have hv := congrArg (fun L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) => L v) hL
  have hw := congrArg (fun L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) => L w) hL
  change fderiv ℝ (movedPortFoldRecovery m hm a τ) (movedPortFold m hm a τ q)
    (fderiv ℝ (movedPortFold m hm a τ) q v) = v at hv
  change fderiv ℝ (movedPortFoldRecovery m hm a τ) (movedPortFold m hm a τ q)
    (fderiv ℝ (movedPortFold m hm a τ) q w) = w at hw
  rw [hvw] at hv
  exact hv.symm.trans hw

/-- Signed collars belong to their genuine original reserves, including negative rho. -/
theorem actual_signedFold_mem_reserved (a : Fin 4) (y ρ : ℝ)
    (hy : |y| ≤ 3 * endRadius m hm a / 2)
    (hρ : |ρ| ≤ commonFoldWidth m hm) :
    portFoldAmbient m hm a (y, ρ) ∈ reservedTube m hm a (rootRadius m hm) := by
  rw [← port_final_signedCap m hm a y ρ hy hρ]
  exact (port_reserved_invariant m hm a 1 _
    (fullSignedCap_mem_reserved m hm a y ρ hy hρ)).1

/-- Inverse motion preserves the own reserve, so no height assumption is needed here. -/
theorem movedPortFold_mem_reserved (a : Fin 4) (τ y ρ : ℝ)
    (hy : |y| ≤ 3 * endRadius m hm a / 2)
    (hρ : |ρ| ≤ commonFoldWidth m hm) :
    movedPortFold m hm a τ (y, ρ) ∈ reservedTube m hm a (rootRadius m hm) := by
  have hp := actual_signedFold_mem_reserved m hm a y ρ hy hρ
  change independentPortInverse m hm ((fun _ => τ), portFoldAmbient m hm a (y, ρ)) ∈ _
  rw [independent_inverse_on_reserved m hm (fun _ => τ) a _ hp]
  exact (port_reserved_invariant m hm a τ _ hp).2

/-- The common signed parameter rectangle has a width constructed above. -/
def signedCollarWindow : Set (ℝ × ℝ) :=
  {q | |q.1| ≤ collarHalfWidth m hm ∧ |q.2| ≤ collarHalfWidth m hm}

/-- The two original collars remain separated, even at independently chosen times. -/
theorem originalZero_movedSignedCollars_disjoint (τ σ : ℝ) :
    Disjoint
      (movedPortFold m hm (firstCapIndex (Fin.rev (0 : Fin 2))) τ '' signedCollarWindow m hm)
      (movedPortFold m hm (lastCapIndex (Fin.rev (0 : Fin 2))) σ '' signedCollarWindow m hm) := by
  apply (DoubleTwistSeifertGlobalPortSeparation.reservedTube_pairwise_disjoint m hm
    (rootRadius m hm) (rootRadius_pos m hm) (rootRadius_le_safe m hm)
    (show firstCapIndex (Fin.rev (0 : Fin 2)) ≠ lastCapIndex (Fin.rev (0 : Fin 2)) by decide)).mono
  · rintro p ⟨⟨y, ρ⟩, hq, rfl⟩
    have hy := hq.1.trans (collarHalfWidth_le_first m hm)
    have hR := endRadius_pos m hm (firstCapIndex (1 : Fin 2))
    exact movedPortFold_mem_reserved m hm _ τ y ρ (by change |y| ≤ 3 * endRadius m hm (firstCapIndex (1 : Fin 2)) / 2; linarith)
      (hq.2.trans (collarHalfWidth_le_fold m hm))
  · rintro p ⟨⟨y, ρ⟩, hq, rfl⟩
    have hy := hq.1.trans (collarHalfWidth_le_last m hm)
    have hR := endRadius_pos m hm (lastCapIndex (1 : Fin 2))
    exact movedPortFold_mem_reserved m hm _ σ y ρ (by change |y| ≤ 3 * endRadius m hm (lastCapIndex (1 : Fin 2)) / 2; linarith)
      (hq.2.trans (collarHalfWidth_le_fold m hm))

/-- The nonnegative halves are actual Bowl collars before straightening. -/
theorem originalZero_actual_collars_mem_bowl (y ρ : ℝ)
    (hy : |y| ≤ collarHalfWidth m hm) (hρ : ρ ∈ Icc (0 : ℝ) (collarHalfWidth m hm)) :
    portFoldAmbient m hm (firstCapIndex (Fin.rev (0 : Fin 2))) (y, ρ) ∈ negativeBowlSet m hm ∧
    portFoldAmbient m hm (lastCapIndex (Fin.rev (0 : Fin 2))) (y, ρ) ∈ negativeBowlSet m hm := by
  have hρupper := hρ.2.trans (collarHalfWidth_le_sixteenth m hm)
  constructor
  · apply portFold_mem_bowl
    have hyR := hy.trans (collarHalfWidth_le_first m hm)
    have hR := endRadius_pos m hm (firstCapIndex (1 : Fin 2))
    have hyabs := abs_le.mp hyR
    change y ∈ Icc (-3 * endRadius m hm (firstCapIndex (1 : Fin 2)) / 2)
        (3 * endRadius m hm (firstCapIndex (1 : Fin 2)) / 2) ∧ ρ ∈ Icc (0 : ℝ) (1 / 16)
    exact ⟨⟨by linarith, by linarith⟩, hρ.1, hρupper⟩
  · apply portFold_mem_bowl
    have hyR := hy.trans (collarHalfWidth_le_last m hm)
    have hR := endRadius_pos m hm (lastCapIndex (1 : Fin 2))
    have hyabs := abs_le.mp hyR
    change y ∈ Icc (-3 * endRadius m hm (lastCapIndex (1 : Fin 2)) / 2)
        (3 * endRadius m hm (lastCapIndex (1 : Fin 2)) / 2) ∧ ρ ∈ Icc (0 : ℝ) (1 / 16)
    exact ⟨⟨by linarith, by linarith⟩, hρ.1, hρupper⟩

end KnotHolonomy.ProofExecution20261018.Task0302.ActualFoldStraightening
