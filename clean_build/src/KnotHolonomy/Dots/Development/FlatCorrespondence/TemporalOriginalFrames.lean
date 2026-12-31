import KnotHolonomy.Dots.Development.FlatCorrespondence.FamilyTemporalTransport
import KnotHolonomy.Dots.Development.FlatCorrespondence.NativeFrameConnection

/-! Actual original local frames of the whole family, obtained by transporting
genuine initial frames. Their compatibility and parameter smoothness are proved. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open scoped Manifold ContDiff Matrix Matrix.Norms.Elementwise
open Set Topology Manifold Bundle
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development.ManifoldConnections
open KnotHolonomy.Dots.Development.GaugeGeometry
namespace KnotHolonomy.Dots.Development.FlatCorrespondence

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {X : Type*} [TopologicalSpace X]
  [LocallyPathConnectedSpace X] [ChartedSpace H X] (I : ModelWithCorners ℝ E H)
  (S : TopologicalSpace.Opens ℝ) (hS : Convex ℝ (S : Set ℝ)) (h0 : (0 : ℝ) ∈ S)
  {ι : Type*} {b : X} (C : SimplyConnectedOpenCover X ι)
  (p : (x : X) → Path.Homotopic.Quotient b x)
  (ρ : S → (FundamentalGroup X b →* SU2))
  (hsmooth : ∀ γ, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, Matrix2) ∞ (fun t => (ρ t γ : Matrix2)))
  (φ : SmoothPartitionOfUnity ι I X univ) (F0 : ι → X → SU2)

/-- Actual original frame: the initial defining frame composed with inverse
temporal transport, with the order fixed by the principal chart formula. -/
def temporalOriginalFrame (i : ι) (z : X × S) : SU2 :=
  F0 i z.1 * (familyTemporalTransport I S hS h0 C p ρ hsmooth φ i z)⁻¹

theorem temporalOriginalFrame_initial (i : ι) (x : X) :
    temporalOriginalFrame I S hS h0 C p ρ hsmooth φ F0 i (x, ⟨0, h0⟩) = F0 i x := by
  rw [temporalOriginalFrame, familyTemporalTransport_initial, inv_one, mul_one]

/-- Full initial compatibility and actual temporal covariance derive the
literal family frame transition; no new compatibility certificate is supplied. -/
theorem temporalOriginalFrame_transition
    (hF0 : ∀ i j x, F0 j x * representationTransition C p (ρ ⟨0, h0⟩) i j x = F0 i x)
    (i j : ι) (z : X × S) :
    temporalOriginalFrame I S hS h0 C p ρ hsmooth φ F0 j z *
      familyRepresentationTransition C p ρ i j z =
      temporalOriginalFrame I S hS h0 C p ρ hsmooth φ F0 i z := by
  rw [temporalOriginalFrame, temporalOriginalFrame,
    familyTemporalTransport_overlap I S hS h0 C p ρ hsmooth φ i j z.1 z.2]
  simp only [mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel, mul_one]
  rw [← mul_assoc]
  exact congrArg (fun g => g * (familyTemporalTransport I S hS h0 C p ρ hsmooth φ i z)⁻¹) (hF0 i j z.1)

variable [I.Boundaryless] (hφ : φ.IsSubordinate C.baseSet)
  (hF0reg : ∀ i, ContMDiffOn I 𝓘(ℝ, Matrix2) ∞ (fun x => (F0 i x : Matrix2)) (C.baseSet i))
include hφ hF0reg

/-- Genuine joint native matrix smoothness of the original family frames on
their actual product patches, derived from both constructed factors. -/
theorem temporalOriginalFrame_contMDiffAt (i : ι) {z : X × S} (hz : z.1 ∈ C.baseSet i) :
    ContMDiffAt (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, Matrix2) ∞
      (fun w => (temporalOriginalFrame I S hS h0 C p ρ hsmooth φ F0 i w : Matrix2)) z := by
  have hinit : ContMDiffAt (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, Matrix2) ∞
      (fun w : X × S => (F0 i w.1 : Matrix2)) z :=
    ((hF0reg i z.1 hz).contMDiffAt ((C.isOpen_baseSet i).mem_nhds hz)).comp z contMDiffAt_fst
  have hinv := matrix_conjTranspose_contDiff.contDiffAt.comp_contMDiffAt
    (familyTemporalTransport_contMDiffAt I S hS h0 C p ρ hsmooth φ hφ i hz)
  exact (matrix_contDiff_mul_coordinates contDiff_fst contDiff_snd).contDiffAt.comp_contMDiffAt
    (hinit.prodMk_space hinv)

/-- Each genuine parameter slice is smooth on its actual spatial frame domain. -/
theorem temporalOriginalFrame_slice_contMDiffOn (i : ι) (t : S) :
    ContMDiffOn I 𝓘(ℝ, Matrix2) ∞
      (fun x => (temporalOriginalFrame I S hS h0 C p ρ hsmooth φ F0 i (x, t) : Matrix2)) (C.baseSet i) := by
  intro x hx
  exact ((temporalOriginalFrame_contMDiffAt I S hS h0 C p ρ hsmooth φ F0 hφ hF0reg i (z := (x, t)) hx).comp x
    (contMDiffAt_id.prodMk contMDiffAt_const)).contMDiffWithinAt

end KnotHolonomy.Dots.Development.FlatCorrespondence
