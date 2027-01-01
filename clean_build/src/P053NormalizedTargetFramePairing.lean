import P053NormalizedTargetPairing
import P053RawTargetReconstructionData

/-! Pointwise inverse-frame pairing in generic native fibres. Actual
geometry is supplied once as the unchanged frame and inverse; the proof
does not repeatedly unfold those large concrete normed structures. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxHeartbeats 120000
open Set Function
open scoped InnerProductSpace
open KnotHolonomy.ContractRevision20261117.SourceForward0306 NativeFiniteJets
namespace P053.NormalizedTargetFramePairing

theorem curry_smul {d : ℕ} {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (r : ℝ) {v v' : W × NativeAlternating d 2 W} (h : v = v') :
    RawTargetReconstructionData.scalarLift (r • v) =
      r • RawTargetReconstructionData.scalarLift v' := by
  rw [h,map_smul]

universe u v
variable {M : Type u} [TopologicalSpace M] [T2Space M]
  (A : NativeAtlasData M) (V : A.Chart → Type v)
  [∀ i, NormedAddCommGroup (V i)] [∀ i, InnerProductSpace ℝ (V i)]
  (B : NativeAdjointData A V) (g : NativeMetricData A) (H : NativeHodgeTwoData A V)
  (i : A.Chart) (z : A.domain i) {r : ℕ}
  (e : GenuineTargetPairing.Fibre A V B g H i z ≃ₗᵢ[ℝ] NativeE r)
  (inv : NativeE r →L[ℝ]
    (NativeOrdered A.dimension 0 (V i) × NativeAlternating A.dimension 2 (V i)))

theorem from_frame
    (hinv : ∀ q : GenuineTargetPairing.Fibre A V B g H i z,
      inv (e q) = NormalizedChartDensity.inverseHalf g i z •
        GenuineTargetPairing.read A V B g H i z q)
    (p : GenuineTargetPairing.Fibre A V B g H i z) (w : NativeE r) :
    NormalizedChartDensity.density g i z *
      DeckPhysicalPairing.genuineTargetPairingCLM A V g i z
        (GenuineTargetPairing.read A V B g H i z p) (inv w) =
      inner ℝ (NormalizedChartDensity.half g i z • e p) w := by
  have hi : inv w = GenuineTargetPairing.read A V B g H i z
      (NormalizedChartDensity.inverseHalf g i z • e.symm w) := by
    have h := hinv (e.symm w)
    rw [LinearIsometryEquiv.apply_symm_apply] at h
    exact h.trans (map_smul (GenuineTargetPairing.read A V B g H i z) _ _).symm
  rw [hi]
  exact NormalizedTargetPairing.density_inverse_pairing A V B g H i z e p w

#print axioms curry_smul
#print axioms from_frame
end P053.NormalizedTargetFramePairing
