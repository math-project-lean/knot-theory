import KnotHolonomy.ContractRevision20261114.ActualFilledCapPositiveDeckSmooth075
import KnotHolonomy.ContractRevision20261114.ActualCapInteriorCyclicHcComplexRepresentation074

/-!
SOURCE-FIRST / UNBUILT. Child Lean/import/probe/compiler0.

Every element of the EXISTING actual finite cyclic homeomorphism action
on the SAME literal interior is C-infinity. Its map is still P^residue,
not a replacement complement deck action. Inverse smoothness follows
from the SAME homomorphism evaluated at g inverse; all group laws and
positive +1/n=1 conventions remain the existing produced ones.

This smooth lift does not change Hc/its coefficients, construct a varying
flat LS/sector, act on the full boundary cap, or assert product-form
pullback/gluing/D3D4/physical measure/PD. The imported075 smoothness remains
source-only until parent execution. No desired Gamma-smoothness premise.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
open Set Function Topology Manifold
open scoped Topology ContDiff Manifold

namespace KnotHolonomy.ContractRevision20261114.ActualCapInteriorCyclicSmoothAction075
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109
open SourceEndpointContracts SourceActualCapInteriorModel
open KnotHolonomy.ContractRevision20261114
open SourceCapInteriorPositiveDeckHomeomorphism074 ActualFilledCapPositiveDeckSmooth075
open ActualCapInteriorCyclicHcComplexRepresentation074

private theorem smooth_homeomorph_pow
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    (I : ModelWithCorners ℝ E H) (h : M ≃ₜ M)
    (hh : ContMDiff I I ∞ h) (k : ℕ) : ContMDiff I I ∞ (h ^ k : M ≃ₜ M) := by
  induction k with
  | zero => exact contMDiff_id
  | succ k ih =>
    have he : ((h ^ (k + 1) : M ≃ₜ M) : M → M) = (h ^ k : M ≃ₜ M) ∘ h := by
      funext z
      rw [pow_succ,Homeomorph.mul_apply]
      rfl
    rw [he]
    exact ih.comp hh

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)

/-- Actual Gamma-smoothness is DERIVED from013 and the exact previously
produced finite-clock action. No global action instance is installed. -/
theorem capInteriorCyclicHomeomorphRepresentation_contMDiff
    (n : ℕ) (hn : 0 < n) (g : Multiplicative (ZMod n)) :
    letI := capInteriorEuclideanChartedSpace x d n hn
    ContMDiff 𝓘(ℝ,E4) 𝓘(ℝ,E4) ∞
      (capInteriorCyclicHomeomorphRepresentation x d n hn g) := by
  letI := capInteriorEuclideanChartedSpace x d n hn
  letI := capInteriorEuclideanIsManifold x d n hn
  letI : NeZero n := ⟨hn.ne'⟩
  let h := capInteriorPositiveDeckHomeomorph x d n hn
  change ContMDiff 𝓘(ℝ,E4) 𝓘(ℝ,E4) ∞
    (h ^ (Multiplicative.toAdd g).val : capInteriorOpen x d n hn ≃ₜ capInteriorOpen x d n hn)
  exact smooth_homeomorph_pow 𝓘(ℝ,E4) h
    (capInteriorPositiveDeck_contMDiff x d n hn) (Multiplicative.toAdd g).val

/-- The very SAME actual homeomorphism for each g, with both smooth
directions produced. Its underlying action laws are the unchanged old
MonoidHom laws, not new desired group-law assumptions. -/
def capInteriorCyclicDiffeomorph
    (n : ℕ) (hn : 0 < n) (g : Multiplicative (ZMod n)) :
    letI := capInteriorEuclideanChartedSpace x d n hn
    Diffeomorph 𝓘(ℝ,E4) 𝓘(ℝ,E4)
      (capInteriorOpen x d n hn) (capInteriorOpen x d n hn) ∞ := by
  letI := capInteriorEuclideanChartedSpace x d n hn
  let ρ := capInteriorCyclicHomeomorphRepresentation x d n hn
  have hInv : ρ (g⁻¹) = (ρ g).symm := ρ.map_inv g
  exact
    { toEquiv := (ρ g).toEquiv
      contMDiff_toFun := capInteriorCyclicHomeomorphRepresentation_contMDiff x d n hn g
      contMDiff_invFun := by
        change ContMDiff 𝓘(ℝ,E4) 𝓘(ℝ,E4) ∞
          ((ρ g).symm : capInteriorOpen x d n hn → capInteriorOpen x d n hn)
        rw [←hInv]
        exact capInteriorCyclicHomeomorphRepresentation_contMDiff x d n hn (g⁻¹) }

end KnotHolonomy.ContractRevision20261114.ActualCapInteriorCyclicSmoothAction075
