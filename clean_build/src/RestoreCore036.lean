import ReadAdjoint036
import RecoverParts036
import ScalarMask036
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 2200000
set_option maxRecDepth 11900
open Set
open Filter
open Topology
open MeasureTheory
open scoped ContDiff RealInnerProductSpace Matrix
namespace Knot036.Harmonic
open Knot036.Chart
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.ContractRevision20261029
open ActualCoulombCoefficientLocalization
open ActualVariableCoulombWeakGain
open ActualFrozenCoulombWeakGain
open KnotHolonomy.ContractRevision20261030
open ActualAllFiniteLocalSmoothRepresentative
open ActualOrdinaryCoulombFiniteOrderGain
open ActualOffAxisCoulombLocalGain
open ActualCoulombCoordinateSymbol
open ActualLocalWeakPartialRegularity
open ActualOrdinaryCoulombWeakJetStep
open KnotHolonomy.ContractRevision20261020
open NativeCovariantCalculus
open ActualOrdinaryCoulombJetCommutation

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

theorem mask_symmetric (b : Plane → ℝ) (hb : ContDiff ℝ ∞ b) (hc : HasCompactSupport b)
    (v w : LocalL2) : inner ℝ v (mask b hb hc w) = inner ℝ w (mask b hb hc v) := by
  rw [L2.inner_def,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [mask_read b hb hc v,mask_read b hb hc w] with z hv hw
  rw [hv,hw,real_inner_smul_right,real_inner_smul_right,real_inner_comm (v z)]

theorem mask_norm (U : Set Plane) (hu : IsOpen U)
    (R : H →L[ℝ] Lp Fibre 2 (volume.restrict U))
    (b : Plane → ℝ) (hb : ContDiff ℝ ∞ b) (hc : HasCompactSupport b)
    (x : H) (f : Plane → Fibre) (g : Plane → ℝ) (hr : (R x : Plane → Fibre) =ᵐ[volume.restrict U] f)
    (hg : ∀ z ∈ U, ‖f z‖ ^ 2 = g z) :
    let s := synthesis volume U R
    inner ℝ x (s (mask b hb hc (s.adjoint x))) = ∫ z in U, (b z)^2 * g z := by
  let v := (synthesis volume U R).adjoint x
  have h : (v : Plane → Fibre) =ᵐ[volume.restrict U] f := (synthesis_adj_read U hu R x).trans hr
  have he : (mask b hb hc v : Plane → Fibre) =ᵐ[volume.restrict U] (fun z => (b z)^2 • f z) := by
    filter_upwards [ae_restrict_of_ae (mask_read b hb hc v),h] with z h1 h2
    rw [h1,h2]
  refine (synthesis_test volume U R x _ _ _ hr he).2.trans ?_
  apply setIntegral_congr_fun hu.measurableSet
  intro z hz
  dsimp only
  rw [real_inner_smul_right,real_inner_self_eq_norm_sq,hg z hz]

theorem recover_core {ι E : Type*} [Fintype ι] [AddCommGroup E] [Module ℝ E]
    (u : E →ₗ[ℝ] H) (hd : DenseRange u)
    (U : ι → Set Plane) (hu : ∀ i, IsOpen (U i))
    (R : ∀ i, H →L[ℝ] Lp Fibre 2 (volume.restrict (U i)))
    (b : ι → Plane → ℝ) (hb : ∀ i, ContDiff ℝ ∞ (b i))
    (hc : ∀ i, HasCompactSupport (b i)) (hs : ∀ i, tsupport (b i) ⊆ U i)
    (f : ι → E → Plane → Fibre) (g : ι → E → Plane → ℝ)
    (hr : ∀ i e, (R i (u e) : Plane → Fibre) =ᵐ[volume.restrict (U i)] f i e)
    (hg : ∀ i e z, z ∈ U i → ‖f i e z‖ ^ 2 = g i e z)
    (hn : ∀ e, (∑ i, ∫ z in U i, (b i z)^2 * g i e z) = ‖u e‖ ^ 2)
    (hp : ∀ i q, TestIn (U i) q → ∃ e, u e = synthesis volume (U i) (R i) (bin q))
    (x : H) (h : ∀ i, ∃ q, representedHere (U i) ((synthesis volume (U i) (R i)).adjoint x) q) :
    ∃ e, u e = x := by
  refine recover_by_parts u hd (fun i => synthesis volume (U i) (R i))
    (fun i => mask (b i) (hb i) (hc i)) (fun i => mask_symmetric _ _ _) ?_ x ?_
  · intro e
    exact Eq.trans (Finset.sum_congr rfl fun i _ => mask_norm (U i) (hu i) (R i)
      (b i) (hb i) (hc i) (u e) (f i e) (g i e) (hr i e) (hg i e)) (hn e)
  · intro i
    obtain ⟨q,hq⟩ := h i
    obtain ⟨ht,he⟩ := mask_test (hu i) (b i) (hb i) (hc i) (hs i) _ q hq
    rw [he]
    exact hp i _ ht

#print axioms mask_symmetric
#print axioms mask_norm
#print axioms recover_core
end Knot036.Harmonic
end
