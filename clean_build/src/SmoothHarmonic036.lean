import WeakLocalNul036
import FluxGain036
import WeakDivergence036
import LocalSmooth036
import FluxSymbol036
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

variable {U : Set Plane} {A : FirstMatrix} {B : ZeroMatrix} {R : Plane → Frame4}

theorem all_orders (hu : IsOpen U) (hB : ContDiffOn ℝ ∞ B U)
    {a : Block} (ha : ∀ r j d, ContDiffOn ℝ ∞ (a r j d) U)
    (v : LocalL2) (ε : ℝ)
    (h : ∀ c, divergence U a (localRows v c) (lowRows v B ε c))
    (y : Plane) (hy : y ∈ U) (h0 : ellipticAt a y) (k : ℕ) :
    ∃ V, IsOpen V ∧ y ∈ V ∧ V ⊆ U ∧
      ∀ j c, nativeLocalFourierSobolev V (localRows v c j) k := by
  induction k with
  | zero =>
      refine ⟨U,hu,hy,Subset.rfl,fun j c => ?_⟩
      rw [Nat.cast_zero]
      exact nativeLocalFourierSobolev_order_zero _ _
        (fun _ _ _ => (local_mem v c j).mono_measure Measure.restrict_le_self)
  | succ k ih =>
      obtain ⟨Q,hq,hyq,hqu,hk⟩ := ih
      obtain ⟨V,hv,hyv,hvq,hg⟩ := flux_gain hq (fun r j d => (ha r j d).mono hqu) y hyq h0 k
      refine ⟨V,hv,hyv,hvq.trans hqu,fun j c => ?_⟩
      have hq' : divergence Q a (localRows v c) (lowRows v B ε c) :=
        fun r t ht hc hs => h c r t ht hc (hs.trans hqu)
      rw [Nat.cast_succ]
      exact hg _ _ (fun j => hk j c) (low_sob hq (hB.mono hqu) v k hk ε c) hq' j

theorem weak_smooth (hu : IsOpen U)
    (hA : ∀ j, ContDiffOn ℝ ∞ (A j) U) (hB : ContDiffOn ℝ ∞ B U)
    (hR : ContDiffOn ℝ ∞ (frameMap R) U)
    (σ ε : ℝ) (hs : σ = 1 ∨ σ = -1)
    (he : ∀ r c d z, z ∈ U → ∀ w : Fibre, ε * inner ℝ w (A d z (vectorAt r c)) =
        ∑ j, coeffs R σ r j d z * blockRead w j c)
    (v : LocalL2) (h : nul U A B v) : ∃ g : Plane → Fibre, representedHere U v g := by
  have ha := coeffs_smooth hR σ
  exact sob_represent v (fun y hy =>
    all_orders hu hB ha v ε (weak_rows hu hA hB ha he v h) y hy (coeffs_elliptic R σ hs y))

variable {σ τ : Type*} [AddCommGroup σ] [Module ℝ σ] [AddCommGroup τ] [Module ℝ τ]
  {P : Excision.Piece σ τ} {S : LocalL2 →L[ℝ] P.H} {T : LocalL2 →L[ℝ] P.Y}

theorem smooth_target (h : LocalPair P U A B S T)
    (hR : ContDiffOn ℝ ∞ (frameMap R) U)
    (ha : ∀ d, EqOn (A d) (frameSymbol primary (frameMap R) d) U)
    (v : P.Y) (hv : ∀ x, inner ℝ v (P.D x) = 0) :
    ∃ g : Plane → Fibre, representedHere U (T.adjoint v) g := by
  refine weak_smooth h.opened h.smoothA h.smoothB hR (-1) 1 (Or.inr rfl) ?_ _
    (target_nul h v hv)
  intro r c d z hz w
  rw [ha d hz,one_mul]
  exact block_primary R r c d z w

theorem smooth_source (h : LocalPair P U A B S T)
    (hR : ContDiffOn ℝ ∞ (frameMap R) U)
    (ha : ∀ d, EqOn (A d) (frameSymbol primary (frameMap R) d) U)
    (x : P.X) (hx : P.D x = 0) :
    ∃ g : Plane → Fibre, representedHere U (S.adjoint (P.J x)) g := by
  have hp := oppA_smooth A U h.opened h.smoothA
  have hb := oppB_smooth A B U h.opened h.smoothA h.smoothB
  refine weak_smooth h.opened hp hb hR 1 (-1) (Or.inl rfl) ?_ _ (source_nul h x hx)
  intro r c d z hz w
  simp only [oppA,ha d hz,ContinuousLinearMap.neg_apply,inner_neg_right,neg_mul,one_mul,neg_neg]
  exact block_dual R r c d z w

#print axioms all_orders
#print axioms weak_smooth
#print axioms smooth_target
#print axioms smooth_source
end Knot036.Harmonic
end
