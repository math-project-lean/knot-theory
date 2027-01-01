import OperatorSquare
import HarmonicRows036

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
open ActualOrdinaryCoulombFiniteOrderGain
open ActualOffAxisCoulombLocalGain
open ActualCoulombCoordinateSymbol
open ActualLocalWeakPartialRegularity
open ActualOrdinaryCoulombWeakJetStep
open KnotHolonomy.ContractRevision20261020
open NativeCovariantCalculus
open ActualOrdinaryCoulombJetCommutation

section LocalNull

variable {σ τ : Type*} [AddCommGroup σ] [Module ℝ σ] [AddCommGroup τ] [Module ℝ τ]
  {P : Excision.Piece σ τ} {U : Set Plane} {A : FirstMatrix} {B : ZeroMatrix}
  {S : LocalL2 →L[ℝ] P.H} {T : LocalL2 →L[ℝ] P.Y}

theorem target_nul (h : LocalPair P U A B S T) (v : P.Y)
    (hv : ∀ x, inner ℝ v (P.D x) = 0) : nul U A B (T.adjoint v) := by
  intro g hg
  obtain ⟨x, _, hD⟩ := h.primal g hg
  rw [ContinuousLinearMap.adjoint_inner_left, ← hD]
  exact hv x

theorem source_nul (h : LocalPair P U A B S T) (x : P.X) (hx : P.D x = 0) :
    nul U (oppA A) (oppB A B) (S.adjoint (P.J x)) := by
  intro g hg
  have hReverse : reverseOp A B g = operate (oppA A) (oppB A B) g := by
    funext z
    by_cases hz : z ∈ U
    · exact reverse_apply A B U h.opened h.smoothA g hg.1.contDiffOn z hz
    · have hs : z ∉ tsupport g := fun hmem => hz (hg.2.2 hmem)
      have hLeft : z ∉ tsupport (reverseOp A B g) :=
        fun hmem => hs (reverseOp_support A B g hmem)
      have hRight : z ∉ tsupport (operate (oppA A) (oppB A B) g) :=
        fun hmem => hs (operate_support (oppA A) (oppB A B) g hmem)
      exact (image_eq_zero_of_notMem_tsupport hLeft).trans
        (image_eq_zero_of_notMem_tsupport hRight).symm
  let t := T (bin g)
  let s := S (bin (reverseOp A B g))
  have hLeft : Continuous (fun w : P.X => inner ℝ (P.D w) t) :=
    P.D.continuous.inner continuous_const
  have hRight : Continuous (fun w : P.X => inner ℝ (P.J w) s) :=
    P.J.continuous.inner continuous_const
  have hCore : range P.src ⊆ {w : P.X | inner ℝ (P.D w) t = inner ℝ (P.J w) s} := by
    rintro _ ⟨a, rfl⟩
    exact h.dual g hg a
  have hDual : inner ℝ (P.D x) t = inner ℝ (P.J x) s :=
    closure_minimal hCore (isClosed_eq hLeft hRight) (P.source_dense x)
  rw [← hReverse, ContinuousLinearMap.adjoint_inner_left]
  exact hDual.symm.trans (by rw [hx, inner_zero_left])

end LocalNull

#print axioms target_nul
#print axioms source_nul

end Knot036.Harmonic
end
