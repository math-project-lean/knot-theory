import K036CapDiagonalIncoming
import K036CapDiagonalOutgoing
import K036SourceExtensionality
import K036CompactDiagonal
import OutgoingMass
import LeftBackEnergy
import CoordinateSymbol
import AddedMove
import ClosedCoreDiagonal
import PositiveChart036
import RationalAbs036
import TwoLog036
import MiddleSign036
import RationalReps036
import CastRead036
import ThomSign036
noncomputable section
open Set Function Filter Bundle Manifold CategoryTheory
open scoped Topology ContDiff Manifold unitInterval
namespace Knot036.Two
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open DG01 DG01.RationalCap P040SigmaModel P040DG11 P040DG11.Coefficient
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option maxRecDepth 10000

open TE03.PureAW TE03.OriginalSurface TE05 TE06 TE08
open KnotHolonomy.Topology.SingularLoopClass
open KnotHolonomy.FullContracts20261013 FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open P040Sigma P040SigmaCup
open scoped TensorProduct
universe u
attribute [local implicit_reducible] OriginalRationalCocycle SigmaTop SurfaceProduct
local instance (X : TopCat.{0}) (r : ℕ) :
    CoeFun (RationalFunctional X r) (fun _ => (chainComplexQ X).X r → ℚ) :=
  ⟨fun a => (fun f : (chainComplexQ X).X r →ₗ[ℚ] ℚ => ⇑f) a⟩
local instance (D : SSet.{0}) (r : ℕ) : Zero (SC20Actual.Cochain D r) :=
  ⟨(0 : (D.chainComplex SC20Actual.rationalCoeff).X r ⟶ ModuleCat.of ℚ ℂ)⟩



open TE02

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega)
local notation "Σ₀" => SigmaTop x d n S
local notation "uu" => surfaceRepresentative x d n S
local notation "H₁" => (actualOrdinaryCohomology (Σ₀) 1 : Type)
local notation "B₁" => middle_form x d n S
local notation "N₁" => actualSurfaceBetti1 x d n S
local notation "pair₁" => fun (a b : RF (Σ₀) 1) => originalRawCupFunctional (Σ₀) 1 1 a b (uu)

theorem middle_frame :
    ∃ E D : Fin (N₁) → RF (Σ₀) 1,
      (∀ i, OriginalRationalCocycle (Σ₀) 1 (E i)) ∧ (∀ i, OriginalRationalCocycle (Σ₀) 1 (D i)) ∧
      (∀ (a b : RF (Σ₀) 1), OriginalRationalCocycle (Σ₀) 1 a →
        OriginalRationalCocycle (Σ₀) 1 b →
        (∑ i, - ((pair₁) a (E i) * (pair₁) b (D i))) = (pair₁) a b) ∧
      (∑ i, (pair₁) (E i) (D i)) = -2 := by
  classical
  let e : Fin (N₁) → (H₁) := by k036_done (fun i => (actualSurfaceCohomologyBasis x d n S) i)
  let d₁ : Fin (N₁) → (H₁) := by k036_done actualSurfaceCupLeftDual x d n S
  have hrep (w : Fin (N₁) → (H₁)) (i : Fin (N₁)) :
      ∃ (a : RF (Σ₀) 1) (ha : OriginalRationalCocycle (Σ₀) 1 a),
        ordinaryClassOfRationalCocycle (Σ₀) 1 a ha = w i :=
    ordinary_has_rep (Σ₀) 1 (w i)
  choose E hE eE using hrep e
  choose D hD eD using hrep d₁
  have hs (a b : RF (Σ₀) 1) (ha : OriginalRationalCocycle (Σ₀) 1 a)
      (hb : OriginalRationalCocycle (Σ₀) 1 b) :
      (pair₁) b a = -(pair₁) a b :=
    odd_swap (Σ₀) a b ha hb (uu) (surfaceRepresentative_closed x d n S)
  have hv (a b : RF (Σ₀) 1) (ha : OriginalRationalCocycle (Σ₀) 1 a)
      (hb : OriginalRationalCocycle (Σ₀) 1 b) :
      (pair₁) a b = (B₁) (ordinaryClassOfRationalCocycle (Σ₀) 1 a ha)
        (ordinaryClassOfRationalCocycle (Σ₀) 1 b hb) := (mid_value x d n S a b ha hb).symm
  refine ⟨E,D,hE,hD,?_,?_⟩
  · intro a b ha hb
    let A := ordinaryClassOfRationalCocycle (Σ₀) 1 a ha
    let B := ordinaryClassOfRationalCocycle (Σ₀) 1 b hb
    have exp : ∑ i, (B₁) (d₁ i) B • e i = B := by
      k036_done actualSurfaceCupLeftDual_expansion x d n S (by k036_done B)
    have he : ∑ i, (B₁) (d₁ i) B * (B₁) A (e i) = (B₁) A B := by
      have he' := congrArg ((B₁) A) exp
      rw [map_sum] at he'
      simpa only [map_smul,smul_eq_mul] using he'
    refine Eq.trans (Finset.sum_congr rfl ?_) (he.trans (hv a b ha hb).symm)
    intro i _
    rw [hs (D i) b (hD i) hb,hv a (E i) ha (hE i),hv (D i) b (hD i) hb,eE,eD]
    rw [mul_neg,neg_neg,mul_comm]
  · have ht : (∑ i, (B₁) (d₁ i) (e i)) = (N₁ : ℚ) := by k036_done actualCupDualTrace x d n S
    have hr : -(∑ i, (B₁) (d₁ i) (e i)) = -2 := by
      rw [ht,actualSurfaceBetti1_eq_two]
      norm_num
    refine Eq.trans ?_ hr
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [hs (D i) (E i) (hD i) (hE i),hv (D i) (E i) (hD i) (hE i),eE,eD]
#print axioms middle_frame
end Knot036.Two
end
