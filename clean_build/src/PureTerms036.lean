import PatchIndex036
import TopTest036
import GridTests036
import TraceTerms036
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
local notation "om" => surfaceOmega x d n S
local notation "one₀" => cup_one (Σ₀)
local notation "N₁" => actualSurfaceBetti1 x d n S
local notation "pair₁" => fun (a b : RF (Σ₀) 1) => originalRawCupFunctional (Σ₀) 1 1 a b (uu)

local notation "T₄" => square_value x d n S
local notation "T₂" => pull_value x d n S
local notation "cr" => originalRawCrossFunctional (Σ₀) (Σ₀)

local notation "X₁" => (cr) 1 1
local notation "J" => Fin (N₁)
local notation "U₁" => (J) → RF (Σ₀) 1
local notation "test" => test_sum x d n S
local notation "hU" => cup_one_closed (Σ₀)
local notation "hΩ" => omega_cycle x d n S

theorem pure_20 (E D : U₁) (hE : ∀ i, OriginalRationalCocycle (Σ₀) 1 (E i))
    (hD : ∀ i, OriginalRationalCocycle (Σ₀) 1 (D i))
    (hm : ∀ a b : RF (Σ₀) 1, OriginalRationalCocycle (Σ₀) 1 a →
      OriginalRationalCocycle (Σ₀) 1 b →
      (∑ i, - ((pair₁) a (E i) * (pair₁) b (D i))) = (pair₁) a b)
    (a : RF (Σ₀) 2) (b : RF (Σ₀) 0) (ha : OriginalRationalCocycle (Σ₀) 2 a)
    (hb : OriginalRationalCocycle (Σ₀) 0 b) :
    (T₂) ((cr) 2 0 a b) = (test) E D ((cr) 2 0 a b) := by
  have h₂ := grid_20_20 x d n S a b (om) (one₀) ha hb (hΩ) (hU)
  have h₀ := grid_20_02 x d n S a b (one₀) (om) ha hb (hU) (hΩ)
  have h₁ (i : J) := grid_20_11 x d n S a b (E i) (D i) ha hb (hE i) (hD i)
  unfold test_sum
  rw [h₂,h₀]
  have he : ∑ i : J, (T₄) ((cr) 2 0 a b) ((X₁) (E i) (D i)) = 0 :=
    Finset.sum_eq_zero (fun i _ => h₁ i)
  rw [he,add_zero,zero_add,cup_one_right,top_swap x d n S (om) b (hΩ) hb]
  k036_done top_left_test x d n S a b ha hb

theorem pure_11 (E D : U₁) (hE : ∀ i, OriginalRationalCocycle (Σ₀) 1 (E i))
    (hD : ∀ i, OriginalRationalCocycle (Σ₀) 1 (D i))
    (hm : ∀ a b : RF (Σ₀) 1, OriginalRationalCocycle (Σ₀) 1 a →
      OriginalRationalCocycle (Σ₀) 1 b →
      (∑ i, - ((pair₁) a (E i) * (pair₁) b (D i))) = (pair₁) a b)
    (a : RF (Σ₀) 1) (b : RF (Σ₀) 1) (ha : OriginalRationalCocycle (Σ₀) 1 a)
    (hb : OriginalRationalCocycle (Σ₀) 1 b) :
    (T₂) ((cr) 1 1 a b) = (test) E D ((cr) 1 1 a b) := by
  have h₂ := grid_11_20 x d n S a b (om) (one₀) ha hb (hΩ) (hU)
  have h₀ := grid_11_02 x d n S a b (one₀) (om) ha hb (hU) (hΩ)
  have h₁ (i : J) := grid_11_11 x d n S a b (E i) (D i) ha hb (hE i) (hD i)
  unfold test_sum
  rw [h₂,h₀]
  have he : ∑ i : J, (T₄) ((cr) 1 1 a b) ((X₁) (E i) (D i)) = (pair₁) a b :=
    (Finset.sum_congr rfl (fun i _ => h₁ i)).trans (hm a b ha hb)
  rw [he,zero_add,zero_add]
  rfl

theorem pure_02 (E D : U₁) (hE : ∀ i, OriginalRationalCocycle (Σ₀) 1 (E i))
    (hD : ∀ i, OriginalRationalCocycle (Σ₀) 1 (D i))
    (hm : ∀ a b : RF (Σ₀) 1, OriginalRationalCocycle (Σ₀) 1 a →
      OriginalRationalCocycle (Σ₀) 1 b →
      (∑ i, - ((pair₁) a (E i) * (pair₁) b (D i))) = (pair₁) a b)
    (a : RF (Σ₀) 0) (b : RF (Σ₀) 2) (ha : OriginalRationalCocycle (Σ₀) 0 a)
    (hb : OriginalRationalCocycle (Σ₀) 2 b) :
    (T₂) ((cr) 0 2 a b) = (test) E D ((cr) 0 2 a b) := by
  have h₂ := grid_02_20 x d n S a b (om) (one₀) ha hb (hΩ) (hU)
  have h₀ := grid_02_02 x d n S a b (one₀) (om) ha hb (hU) (hΩ)
  have h₁ (i : J) := grid_02_11 x d n S a b (E i) (D i) ha hb (hE i) (hD i)
  unfold test_sum
  rw [h₂,h₀]
  have he : ∑ i : J, (T₄) ((cr) 0 2 a b) ((X₁) (E i) (D i)) = 0 :=
    Finset.sum_eq_zero (fun i _ => h₁ i)
  rw [he,add_zero,add_zero,cup_one_right,mul_comm,top_swap x d n S (om) a (hΩ) ha]
  k036_done (top_swap x d n S b a hb ha).trans (top_left_test x d n S b a hb ha)
#print axioms pure_20
#print axioms pure_11
#print axioms pure_02
end Knot036.Two
end
