import K036GapAlgebra
import K036CylinderAlgebra
import TraceInduction036
import PureTerms036
import AtlasFrame036
import TestTrace036

universe uRaw36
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
local notation "P₀" => SurfaceProduct x d n S
local notation "uu" => surfaceRepresentative x d n S
local notation "om" => surfaceOmega x d n S
local notation "one₀" => cup_one (Σ₀)
local notation "N₁" => actualSurfaceBetti1 x d n S
local notation "pair₁" => fun (a b : RF (Σ₀) 1) => originalRawCupFunctional (Σ₀) 1 1 a b (uu)

local notation "T₂" => pull_value x d n S

local notation "J" => Fin (N₁)
local notation "U₁" => (J) → RF (Σ₀) 1
local notation "test" => test_sum x d n S
local notation "hU" => cup_one_closed (Σ₀)
local notation "hΩ" => omega_cycle x d n S

theorem trace_formula (E D : U₁) (hE : ∀ i, OriginalRationalCocycle (Σ₀) 1 (E i))
    (hD : ∀ i, OriginalRationalCocycle (Σ₀) 1 (D i))
    (hm : ∀ a b : RF (Σ₀) 1, OriginalRationalCocycle (Σ₀) 1 a →
      OriginalRationalCocycle (Σ₀) 1 b →
      (∑ i, - ((pair₁) a (E i) * (pair₁) b (D i))) = (pair₁) a b)
    (F : RF (P₀) 2) (hF : OriginalRationalCocycle (P₀) 2 F) :
    (T₂) F = (test) E D F := by
  refine trace_induct x d n S (fun G => (T₂) G = (test) E D G)
    ?_ ?_ ?_ (pure_20 x d n S E D hE hD hm) (pure_11 x d n S E D hE hD hm)
    (pure_02 x d n S E D hE hD hm) F hF
  · have h := test_plus x d n S E D 0 0
    rw [zero_add] at h
    have hz : (test) E D 0 = 0 := by linarith
    rw [hz]
    rfl
  · intro G H e f
    rw [pull_plus,test_plus,e,f]
  · intro G H he hG
    exact (pull_same x d n S G H he).symm.trans
      (hG.trans (test_same x d n S E D hE hD G H he))
end Knot036.Two
end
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
  (S : ASDSetup.Raw.{uRaw36} d.disk n x.omega)
local notation "Σ₀" => SigmaTop x d n S
local notation "P₀" => SurfaceProduct x d n S
local notation "om" => surfaceOmega x d n S
local notation "one₀" => cup_one (Σ₀)


local notation "test" => test_sum x d n S
local notation "hU" => cup_one_closed (Σ₀)
local notation "hΩ" => omega_cycle x d n S

theorem euler_trace : diagonal_number x d n S = 0 := by
  obtain ⟨E,D,hE,hD,hm,ht⟩ := middle_frame x d n S
  let F : RF (P₀) 2 := desc_delta x d n S
  have he : (test) E D F = 0 := by
    refine trace_on_delta x d n S E D hE hD ht F ?_ ?_ ?_
    · k036_done te_test_20 x d n S (om) (one₀) (hΩ) (hU)
    · k036_done te_test_02 x d n S (one₀) (om) (hU) (hΩ)
    · intro i
      k036_done te_test_11 x d n S (E i) (D i) (hE i) (hD i)
  exact (diagonal_read x d n S).trans
    ((trace_formula x d n S E D hE hD hm F (desc_delta_closed x d n S)).trans he)

#print axioms trace_formula
#print axioms euler_trace
end Knot036.Two
end
