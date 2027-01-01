import K036IncomingDeep
import K036OutgoingDeep
import K036OriginalDiagonal
import K036OutgoingMixed
import K036CapDiagonalIncoming
import K036CapDiagonalOutgoing
import K036SourceExtensionality
import K036CompactDiagonal
import EvalT036
import TwoGauge036
import AbsRead036
import TopLine036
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

theorem anchored_top (a : RF (Σ₀) 2) (ha : OriginalRationalCocycle (Σ₀) 2 a) :
    let V : RF (Σ₀) 2 := (om)
    OriginalCohomologous (Σ₀) 2 a ((a (uu)) • V) := by
  let V : RF (Σ₀) 2 := (om)
  have hv : OriginalRationalCocycle (Σ₀) 2 V := omega_cycle x d n S
  have ho : V (uu) = 1 := omega_read x d n S
  have hz : repr_two (Σ₀) V hv ≠ 0 := by
    intro h
    have he := h.trans (repr_zero (Σ₀)).symm
    have hh := class_equivalence (Σ₀) V 0 hv (cy_zero _) he
    have ev : V (uu) = 0 := by
      k036_done cohomologous_eval_on_closed (Σ₀) 1 V (0 : RF (Σ₀) 2) hh (uu) (surfaceRepresentative_closed x d n S)
    exact one_ne_zero (ho.symm.trans ev)
  obtain ⟨r,hr⟩ := span_top (surface_top_line x d n S) _ (repr_two (Σ₀) a ha) hz
  have he := hr.trans (repr_scale (Σ₀) V hv r).symm
  have hh := class_equivalence (Σ₀) a (r • V) ha (cy_scale (Σ₀) V hv r) he
  have ev : a (uu) = (r • V) (uu) :=
    cohomologous_eval_on_closed (Σ₀) 1 a (r • V) hh (uu) (surfaceRepresentative_closed x d n S)
  rw [LinearMap.smul_apply,ho,smul_eq_mul,mul_one] at ev
  rw [ev]
  exact hh

theorem top_left_test (a : RF (Σ₀) 2) (b : RF (Σ₀) 0)
    (ha : OriginalRationalCocycle (Σ₀) 2 a) (hb : OriginalRationalCocycle (Σ₀) 0 b) :
    originalRawCupFunctional (Σ₀) 2 0 a b (uu) =
      a (uu) * originalRawCupFunctional (Σ₀) 2 0 (om) b (uu) := by
  let V : RF (Σ₀) 2 := (om)
  let r := a (uu)
  let L : RF (Σ₀) 2 →ₗ[ℚ] RF (Σ₀) 2 := originalRawCupAt_leftLinear (Σ₀) 2 ⟨(2,0),rfl⟩ b
  have hc := originalRawCupAt_cohomologous_left (Σ₀) 2 ⟨(2,0),rfl⟩ a (r • V) b
    (anchored_top x d n S a ha) hb
  have he : L a (uu) = L (r • V) (uu) :=
    cohomologous_eval_on_closed (Σ₀) 1 _ _ hc (uu) (surfaceRepresentative_closed x d n S)
  rw [map_smul,LinearMap.smul_apply,smul_eq_mul] at he
  k036_done he

theorem top_swap (a : RF (Σ₀) 2) (b : RF (Σ₀) 0)
    (ha : OriginalRationalCocycle (Σ₀) 2 a) (hb : OriginalRationalCocycle (Σ₀) 0 b) :
    originalRawCupFunctional (Σ₀) 0 2 b a (uu) =
      originalRawCupFunctional (Σ₀) 2 0 a b (uu) := by
  let L : RF (Σ₀) 2 := originalRawCupFunctional (Σ₀) 2 0 a b
  have h : OriginalCohomologous (Σ₀) 2 (originalRawCupFunctional (Σ₀) 0 2 b a)
      (((-1:ℤ)^(2*0:ℕ)) • L) := by
    k036_done originalRawCupAt_cohomologous_reversal (Σ₀) 2 ⟨(2,0),rfl⟩ a b ha hb
  have h1 : (-1:ℤ)^(2*0:ℕ) = 1 := by norm_num
  rw [h1,one_zsmul] at h
  k036_done cohomologous_eval_on_closed (Σ₀) 1 _ _ h (uu) (surfaceRepresentative_closed x d n S)
#print axioms anchored_top
#print axioms top_left_test
#print axioms top_swap
end Knot036.Two
end
