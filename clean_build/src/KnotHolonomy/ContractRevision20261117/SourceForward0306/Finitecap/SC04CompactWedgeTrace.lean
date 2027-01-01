import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC04NativeWedgeBilinear
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC01ActualCompactQuotient

set_option maxHeartbeats 8000000
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Manifold Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC04
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.ContractRevision20261114 ActualCapComplexLinearDifferential030
open SC01 SC02 SC03

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
local notation "Forms" => capComplexSmoothSubmodule x d n hn
local notation "K" => OmegaC x d n hn
local notation "S" => retainedSupport x d n hn
local notation "Top" => actualCompactNativeTopForms x d n hn
local notation "T" => SupportedAtlasTraceData.Tplus (actualSC02 x d n hn)

def compactWedge₄ (p : Fin 5) (a : K p.val) (b : Forms (4-p.val)) : Top := by
  refine ⟨firstPairingWedge₄ x d n hn p a.val b,?_⟩
  exact a.property.of_isClosed_subset (retainedSupport_isClosed x d n hn 4 _)
    (((actualSC03 x d n hn).wedge₄_support p a.val b).trans inter_subset_left)

def compactWedgeLinear (p : Fin 5) :
    ↥(K p.val) →ₗ[ℂ] ↥(Forms (4-p.val)) →ₗ[ℂ] ↥Top :=
  LinearMap.mk₂ ℂ (compactWedge₄ x d n hn p)
    (by
      intro a b c
      apply Subtype.ext
      change nativeWedgeLinear x d n hn p (a.val+b.val) c =
        nativeWedgeLinear x d n hn p a.val c + nativeWedgeLinear x d n hn p b.val c
      rw [map_add,LinearMap.add_apply])
    (by
      intro t a b
      apply Subtype.ext
      change nativeWedgeLinear x d n hn p (t • a.val) b = t • nativeWedgeLinear x d n hn p a.val b
      rw [map_smul,LinearMap.smul_apply])
    (by
      intro a b c
      apply Subtype.ext
      change nativeWedgeLinear x d n hn p a.val (b+c) =
        nativeWedgeLinear x d n hn p a.val b + nativeWedgeLinear x d n hn p a.val c
      exact map_add _ _ _)
    (by
      intro t a b
      apply Subtype.ext
      change nativeWedgeLinear x d n hn p a.val (t • b) = t • nativeWedgeLinear x d n hn p a.val b
      exact map_smul _ _ _)

def compactWedgeTrace (p : Fin 5) :
    ↥(K p.val) →ₗ[ℂ] ↥(Forms (4-p.val)) →ₗ[ℂ] ℂ :=
  LinearMap.mk₂ ℂ (fun a b => T (compactWedgeLinear x d n hn p a b))
    (by intro a b c; rw [map_add, LinearMap.add_apply, map_add])
    (by intro t a b; rw [map_smul, LinearMap.smul_apply, map_smul])
    (by intro a b c; rw [map_add,map_add])
    (by intro t a b; rw [map_smul,map_smul])

theorem compactWedgeTrace_eval (p : Fin 5) (a : K p.val) (b : Forms (4-p.val)) :
    compactWedgeTrace x d n hn p a b = T (compactWedge₄ x d n hn p a b) := rfl

#print axioms compactWedgeTrace_eval
end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC04
