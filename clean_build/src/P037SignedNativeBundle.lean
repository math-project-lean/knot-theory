import P037NativeFlatCoefficient

/-! The actual trivial native bundle carries the original nontrivial global
finite representation. The local order-one chart action and the global
positive deck action are distinct structures. Every global deck label acts
by the original Cartan/LOWER isometry, and componentwise d is natural under
that constant coefficient action and every smooth native base change. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxHeartbeats 500000
open Set Function Filter
open scoped ContDiff Topology BigOperators

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P037OriginalFlat
open Geometry Geometry.GG26CanonicalFibre Geometry.GG17
open GG28Construction GG29Construction
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.ContractRevision20261020 NativeEndParameterGeometry PositiveWeightSupply
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism

universe u v
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) {n : ℕ}
  (S : ASDSetup.Raw.{u} d.disk n x.omega) [NeZero n]
  (hS : S.GeometryConditions) (hAb : AbelianBoundary S) (anchor : Circle)
  (D26 : GG26Data x d S hS hAb anchor)

/-- Literal full-native total space, with its product topology. -/
abbrev NativeTotalSpace (M : Type v) := M × InitialFibre x d S hS hAb anchor

variable {M : Type v} [TopologicalSpace M]

/-- Positive finite deck on the total bundle, using the actual base deck. -/
def totalDeck (base : ZMod n → M ≃ₜ M) (k : ZMod n) :
    NativeTotalSpace x d S hS hAb anchor M ≃ₜ NativeTotalSpace x d S hS hAb anchor M :=
  (base k).prodCongr (signedTransport x d S hS hAb anchor D26 k).toHomeomorph

theorem totalDeck_base (base : ZMod n → M ≃ₜ M) (k : ZMod n)
    (z : NativeTotalSpace x d S hS hAb anchor M) :
    (totalDeck x d S hS hAb anchor D26 base k z).1 = base k z.1 := rfl

theorem totalDeck_coefficient (base : ZMod n → M ≃ₜ M) (k : ZMod n)
    (z : NativeTotalSpace x d S hS hAb anchor M) :
    (totalDeck x d S hS hAb anchor D26 base k z).2 =
      signedTransport x d S hS hAb anchor D26 k z.2 := rfl

theorem totalDeck_zero (base : ZMod n → M ≃ₜ M)
    (hzero : ∀ p : M, base 0 p = p)
    (z : NativeTotalSpace x d S hS hAb anchor M) :
    totalDeck x d S hS hAb anchor D26 base 0 z = z := by
  apply Prod.ext
  · exact hzero z.1
  · exact signedTransport_zero x d S hS hAb anchor D26 z.2

theorem totalDeck_add (base : ZMod n → M ≃ₜ M)
    (hadd : ∀ k l p, base (k+l) p = base k (base l p))
    (k l : ZMod n) (z : NativeTotalSpace x d S hS hAb anchor M) :
    totalDeck x d S hS hAb anchor D26 base (k+l) z =
      totalDeck x d S hS hAb anchor D26 base k
        (totalDeck x d S hS hAb anchor D26 base l z) := by
  apply Prod.ext
  · exact hadd k l z.1
  · exact signedTransport_add x d S hS hAb anchor D26 k l z.2

/-- The actual signed coefficient applies exactly once to the form value. -/
def signedFormMap (m q : ℕ) (k : ZMod n)
    (eta : NativeAlternating m q (InitialFibre x d S hS hAb anchor)) :
    NativeAlternating m q (InitialFibre x d S hS hAb anchor) :=
  (signedTransport x d S hS hAb anchor D26 k).toContinuousLinearMap.compContinuousAlternatingMap eta

theorem signedFormMap_all_slots (m q : ℕ) (k : ZMod n)
    (eta : NativeAlternating m q (InitialFibre x d S hS hAb anchor))
    (w : Fin q → NativeE m) :
    signedFormMap x d S hS hAb anchor D26 m q k eta w =
      signedTransport x d S hS hAb anchor D26 k (eta w) := rfl

section Calculus
variable {E F W Z : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- d commutes with a constant coefficient map, in every degree. -/
theorem extDeriv_coefficient {q : ℕ} (L : W →L[ℝ] Z)
    (eta : E → E [⋀^Fin q]→L[ℝ] W) (z : E)
    (heta : DifferentiableAt ℝ eta z) :
    extDeriv (fun y => L.compContinuousAlternatingMap (eta y)) z =
      L.compContinuousAlternatingMap (extDeriv eta z) := by
  let C : (E [⋀^Fin q]→L[ℝ] W) →L[ℝ] (E [⋀^Fin q]→L[ℝ] Z) :=
    (ContinuousLinearMap.compContinuousAlternatingMapCLM ℝ E W Z (Fin q)) L
  have hC : DifferentiableAt ℝ (fun y => L.compContinuousAlternatingMap (eta y)) z :=
    C.differentiableAt.comp z heta
  have hd : fderiv ℝ (fun y => L.compContinuousAlternatingMap (eta y)) z =
      C.comp (fderiv ℝ eta z) := (C.hasFDerivAt.comp z heta.hasFDerivAt).fderiv
  unfold extDeriv
  rw [hd]
  ext w
  simp [ContinuousAlternatingMap.alternatizeUncurryFin_apply, C, map_sum]

/-- The full base derivative is used in every tangent slot before the one
coefficient action. This is genuine naturality, with no flatness premise. -/
theorem extDeriv_signed_pullback {q : ℕ} (L : W →L[ℝ] Z)
    (eta : F → F [⋀^Fin q]→L[ℝ] W) (f : E → F) (z : E)
    (heta : ContDiffAt ℝ ∞ eta (f z)) (hf : ContDiffAt ℝ ∞ f z) :
    extDeriv (fun y => L.compContinuousAlternatingMap
      ((eta (f y)).compContinuousLinearMap (fderiv ℝ f y))) z =
      L.compContinuousAlternatingMap
        ((extDeriv eta (f z)).compContinuousLinearMap (fderiv ℝ f z)) := by
  have hdf : DifferentiableAt ℝ (fderiv ℝ f) z :=
    (hf.fderiv_right (m := 1) (by simp)).differentiableAt (by simp)
  have hp : DifferentiableAt ℝ
      (fun y => (eta (f y)).compContinuousLinearMap (fderiv ℝ f y)) z :=
    ((heta.differentiableAt (by simp)).comp z
      (hf.differentiableAt (by simp))).continuousAlternatingMapCompContinuousLinearMap hdf
  rw [extDeriv_coefficient L _ z hp,
    extDeriv_pullback (heta.differentiableAt (by simp)) hf (by simp)]

end Calculus

/-- The original LOWER-rho action commutes with d, not just with a renamed
scalar proxy, and keeps every true native covariant slot. -/
theorem original_signed_d_natural (m q : ℕ) (k : ZMod n)
    (eta : NativeE m → NativeAlternating m q (InitialFibre x d S hS hAb anchor))
    (f : NativeE m → NativeE m) (z : NativeE m)
    (heta : ContDiffAt ℝ ∞ eta (f z)) (hf : ContDiffAt ℝ ∞ f z) :
    extDeriv (fun y => signedFormMap x d S hS hAb anchor D26 m q k
      ((eta (f y)).compContinuousLinearMap (fderiv ℝ f y))) z =
      signedFormMap x d S hS hAb anchor D26 m (q+1) k
        ((extDeriv eta (f z)).compContinuousLinearMap (fderiv ℝ f z)) :=
  extDeriv_signed_pullback (signedTransport x d S hS hAb anchor D26 k).toContinuousLinearMap
    eta f z heta hf

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P037OriginalFlat
