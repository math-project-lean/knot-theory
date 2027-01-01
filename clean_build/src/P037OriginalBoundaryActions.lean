import P037FiniteDeckSmooth
import P037ActualCylinderNativeAtlases
import GG39bOutgoingBoundaryDeckSmooth

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096
open Set Function Filter Topology Manifold
open scoped Topology Manifold ContDiff

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P037OriginalFlat

def homeomorphOfPeriod {M : Type*} [TopologicalSpace M] (f : M → M) (hf : Continuous f)
    (n : ℕ) (hn : 0 < n) (period : ∀ p, f^[n] p = p) : M ≃ₜ M where
  toFun := f
  invFun := f^[n-1]
  left_inv p := by
    have he : (n-1).succ = n := by omega
    calc
      f^[n-1] (f p) = f^[(n-1).succ] p := (Function.iterate_succ_apply f (n-1) p).symm
      _ = p := by rw [he]; exact period p
  right_inv p := by
    have he : (n-1).succ = n := by omega
    calc
      f (f^[n-1] p) = f^[(n-1).succ] p := (Function.iterate_succ_apply' f (n-1) p).symm
      _ = p := by rw [he]; exact period p
  continuous_toFun := hf
  continuous_invFun := hf.iterate _

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P037OriginalFlat

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P037ActualNative
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry
open Geometry.GG41 GG41Original GG41Product P037OriginalFlat GG39bActualDeck
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects ASDAdjoint
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceActualCapSphereRegularity

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)

def outgoingBoundaryPositive : OutgoingBoundary x d n ≃ₜ OutgoingBoundary x d n := by
  letI := outgoingBoundaryChartedSpace x d n hn
  exact homeomorphOfPeriod (outgoingPositive x d n hn)
    (outgoingPositive_smooth x d n hn).continuous n hn (outgoingPositive_period x d n hn)

theorem outgoingBoundaryPositive_value (y : OutgoingBoundary x d n) :
    outgoingBoundaryPositive x d n hn y = outgoingPositive x d n hn y := rfl

def outgoingCylinderPositive : OutgoingCylinder x d n ≃ₜ OutgoingCylinder x d n :=
  (outgoingBoundaryPositive x d n hn).prodCongr (Homeomorph.refl ℝ)

theorem outgoingCylinderPositive_period (p : OutgoingCylinder x d n) :
    (outgoingCylinderPositive x d n hn)^[n] p = p := by
  apply Prod.ext
  · exact ((show Semiconj (Prod.fst : OutgoingCylinder x d n → OutgoingBoundary x d n)
        (outgoingCylinderPositive x d n hn) (outgoingPositive x d n hn) from fun _ => rfl).iterate_right n p).trans (outgoingPositive_period x d n hn p.1)
  · have h := (show Semiconj (Prod.snd : OutgoingCylinder x d n → ℝ)
        (outgoingCylinderPositive x d n hn) id from fun _ => rfl).iterate_right n p
    simpa using h

def incomingBoundaryPositive (n : ℕ) : IncomingBoundary ≃ₜ IncomingBoundary :=
  incomingNativeSphereRotation (deckCircle n 1)

def incomingCylinderPositive (n : ℕ) : IncomingCylinder ≃ₜ IncomingCylinder :=
  (incomingBoundaryPositive n).prodCongr (Homeomorph.refl ℝ)

theorem incomingCylinderPositive_period (n : ℕ) (hn : 0 < n) (p : IncomingCylinder) :
    (incomingCylinderPositive n)^[n] p = p := by
  apply Prod.ext
  · exact ((show Semiconj (Prod.fst : IncomingCylinder → IncomingBoundary)
        (incomingCylinderPositive n) (incomingPositive n) from fun _ => rfl).iterate_right n p).trans (incomingPositive_period n hn p.1)
  · have h := (show Semiconj (Prod.snd : IncomingCylinder → ℝ)
        (incomingCylinderPositive n) id from fun _ => rfl).iterate_right n p
    simpa using h

variable [NeZero n]

def outgoingBoundaryFiniteDiffeomorph (k : ZMod n) :
    letI := outgoingBoundaryChartedSpace x d n hn
    Diffeomorph 𝓘(ℝ,BoundaryCoord) 𝓘(ℝ,BoundaryCoord)
      (OutgoingBoundary x d n) (OutgoingBoundary x d n) ∞ := by
  letI := outgoingBoundaryChartedSpace x d n hn
  exact nativeFiniteDiffeomorph 𝓘(ℝ,BoundaryCoord) (outgoingBoundaryPositive x d n hn)
    (outgoingPositive_smooth x d n hn) (outgoingPositive_period x d n hn) k

def outgoingCylinderFiniteDiffeomorph (k : ZMod n) :
    letI := outgoingBoundaryChartedSpace x d n hn
    Diffeomorph OutgoingNativeProductModel OutgoingNativeProductModel
      (OutgoingCylinder x d n) (OutgoingCylinder x d n) ∞ := by
  letI := outgoingBoundaryChartedSpace x d n hn
  exact nativeFiniteDiffeomorph OutgoingNativeProductModel (outgoingCylinderPositive x d n hn)
    ((outgoingPositive_smooth x d n hn).prodMap contMDiff_id)
    (outgoingCylinderPositive_period x d n hn) k

def incomingBoundaryFiniteDiffeomorph (n : ℕ) [NeZero n] (k : ZMod n) :
    Diffeomorph (𝓡 3) (𝓡 3) IncomingBoundary IncomingBoundary ∞ :=
  nativeFiniteDiffeomorph (𝓡 3) (incomingBoundaryPositive n)
    (incomingPositive_smooth n) (incomingPositive_period n (NeZero.pos n)) k

def incomingCylinderFiniteDiffeomorph (n : ℕ) [NeZero n] (k : ZMod n) :
    Diffeomorph SphereTimeModel SphereTimeModel IncomingCylinder IncomingCylinder ∞ :=
  nativeFiniteDiffeomorph SphereTimeModel (incomingCylinderPositive n)
    ((incomingPositive_smooth n).prodMap contMDiff_id)
    (incomingCylinderPositive_period n (NeZero.pos n)) k

theorem incomingCylinderFinite_clock (n : ℕ) [NeZero n] (k : ZMod n) (p : IncomingCylinder) :
    (incomingCylinderFiniteDiffeomorph n k p).2 = p.2 := by
  change (nativeFiniteDeck (incomingCylinderPositive n) k p).2 = p.2
  rw [nativeFiniteDeck,nativeIterateHomeomorph_apply]
  have h := (show Semiconj (Prod.snd : IncomingCylinder → ℝ) (incomingCylinderPositive n) id
    from fun _ => rfl).iterate_right k.val p
  simpa using h

theorem outgoingCylinderFinite_clock (k : ZMod n) (p : OutgoingCylinder x d n) :
    letI := outgoingBoundaryChartedSpace x d n hn
    (outgoingCylinderFiniteDiffeomorph x d n hn k p).2 = p.2 := by
  letI := outgoingBoundaryChartedSpace x d n hn
  change (nativeFiniteDeck (outgoingCylinderPositive x d n hn) k p).2 = p.2
  rw [nativeFiniteDeck,nativeIterateHomeomorph_apply]
  have h := (show Semiconj (Prod.snd : OutgoingCylinder x d n → ℝ)
    (outgoingCylinderPositive x d n hn) id from fun _ => rfl).iterate_right k.val p
  simpa using h

#print axioms outgoingCylinderFiniteDiffeomorph
#print axioms incomingCylinderFiniteDiffeomorph
#print axioms outgoingBoundaryFiniteDiffeomorph
#print axioms incomingBoundaryFiniteDiffeomorph
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P037ActualNative
