import P040SigmaTE12Call
import P032TE05SurfaceReadback
import P032TE05CupReadback
import P032TE08CupBasisReceiver
import P032TE06OriginalPositiveProduct
import PairSign036
import SplittingColumns036
import P040NE02SignedCount
import SectionCoordinates036
import NormalCover036
import CenterDerivative036
import PostedDerivative
import OutgoingWindow
import TestRegion036
import SubtypeRoots036
import OutsideRule
import RetainedLift
import CapGapOutside
import SourceMatch
import RetainedClosedIntegral
import RetainedEndIntegral
import PhysicalControls
import OriginalSamples
import RightCapTarget
import ReverseCapBound
import CapSamples
import RankTurn
import ClosedTargetFrame
import IncomingWeighted
import IncomingProjected
import OutgoingProjected
import OutgoingWeighted
import BothSlices
import AddedData
import CapTangentSquare
import OrdinaryProjected
import OutgoingCentre
import FlatSlots
import IncomingSlots
import OutgoingZone
import OutgoingSlots

noncomputable section

set_option autoImplicit false
set_option debug.skipKernelTC false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

open CategoryTheory
open scoped TensorProduct

namespace Knot036.Two

open KnotHolonomy.FullContracts20261013 FloerObjects
open KnotHolonomy.ContractRevision20261109.SourceEndpointContracts
open KnotHolonomy.Topology.SingularLoopClass
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open TE03.PureAW TE06 TE05 TE03.OriginalSurface DG01 DG01.RationalCap

local instance (X : TopCat.{0}) (r : ℕ) :
    CoeFun (RationalFunctional X r) (fun _ => (chainComplexQ X).X r → ℚ) :=
  ⟨fun a => (fun f : (chainComplexQ X).X r →ₗ[ℚ] ℚ => ⇑f) a⟩

attribute [local implicit_reducible] SigmaTop SurfaceProduct

theorem ordinary_has_rep (X : TopCat.{0}) (p : ℕ) (a : actualOrdinaryCohomology X p) :
    ∃ (f : RationalFunctional X p) (hf : OriginalRationalCocycle X p f),
      ordinaryClassOfRationalCocycle X p f hf = a := by
  let D := (chainComplexQ X).linearYonedaObj ℚ coeff
  obtain ⟨g, hg, hClass⟩ := D.exists_homologyπ_moduleCatCyclesMk_eq (p + 1) (by simp)
    (show D.homology p from a)
  let z : D.cycles p := D.moduleCatCyclesMk g (p + 1) (by simp) hg
  let f := ordinaryCocycleFunctional X p z
  have hf : OriginalRationalCocycle X p f := ordinaryCocycleFunctional_closed X p z
  refine ⟨f, hf, ?_⟩
  have hRep : ordinaryRationalCocycleCycle X p f hf = z := by
    apply D.moduleCat_iCycles_injective p
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro t
    apply (originalCoefficientEquiv.{0}).injective
    k036_done congrArg (fun u : RationalFunctional X p => u t) (ordinaryRationalCocycleCycle_functional X p f hf)
  change (D.homologyπ p).hom (ordinaryRationalCocycleCycle X p f hf) = a
  rw [hRep]
  exact hClass

private theorem tensor_induction {A B V : Type*}
    [AddCommGroup A] [Module ℚ A] [AddCommGroup B] [Module ℚ B]
    [AddCommGroup V] [Module ℚ V] (P : V → Prop) (F : A ⊗[ℚ] B →ₗ[ℚ] V)
    (zero : P 0) (add : ∀ a b, P a → P b → P (a + b))
    (pure : ∀ a b, P (F (a ⊗ₜ[ℚ] b))) (t : A ⊗[ℚ] B) : P (F t) := by
  refine TensorProduct.induction_on (motive := fun w => P (F w)) t ?_ pure ?_
  · rw [map_zero]
    exact zero
  · intro a b ha hb
    rw [map_add]
    exact add _ _ ha hb

universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega)

local notation "Σ₀" => SigmaTop x d n S

theorem pure_induction (P : actualOrdinaryCohomology (SurfaceProduct x d n S) 2 → Prop)
    (zero : P 0) (add : ∀ a b, P a → P b → P (a + b))
    (h20 : ∀ (a : RationalFunctional (Σ₀) 2) (b : RationalFunctional (Σ₀) 0)
      (ha : OriginalRationalCocycle (Σ₀) 2 a) (hb : OriginalRationalCocycle (Σ₀) 0 b),
      P (ordinaryClassOfRationalCocycle _ 2 (originalRawCrossFunctional (Σ₀) (Σ₀) 2 0 a b)
        (originalRawCross_is_cocycle _ _ _ _ a b ha hb)))
    (h11 : ∀ (a b : RationalFunctional (Σ₀) 1)
      (ha : OriginalRationalCocycle (Σ₀) 1 a) (hb : OriginalRationalCocycle (Σ₀) 1 b),
      P (ordinaryClassOfRationalCocycle _ 2 (originalRawCrossFunctional (Σ₀) (Σ₀) 1 1 a b)
        (originalRawCross_is_cocycle _ _ _ _ a b ha hb)))
    (h02 : ∀ (a : RationalFunctional (Σ₀) 0) (b : RationalFunctional (Σ₀) 2)
      (ha : OriginalRationalCocycle (Σ₀) 0 a) (hb : OriginalRationalCocycle (Σ₀) 2 b),
      P (ordinaryClassOfRationalCocycle _ 2 (originalRawCrossFunctional (Σ₀) (Σ₀) 0 2 a b)
        (originalRawCross_is_cocycle _ _ _ _ a b ha hb))) :
    ∀ c, P c := by
  let H (p : ℕ) := (actualOrdinaryCohomology (Σ₀) p : Type)
  let T20 := H 2 ⊗[ℚ] H 0
  let T11 := H 1 ⊗[ℚ] H 1
  let T02 := H 0 ⊗[ℚ] H 2
  let V := (actualOrdinaryCohomology (SurfaceProduct x d n S) 2 : Type)
  let E : (T20 × (T11 × T02)) ≃ₗ[ℚ] V := actualOrdinaryTwoCrossProduct x d n S
  let F20 : T20 →ₗ[ℚ] V := E.toLinearMap.comp (LinearMap.inl ℚ T20 (T11 × T02))
  let F11 : T11 →ₗ[ℚ] V := E.toLinearMap.comp
    ((LinearMap.inr ℚ T20 (T11 × T02)).comp (LinearMap.inl ℚ T11 T02))
  let F02 : T02 →ₗ[ℚ] V := E.toLinearMap.comp
    ((LinearMap.inr ℚ T20 (T11 × T02)).comp (LinearMap.inr ℚ T11 T02))
  have hPure20 (a : H 2) (b : H 0) : P (F20 (a ⊗ₜ[ℚ] b)) := by
    obtain ⟨a', ha, rfl⟩ := ordinary_has_rep (Σ₀) 2 a
    obtain ⟨b', hb, rfl⟩ := ordinary_has_rep (Σ₀) 0 b
    k036_done Eq.mpr (congrArg P (actualOrdinaryTwoCrossProduct_raw_20 x d n S a' b' ha hb))
      (h20 a' b' ha hb)
  have hPure11 (a b : H 1) : P (F11 (a ⊗ₜ[ℚ] b)) := by
    obtain ⟨a', ha, rfl⟩ := ordinary_has_rep (Σ₀) 1 a
    obtain ⟨b', hb, rfl⟩ := ordinary_has_rep (Σ₀) 1 b
    k036_done Eq.mpr (congrArg P (actualOrdinaryTwoCrossProduct_raw_11 x d n S a' b' ha hb))
      (h11 a' b' ha hb)
  have hPure02 (a : H 0) (b : H 2) : P (F02 (a ⊗ₜ[ℚ] b)) := by
    obtain ⟨a', ha, rfl⟩ := ordinary_has_rep (Σ₀) 0 a
    obtain ⟨b', hb, rfl⟩ := ordinary_has_rep (Σ₀) 2 b
    k036_done Eq.mpr (congrArg P (actualOrdinaryTwoCrossProduct_raw_02 x d n S a' b' ha hb))
      (h02 a' b' ha hb)
  intro c
  obtain ⟨⟨w20, w11, w02⟩, rfl⟩ := E.surjective c
  have hSplit : ((w20, w11, w02) : T20 × (T11 × T02)) =
      (w20, 0, 0) + (0, w11, 0) + (0, 0, w02) := by simp
  have hSum : E (w20, w11, w02) = F20 w20 + F11 w11 + F02 w02 := by
    calc
      _ = E ((w20, 0, 0) + (0, w11, 0) + (0, 0, w02)) := congrArg E hSplit
      _ = _ := by simp only [map_add] <;> rfl
  rw [hSum]
  exact add _ _ (add _ _
    (tensor_induction P F20 zero add hPure20 w20) (tensor_induction P F11 zero add hPure11 w11))
    (tensor_induction P F02 zero add hPure02 w02)

#print axioms ordinary_has_rep
#print axioms pure_induction

end Knot036.Two
