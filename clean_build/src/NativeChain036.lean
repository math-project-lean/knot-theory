import FiniteBranch036
import NeutralStrip036
import OX07OrdinaryDRReadback
import OX07NativeComparison
import OX07FirstIntegration
import KernelCount036
import RestoreCore036
import PointPDE036
import SmoothHarmonic036
import FlatTargetPosting036
import FlatPostedDerivative036
import RetainedLift
import FlatSourceMatch036
import FlatClosedSourceFrame036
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
import FlatClosedTargetFrame036
import FlatBothSlices036
import CapTangentSquare
import OrdinaryProjected
import OutgoingCentre
import FlatSlots
import IncomingSlots
import OutgoingZone
import OutgoingSlots
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2200000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology CategoryTheory CategoryTheory.Limits
open scoped Topology Simplicial ContDiff
namespace Knot036.Chains
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open SC20Actual AD01Reentry1013 AD01Reentry1014 AD02Reentry1015 AD03Reentry1023 P009Relative

abbrev Simp (M : Type) [TopologicalSpace M] (n : ℕ) := (Singular (Y:=M)) _⦋n⦌
abbrev Ch (M : Type) [TopologicalSpace M] (n : ℕ) :=
  ↥(((Singular (Y:=M)).chainComplex rationalCoeff).X n)
abbrev Species (M : Type) [TopologicalSpace M] := (Singular (Y:=M)).Subcomplex

variable {M : Type} [TopologicalSpace M] {N : NativeAtlasData M} {n : ℕ}

def spl (s : Simp M n) := TopCat.toSSetObjEquiv (TopCat.of M) (Opposite.op ⦋n⦌) s
def weights (M : Type) [TopologicalSpace M] (n : ℕ) :
    Ch M n ≃ₗ[ℚ] (Simp M n →₀ ULift.{0} ℚ) :=
  SSet.chainsLinearEquivFinsupp (k:=ℚ) (Singular (Y:=M)) (ULift.{0} ℚ) n

def cell (s : Simp M n) (a : ULift.{0} ℚ) : Ch M n :=
  ((Singular (Y:=M)).ιChainComplex (R:=rationalCoeff) s).hom a

def bd (M : Type) [TopologicalSpace M] (n : ℕ) : Ch M n →ₗ[ℚ] Ch M (n-1) :=
  ((Singular (Y:=M)).chainComplex rationalCoeff |>.d n (n-1)).hom

def face (M : Type) [TopologicalSpace M] (n : ℕ) : Ch M (n+1) →ₗ[ℚ] Ch M n :=
  ((Singular (Y:=M)).chainComplex rationalCoeff |>.d (n+1) n).hom

def fits (K : Species M) (n : ℕ) : Submodule ℚ (Ch M n) :=
  ((inclusion K).f n).hom.range

abbrev onSet (U : Set M) (n : ℕ) := fits (insideSubcomplex U) n
abbrev lifted (N : NativeAtlasData M) (n : ℕ) := fits (nativeSingular N) n

def capOk (N : NativeAtlasData M) (U : Set M) (n : ℕ) : Prop :=
  ∀ c : Ch M n, c ∈ onSet U n → bd M n c ∈ lifted N (n-1) →
    ∃ b : Ch M (n+1), b ∈ onSet U (n+1) ∧ c - face M n b ∈ lifted N n

def nativeMove (N : NativeAtlasData M) (U : Set M)
    {T : TopCat.of M ⟶ TopCat.of M} (H : TopCat.Homotopy (𝟙 (TopCat.of M)) T) : Prop :=
  (∃ p : M, ∀ x ∈ U, T x = p) ∧ (∀ t x, x ∈ U → H (t,x) ∈ U) ∧
    ∀ k (s : Simp M k), (∀ z, spl s z ∈ U) → nativeSmooth N (Opposite.op ⦋k⦌) s →
      nativePrismSmooth N (P013Staircase.homotopyPrism H s)

theorem bd_cell (s : Simp M n) (q : ULift.{0} ℚ) :
    weights M n (cell s q) = Finsupp.single s q :=
  SSet.chainsLinearEquivFinsupp_ιChainComplex _ _ _

theorem bd_fits (K : Species M) {c : Ch M n} (h : c ∈ fits K n) :
    bd M n c ∈ fits K (n-1) := by
  obtain ⟨b,rfl⟩ := h
  refine ⟨((chains K).d n (n-1)).hom b,?_⟩
  exact (congrArg (fun q => ModuleCat.Hom.hom q b) ((inclusion K).comm n (n-1))).symm

theorem bd_twice (c : Ch M (n+1)) : bd M n (face M n c) = 0 := by
  exact congrArg (fun h => ModuleCat.Hom.hom h c)
    (((Singular (Y:=M)).chainComplex rationalCoeff).d_comp_d (n+1) n (n-1))

#print axioms Simp
#print axioms Ch
#print axioms Species
#print axioms spl
#print axioms weights
#print axioms cell
#print axioms bd
#print axioms face
#print axioms fits
#print axioms onSet
#print axioms lifted
#print axioms capOk
#print axioms nativeMove
#print axioms bd_cell
#print axioms bd_fits
#print axioms bd_twice
end Knot036.Chains
end
