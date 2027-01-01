import K036TargetReadbacks
import KnotHolonomy.ContractRevision20261029.NativeNormalTopFormPullback
import KnotHolonomy.ContractRevision20261030.ActualRegularOriginalHighFredholm
import ColumnDiagonal
import CurvatureSums
import Mathlib.Algebra.Module.Equiv.Defs
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.Notation.Prod
import Mathlib.Analysis.Normed.Module.Multilinear.Basic
import Mathlib.Data.Sum.Basic
import Mathlib.LinearAlgebra.Multilinear.Basic
import Mathlib.Logic.Equiv.Prod
import Mathlib.Logic.Function.Basic
import Mathlib.Topology.OpenPartialHomeomorph.IsImage
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Analytic.A12
import Lean.Elab.BuiltinCommand
import Lean.Elab.Term
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Logic.Equiv.Defs
import Mathlib.MeasureTheory.Measure.Map
import P053FirstJetCoercivity
import P053IncomingAdjointReadback
import P053N12OriginalNativeCompleteness
import P053OutgoingAdjointReadback
import P037OriginalCalibratedCopyData
import P053IncomingBallChartMeasure
import P053IncomingCylinderOrientation
import P053N12CompactWeightSameQReadbacks
import P053N12OriginalActualWeightMatching
import P053ProductCoefficientReadback
import P053RefinedHodgeDescent
import P053TailChartMeasure
import OriginalProductInstances
import P053N12OriginalChannelDifferential
import P053OrientedChartMeasure
import P053RefinedCoarseSquare
import P053RefinedSignedCore
import RotationIndex
import K036ForwardSource
import P053N12OriginalCoreDefect
import K036PhysicalMixed
import CanonicalOutput
import SelectedDetection
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option debug.skipKernelTC false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2400000
set_option maxRecDepth 9600
open Set Function Filter Topology
open scoped ContDiff
namespace Knot036.SelectedOutput
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open Geometry.GG02.NormalizedFamily809 GG28Construction
open P026FullBundle P026FullFamilyGroupoid P026SelectedFamilyBundle
open P037OriginalSourceSections
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects ASDAdjoint ASDGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
open KnotHolonomy.ContractRevision20261110 SourceActualTwoCapGluing001


open Geometry.GG02 P037BandFields P037PairedSourceMetric P037Hodge P030ExactHodge
open ASDCharacteristicNumbers ASDNormalConventions P026OriginalContext
open P043RotationFullOrderedSection
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega)
  (hS : S.GeometryConditions) (hAb : EndpointIndexContracts.AbelianBoundary S)
  (anchor : Circle) (hn : 0<n) (w : P037SameWitness.Paired x d n S hn anchor)
  (pos : PositiveNormalConvention S) (hR : ReductionEndCondition S.bundle S.normalReduction)
local instance : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
variable (s : P043RotationSelectedTarget.TargetCore x d n S hS hAb anchor hn w pos hR)
local notation "P" => P026Original.ofOriginal x d n S hS hAb pos anchor hn w.Q hR
local notation "QF" => P037PairedNative.originalCoefficientFamily x d n S hn anchor w hS hAb pos hR
local notation "e" => selectedCoordinates x d n S hS hAb anchor hn w.Q.D7
local notation "HH" => originalSelectedHodge x d n S hS hAb anchor hn w.Q


local notation "zeroPart" => scalarData x d n S hS hAb anchor hn w pos hR
local notation "twoPart" => twoData x d n S hS hAb anchor hn w pos hR
local notation "target" => P043RotationSelectedTarget.TargetCore x d n S hS hAb anchor hn w pos hR
local notation "J" => Normalized809Index x d n S
local notation "chart₀" => normalized809Family x d n S hn w.Q.D7.charts.beta
local notation "idx" => w.Q.D7.charts.finite.index

def observation (i : J) (z : E4) (v : Fin 2 → E4) : AdjointModel × AdjointModel :=
  (((zeroPart) s).value i z Fin.elim0,((twoPart) s).value i z v)
local notation "observe" => observation x d n S hS hAb anchor hn w pos hR

theorem on_selected (i : w.Q.D7.native.Chart) (z : E4) (hz : z ∈ w.Q.D7.native.domain i)
    (v : Fin 2 → E4) :
    (observe) s ((idx) i) z v =
      (e i (s.1.val i z Fin.elim0), e i (s.2.val.val i z v)) := by
  have h₀ := full_zero_read x d n S hS hAb anchor hn w.Q.D7 (P).D28 (P).D29 (HH)
    s w.Q.g w.Q.D5 i z hz
  have h₂ := full_two_read x d n S hS hAb anchor hn w.Q.D7 (P).D28 (P).D29 (HH)
    s w.Q.g w.Q.D5 i z hz
  apply Prod.ext
  · k036_done (scalarData_read x d n S hS hAb anchor hn w pos hR s ((idx) i) z Fin.elim0).trans h₀
  · k036_done (twoData_read x d n S hS hAb anchor hn w pos hR s ((idx) i) z v).trans
      (congrArg (fun a : NativeAlternating 4 2 AdjointModel => a v) h₂)

theorem along_arrow {i j : J}
    (A : Arrow x d n S hn w.Q.D7.charts.beta i j) (z : E4) (hz : z ∈ A.base.source)
    (v : Fin 2 → E4) :
    (observe) s j (A.base z) (fun k => fderiv ℝ A.base z (v k)) =
      Prod.map ((QF).E A z) ((QF).E A z) ((observe) s i z v) := by
  have h₀ := ((zeroPart) s).covariant A z hz Fin.elim0
  have h₂ := ((twoPart) s).covariant A z hz v
  have h0 : (fun k : Fin 0 => fderiv ℝ A.base z (Fin.elim0 k)) = Fin.elim0 := Subsingleton.elim _ _
  have h₃ := congrArg (fun w' : Fin 0 → E4 =>
    ((zeroPart) s).value j (A.base z) w') h0.symm
  apply Prod.ext
  · k036_done h₃.trans h₀
  · k036_done h₂

private theorem pair_add {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (F₀ : V ≃ₗᵢ[ℝ] V) (p q r : V × V)
    (hp : Prod.map F₀ F₀ p = Prod.map F₀ F₀ q + Prod.map F₀ F₀ r) : p = q + r := by
  refine Prod.ext (F₀.injective ?_) (F₀.injective ?_)
  · simpa using congrArg Prod.fst hp
  · simpa using congrArg Prod.snd hp

private theorem read_pair_add {V W : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    (L : V ≃ₗᵢ[ℝ] V) (C : W ≃ₗᵢ[ℝ] V)
    {p q r : V × V} {p₀ p₂ q₀ q₂ r₀ r₂ : W}
    (hp : Prod.map L L p = (C p₀, C p₂))
    (hq : Prod.map L L q = (C q₀, C q₂))
    (hr : Prod.map L L r = (C r₀, C r₂))
    (h : p₀ = q₀ + r₀ ∧ p₂ = q₂ + r₂) : p = q + r := by
  apply pair_add L
  rw [hp, hq, hr, h.1, h.2, map_add, map_add]
  rfl

theorem propagate_add (a b : target)
    (h : ∀ i z, z ∈ w.Q.D7.native.domain i → ∀ v : Fin 2 → E4,
      s.1.val i z Fin.elim0 = a.1.val i z Fin.elim0 + b.1.val i z Fin.elim0 ∧
      s.2.val.val i z v = a.2.val.val i z v + b.2.val.val i z v)
    (i : J) (z : E4) (hz : z ∈ (chart₀ i).domain) (v : Fin 2 → E4) :
    (observe) s i z v = (observe) a i z v + (observe) b i z v := by
  have cover : ∃ (j : w.Q.D7.native.Chart) (A : Arrow x d n S hn w.Q.D7.charts.beta i ((idx) j)),
      z ∈ A.base.source :=
    P043RotationSelectedSource.sourceDomain_all x d n S hn w.Q.D7 w.Q.g w.Q.D5 i z hz
  let j := cover.choose
  let A := cover.choose_spec.choose
  have hA : z ∈ A.base.source := cover.choose_spec.choose_spec
  have hj : A.base z ∈ w.Q.D7.native.domain j := A.target (A.base.map_source hA)
  let u : Fin 2 → E4 := fun k => fderiv ℝ A.base z (v k)
  have readAt := fun c : target =>
    (along_arrow x d n S hS hAb anchor hn w pos hR c A z hA v).symm.trans
      (on_selected x d n S hS hAb anchor hn w pos hR c j (A.base z) hj u)
  k036_done read_pair_add ((QF).E A z) (e j) (readAt s) (readAt a) (readAt b)
    (h j (A.base z) hj u)

theorem observation_ext (t : target)
    (h : ∀ i z, z ∈ (chart₀ i).domain → ∀ v, (observe) s i z v = (observe) t i z v) : s = t := by
  have selectedEq := fun (i : w.Q.D7.native.Chart) (z : E4)
      (hz : z ∈ w.Q.D7.native.domain i) (v : Fin 2 → E4) =>
    (on_selected x d n S hS hAb anchor hn w pos hR s i z hz v).symm.trans
      ((h ((idx) i) z hz v).trans
        (on_selected x d n S hS hAb anchor hn w pos hR t i z hz v))
  apply Prod.ext
  · apply NativeCompactCore.ext_on
    intro i z hz
    apply ContinuousMultilinearMap.ext
    intro u
    have hu : u = Fin.elim0 := Subsingleton.elim _ _
    have he := (e i).injective (congrArg Prod.fst (selectedEq i z hz (fun _ => 0)))
    k036_done (congrArg (fun l : Fin 0 → E4 => s.1.val i z l) hu).trans
      (he.trans (congrArg (fun l : Fin 0 → E4 => t.1.val i z l) hu.symm))
  · apply Subtype.ext
    apply NativeCompactCore.ext_on
    intro i z hz
    apply ContinuousAlternatingMap.ext
    intro v
    k036_done (e i).injective (congrArg Prod.snd (selectedEq i z hz v))

#print axioms observation
#print axioms on_selected
#print axioms along_arrow
#print axioms propagate_add
#print axioms observation_ext
end Knot036.SelectedOutput
end
