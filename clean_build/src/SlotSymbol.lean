import WeightedMass
import SevenErrors
import TwoEndTests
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
import K036ForwardSource
import P053N12OriginalCoreDefect
import PhysicalTrace
import OrdinaryStar
import FullEndStar
import K036PhysicalMixed
import AddedStar
import LeftCapRead
import PostedReturn
import TargetOffCap
import GlobalOrderedBack
import SourceOffCap
import LocalTargetBack
import NativeTargetBack
import OriginalPhysicalProjection
import OldCylinderDual
import CanonicalOutput
import RightIntegral
import SelectedDetection
import RegularCut
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option quotPrecheck false
set_option maxHeartbeats 1880000
set_option maxRecDepth 10400
set_option synthInstance.maxHeartbeats 245000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
open Set Filter
open scoped Topology ContDiff BigOperators RealInnerProductSpace InnerProductSpace

namespace Knot036.Cutoff
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open NativeFiniteJets NativePositiveWeights NativeInvariantSmoothing P036OriginalTargetDensity
open P043NativeTensorAlgebra
open P053N12OriginalChannelDifferential P043ChannelMeasureTransport

variable {M : Type*} [TopologicalSpace M] [T2Space M] {A : NativeAtlasData M}
  {V : A.Chart → Type*} [∀ i, NormedAddCommGroup (V i)] [∀ i, InnerProductSpace ℝ (V i)]
  (C : LocalConnectionCoefficients A V)
  (g : NativeMetricData A) (H : NativeHodgeTwoData A V) (j : A.Chart) (y : A.Model)
local notation "One" => NativeOrdered A.dimension 1 (V j)
local notation "Two" => NativeOrdered A.dimension 2 (V j)
local notation "Alt" => NativeAlternating A.dimension 2 (V j)
local notation "eval2" => (Fin 2 → A.Model) → (V j × V j)
local notation "e" => Geometry.GG37.nativeMetricFrame A g j y

def SlotSymbol (T : V j × Alt) (b : eval2) (ξ : A.Model →L[ℝ] ℝ) (m : ℝ) : Prop :=
  ∃ a : One,
    (∀ v, (T.1,T.2 v) - b v =
      let t := sym g H j y ξ a
      (t.1,t.2 v)) ∧ coefficientEnergy (e) a = m

theorem coefficient_zero {X W : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup W] [NormedSpace ℝ W] {d r : ℕ}
    (Γ : X → X →L[ℝ] X →L[ℝ] X) (B : X → X →L[ℝ] W →L[ℝ] W)
    (f : X → ContinuousMultilinearMap ℝ (fun _ : Fin r => X) W) (u : Fin d → X) (z : X) :
    coefficientEnergy u (f z) = jetEnergy Γ B f 0 u z := by
  simp only [jetEnergy, Nat.zero_add, Finset.sum_range_one] <;> rfl

theorem slot_pair (hy : y ∈ A.domain j) (a : One) :
    coefficientEnergy (e) a = nativeOrderedPairing (V:=V) g j y a a := by
  refine Eq.trans ?_ (pairing_in_any_actual_orthonormalFrame (V:=V) g j y (e)
    (Geometry.GG37.nativeMetricFrame_orthonormal A g j y hy) a a)
  unfold coefficientEnergy
  apply Finset.sum_congr rfl
  intro σ _
  exact (real_inner_self_eq_norm_sq _).symm

theorem cut_slots
    (k : A.Model → ℝ) (hf : DifferentiableAt ℝ k y) (hpos : ∀ z, 0 ≤ k z)
    (r b : A.Model → One) (a : One) (T : eval2) (w t : ℝ)
    (ht : 0 < t) (hw : k y ≠ 0 → w = t)
    (hb : DifferentiableAt ℝ b y) (ha : b y = t • a) (he : r =ᶠ[𝓝 y] fun z => k z • b z)
    (hT : ∀ v, T v = k y • (let P := project g H j y (t⁻¹ • orderedCovariantTensor C j b y); (P.1,P.2 v)))
    (m : ℝ) (hm : coefficientEnergy (e) a = m) :
    SlotSymbol g H j y (project g H j y (w⁻¹ • orderedCovariantTensor C j r y))
      T (fderiv ℝ k y) m := by
  refine ⟨a,?_,hm⟩
  have hjet : w⁻¹ • orderedCovariantTensor C j r y -
        k y • t⁻¹ • orderedCovariantTensor C j b y = firstProduct (fderiv ℝ k y) a := by
    by_cases h : k y = 0
    · rw [covariant_germ C j hf hb r he,h,zero_smul,zero_add,zero_smul,sub_zero]
      apply ContinuousMultilinearMap.ext
      intro v
      rw [ContinuousMultilinearMap.smul_apply,firstProduct_apply,firstProduct_apply,
        inactive_product k _ y hpos h,inactive_product k _ y hpos h,smul_zero]
    · rw [hw h]
      exact weighted_covariant_gap C j hf hb r he t ht a ha
  have h := congrArg (project g H j y) hjet
  rw [map_sub,map_smul (project g H j y) (k y)] at h
  intro v
  rw [hT]
  exact congrArg (fun q : V j × Alt => (q.1,q.2 v)) h

theorem on_local_slots
    (k : A.Model → ℝ) (hf : DifferentiableAt ℝ k y) (hpos : ∀ z, 0 ≤ k z)
    (r u b : A.Model → One) (T : eval2) (w t : A.Model → ℝ)
    (ht : 0 < t y) (hw : ∀ᶠ z in 𝓝 y, k z ≠ 0 → w z = t z)
    (hb : DifferentiableAt ℝ b y)
    (ha : ∀ᶠ z in 𝓝 y, b z = t z • u z)
    (he : ∀ᶠ z in 𝓝 y, r z = w z • k z • u z)
    (a₀ : NativeOrdered A.dimension 0 (V j)) (a₂ : Two)
    (hT : ∀ v, T v = k y • (a₀ Fin.elim0, a₂ v))
    (hp : let P := project g H j y ((t y)⁻¹ • P043NativeTensorAlgebra.jet (C.christoffel j) (C.coefficient j) b 1 y); P.1 = a₀ Fin.elim0 ∧ ∀ v, P.2 v = a₂ v)
    (m : ℝ) (hm : jetEnergy (C.christoffel j) (C.coefficient j) u 0 (e) y = m) :
    SlotSymbol g H j y (project g H j y ((w y)⁻¹ • orderedCovariantTensor C j r y))
      T (fderiv ℝ k y) m := by
  refine cut_slots C g H j y k hf hpos r b (u y) T (w y) (t y) ht hw.self_of_nhds hb
    ha.self_of_nhds ?_ ?_ m ((coefficient_zero _ _ u (e) y).trans hm)
  · filter_upwards [hw,ha,he] with z hz hh hr
    rw [hr,hh,smul_comm (w z) (k z)]
    by_cases h : k z = 0
    · rw [h,zero_smul,zero_smul]
    rw [hz h]
  · intro v
    rw [hT,covariant_first]
    exact congrArg (fun q : V j × V j => k y • q) (Prod.ext hp.1.symm (hp.2 v).symm)

#print axioms SlotSymbol
#print axioms coefficient_zero
#print axioms slot_pair
#print axioms cut_slots
#print axioms on_local_slots
end Knot036.Cutoff
end
