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
import TargetOffCap
import SourceOffCap
import RegularCut
noncomputable section
namespace Knot036.Cutoff
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open NativeFiniteJets NativeInvariantSmoothing NativePositiveWeights P036OriginalTargetDensity
open P053N12OriginalChannelDifferential P043ChannelMeasureTransport
open Filter Set
open scoped BigOperators ContDiff Topology RealInnerProductSpace InnerProductSpace
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option maxHeartbeats 1820000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 10300
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
universe u v w s
variable (D : OriginalNativeAnalyticChannel.{u,v})
    (S : OriginalNativeAnalyticChannel.{w,s})
    (i : D.atlas.Chart) (x : D.atlas.Model) (j : S.atlas.Chart) (y : S.atlas.Model)
    (L : D.atlas.Model ≃L[ℝ] S.atlas.Model) (J : S.colour j ≃ₗᵢ[ℝ] D.colour i)
local notation "eD" => Geometry.GG37.nativeMetricFrame D.atlas D.metric i x
local notation "DA" => D.atlas
local notation "i1" => NativeOrdered (DA).dimension 1 (D.colour i)

local notation "pD" => (DA).projection i

open P043NativeTensorAlgebra P043NativeMultiplierEnergy
open KnotHolonomy.Dots.SharedGeometry

theorem calibrated_as_operator
    {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    {Y : Type*} (a : E4 →L[ℝ] E4 →L[ℝ] ℝ)
    (S : Y → (Fin 2 → E4) → W) (T : Y → (Fin 2 → E4) → W)
    (h : ∀ (b : Y) (t : NativeAlternating 4 2 W),
      (∀ v, t v = S b v) → ∀ v,
      P037Hodge.calibratedHodge P037BandFields.nativeBasis a 1 t v = T b v) :
    ∀ (b : Y) (t : NativeAlternating 4 2 W),
      (∀ v, t v = S b v) → ∀ v,
      P039CalibratedHodge.starOperator P037BandFields.nativeBasis W a t v = T b v := by
  intro b t h₀ v
  rw [P039CalibratedHodge.starOperator_actual]
  exact h b t h₀ v

theorem jet_value (u : (DA).Model → i1) :
    valueSq D i x (u x) =
      jetEnergy (D.connection.christoffel i) (D.connection.coefficient i) u 0 (eD) x := by
  have h : jetEnergy (D.connection.christoffel i) (D.connection.coefficient i) u 0 (eD) x =
        coefficientEnergy (eD) (u x) := by
    simp only [jetEnergy,Nat.zero_add,Finset.sum_range_one] <;> rfl
  rw [h]
  let e : Fin (DA).dimension ≃ (Fin 1 → Fin (DA).dimension) :=
    ⟨fun a _ => a,fun b => b 0,fun _ => rfl,fun b => by funext k; fin_cases k; rfl⟩
  unfold valueSq coefficientEnergy
  apply Fintype.sum_equiv e
  intro k
  have he : (fun j : Fin 1 => (eD) (e k j)) = ![(eD) k] := by
    funext j; fin_cases j; rfl
  rw [he]

theorem cut_by_slots
    (BL : NativeAdjointLaws D.atlas D.atlasLaws D.colour D.adjoint)
    (hx : x ∈ (DA).domain i)
    (s : D.SourceCore) (t : D.TargetCore) (f : D.Base → ℝ)
    (hpos : ∀ p, 0 ≤ f p)
    (hf : DifferentiableAt ℝ (fun y => f (pD y)) x)
    (u b : (DA).Model → i1) (a : (DA).Model → ℝ)
    (hd : DifferentiableAt ℝ b x)
    (hs : ∀ᶠ y in 𝓝 x, s.val i y = f (pD y) • u y)
    (hb : ∀ᶠ y in 𝓝 x, b y = a y • u y)
    (hw : ∀ᶠ y in 𝓝 x, f (pD y) ≠ 0 → D.weight.val (pD y) = a y)
    (t₀ : NativeOrdered (DA).dimension 0 (D.colour i))
    (t₂ : NativeOrdered (DA).dimension 2 (D.colour i))
    (h₀ : t.1.val i x = f (pD x) • t₀)
    (h₂ : (t.2.val.val i x).toContinuousMultilinearMap = f (pD x) • t₂)
    (hp :
      let r := P043NativeTensorAlgebra.jet (D.connection.christoffel i)
        (D.connection.coefficient i) b 1 x
      let P := project D.metric D.hodge i x ((a x)⁻¹ • r)
      P.1 = t₀ Fin.elim0 ∧ ∀ v, P.2 v = t₂ v)
    (m : ℝ) (hm :
      jetEnergy (D.connection.christoffel i) (D.connection.coefficient i) u 0 (eD) x = m) :
    SymbolAt D (nativeCore D BL s - t) f (pD x) m := by
  refine cut_regular D i x BL hx s t f hpos hf u b a hd hs hb hw ?_ m
    ((jet_value D i x u).trans hm)
  rw [covariant_first]
  let r := P043NativeTensorAlgebra.jet (D.connection.christoffel i) (D.connection.coefficient i) b 1 x
  let P := project D.metric D.hodge i x ((a x)⁻¹ • r)
  apply Prod.ext
  · change t.1.val i x Fin.elim0 = f (pD x) • P.1
    exact (congrArg (fun a => a Fin.elim0) h₀).trans (congrArg (fun a => f (pD x) • a) hp.1.symm)
  · apply ContinuousAlternatingMap.ext
    intro v
    exact (congrArg (fun a => a v) h₂).trans (congrArg (fun a => f (pD x) • a) (hp.2 v).symm)

#print axioms calibrated_as_operator
#print axioms jet_value
#print axioms cut_by_slots
end Knot036.Cutoff
end
