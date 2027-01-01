import JetRepresentation
import FrameParallel
import CapFrames036
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option quotPrecheck false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2700000
set_option maxRecDepth 13300
set_option synthInstance.maxHeartbeats 420000
namespace Knot036.Tail
open Set
open Filter
open Function
open MeasureTheory
open Topology
open scoped ContDiff Topology BigOperators Matrix
open Knot036.Chart
open Knot036.Cutoff
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.FullContracts20261013.ASDGeometry
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.P007I13.GaugeTrace
open KnotHolonomy.P007I13.OperatorNormalization
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open NativeFiniteJets
open NativeInvariantSmoothing
open P038Geometry

open Knot036.Gaussian
variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
local notation "std" d:arg => (EuclideanSpace.basisFun (Fin d) ℝ).toBasis
local notation "O" => NativeOrdered 4 1 W
local notation "II" => NativeOrdered 4 2 W
local notation "AA" => NativeAlternating 4 2 W
local notation "TT" => W × NativeAlternating 4 2 W
local notation "GG" => Plane →L[ℝ] Plane →L[ℝ] ℝ

def localEquations (U : Set Plane) (L : (Plane → Fibre) → Plane → Fibre)
    (S : Plane → Fibre →L[ℝ] O) (T : Plane → TT →L[ℝ] Fibre)
    (P : Plane → (Plane →L[ℝ] ℝ) → O → TT) : Prop :=
    (∀ f, ContDiffOn ℝ ∞ f U → ContDiffOn ℝ ∞ (L f) U) ∧
    (∀ f k, ContDiffOn ℝ ∞ f U → ContDiffOn ℝ ∞ k U →
      ∀ (c : ℝ) z, z ∈ U → L (fun y => f y + c • k y) z = L f z + c • L k z) ∧
    (∀ f k, ContDiffOn ℝ ∞ f U → ContDiffOn ℝ ∞ k U →
      ∀ z, z ∈ U → f z = k z → fderiv ℝ f z = fderiv ℝ k z → L f z = L k z) ∧
    ∀ z ∈ U, ∀ (ξ : Plane →L[ℝ] ℝ) (v : Fibre),
      L (fun y => ξ (y-z) • v) z = T z (P z ξ (S z v))

private theorem index_affine (a : FirstMatrix) (b : ZeroMatrix)
    (z : Plane) (k : Fin 4) (v : Fibre) :
    operate a b (fun y => (EuclideanSpace.proj k : Plane →L[ℝ] ℝ) (y - z) • v) z = a k z v := by
  let ξ := (EuclideanSpace.proj k : Plane →L[ℝ] ℝ)
  let χ (y : Plane) : ℝ := ξ (y - z)
  let f (y : Plane) : Fibre := χ y • v
  have hχD : HasFDerivAt χ ξ z := by
    have h : HasFDerivAt (fun y : Plane => ξ y - ξ z) ξ z := ξ.hasFDerivAt.sub_const (ξ z)
    simpa only [χ, map_sub] using h
  have hfD : fderiv ℝ f z = ξ.smulRight v := (hχD.smul_const v).fderiv
  have hf₀ : f z = 0 := by simp [f,χ]
  change operate a b f z = _
  rw [operate,hf₀,map_zero,zero_add,hfD,Finset.sum_eq_single k]
  · change a k z (EuclideanSpace.single k (1:ℝ) k • v) = _
    simp
  · intro j _ hj
    change a j z (EuclideanSpace.single j (1:ℝ) k • v) = _
    simp [EuclideanSpace.single_apply, Ne.symm hj,hj]
  · simp

variable (U : Set Plane) (g : Plane → GG)
  (symm : ∀ z ∈ U, ∀ v w, g z v w = g z w v)
  (pos : ∀ z ∈ U, ∀ v, v ≠ 0 → 0 < g z v v)

def onTarget (C : W ≃ₗᵢ[ℝ] RGB) (z : Plane) : TT →L[ℝ] Fibre :=
  plusRead C (frameVector (onFrame U g symm pos z))

local notation "Fr" => onFrame U g symm pos
local notation "Sp" => onSource U g symm pos
local notation "Tp" => onTarget U g symm pos

theorem read_smooth (C : W ≃ₗᵢ[ℝ] RGB) (hg : ContDiffOn ℝ ∞ g U) :
    ContDiffOn ℝ ∞ (frameMap (Fr)) U ∧
    ContDiffOn ℝ ∞ (frameInv (Fr)) U ∧
    ContDiffOn ℝ ∞ (fun z => ((Sp) C z).toContinuousLinearMap) U ∧
    ContDiffOn ℝ ∞ (fun z => ((Sp) C z).symm.toContinuousLinearMap) U ∧
    ContDiffOn ℝ ∞ ((Tp) C) U := by
  have h := coframeField_inverse_smooth U g symm pos (std 4) hg
  refine ⟨h, coframeField_smooth U g symm pos (std 4) hg,
    sourceFrameField_smooth U g symm pos (std 4) C hg,
    sourceFrameField_inverse_smooth U g symm pos (std 4) C hg, ?_⟩
  exact plusRead_smooth C U (fun z => frameVector ((Fr) z))
    (fun j => h.clm_apply (contDiffOn_const (c := unit j)))

theorem read_first (C : W ≃ₗᵢ[ℝ] RGB) (hu : IsOpen U) (hg : ContDiffOn ℝ ∞ g U)
    (hd : ∀ z ∈ U, 0 < ((std 4).toMatrix
      (fun k => unitFrameField U g symm pos (std 4) k z)).det)
    (L : (Plane → Fibre) → Plane → Fibre)
    (P : Plane → (Plane →L[ℝ] ℝ) → O → TT)
    (hl : localEquations U L (fun z => ((Sp) C z).symm.toContinuousLinearMap) ((Tp) C) P)
    (hp : ∀ z ∈ U, ∀ e : Fin 4 → Plane,
      (∀ j k, g z (e j) (e k) = if j = k then 1 else 0) →
      ∀ ξ a, P z ξ a = pairSym (g z) e ξ a) :
    ∃ b : ZeroMatrix, ContDiffOn ℝ ∞ b U ∧
      ∀ f : Plane → Fibre, ContDiffOn ℝ ∞ f U → ∀ z ∈ U,
        L f z = operate (frameSymbol primary (frameMap (Fr))) b f z := by
  obtain ⟨a,b,ha,hb,h⟩ := represent_first U hu L hl.1 hl.2.1 hl.2.2.1
  have heq (k : Fin 4) (z : Plane) (hz : z ∈ U) (v : Fibre) :
      a k z v = frameSymbol primary (frameMap (Fr)) k z v := by
    let ξ := (EuclideanSpace.proj k : Plane →L[ℝ] ℝ)
    let f (y : Plane) := ξ (y-z) • v
    have hf : ContDiff ℝ ∞ f := (ξ.contDiff.comp (contDiff_id.sub contDiff_const)).smul_const v
    have hr := hl.2.2.2 z hz ξ v
    have hu' := h f hf.contDiffOn z hz
    have ht := (hu'.trans (index_affine a b z k v)).symm.trans hr
    let e := frameVector ((Fr) z)
    have hmet := onFrame_metric U g symm pos z hz
    have hdet : 0 < ((std 4).toMatrix e).det := by
      have hfr : e = fun j => unitFrameField U g symm pos (std 4) j z :=
        funext (onFrame_basis U g symm pos z hz)
      rw [hfr]
      exact hd z hz
    let u := ((Sp) C z).symm v
    have hs : stack (fun i => C (u ![e i])) = v :=
      (onSource_value U g symm pos C z hz u).symm.trans (((Sp) C z).apply_symm_apply v)
    refine ht.trans ?_
    change plusRead C e (P z ξ u) = _
    rw [hp z hz e hmet]
    refine (symbol_frame (g z) ((Fr) z) C hdet hmet ξ u).trans ?_
    change (∑ j, ξ (e j) • primary j (stack (fun i => C (u ![e i])))) = _
    rw [hs,frameSymbol,ContinuousLinearMap.sum_apply]
    rfl
  refine ⟨b,hb,fun f hf z hz => (h f hf z hz).trans ?_⟩
  unfold operate
  exact congrArg (b z (f z) + ·) (Finset.sum_congr rfl (fun k _ => heq k z hz _))

#print axioms localEquations
#print axioms onTarget
#print axioms read_smooth
#print axioms read_first
end Knot036.Tail
end
