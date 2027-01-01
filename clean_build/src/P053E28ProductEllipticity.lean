import P053E28ProductFrames
import BoundaryPhysicalFrames
import P046CompositionBoundaryDeRham

set_option quotPrecheck false
attribute [local instance] Classical.propDecidable

/-! Atlas-independent component algebra for the actual normalized adjoint.
The six-slot hypothesis below is the literal output of the original
target-inverse frame; no ellipticity or Sobolev estimate is assumed. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxErrors 1
set_option maxHeartbeats 1000000
open scoped BigOperators Matrix
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.FullContracts20261013.ASDGeometry
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open P038Geometry P046.SymbolMatrix

namespace P053.ProductSymbol

section Slots
variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The exact nativeAdjointFirstJet_rankOne expression, evaluated on the
four original metric frame vectors and the actual six self-dual slots. -/
theorem adjoint_rankOne_six_slots (e : Fin 4 → E) (ξ : E →L[ℝ] ℝ)
    (f : V) (T : E [⋀^Fin 2]→L[ℝ] V) (a : Fin 3 → V)
    (hT : actualTwoFormFrameCoefficient T e = plusCoefficients a) :
    (fun k : Fin 4 => ξ (e k) • f - Real.sqrt 2 •
      ∑ j : Fin 4, ξ (e j) • T ![e j,e k]) =
      -asdTransposeModule (fun j => ξ (e j)) (normalizedTargetBlocks (f,a)) := by
  have h01 := congrFun hT 0
  have h02 := congrFun hT 1
  have h03 := congrFun hT 2
  have h23 := congrFun hT 3
  have h31 := congrFun hT 4
  have h12 := congrFun hT 5
  change T ![e 0,e 1] = a 0 at h01
  change T ![e 0,e 2] = a 1 at h02
  change T ![e 0,e 3] = a 2 at h03
  change T ![e 2,e 3] = a 0 at h23
  change T ![e 3,e 1] = a 1 at h31
  change T ![e 1,e 2] = a 2 at h12
  have h10 := actualTwoForm_swap T (e 0) (e 1)
  have h20 := actualTwoForm_swap T (e 0) (e 2)
  have h30 := actualTwoForm_swap T (e 0) (e 3)
  have h32 := actualTwoForm_swap T (e 2) (e 3)
  have h13 := actualTwoForm_swap T (e 3) (e 1)
  have h21 := actualTwoForm_swap T (e 1) (e 2)
  have hb : normalizedTargetBlocks (f,a) =
      ![f,Real.sqrt 2 • a 0,Real.sqrt 2 • a 1,Real.sqrt 2 • a 2] := by
    funext j
    fin_cases j <;> rfl
  rw [hb]
  funext k
  fin_cases k
  · change ξ (e 0) • f - Real.sqrt 2 • ∑ j : Fin 4, ξ (e j) • T ![e j,e 0] =
      -(-(ξ (e 0) • f + ξ (e 1) • (Real.sqrt 2 • a 0) +
        ξ (e 2) • (Real.sqrt 2 • a 1) + ξ (e 3) • (Real.sqrt 2 • a 2)))
    simp [Fin.sum_univ_succ,actualTwoForm_same,h10,h20,h30,
      h01,h02,h03] <;> module
  · change ξ (e 1) • f - Real.sqrt 2 • ∑ j : Fin 4, ξ (e j) • T ![e j,e 1] =
      -(-ξ (e 1) • f + ξ (e 0) • (Real.sqrt 2 • a 0) +
        ξ (e 3) • (Real.sqrt 2 • a 1) - ξ (e 2) • (Real.sqrt 2 • a 2))
    simp [Fin.sum_univ_succ,actualTwoForm_same,h21,
      h01,h12,h31] <;> module
  · change ξ (e 2) • f - Real.sqrt 2 • ∑ j : Fin 4, ξ (e j) • T ![e j,e 2] =
      -(-ξ (e 2) • f - ξ (e 3) • (Real.sqrt 2 • a 0) +
        ξ (e 0) • (Real.sqrt 2 • a 1) + ξ (e 1) • (Real.sqrt 2 • a 2))
    simp [Fin.sum_univ_succ,actualTwoForm_same,h32,
      h02,h12,h23] <;> module
  · change ξ (e 3) • f - Real.sqrt 2 • ∑ j : Fin 4, ξ (e j) • T ![e j,e 3] =
      -(-ξ (e 3) • f + ξ (e 2) • (Real.sqrt 2 • a 0) -
        ξ (e 1) • (Real.sqrt 2 • a 1) + ξ (e 0) • (Real.sqrt 2 • a 2))
    simp [Fin.sum_univ_succ,actualTwoForm_same,h13,
      h03,h23,h31] <;> module

theorem asdTransposeModule_map {W : Type*} [AddCommGroup W] [Module ℝ W]
    (L : V →ₗ[ℝ] W) (t : Fin 4 → ℝ) (a : Fin 4 → V) :
    (fun j => L (asdTransposeModule t a j)) =
      asdTransposeModule t (fun j => L (a j)) := by
  funext j
  fin_cases j <;> simp [asdTransposeModule]

variable [FiniteDimensional ℝ V]

/-- The original colour coordinates and genuine sqrt(2) target normalization
turn that same six-slot formula into the fixed real twelve-dimensional
negative transpose. -/
theorem adjoint_rankOne_euclidean (e : Fin 4 → E) (ξ : E →L[ℝ] ℝ)
    (colour : V ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3))
    (f : V) (T : E [⋀^Fin 2]→L[ℝ] V) (a : Fin 3 → V)
    (hT : actualTwoFormFrameCoefficient T e = plusCoefficients a) :
    flattenEuclidean 4 3 (fun k : Fin 4 => colour
      (ξ (e k) • f - Real.sqrt 2 • ∑ j : Fin 4, ξ (e j) • T ![e j,e k])) =
      -asdTransposeEuclidean (fun j => ξ (e j)) (normalizedTargetComponents colour (f,a)) := by
  have hs := congrArg (fun c : Fin 4 → V =>
    flattenEuclidean 4 3 (fun j => colour (c j)))
      (adjoint_rankOne_six_slots e ξ f T a hT)
  simp only [Pi.neg_apply,map_neg] at hs
  have hm : (fun j => -colour (asdTransposeModule (fun j => ξ (e j))
      (normalizedTargetBlocks (f,a)) j)) =
      -(asdTransposeModule (fun j => ξ (e j))
        (fun j => colour (normalizedTargetBlocks (f,a) j))) :=
    congrArg Neg.neg (asdTransposeModule_map colour.toLinearMap _ _)
  rw [hm,map_neg] at hs
  change _ = -flattenEuclidean 4 3
    (asdTransposeModule (fun j => ξ (e j))
      ((flattenEuclidean 4 3).symm
        (flattenEuclidean 4 3 (fun j => colour (normalizedTargetBlocks (f,a) j)))))
  rw [ContinuousLinearEquiv.symm_apply_apply]
  exact hs

end Slots

/-- Once the actual coefficient readback above is supplied, its inverse is
the original ASD symbol divided by the strictly positive metric covector
square. Both sides use the same fixed twelve-dimensional physical fibre. -/
theorem negative_transpose_right_inverse (t : Fin 4 → ℝ)
    (ht : t ≠ 0) (w : EuclideanSpace ℝ (Fin 12)) :
    (-asdTransposeEuclidean t) (-(covectorSquare t)⁻¹ • asdEuclidean t w) = w := by
  simp only [ContinuousLinearMap.neg_apply,map_smul,asdEuclidean_gram]
  have hq := (covectorSquare_pos t ht).ne'
  simp [neg_smul,smul_neg,smul_smul,hq]

theorem negative_transpose_left_inverse (t : Fin 4 → ℝ)
    (ht : t ≠ 0) (w : EuclideanSpace ℝ (Fin 12)) :
    (-(covectorSquare t)⁻¹ • asdEuclidean t) ((-asdTransposeEuclidean t) w) = w := by
  simp only [ContinuousLinearMap.smul_apply,ContinuousLinearMap.neg_apply,
    map_neg,asdEuclidean_cogram,smul_neg,smul_smul]
  have hq := (covectorSquare_pos t ht).ne'
  simp [hq]

#print axioms adjoint_rankOne_six_slots
#print axioms adjoint_rankOne_euclidean
#print axioms negative_transpose_right_inverse
#print axioms negative_transpose_left_inverse
end P053.ProductSymbol

end

/-! The literal product coefficient is read through its actual metric frame.
The only auxiliary hypotheses in the linear algebra lemma below are component
identities, discharged by the native first-jet and target-inverse suppliers. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false
open Set Function
open scoped BigOperators Matrix
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.FullContracts20261013.ASDGeometry
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open P038Geometry P046.SymbolMatrix P046.SymbolFourier I07FourierCore
namespace P053.ProductSymbol

theorem sourceFrame_components {X E V : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (U : Set X) (g : X → E →L[ℝ] E →L[ℝ] ℝ)
    (hs : ∀ z ∈ U, ∀ v w, g z v w = g z w v)
    (hp : ∀ z ∈ U, ∀ v, v ≠ 0 → 0 < g z v v)
    (b : Module.Basis (Fin 4) ℝ E)
    (colour : V ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3))
    (z : X) (hz : z ∈ U) (T : E [×1]→L[ℝ] V) :
    sourceFrameField U g hs hp b colour z T =
      flattenEuclidean 4 3 (fun j => colour
        (T (fun _ => unitFrameField U g hs hp b j z))) := by
  ext k
  obtain ⟨⟨j,c⟩,rfl⟩ := (finProdFinEquiv : Fin 4 × Fin 3 ≃ Fin 12).surjective k
  exact (sourceFrameField_apply U g hs hp b colour z hz T j c).trans
    (flattenEuclidean_apply 4 3
      (fun j => colour (T (fun _ => unitFrameField U g hs hp b j z))) j c).symm

theorem physical_rankOne {E V : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (e : Fin 4 → E) (colour : V ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3))
    (S : (E [×1]→L[ℝ] V) →L[ℝ] EuclideanSpace ℝ (Fin 12))
    (T : EuclideanSpace ℝ (Fin 12) →L[ℝ] (V × (E [⋀^Fin 2]→L[ℝ] V)))
    (J : (E →L[ℝ] (V × (E [⋀^Fin 2]→L[ℝ] V))) →L[ℝ] (E [×1]→L[ℝ] V))
    (hS : ∀ p, S p = flattenEuclidean 4 3 (fun j => colour (p (fun _ => e j))))
    (hT0 : ∀ w, (T w).1 = ((normalizedTargetComponents colour).symm w).1)
    (hT2 : ∀ w, actualTwoFormFrameCoefficient (T w).2 e =
      plusCoefficients (((normalizedTargetComponents colour).symm w).2))
    (hJ : ∀ (ξ : E →L[ℝ] ℝ) (p : V × (E [⋀^Fin 2]→L[ℝ] V)) (k : Fin 4), J (ξ.smulRight p) (fun _ => e k) =
      ξ (e k) • p.1 - Real.sqrt 2 • ∑ j : Fin 4, ξ (e j) • p.2 ![e j,e k])
    (δ δi : ℝ) (hδ : δ * δi = 1) (ξ : E →L[ℝ] ℝ)
    (w : EuclideanSpace ℝ (Fin 12)) :
    δ • S (J (ξ.smulRight (δi • T w))) =
      -asdTransposeEuclidean (fun j => ξ (e j)) w := by
  have hr : ξ.smulRight (δi • T w) = δi • ξ.smulRight (T w) := by
    ext v : 1
    change ξ v • (δi • T w) = δi • (ξ v • T w)
    exact smul_comm _ _ _
  rw [hr,map_smul,map_smul,smul_smul,hδ,one_smul,hS]
  simp_rw [hJ]
  have h := adjoint_rankOne_euclidean e ξ colour (T w).1 (T w).2
    (((normalizedTargetComponents colour).symm w).2) (hT2 w)
  rw [hT0] at h
  change _ = -asdTransposeEuclidean (fun j => ξ (e j))
    (normalizedTargetComponents colour ((normalizedTargetComponents colour).symm w)) at h
  rw [ContinuousLinearEquiv.apply_symm_apply] at h
  rw [hT0]
  exact h

theorem fourier_negative_transpose_isUnit (t : Fin 4 → ℝ) (ht : t ≠ 0) :
    IsUnit (fourierFactor • complexifyMatrix (clmMatrix (-asdTransposeEuclidean t))) := by
  let L := -asdTransposeEuclidean t
  let J := -(covectorSquare t)⁻¹ • asdEuclidean t
  have hL : L.comp J = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 12)) := by
    ext w : 1
    exact negative_transpose_right_inverse t ht w
  have hJ : J.comp L = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 12)) := by
    ext w : 1
    exact negative_transpose_left_inverse t ht w
  have hr : (fourierFactor • complexifyMatrix (clmMatrix L)) *
      (fourierFactor⁻¹ • complexifyMatrix (clmMatrix J)) = 1 := by
    rw [Matrix.smul_mul,Matrix.mul_smul,smul_smul,
      mul_inv_cancel₀ fourierFactor_ne_zero,one_smul,← complexify_mul,
      ← clmMatrix_comp,hL,clmMatrix_id,complexify_one]
  have hl : (fourierFactor⁻¹ • complexifyMatrix (clmMatrix J)) *
      (fourierFactor • complexifyMatrix (clmMatrix L)) = 1 := by
    rw [Matrix.smul_mul,Matrix.mul_smul,smul_smul,
      inv_mul_cancel₀ fourierFactor_ne_zero,one_smul,← complexify_mul,
      ← clmMatrix_comp,hJ,clmMatrix_id,complexify_one]
  exact ⟨⟨_,fourierFactor⁻¹ • complexifyMatrix (clmMatrix J),hr,hl⟩,rfl⟩

#print axioms physical_rankOne
#print axioms fourier_negative_transpose_isUnit
end P053.ProductSymbol
end

/-! The actual product principal inverse. All objects below are the positive
original cylinder atlas, its original metric, its initial-fibre coefficients,
and the original half-density. The six-slot calculation is applied to them. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false
open Set Function
open scoped BigOperators Matrix ContDiff Matrix.Norms.Elementwise
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P053E28ProductEllipticity
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceActualCapSphereRegularity
open Geometry.GG41Original Geometry.GG41Product P037ActualNative
open Geometry.GG26CanonicalFibre Geometry.GG17 GG28Construction GG29Construction
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open KnotHolonomy.ContractRevision20261109.SourcePositiveMetricGram
open P038Geometry P053E28ProductFrames P046.SymbolMatrix P046.SymbolFourier
open I07FourierCore
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n) [NeZero n]
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : AbelianBoundary S) (anchor : Circle)
  (D : GG41OriginalSelection x d n S hn anchor)
local notation "inA" => P037ProductOriented.incomingCylinderAtlas
local notation "outA" => P037ProductOriented.outgoingCylinderAtlas x d n hn
local notation "inG" => P037ProductOriented.incomingCylinderMetric x d n hn S hS
local notation "outG" => P037ProductOriented.outgoingCylinderMetric x d n hn S anchor D
local notation "V" => P037OriginalFlat.InitialFibre x d S hS hAb anchor
local notation "inB" => P037OriginalFlat.nativeCoefficients x d S hS hAb anchor inA
local notation "outB" => P037OriginalFlat.nativeCoefficients x d S hS hAb anchor outA
local notation "std" => (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis

section incoming

def incomingPhysicalSymbol (ia : IncomingChartIndex × Bool) (a : ℝ) (z : E4) (ξ : E4 →L[ℝ] ℝ) :
    EuclideanSpace ℝ (Fin 12) →L[ℝ] EuclideanSpace ℝ (Fin 12) :=
  (incomingPhysicalSource x d n hn S hS hAb anchor ia a z).comp
    ((nativeAdjointFirstJet (A := inA) («V» := fun _ => V) inG ((ia.1,a),ia.2) z).comp
      ((ContinuousLinearMap.smulRightL ℝ E4 (V × NativeAlternating 4 2 V) ξ).comp
        (incomingPhysicalTargetInverse x d n hn S hS hAb anchor ia a z)))

theorem incoming_physical_symbol (ia : IncomingChartIndex × Bool) (a : ℝ)
    (z : E4) (hz : z ∈ (inA).domain ((ia.1,a),ia.2)) (ξ : E4 →L[ℝ] ℝ) :
    incomingPhysicalSymbol x d n hn S hS hAb anchor ia a z ξ =
      -asdTransposeEuclidean (fun j => ξ (actualTangentFrame (A := inA) inG ((ia.1,a),ia.2) z j)) := by
  letI : FiniteDimensional ℝ V := (inB).finiteDimensional ((ia.1,a),ia.2)
  have he : (actualTangentBasis (A := inA) inG ((ia.1,a),ia.2) z : Fin 4 → E4) =
      actualTangentFrame (A := inA) inG ((ia.1,a),ia.2) z := by
    funext j
    erw [actualTangentBasis_on (A := inA) inG ((ia.1,a),ia.2) z hz,metricUnitBasis_apply,
      actualTangentFrame_on (A := inA) inG ((ia.1,a),ia.2) z hz]
  ext w : 1
  change halfDensity inG ((ia.1,a),ia.2) z •
    P053E28MetricFrames.sourceFrame (A := inA) inG inB std ((ia.1,a),ia.2) z
      (nativeAdjointFirstJet (A := inA) («V» := fun _ => V) inG ((ia.1,a),ia.2) z
        (ξ.smulRight (inverseHalfDensity inG ((ia.1,a),ia.2) z •
          P053E28MetricFrames.targetInverse (A := inA) inG inB std ((ia.1,a),ia.2) z w))) =
    -asdTransposeEuclidean (fun j => ξ (actualTangentFrame (A := inA) inG ((ia.1,a),ia.2) z j)) w
  apply P053.ProductSymbol.physical_rankOne
    (actualTangentFrame (A := inA) inG ((ia.1,a),ia.2) z)
    (P053E28MetricFrames.colour inB ((ia.1,a),ia.2))
    (P053E28MetricFrames.sourceFrame (A := inA) inG inB std ((ia.1,a),ia.2) z).toContinuousLinearMap
    (P053E28MetricFrames.targetInverse (A := inA) inG inB std ((ia.1,a),ia.2) z)
    (nativeAdjointFirstJet (A := inA) («V» := fun _ => V) inG ((ia.1,a),ia.2) z)
  · intro p
    exact P053.ProductSymbol.sourceFrame_components ((inA).domain ((ia.1,a),ia.2))
      ((inG).tensor ((ia.1,a),ia.2)) ((inG).symmetric ((ia.1,a),ia.2))
      ((inG).positive ((ia.1,a),ia.2)) std
      (P053E28MetricFrames.colour inB ((ia.1,a),ia.2)) z hz p
  · intro p
    rfl
  · intro p
    have h : actualTwoFormFrameCoefficient
        (P053E28MetricFrames.targetInverse (A := inA) inG inB std ((ia.1,a),ia.2) z p).2
        (actualTangentBasis (A := inA) inG ((ia.1,a),ia.2) z) =
        plusCoefficients (((normalizedTargetComponents
          (P053E28MetricFrames.colour inB ((ia.1,a),ia.2))).symm p).2) :=
      incoming_targetInverse_twoFrame x d n hn S hS hAb anchor ia a z p
    rw [he] at h
    exact h
  · intro η p k
    exact nativeAdjointFirstJet_rankOne (A := inA) («V» := fun _ => V)
      inG ((ia.1,a),ia.2) z η p (fun _ => actualTangentFrame (A := inA) inG ((ia.1,a),ia.2) z k)
  · exact halfDensity_mul_inverse inG ((ia.1,a),ia.2) z hz

theorem incoming_frame_frequency_ne_zero (ia : IncomingChartIndex × Bool) (a : ℝ)
    (z : E4) (hz : z ∈ (inA).domain ((ia.1,a),ia.2)) (ξ : E4) (hξ : ξ ≠ 0) :
    (fun j => P046Physical.frequencyCovector ξ (actualTangentFrame (A := inA) inG ((ia.1,a),ia.2) z j)) ≠ 0 := by
  have he : (actualTangentBasis (A := inA) inG ((ia.1,a),ia.2) z : Fin 4 → E4) =
      actualTangentFrame (A := inA) inG ((ia.1,a),ia.2) z := by
    funext j
    erw [actualTangentBasis_on (A := inA) inG ((ia.1,a),ia.2) z hz,metricUnitBasis_apply,
      actualTangentFrame_on (A := inA) inG ((ia.1,a),ia.2) z hz]
  have hp := P046.ExteriorSymbol.frameCovectorSquare_pos (ι := Fin 4) (E := E4)
    (actualTangentBasis (A := inA) inG ((ia.1,a),ia.2) z)
    (P046Physical.frequencyCovector ξ) (P046Physical.frequencyCovector_ne_zero ξ hξ)
  change 0 < ∑ j : Fin 4, (P046Physical.frequencyCovector ξ
    (actualTangentBasis (A := inA) inG ((ia.1,a),ia.2) z j)) ^ 2 at hp
  simp_rw [congrFun he] at hp
  intro h
  have hzero (j : Fin 4) := congrFun h j
  simp only [Pi.zero_apply] at hzero
  simp only [hzero,zero_pow (by decide : (2 : ℕ) ≠ 0),Finset.sum_const_zero,lt_self_iff_false] at hp

theorem incoming_realLeading_symbol (ia : IncomingChartIndex × Bool) (a : ℝ) (z ξ : E4) :
    (∑ j : Fin 4, ξ j • incomingRealLeading x d n hn S hS hAb anchor ia a j z) =
      clmMatrix (incomingPhysicalSymbol x d n hn S hS hAb anchor ia a z (P046Physical.frequencyCovector ξ)) := by
  apply Matrix.toEuclideanLin.injective
  ext w : 1
  simp only [map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply,
    incomingRealLeading,clmMatrix_action]
  have h := P038.PrincipalCoordinateAlgebra.contracted_coordinates
    (incomingPhysicalSource x d n hn S hS hAb anchor ia a z)
    (nativeAdjointFirstJet (A := inA) («V» := fun _ => V) inG ((ia.1,a),ia.2) z)
    (incomingPhysicalTargetInverse x d n hn S hS hAb anchor ia a z) (P046Physical.frequencyCovector ξ) w
  simp only [P046Physical.frequencyCovector_basis] at h
  exact h

def incomingComplexLeading (ia : IncomingChartIndex × Bool) (a : ℝ) (j : Fin 4) (z : E4) : Mat 12 :=
  complexifyMatrix (incomingRealLeading x d n hn S hS hAb anchor ia a j z)

theorem incoming_complexLeading_smooth (ia : IncomingChartIndex × Bool) (a : ℝ) (j : Fin 4) :
    ContDiffOn ℝ ∞ (incomingComplexLeading x d n hn S hS hAb anchor ia a j) ((inA).domain ((ia.1,a),ia.2)) :=
  complexifyCLM.contDiff.comp_contDiffOn (incoming_realLeading_smooth x d n hn S hS hAb anchor ia a j)

theorem incoming_p1dag_readback (ia : IncomingChartIndex × Bool) (a : ℝ) (z ξ : E4) :
    p1dag (incomingComplexLeading x d n hn S hS hAb anchor ia a) z ξ =
      fourierFactor • complexifyMatrix
        (clmMatrix (incomingPhysicalSymbol x d n hn S hS hAb anchor ia a z (P046Physical.frequencyCovector ξ))) := by
  rw [← incoming_realLeading_symbol x d n hn S hS hAb anchor ia a z ξ]
  change fourierFactor • (∑ j, (ξ j : ℂ) • complexifyMatrix
    (incomingRealLeading x d n hn S hS hAb anchor ia a j z)) = _
  congr 1
  change _ = complexifyCLM (∑ j, ξ j • incomingRealLeading x d n hn S hS hAb anchor ia a j z)
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro j _
  exact (complexify_real_smul (ξ j) _).symm

theorem incoming_p1dag_isUnit (ia : IncomingChartIndex × Bool) (a : ℝ)
    (z : E4) (hz : z ∈ (inA).domain ((ia.1,a),ia.2)) (ξ : E4) (hξ : ξ ≠ 0) :
    IsUnit (p1dag (incomingComplexLeading x d n hn S hS hAb anchor ia a) z ξ) := by
  rw [incoming_p1dag_readback,incoming_physical_symbol x d n hn S hS hAb anchor ia a z hz]
  exact P053.ProductSymbol.fourier_negative_transpose_isUnit _
    (incoming_frame_frequency_ne_zero x d n hn S hS ia a z hz ξ hξ)

theorem incoming_principal_det (ia : IncomingChartIndex × Bool) (a : ℝ)
    (z : E4) (hz : z ∈ (inA).domain ((ia.1,a),ia.2)) (ξ : E4) (hξ : ξ ≠ 0) :
    IsUnit (p1dag (incomingComplexLeading x d n hn S hS hAb anchor ia a) z ξ).det :=
  (Matrix.isUnit_iff_isUnit_det _).mp (incoming_p1dag_isUnit x d n hn S hS hAb anchor ia a z hz ξ hξ)

#print axioms incoming_physical_symbol
#print axioms incoming_principal_det
end incoming


section outgoing

def outgoingPhysicalSymbol (ia : OutgoingChartIndex x d n hn × Bool) (a : ℝ) (z : E4) (ξ : E4 →L[ℝ] ℝ) :
    EuclideanSpace ℝ (Fin 12) →L[ℝ] EuclideanSpace ℝ (Fin 12) :=
  (outgoingPhysicalSource x d n hn S hS hAb anchor D ia a z).comp
    ((nativeAdjointFirstJet (A := outA) («V» := fun _ => V) outG ((ia.1,a),ia.2) z).comp
      ((ContinuousLinearMap.smulRightL ℝ E4 (V × NativeAlternating 4 2 V) ξ).comp
        (outgoingPhysicalTargetInverse x d n hn S hS hAb anchor D ia a z)))

theorem outgoing_physical_symbol (ia : OutgoingChartIndex x d n hn × Bool) (a : ℝ)
    (z : E4) (hz : z ∈ (outA).domain ((ia.1,a),ia.2)) (ξ : E4 →L[ℝ] ℝ) :
    outgoingPhysicalSymbol x d n hn S hS hAb anchor D ia a z ξ =
      -asdTransposeEuclidean (fun j => ξ (actualTangentFrame (A := outA) outG ((ia.1,a),ia.2) z j)) := by
  letI : FiniteDimensional ℝ V := (outB).finiteDimensional ((ia.1,a),ia.2)
  have he : (actualTangentBasis (A := outA) outG ((ia.1,a),ia.2) z : Fin 4 → E4) =
      actualTangentFrame (A := outA) outG ((ia.1,a),ia.2) z := by
    funext j
    erw [actualTangentBasis_on (A := outA) outG ((ia.1,a),ia.2) z hz,metricUnitBasis_apply,
      actualTangentFrame_on (A := outA) outG ((ia.1,a),ia.2) z hz]
  ext w : 1
  change halfDensity outG ((ia.1,a),ia.2) z •
    P053E28MetricFrames.sourceFrame (A := outA) outG outB std ((ia.1,a),ia.2) z
      (nativeAdjointFirstJet (A := outA) («V» := fun _ => V) outG ((ia.1,a),ia.2) z
        (ξ.smulRight (inverseHalfDensity outG ((ia.1,a),ia.2) z •
          P053E28MetricFrames.targetInverse (A := outA) outG outB std ((ia.1,a),ia.2) z w))) =
    -asdTransposeEuclidean (fun j => ξ (actualTangentFrame (A := outA) outG ((ia.1,a),ia.2) z j)) w
  apply P053.ProductSymbol.physical_rankOne
    (actualTangentFrame (A := outA) outG ((ia.1,a),ia.2) z)
    (P053E28MetricFrames.colour outB ((ia.1,a),ia.2))
    (P053E28MetricFrames.sourceFrame (A := outA) outG outB std ((ia.1,a),ia.2) z).toContinuousLinearMap
    (P053E28MetricFrames.targetInverse (A := outA) outG outB std ((ia.1,a),ia.2) z)
    (nativeAdjointFirstJet (A := outA) («V» := fun _ => V) outG ((ia.1,a),ia.2) z)
  · intro p
    exact P053.ProductSymbol.sourceFrame_components ((outA).domain ((ia.1,a),ia.2))
      ((outG).tensor ((ia.1,a),ia.2)) ((outG).symmetric ((ia.1,a),ia.2))
      ((outG).positive ((ia.1,a),ia.2)) std
      (P053E28MetricFrames.colour outB ((ia.1,a),ia.2)) z hz p
  · intro p
    rfl
  · intro p
    have h : actualTwoFormFrameCoefficient
        (P053E28MetricFrames.targetInverse (A := outA) outG outB std ((ia.1,a),ia.2) z p).2
        (actualTangentBasis (A := outA) outG ((ia.1,a),ia.2) z) =
        plusCoefficients (((normalizedTargetComponents
          (P053E28MetricFrames.colour outB ((ia.1,a),ia.2))).symm p).2) :=
      outgoing_targetInverse_twoFrame x d n hn S hS hAb anchor D ia a z p
    rw [he] at h
    exact h
  · intro η p k
    exact nativeAdjointFirstJet_rankOne (A := outA) («V» := fun _ => V)
      outG ((ia.1,a),ia.2) z η p (fun _ => actualTangentFrame (A := outA) outG ((ia.1,a),ia.2) z k)
  · exact halfDensity_mul_inverse outG ((ia.1,a),ia.2) z hz

theorem outgoing_frame_frequency_ne_zero (ia : OutgoingChartIndex x d n hn × Bool) (a : ℝ)
    (z : E4) (hz : z ∈ (outA).domain ((ia.1,a),ia.2)) (ξ : E4) (hξ : ξ ≠ 0) :
    (fun j => P046Physical.frequencyCovector ξ (actualTangentFrame (A := outA) outG ((ia.1,a),ia.2) z j)) ≠ 0 := by
  have he : (actualTangentBasis (A := outA) outG ((ia.1,a),ia.2) z : Fin 4 → E4) =
      actualTangentFrame (A := outA) outG ((ia.1,a),ia.2) z := by
    funext j
    erw [actualTangentBasis_on (A := outA) outG ((ia.1,a),ia.2) z hz,metricUnitBasis_apply,
      actualTangentFrame_on (A := outA) outG ((ia.1,a),ia.2) z hz]
  have hp := P046.ExteriorSymbol.frameCovectorSquare_pos (ι := Fin 4) (E := E4)
    (actualTangentBasis (A := outA) outG ((ia.1,a),ia.2) z)
    (P046Physical.frequencyCovector ξ) (P046Physical.frequencyCovector_ne_zero ξ hξ)
  change 0 < ∑ j : Fin 4, (P046Physical.frequencyCovector ξ
    (actualTangentBasis (A := outA) outG ((ia.1,a),ia.2) z j)) ^ 2 at hp
  simp_rw [congrFun he] at hp
  intro h
  have hzero (j : Fin 4) := congrFun h j
  simp only [Pi.zero_apply] at hzero
  simp only [hzero,zero_pow (by decide : (2 : ℕ) ≠ 0),Finset.sum_const_zero,lt_self_iff_false] at hp

theorem outgoing_realLeading_symbol (ia : OutgoingChartIndex x d n hn × Bool) (a : ℝ) (z ξ : E4) :
    (∑ j : Fin 4, ξ j • outgoingRealLeading x d n hn S hS hAb anchor D ia a j z) =
      clmMatrix (outgoingPhysicalSymbol x d n hn S hS hAb anchor D ia a z (P046Physical.frequencyCovector ξ)) := by
  apply Matrix.toEuclideanLin.injective
  ext w : 1
  simp only [map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply,
    outgoingRealLeading,clmMatrix_action]
  have h := P038.PrincipalCoordinateAlgebra.contracted_coordinates
    (outgoingPhysicalSource x d n hn S hS hAb anchor D ia a z)
    (nativeAdjointFirstJet (A := outA) («V» := fun _ => V) outG ((ia.1,a),ia.2) z)
    (outgoingPhysicalTargetInverse x d n hn S hS hAb anchor D ia a z) (P046Physical.frequencyCovector ξ) w
  simp only [P046Physical.frequencyCovector_basis] at h
  exact h

def outgoingComplexLeading (ia : OutgoingChartIndex x d n hn × Bool) (a : ℝ) (j : Fin 4) (z : E4) : Mat 12 :=
  complexifyMatrix (outgoingRealLeading x d n hn S hS hAb anchor D ia a j z)

theorem outgoing_complexLeading_smooth (ia : OutgoingChartIndex x d n hn × Bool) (a : ℝ) (j : Fin 4) :
    ContDiffOn ℝ ∞ (outgoingComplexLeading x d n hn S hS hAb anchor D ia a j) ((outA).domain ((ia.1,a),ia.2)) :=
  complexifyCLM.contDiff.comp_contDiffOn (outgoing_realLeading_smooth x d n hn S hS hAb anchor D ia a j)

theorem outgoing_p1dag_readback (ia : OutgoingChartIndex x d n hn × Bool) (a : ℝ) (z ξ : E4) :
    p1dag (outgoingComplexLeading x d n hn S hS hAb anchor D ia a) z ξ =
      fourierFactor • complexifyMatrix
        (clmMatrix (outgoingPhysicalSymbol x d n hn S hS hAb anchor D ia a z (P046Physical.frequencyCovector ξ))) := by
  rw [← outgoing_realLeading_symbol x d n hn S hS hAb anchor D ia a z ξ]
  change fourierFactor • (∑ j, (ξ j : ℂ) • complexifyMatrix
    (outgoingRealLeading x d n hn S hS hAb anchor D ia a j z)) = _
  congr 1
  change _ = complexifyCLM (∑ j, ξ j • outgoingRealLeading x d n hn S hS hAb anchor D ia a j z)
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro j _
  exact (complexify_real_smul (ξ j) _).symm

theorem outgoing_p1dag_isUnit (ia : OutgoingChartIndex x d n hn × Bool) (a : ℝ)
    (z : E4) (hz : z ∈ (outA).domain ((ia.1,a),ia.2)) (ξ : E4) (hξ : ξ ≠ 0) :
    IsUnit (p1dag (outgoingComplexLeading x d n hn S hS hAb anchor D ia a) z ξ) := by
  rw [outgoing_p1dag_readback,outgoing_physical_symbol x d n hn S hS hAb anchor D ia a z hz]
  exact P053.ProductSymbol.fourier_negative_transpose_isUnit _
    (outgoing_frame_frequency_ne_zero x d n hn S anchor D ia a z hz ξ hξ)

theorem outgoing_principal_det (ia : OutgoingChartIndex x d n hn × Bool) (a : ℝ)
    (z : E4) (hz : z ∈ (outA).domain ((ia.1,a),ia.2)) (ξ : E4) (hξ : ξ ≠ 0) :
    IsUnit (p1dag (outgoingComplexLeading x d n hn S hS hAb anchor D ia a) z ξ).det :=
  (Matrix.isUnit_iff_isUnit_det _).mp (outgoing_p1dag_isUnit x d n hn S hS hAb anchor D ia a z hz ξ hξ)

#print axioms outgoing_physical_symbol
#print axioms outgoing_principal_det
end outgoing

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P053E28ProductEllipticity
end

/-! Consolidated from P053E28BoundaryProfiles. -/
/-! Finite budgets for the actual Raw S boundary differential matrices and
physical frames on the SAME enlarged native cutoff carriers. Both sides,
all deck fibres and the full degree-zero through degree-three form bundle
are retained. -/
noncomputable section
attribute [local instance] Classical.propDecidable
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxErrors 1
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false
open Set Function
open scoped Topology BigOperators ContDiff Matrix.Norms.Elementwise
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P053E28
open KnotHolonomy.FullContracts20261013 FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.ContractRevision20261125.P003
open P038.Cutoffs P038Geometry P046RD02
universe u v
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) {n : ℕ}
  (S : ASDSetup.Raw.{u} d.disk n x.omega) [NeZero n]
  (hS : S.GeometryConditions) (hAb : AbelianBoundary S) (anchor : Circle) (side : Bool)
local notation "A" => BoundaryActualAtlas.atlas S hS side
variable {ι : Type v} [Fintype ι]
  (chart : ι → (BoundaryActualAtlas.atlas S hS side).Chart)
  (K : ι → Set (BoundaryActualAtlas.atlas S hS side).Model)
  (c : ∀ a, NestedCutoffs (BoundaryActualAtlas.atlas S hS side) (chart a) (K a))

/-- The native domain topology stays abstract while the finite compact
jet theorem is specialized. Its instance is then preserved under an
actual atlas substitution. -/
theorem native_finite_coefficient_jets
    {M : Type*} [TopologicalSpace M] {A₀ : NativeAtlasData M}
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {κ : Type*} [Fintype κ] (chart : κ → A₀.Chart) (K : κ → Set A₀.Model)
    (f : κ → A₀.Model → F) (hK : ∀ a, IsCompact (K a))
    (hKU : ∀ a, K a ⊆ A₀.domain (chart a))
    (hf : ∀ a, ContDiffOn ℝ ∞ (f a) (A₀.domain (chart a))) (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ j ≤ m, ∀ z : A₀.Model,
      (∑ a, if z ∈ K a then ‖iteratedFDeriv ℝ j (f a) z‖ else 0) ≤ C :=
  finite_coefficient_jet_sum (E := A₀.Model) (F := F)
    (fun a => A₀.domain (chart a)) K f (fun a => A₀.domain_open (chart a)) hK hKU hf m

/-- The support inclusion and compactness of a nested cutoff are consumed
while the native atlas is abstract. An actual boundary instantiation therefore
retains those very fields without inferring its chart domain anew. -/
theorem native_nested_coefficient_jets
    {M : Type*} [TopologicalSpace M] {A₀ : NativeAtlasData M}
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {κ : Type*} [Fintype κ] (chart : κ → A₀.Chart) (K : κ → Set A₀.Model)
    (c : ∀ a, NestedCutoffs A₀ (chart a) (K a))
    (f : κ → A₀.Model → F)
    (hf : ∀ a, ContDiffOn ℝ ∞ (f a) (A₀.domain (chart a))) (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ j ≤ m, ∀ z : A₀.Model,
      (∑ a, if z ∈ (c a).outer.carrier then ‖iteratedFDeriv ℝ j (f a) z‖ else 0) ≤ C :=
  native_finite_coefficient_jets (A₀ := A₀) (F := F) chart
    (fun a => (c a).outer.carrier) f
    (fun a => (c a).outer.compact_carrier)
    (fun a => (c a).outer.carrier_subset) hf m


/-- Summation uses pointwise finite jet bounds already proved on the exact
outer E16 carrier, preserving its native model and inclusion proof. -/
theorem finite_family_jet_budget {E F κ : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype κ]
    (K : κ → Set E) (f : κ → E → F) (m : ℕ)
    (h : ∀ a, ∃ B : ℝ, 0 ≤ B ∧ ∀ j ≤ m, ∀ z ∈ K a,
      ‖iteratedFDeriv ℝ j (f a) z‖ ≤ B) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ j ≤ m, ∀ z : E,
      (∑ a, if z ∈ K a then ‖iteratedFDeriv ℝ j (f a) z‖ else 0) ≤ B := by
  classical
  choose B hB hbound using h
  refine ⟨∑ a, B a,Finset.sum_nonneg (fun a _ => hB a),?_⟩
  intro j hj z
  apply Finset.sum_le_sum
  intro a _
  split_ifs with hz
  · exact hbound a j hj z hz
  · exact hB a

/-- Each summand uses the original boundary principal matrix and the same
outer carrier of the actual nested E16 cutoffs supplied to E27. -/
def boundary_original_principal_jets (m : ℕ) :=
  native_nested_coefficient_jets (A₀ := A) (F := Matrix (Fin 24) (Fin 24) ℝ)
    (fun a : ι × Fin 3 => chart a.1) (fun a => K a.1) (fun a => c a.1)
    (fun a : ι × Fin 3 => boundaryRealLeading x d S hS side (chart a.1) a.2)
    (fun a => boundaryRealLeading_smooth x d S hS side (chart a.1) a.2) m

def boundary_original_zero_jets (m : ℕ) :=
  native_nested_coefficient_jets (A₀ := A) (F := Matrix (Fin 24) (Fin 24) ℝ)
    chart K c (fun a => boundaryDeRhamRealZero x d S hS hAb anchor side (chart a))
    (fun a => boundaryDeRhamRealZero_smooth x d S hS hAb anchor side (chart a)) m

def boundary_original_frame_jets (m : ℕ) :=
  native_nested_coefficient_jets (A₀ := A)
    (F := EuclideanSpace ℝ (Fin 24) →L[ℝ] EuclideanSpace ℝ (Fin 24))
    chart K c (fun a => fullNormalization x d S hS hAb anchor side (chart a))
    (fun a => fullNormalization_smooth x d S hS hAb anchor side (chart a)) m

def boundary_original_inverse_frame_jets (m : ℕ) :=
  native_nested_coefficient_jets (A₀ := A)
    (F := EuclideanSpace ℝ (Fin 24) →L[ℝ] EuclideanSpace ℝ (Fin 24))
    chart K c (fun a => fullNormalizationInverse x d S hS hAb anchor side (chart a))
    (fun a => fullNormalizationInverse_smooth x d S hS hAb anchor side (chart a)) m

def boundary_original_density_jets (m : ℕ) :=
  native_nested_coefficient_jets (A₀ := A) (F := ℝ)
    chart K c (fun a => P038.BoundaryPhysicalFrames.halfDensity S hS side (chart a))
    (fun a => P038.BoundaryPhysicalFrames.halfDensity_smooth S hS side (chart a)) m

def boundary_original_inverse_density_jets (m : ℕ) :=
  native_nested_coefficient_jets (A₀ := A) (F := ℝ)
    chart K c (fun a z => (P038.BoundaryPhysicalFrames.halfDensity S hS side (chart a) z)⁻¹)
    (fun a => (P038.BoundaryPhysicalFrames.halfDensity_smooth S hS side (chart a)).inv
      (fun z hz => (P038.BoundaryPhysicalFrames.halfDensity_positive S hS side (chart a) z hz).ne')) m

#print axioms boundary_original_principal_jets
#print axioms boundary_original_zero_jets
#print axioms boundary_original_frame_jets
#print axioms boundary_original_inverse_frame_jets
#print axioms boundary_original_density_jets
#print axioms boundary_original_inverse_density_jets
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P053E28
end


