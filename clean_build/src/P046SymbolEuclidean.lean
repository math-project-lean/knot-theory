import P046SymbolPhysical
import P046SymbolExterior
import GeometryTargetInverse

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096
open Set Function
open scoped ContDiff Topology BigOperators Matrix

namespace P046.SymbolMatrix
open KnotHolonomy.ContractRevision20261117.SourceForward0306.P038Geometry

theorem asdModule_map {V W : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup W] [Module ℝ W] (L : V →ₗ[ℝ] W)
    (ξ : Fin 4 → ℝ) (a : Fin 4 → V) :
    (fun j => L (asdModule ξ a j)) = asdModule ξ (fun j => L (a j)) := by
  funext j
  fin_cases j <;> simp [asdModule]

theorem asdModule_add {V : Type*} [AddCommGroup V] [Module ℝ V]
    (ξ : Fin 4 → ℝ) (a b : Fin 4 → V) :
    asdModule ξ (a+b) = asdModule ξ a + asdModule ξ b := by
  funext j
  fin_cases j <;> simp [asdModule, smul_add] <;> abel

theorem asdModule_smul {V : Type*} [AddCommGroup V] [Module ℝ V]
    (ξ : Fin 4 → ℝ) (r : ℝ) (a : Fin 4 → V) :
    asdModule ξ (r • a) = r • asdModule ξ a := by
  funext j
  fin_cases j <;> simp [asdModule, smul_add, smul_sub, smul_smul] <;> module

def asdEuclidean (ξ : Fin 4 → ℝ) :
    EuclideanSpace ℝ (Fin 12) →L[ℝ] EuclideanSpace ℝ (Fin 12) :=
  ({ toFun := fun a => flattenEuclidean 4 3
        (asdModule ξ ((flattenEuclidean 4 3).symm a))
     map_add' := by intro a b; simp [asdModule_add]
     map_smul' := by intro r a; simp [asdModule_smul] } :
    EuclideanSpace ℝ (Fin 12) →ₗ[ℝ] EuclideanSpace ℝ (Fin 12)).toContinuousLinearMap

def asdTransposeEuclidean (ξ : Fin 4 → ℝ) :
    EuclideanSpace ℝ (Fin 12) →L[ℝ] EuclideanSpace ℝ (Fin 12) :=
  ({ toFun := fun a => flattenEuclidean 4 3
        (asdTransposeModule ξ ((flattenEuclidean 4 3).symm a))
     map_add' := by
       intro a b
       rw [map_add]
       have h : asdTransposeModule ξ ((flattenEuclidean 4 3).symm a +
         (flattenEuclidean 4 3).symm b) =
         asdTransposeModule ξ ((flattenEuclidean 4 3).symm a) +
         asdTransposeModule ξ ((flattenEuclidean 4 3).symm b) := by
         funext j; fin_cases j <;> simp [asdTransposeModule, smul_add] <;> abel
       rw [h, map_add]
     map_smul' := by
       intro r a
       rw [map_smul]
       have h : asdTransposeModule ξ (r • (flattenEuclidean 4 3).symm a) =
         r • asdTransposeModule ξ ((flattenEuclidean 4 3).symm a) := by
         funext j
         fin_cases j <;> simp [asdTransposeModule, smul_add, smul_sub, smul_smul] <;> module
       rw [h, map_smul]
       rfl } :
    EuclideanSpace ℝ (Fin 12) →ₗ[ℝ] EuclideanSpace ℝ (Fin 12)).toContinuousLinearMap

theorem asdEuclidean_flatten (ξ : Fin 4 → ℝ)
    (a : Fin 4 → EuclideanSpace ℝ (Fin 3)) :
    asdEuclidean ξ (flattenEuclidean 4 3 a) = flattenEuclidean 4 3 (asdModule ξ a) := by
  change flattenEuclidean 4 3 (asdModule ξ ((flattenEuclidean 4 3).symm
    (flattenEuclidean 4 3 a))) = _
  rw [ContinuousLinearEquiv.symm_apply_apply]

theorem asdEuclidean_gram (ξ : Fin 4 → ℝ) (a : EuclideanSpace ℝ (Fin 12)) :
    asdTransposeEuclidean ξ (asdEuclidean ξ a) = covectorSquare ξ • a := by
  change flattenEuclidean 4 3 (asdTransposeModule ξ ((flattenEuclidean 4 3).symm
    (flattenEuclidean 4 3 (asdModule ξ ((flattenEuclidean 4 3).symm a))))) = _
  rw [ContinuousLinearEquiv.symm_apply_apply, asdModule_gram, map_smul,
    ContinuousLinearEquiv.apply_symm_apply]

theorem asdEuclidean_cogram (ξ : Fin 4 → ℝ) (a : EuclideanSpace ℝ (Fin 12)) :
    asdEuclidean ξ (asdTransposeEuclidean ξ a) = covectorSquare ξ • a := by
  change flattenEuclidean 4 3 (asdModule ξ ((flattenEuclidean 4 3).symm
    (flattenEuclidean 4 3 (asdTransposeModule ξ ((flattenEuclidean 4 3).symm a))))) = _
  rw [ContinuousLinearEquiv.symm_apply_apply, asdModule_cogram, map_smul,
    ContinuousLinearEquiv.apply_symm_apply]

theorem asdModule_pairing {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (ξ : Fin 4 → ℝ) (a b : Fin 4 → V) :
    (∑ j, inner ℝ (asdModule ξ a j) (b j)) =
      ∑ j, inner ℝ (a j) (asdTransposeModule ξ b j) := by
  simp [asdModule, asdTransposeModule, Fin.sum_univ_succ,
    inner_add_left, inner_add_right, inner_sub_left, inner_sub_right,
    real_inner_smul_left, real_inner_smul_right]
  ring

theorem asdEuclidean_pairing (ξ : Fin 4 → ℝ)
    (a b : EuclideanSpace ℝ (Fin 12)) :
    inner ℝ (asdEuclidean ξ a) b = inner ℝ a (asdTransposeEuclidean ξ b) := by
  have ha := (flattenEuclidean 4 3).apply_symm_apply a
  have hb := (flattenEuclidean 4 3).apply_symm_apply b
  change inner ℝ (flattenEuclidean 4 3 (asdModule ξ ((flattenEuclidean 4 3).symm a))) b =
    inner ℝ a (flattenEuclidean 4 3 (asdTransposeModule ξ ((flattenEuclidean 4 3).symm b)))
  conv_lhs => rw [← hb]
  conv_rhs => rw [← ha]
  rw [flattenEuclidean_inner, flattenEuclidean_inner]
  exact asdModule_pairing ξ _ _

end P046.SymbolMatrix

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P046Physical
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
open KnotHolonomy.ContractRevision20261110.SourceActualTwoCapGluing001
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open ASDNormalConventions ASDCharacteristicNumbers
open P026OriginalContext GG28Construction P030ExactHodge NativeFiniteJets
open P038Geometry P038Commutator P046.SymbolMatrix

universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : EndpointIndexContracts.AbelianBoundary S) (pos : PositiveNormalConvention S)
  (anchor : Circle) (hn : 0 < n)
local instance : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
local instance : T2Space (ActualTwoCapAttachment x d S.completion) :=
  actualTwoCapAttachment_t2Space x d S.completion
variable (Q : C0 x d n S hn anchor)
  (hReduction : ReductionEndCondition S.bundle S.normalReduction)
local notation "P" => P026Original.ofOriginal x d n S hS hAb pos anchor hn Q hReduction
local notation "A" => Q.D7.native
local notation "F" => selectedFibre x d n S hS hAb anchor hn Q.D7
local notation "H" => originalSelectedHodge x d n S hS hAb anchor hn Q
local notation "B" => (P).D28.native

theorem actual_sourceFrame_components (i : (A).Chart) (z : E4) (hz : z ∈ (A).domain i)
    (a : NativeOrdered 4 1 (F i)) :
    actualSourceFrame Q.D8.metric B i z a = flattenEuclidean 4 3
      (fun j => Geometry.GG37.nativeColour A F B i
        (sourceComponents x d n S hS hAb anchor hn Q i z a j)) := by
  ext k
  obtain ⟨⟨j,c⟩,rfl⟩ := (finProdFinEquiv : Fin 4 × Fin 3 ≃ Fin 12).surjective k
  exact (sourceFrameField_apply ((A).domain i) (Q.D8.metric.tensor i)
    (Q.D8.metric.symmetric i) (Q.D8.metric.positive i)
    (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
    (Geometry.GG37.nativeColour A F B i) z hz a j c).trans
    (flattenEuclidean_apply 4 3 (fun j => Geometry.GG37.nativeColour A F B i
      (sourceComponents x d n S hS hAb anchor hn Q i z a j)) j c).symm

theorem actual_targetFrame_components (i : (A).Chart) (z : E4) (hz : z ∈ (A).domain i)
    (p : P030PointwiseTarget.Exterior A F H Q.D8.metric B i z hz) :
    originalTargetFrame x d n S hS hAb pos anchor hn Q hReduction i ⟨z,hz⟩ p =
      flattenEuclidean 4 3 (fun j => Geometry.GG37.nativeColour A F B i
        (genuineTargetComponents x d n S hS hAb pos anchor hn Q hReduction i z hz p j)) := rfl

theorem actual_symbol_frame (i : (A).Chart) (z : E4) (hz : z ∈ (A).domain i)
    (ξ : E4 →L[ℝ] ℝ) (a : NativeOrdered 4 1 (F i)) :
    originalTargetFrame x d n S hS hAb pos anchor hn Q hReduction i ⟨z,hz⟩
      (originalSymbol x d n S hS hAb pos anchor hn Q hReduction i z hz ξ a) =
    asdEuclidean (covectorComponents x d n S anchor hn Q i z ξ)
      (actualSourceFrame Q.D8.metric B i z a) := by
  rw [actual_targetFrame_components, actual_symbol_components,
    actual_sourceFrame_components x d n S hS hAb pos anchor hn Q hReduction i z hz a,
    asdEuclidean_flatten]
  apply congrArg (flattenEuclidean 4 3)
  exact asdModule_map (Geometry.GG37.nativeColour A F B i).toLinearMap _ _

theorem actual_physical_primal (i : (A).Chart) (z : E4) (hz : z ∈ (A).domain i)
    (ξ : E4 →L[ℝ] ℝ) (v : EuclideanSpace ℝ (Fin 12)) :
    originalPhysicalPrimalSymbol x d n S hS hAb pos anchor hn Q hReduction i z hz ξ v =
      asdEuclidean (covectorComponents x d n S anchor hn Q i z ξ) v := by
  unfold originalPhysicalPrimalSymbol
  rw [actual_symbol_frame x d n S hS hAb pos anchor hn Q hReduction i z hz ξ]
  rw [← map_smul]
  change asdEuclidean _ (originalPhysicalSource x d n S hS hAb pos anchor hn Q hReduction i z
    (originalPhysicalSourceInverse x d n S hS hAb pos anchor hn Q hReduction i z v)) = _
  rw [originalPhysicalSource_source_inverse x d n S hS hAb pos anchor hn Q hReduction i z hz]

theorem actual_physical_adjoint (i : (A).Chart) (z : E4) (hz : z ∈ (A).domain i)
    (ξ : E4 →L[ℝ] ℝ) (w : EuclideanSpace ℝ (Fin 12)) :
    originalPhysicalAdjointSymbol x d n S hS hAb pos anchor hn Q hReduction i z ξ w =
      -asdTransposeEuclidean (covectorComponents x d n S anchor hn Q i z ξ) w := by
  apply ext_inner_left ℝ
  intro v
  have h := originalPhysicalSymbol_pairing x d n S hS hAb pos anchor hn Q hReduction i z hz ξ v w
  rw [actual_physical_primal, asdEuclidean_pairing] at h
  rw [inner_neg_right]
  linarith

theorem actual_physical_adjoint_gram (i : (A).Chart) (z : E4) (hz : z ∈ (A).domain i)
    (ξ : E4 →L[ℝ] ℝ) (v : EuclideanSpace ℝ (Fin 12)) :
    originalPhysicalAdjointSymbol x d n S hS hAb pos anchor hn Q hReduction i z ξ
      (originalPhysicalPrimalSymbol x d n S hS hAb pos anchor hn Q hReduction i z hz ξ v) =
      -covectorSquare (covectorComponents x d n S anchor hn Q i z ξ) • v := by
  rw [actual_physical_adjoint, actual_physical_primal, asdEuclidean_gram, neg_smul]
  exact hz

theorem actual_physical_adjoint_cogram (i : (A).Chart) (z : E4) (hz : z ∈ (A).domain i)
    (ξ : E4 →L[ℝ] ℝ) (w : EuclideanSpace ℝ (Fin 12)) :
    asdEuclidean (covectorComponents x d n S anchor hn Q i z ξ)
      (originalPhysicalAdjointSymbol x d n S hS hAb pos anchor hn Q hReduction i z ξ w) =
      -covectorSquare (covectorComponents x d n S anchor hn Q i z ξ) • w := by
  rw [actual_physical_adjoint x d n S hS hAb pos anchor hn Q hReduction i z hz,
    map_neg, asdEuclidean_cogram, neg_smul]

theorem actual_covectorSquare_pos (i : (A).Chart) (z : E4) (hz : z ∈ (A).domain i)
    (ξ : E4 →L[ℝ] ℝ) (hξ : ξ ≠ 0) :
    0 < covectorSquare (covectorComponents x d n S anchor hn Q i z ξ) := by
  have he : (actualTangentBasis Q.D8.metric i z : Fin 4 → E4) =
      actualTangentFrame Q.D8.metric i z := by
    funext j
    erw [actualTangentBasis_on Q.D8.metric i z hz, metricUnitBasis_apply,
      actualTangentFrame_on Q.D8.metric i z hz]
  have h := P046.ExteriorSymbol.frameCovectorSquare_pos (ι := Fin 4) (E := E4)
    (actualTangentBasis Q.D8.metric i z) ξ hξ
  change 0 < ∑ j : Fin 4, ξ (actualTangentBasis Q.D8.metric i z j) ^ 2 at h
  change 0 < ∑ j : Fin 4, ξ (actualTangentFrame Q.D8.metric i z j) ^ 2
  convert h using 1
  apply Finset.sum_congr rfl
  intro j _
  rw [congrFun he j]

def originalAdjointSymbolInverse (i : (A).Chart) (z : E4) (ξ : E4 →L[ℝ] ℝ) :
    EuclideanSpace ℝ (Fin 12) →L[ℝ] EuclideanSpace ℝ (Fin 12) :=
  -(covectorSquare (covectorComponents x d n S anchor hn Q i z ξ))⁻¹ •
    asdEuclidean (covectorComponents x d n S anchor hn Q i z ξ)

theorem originalAdjointSymbol_inverse_right (i : (A).Chart) (z : E4)
    (hz : z ∈ (A).domain i) (ξ : E4 →L[ℝ] ℝ) (hξ : ξ ≠ 0)
    (w : EuclideanSpace ℝ (Fin 12)) :
    originalPhysicalAdjointSymbol x d n S hS hAb pos anchor hn Q hReduction i z ξ
      (originalAdjointSymbolInverse x d n S anchor hn Q i z ξ w) = w := by
  simp only [originalAdjointSymbolInverse, ContinuousLinearMap.smul_apply]
  rw [map_smul, actual_physical_adjoint x d n S hS hAb pos anchor hn Q hReduction i z hz,
    asdEuclidean_gram, smul_neg, smul_smul, neg_mul, neg_smul, neg_neg,
    inv_mul_cancel₀ (actual_covectorSquare_pos x d n S anchor hn Q i z hz ξ hξ).ne', one_smul]

theorem originalAdjointSymbol_inverse_left (i : (A).Chart) (z : E4)
    (hz : z ∈ (A).domain i) (ξ : E4 →L[ℝ] ℝ) (hξ : ξ ≠ 0)
    (w : EuclideanSpace ℝ (Fin 12)) :
    originalAdjointSymbolInverse x d n S anchor hn Q i z ξ
      (originalPhysicalAdjointSymbol x d n S hS hAb pos anchor hn Q hReduction i z ξ w) = w := by
  simp only [originalAdjointSymbolInverse, ContinuousLinearMap.smul_apply]
  rw [actual_physical_adjoint_cogram x d n S hS hAb pos anchor hn Q hReduction i z hz,
    smul_smul, neg_mul_neg,
    inv_mul_cancel₀ (actual_covectorSquare_pos x d n S anchor hn Q i z hz ξ hξ).ne', one_smul]

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P046Physical
