import KnotHolonomy.ContractRevision20261030.ActualOriginalLowerClosure
import Mathlib.Analysis.InnerProductSpace.ProdL2

/-!
SOURCE_ONLY: not elaborated or kernel checked.

An auxiliary closed PAIR space of the SAME original order-m core: its
original order-zero source value and its genuine scalar/self-dual output
zero jets. The Fin(1) source packaging is isometric to its literal L2
zero coefficient and gives access to the existing canonical readouts.
The original Raw, order, high source, and genuine high target are intact.

The output projection is a bounded map on a complete Hilbert pair
subspace. This file does NOT assert that its value projection is faithful
on the closure. That closability statement, the actual local weak flux,
compact-middle Rellich, and original-order range lift remain obligations.
The high-to-pair map itself is faithful, by the original zero-jet theorem.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory Filter
open scoped Topology ContDiff Manifold ENNReal InnerProductSpace

namespace KnotHolonomy.ContractRevision20261030.ActualReferencePairClosure
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261021.FaithfulCompletion
open KnotHolonomy.ContractRevision20261021.OriginalCoreWeakAdmission
open KnotHolonomy.ContractRevision20261021.SobolevOrderRestrictionLinearMap
open KnotHolonomy.ContractRevision20261030
open ActualRegularBackgroundDifference ActualBackgroundBracketInterior ActualOriginalLowerClosure

private theorem denseRange_into_range_closure {A B : Type*}
    [TopologicalSpace B] (f : A → B) :
    DenseRange (fun a : A =>
      (⟨f a,subset_closure (mem_range_self a)⟩ : closure (range f))) := by
  exact ((denseRange_inclusion_iff subset_closure).2 subset_rfl).comp
    rangeFactorization_surjective.denseRange (continuous_inclusion subset_closure)

private theorem closure_range_comp_of_dense {A B C : Type*}
    [TopologicalSpace B] [TopologicalSpace C]
    (f : A → B) (hf : DenseRange f) (g : B → C) (hg : Continuous g) :
    closure (range g) = closure (range (fun a => g (f a))) := by
  apply subset_antisymm
  · apply closure_minimal
    · have hr : g '' range f = range (fun a => g (f a)) := by
        ext c
        constructor
        · rintro ⟨b,⟨a,rfl⟩,rfl⟩
          exact ⟨a,rfl⟩
        · rintro ⟨a,rfl⟩
          exact ⟨f a,⟨a,rfl⟩,rfl⟩
      simpa only [hr] using hg.range_subset_closure_image_dense hf
    · exact isClosed_closure
  · apply closure_mono
    rintro _ ⟨a,rfl⟩
    exact mem_range_self (f a)

private theorem pair_norm_le_sum {A B : Type*}
    [NormedAddCommGroup A] [NormedAddCommGroup B] (a : A) (b : B) :
    ‖WithLp.toLp 2 (a,b)‖ ≤ ‖a‖+‖b‖ := by
  have h : WithLp.toLp 2 (a,b) =
      WithLp.toLp 2 (a,(0 : B))+WithLp.toLp 2 ((0 : A),b) := by
    apply WithLp.ofLp_injective 2
    simp only [WithLp.ofLp_toLp,WithLp.ofLp_add,Prod.mk_add_mk,add_zero,zero_add]
  rw [h]
  exact (norm_add_le _ _).trans_eq (by rw [WithLp.norm_toLp_fst,WithLp.norm_toLp_snd])

private theorem singletonPiLp_norm {E : Fin 1 → Type*}
    [∀ j, NormedAddCommGroup (E j)] (v : PiLp 2 E) : ‖v‖ = ‖v 0‖ := by
  have he : v = PiLp.single 2 0 (v 0) := by
    apply PiLp.ext
    intro j
    have hj : j = 0 := by omega
    subst j
    exact (PiLp.single_eq_same 2 0 (v 0)).symm
  calc
    ‖v‖ = ‖PiLp.single 2 0 (v 0)‖ := congrArg norm he
    _ = ‖v 0‖ := PiLp.norm_single 2 E 0 (v 0)

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)
local instance : MeasurableSpace (ASDGeometry.Complement S.completion) :=
  borel (ASDGeometry.Complement S.completion)

/-- The only original source jet is retained, with its original closure. -/
def actualReferenceSourceZeroReadout :
    actualGraphSource S →L[ℝ] OriginalTensorSobolevModule S 1 0 :=
  sobolevOrderRestrictionLinearMap S 1 0 S.order (Nat.zero_le _)

theorem actualOriginalOrderZero_norm (p : ℕ) (v : OriginalTensorSobolevModule S p 0) :
    ‖v‖ = ‖v.val 0‖ := singletonPiLp_norm v.val

theorem actualReferenceSourceZeroReadout_value (x : actualGraphSource S) :
    (actualReferenceSourceZeroReadout S x).val 0 = x.val 0 := rfl

theorem actualReferenceSourceZeroReadout_norm (x : actualGraphSource S) :
    ‖actualReferenceSourceZeroReadout S x‖ = ‖x.val 0‖ :=
  actualOriginalOrderZero_norm S 1 _

include hS in
theorem actualReferenceSourceZeroReadout_injective :
    Function.Injective (actualReferenceSourceZeroReadout S) := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  intro x y hxy
  apply originalZeroJetFaithfulGoal S.bundle S.adjoint S.atlas S.metricData.metric
    S.measure S.reference.val.val S.nativeAdjoint hS.volume 1 S.order
  exact congrArg (fun z : OriginalTensorSobolevModule S 1 0 => z.val 0) hxy

abbrev actualReferencePairAmbient := WithLp 2
  (OriginalTensorSobolevModule S 1 0 × actualAuxiliaryTarget S)

def actualReferenceHighPairMap
    (D0 : actualGraphSource S →L[ℝ] actualGraphTarget S) :
    actualGraphSource S →L[ℝ] actualReferencePairAmbient S :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ
      (OriginalTensorSobolevModule S 1 0) (actualAuxiliaryTarget S)).symm.toContinuousLinearMap ∘L
    (actualReferenceSourceZeroReadout S).prod ((actualHighToBaseTarget S).comp D0)

abbrev actualReferencePairSpace
    (D0 : actualGraphSource S →L[ℝ] actualGraphTarget S) :=
  (actualReferenceHighPairMap S D0).range.topologicalClosure

def actualReferenceHighToPair
    (D0 : actualGraphSource S →L[ℝ] actualGraphTarget S) :
    actualGraphSource S →L[ℝ] actualReferencePairSpace S D0 :=
  (actualReferenceHighPairMap S D0).codRestrict _
    (fun x => subset_closure (LinearMap.mem_range_self _ x))

def actualReferencePairValue
    (D0 : actualGraphSource S →L[ℝ] actualGraphTarget S) :
    actualReferencePairSpace S D0 →L[ℝ] OriginalTensorSobolevModule S 1 0 :=
  ContinuousLinearMap.fst ℝ _ _ ∘L
    (WithLp.prodContinuousLinearEquiv 2 ℝ
      (OriginalTensorSobolevModule S 1 0) (actualAuxiliaryTarget S)).toContinuousLinearMap ∘L
    (actualReferencePairSpace S D0).subtypeL

/-- Exact genuine scalar/self-dual output zero jets, without a full
covariant tensor or unrestricted rank-two replacement. -/
def actualReferencePairOutput
    (D0 : actualGraphSource S →L[ℝ] actualGraphTarget S) :
    actualReferencePairSpace S D0 →L[ℝ] actualAuxiliaryTarget S :=
  ContinuousLinearMap.snd ℝ _ _ ∘L
    (WithLp.prodContinuousLinearEquiv 2 ℝ
      (OriginalTensorSobolevModule S 1 0) (actualAuxiliaryTarget S)).toContinuousLinearMap ∘L
    (actualReferencePairSpace S D0).subtypeL

theorem actualReferencePairValue_high
    (D0 : actualGraphSource S →L[ℝ] actualGraphTarget S) (x : actualGraphSource S) :
    actualReferencePairValue S D0 (actualReferenceHighToPair S D0 x) =
      actualReferenceSourceZeroReadout S x := rfl

theorem actualReferencePairOutput_high
    (D0 : actualGraphSource S →L[ℝ] actualGraphTarget S) (x : actualGraphSource S) :
    actualReferencePairOutput S D0 (actualReferenceHighToPair S D0 x) =
      actualHighToBaseTarget S (D0 x) := rfl

theorem actualReferenceHighToPair_dense
    (D0 : actualGraphSource S →L[ℝ] actualGraphTarget S) :
    DenseRange (actualReferenceHighToPair S D0) :=
  denseRange_into_range_closure (actualReferenceHighPairMap S D0)

theorem actualReferencePairCore_dense
    (D0 : actualGraphSource S →L[ℝ] actualGraphTarget S) :
    DenseRange (fun b : KnotHolonomy.ContractRevision20261021.ASDLinearization.InputCore
      S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference S.nativeAdjoint S.order =>
        actualReferenceHighToPair S D0 (actualBracketCoreElement S 1 S.order b)) :=
  (actualReferenceHighToPair_dense S D0).comp (actualOriginalCore_dense S)
    (actualReferenceHighToPair S D0).continuous

theorem actualReferencePairSpace_eq_originalCore_closure
    (D0 : actualGraphSource S →L[ℝ] actualGraphTarget S) :
    (actualReferencePairSpace S D0 : Set (actualReferencePairAmbient S)) =
      closure (range (fun b : KnotHolonomy.ContractRevision20261021.ASDLinearization.InputCore
        S.bundle S.adjoint S.atlas S.metricData.metric S.measure
        S.reference S.nativeAdjoint S.order =>
          actualReferenceHighPairMap S D0 (actualBracketCoreElement S 1 S.order b))) :=
  closure_range_comp_of_dense _ (actualOriginalCore_dense S)
    (actualReferenceHighPairMap S D0) (actualReferenceHighPairMap S D0).continuous

include hS in
theorem actualReferenceHighToPair_injective
    (D0 : actualGraphSource S →L[ℝ] actualGraphTarget S) :
    Function.Injective (actualReferenceHighToPair S D0) := by
  intro x y hxy
  apply actualReferenceSourceZeroReadout_injective S hS
  exact congrArg (actualReferencePairValue S D0) hxy

theorem actualReferencePair_norm_le_value_add_output
    (D0 : actualGraphSource S →L[ℝ] actualGraphTarget S)
    (x : actualReferencePairSpace S D0) :
    ‖x‖ ≤ ‖actualReferencePairValue S D0 x‖+‖actualReferencePairOutput S D0 x‖ := by
  change ‖x.val‖ ≤ ‖x.val.ofLp.1‖+‖x.val.ofLp.2‖
  simpa only [WithLp.toLp_ofLp] using pair_norm_le_sum x.val.ofLp.1 x.val.ofLp.2

#print axioms actualOriginalOrderZero_norm
#print axioms actualReferenceSourceZeroReadout_value
#print axioms actualReferenceSourceZeroReadout_norm
#print axioms actualReferenceSourceZeroReadout_injective
#print axioms actualReferencePairValue_high
#print axioms actualReferencePairOutput_high
#print axioms actualReferenceHighToPair_dense
#print axioms actualReferencePairCore_dense
#print axioms actualReferencePairSpace_eq_originalCore_closure
#print axioms actualReferenceHighToPair_injective
#print axioms actualReferencePair_norm_le_value_add_output
end KnotHolonomy.ContractRevision20261030.ActualReferencePairClosure
end
