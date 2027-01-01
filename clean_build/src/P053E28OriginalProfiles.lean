import P053E28FiniteJets
import GeometryAdjointCoefficients

/-! The finite E28 estimates on the actual original 4D and boundary 3D
charts. All cutoffs below are the already constructed original nested
cutoffs. The physical coefficient field and late hReduction are unchanged. -/
noncomputable section
attribute [local instance] Classical.propDecidable
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxErrors 1
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 4096
open Set Function
open scoped Topology BigOperators ContDiff
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open P038.Cutoffs P038Geometry

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P053E28
universe u v
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013 FloerObjects ASDAdjoint ASDGeometry
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
open KnotHolonomy.ContractRevision20261110.SourceActualTwoCapGluing001
open ASDNormalConventions ASDCharacteristicNumbers P026OriginalContext

theorem finite_dependent_coefficient_jet_sum
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ι : Type*} [Fintype ι] {F : ι → Type*}
    [∀ a, NormedAddCommGroup (F a)] [∀ a, NormedSpace ℝ (F a)]
    (U L : ι → Set E) (f : ∀ a, E → F a)
    (hU : ∀ a, IsOpen (U a)) (hL : ∀ a, IsCompact (L a))
    (hLU : ∀ a, L a ⊆ U a) (hf : ∀ a, ContDiffOn ℝ ∞ (f a) (U a))
    (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ j ≤ m, ∀ z : E,
      (∑ a, if z ∈ L a then ‖iteratedFDeriv ℝ j (f a) z‖ else 0) ≤ C := by
  classical
  choose B hBnonneg hB using fun a =>
    smooth_compact_finiteJetBound (hU a) (hL a) (hLU a) (hf a) m
  refine ⟨∑ a, B a, Finset.sum_nonneg (fun a _ => hBnonneg a), ?_⟩
  intro j hj z
  apply Finset.sum_le_sum
  intro a _
  by_cases hz : z ∈ L a
  · rw [if_pos hz]
    exact hB a j hj z hz
  · rw [if_neg hz]
    exact hBnonneg a

section Original4D
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (anchor : Circle) (hn : 0 < n)
local instance : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
local instance : T2Space (ActualTwoCapAttachment x d S.completion) :=
  actualTwoCapAttachment_t2Space x d S.completion
variable (Q : C0 x d n S hn anchor)
  {ι : Type v} [Fintype ι] (chart : ι → Q.D7.native.Chart)
  (K : ι → Set E4) (hK : ∀ a, IsCompact (K a))
  (hKU : ∀ a, K a ⊆ Q.D7.native.domain (chart a))

def originalFiniteCutoffs (a : ι) :=
  originalNestedCutoffs x d n S anchor hn Q (chart a) (K a) (hK a) (hKU a)

/-- These are the literal original profiles, for each requested finite
coefficient rank and derivative order. -/
theorem original_finite_profile_uniform (r m : ℕ) (a : ι) :
    let c := originalFiniteCutoffs x d n S anchor hn Q chart K hK hKU a
    c.inner.FixedProfileUniform r m ∧ c.middle.FixedProfileUniform r m ∧
      c.outer.FixedProfileUniform r m :=
  ⟨NativeCutoff.fixed_profile_uniform _ r m, NativeCutoff.fixed_profile_uniform _ r m,
    NativeCutoff.fixed_profile_uniform _ r m⟩

/-- Actual E15/E16 supplier call on the unchanged twelve-dimensional
source/genuine-target profile. -/
theorem original_fixed_supplier_call (m : ℕ) (a : ι) :
    let c := originalFiniteCutoffs x d n S anchor hn Q chart K hK hKU a
    c.inner.FixedProfileUniform 12 m ∧ c.middle.FixedProfileUniform 12 m ∧
      c.outer.FixedProfileUniform 12 m :=
  P038.Cutoffs.original_actual_translate_profile x d n S anchor hn Q
    (chart a) (K a) (hK a) (hKU a) m

theorem original_finite_cutoff_jets (m j : ℕ) (hj : j ≤ m)
    (shift : ι → E4) (z : E4) :
    let c := originalFiniteCutoffs x d n S anchor hn Q chart K hK hKU
    (∑ a, (‖iteratedFDeriv ℝ j (fun y : E4 => (c a).inner.value (y-shift a)) z‖ +
      ‖iteratedFDeriv ℝ j (fun y : E4 => (c a).middle.value (y-shift a)) z‖ +
      ‖iteratedFDeriv ℝ j (fun y : E4 => (c a).outer.value (y-shift a)) z‖)) ≤
      finiteCutoffJetBudget (A := Q.D7.native) chart K c m :=
  finite_nested_cutoff_jet_sum (A := Q.D7.native) chart K
    (originalFiniteCutoffs x d n S anchor hn Q chart K hK hKU) m j hj shift z

theorem original_finite_enlarged_overlap (z : E4) :
    let c := originalFiniteCutoffs x d n S anchor hn Q chart K hK hKU
    (Finset.univ.filter (fun a => z ∈ (c a).outer.carrier)).card ≤ Fintype.card ι :=
  finite_enlarged_overlap (A := Q.D7.native) chart K
    (originalFiniteCutoffs x d n S anchor hn Q chart K hK hKU) z

variable (hS : S.GeometryConditions) (hAb : EndpointIndexContracts.AbelianBoundary S)
  (pos : PositiveNormalConvention S)
  (hReduction : ReductionEndCondition S.bundle S.normalReduction)

/-- The same actual first-order physical coefficient matrices, summed over
the selected original enlarged compact supports and all four derivative slots. -/
theorem original_finite_principal_coefficient_jets (m : ℕ) :
    let c := originalFiniteCutoffs x d n S anchor hn Q chart K hK hKU
    ∃ C : ℝ, 0 ≤ C ∧ ∀ j ≤ m, ∀ z : E4,
      (∑ a : ι × Fin 4, if z ∈ (c a.1).outer.carrier then
        ‖iteratedFDeriv ℝ j
          (originalAdjointCoefficient x d n S hS hAb pos anchor hn Q hReduction
            (chart a.1) a.2) z‖ else 0) ≤ C := by
  let c := originalFiniteCutoffs x d n S anchor hn Q chart K hK hKU
  exact finite_coefficient_jet_sum (E := E4) (F := EuclideanSpace ℝ (Fin 12) →L[ℝ] EuclideanSpace ℝ (Fin 12))
    (fun a : ι × Fin 4 => Q.D7.native.domain (chart a.1))
    (fun a : ι × Fin 4 => (c a.1).outer.carrier)
    (fun a : ι × Fin 4 => originalAdjointCoefficient x d n S hS hAb pos anchor hn Q
      hReduction (chart a.1) a.2)
    (fun a => Q.D7.native.domain_open (chart a.1))
    (fun a => (c a.1).outer.compact_carrier)
    (fun a => (c a.1).outer.carrier_subset)
    (fun a => originalAdjointCoefficient_smooth x d n S hS hAb pos anchor hn Q
      hReduction (chart a.1) a.2) m

/-- The zeroth coefficient contains the original density/frame derivative
terms and is bounded on those same enlarged carriers. -/
theorem original_finite_zero_coefficient_jets (m : ℕ) :
    let c := originalFiniteCutoffs x d n S anchor hn Q chart K hK hKU
    ∃ C : ℝ, 0 ≤ C ∧ ∀ j ≤ m, ∀ z : E4,
      (∑ a, if z ∈ (c a).outer.carrier then
        ‖iteratedFDeriv ℝ j
          (originalAdjointZeroCoefficient x d n S hS hAb pos anchor hn Q hReduction
            (chart a)) z‖ else 0) ≤ C := by
  let c := originalFiniteCutoffs x d n S anchor hn Q chart K hK hKU
  exact finite_coefficient_jet_sum (E := E4) (F := EuclideanSpace ℝ (Fin 12) →L[ℝ] EuclideanSpace ℝ (Fin 12)) (fun a => Q.D7.native.domain (chart a))
    (fun a => (c a).outer.carrier)
    (fun a => originalAdjointZeroCoefficient x d n S hS hAb pos anchor hn Q
      hReduction (chart a))
    (fun a => Q.D7.native.domain_open (chart a))
    (fun a => (c a).outer.compact_carrier) (fun a => (c a).outer.carrier_subset)
    (fun a => originalAdjointZeroCoefficient_smooth x d n S hS hAb pos anchor hn Q
      hReduction (chart a)) m

/-- The physical source/target frame fields may have chart-dependent
fibres. Their real operator norms are summed without identifying fibres. -/
def original_source_frame_jets (m : ℕ) :=
  finite_dependent_coefficient_jet_sum (E := E4) (fun a => Q.D7.native.domain (chart a))
    (fun a => (originalFiniteCutoffs x d n S anchor hn Q chart K hK hKU a).outer.carrier)
    (fun a => originalPhysicalSource x d n S hS hAb pos anchor hn Q hReduction (chart a))
    (fun a => Q.D7.native.domain_open (chart a))
    (fun a => (originalFiniteCutoffs x d n S anchor hn Q chart K hK hKU a).outer.compact_carrier)
    (fun a => (originalFiniteCutoffs x d n S anchor hn Q chart K hK hKU a).outer.carrier_subset)
    (fun a => originalPhysicalSource_smooth x d n S hS hAb pos anchor hn Q hReduction (chart a)) m

def original_source_inverse_frame_jets (m : ℕ) :=
  finite_dependent_coefficient_jet_sum (E := E4) (fun a => Q.D7.native.domain (chart a))
    (fun a => (originalFiniteCutoffs x d n S anchor hn Q chart K hK hKU a).outer.carrier)
    (fun a => originalPhysicalSourceInverse x d n S hS hAb pos anchor hn Q hReduction (chart a))
    (fun a => Q.D7.native.domain_open (chart a))
    (fun a => (originalFiniteCutoffs x d n S anchor hn Q chart K hK hKU a).outer.compact_carrier)
    (fun a => (originalFiniteCutoffs x d n S anchor hn Q chart K hK hKU a).outer.carrier_subset)
    (fun a => originalPhysicalSourceInverse_smooth x d n S hS hAb pos anchor hn Q hReduction (chart a)) m

def original_target_frame_jets (m : ℕ) :=
  finite_dependent_coefficient_jet_sum (E := E4) (fun a => Q.D7.native.domain (chart a))
    (fun a => (originalFiniteCutoffs x d n S anchor hn Q chart K hK hKU a).outer.carrier)
    (fun a => originalPhysicalTarget x d n S hS hAb pos anchor hn Q hReduction (chart a))
    (fun a => Q.D7.native.domain_open (chart a))
    (fun a => (originalFiniteCutoffs x d n S anchor hn Q chart K hK hKU a).outer.compact_carrier)
    (fun a => (originalFiniteCutoffs x d n S anchor hn Q chart K hK hKU a).outer.carrier_subset)
    (fun a => originalPhysicalTarget_smooth x d n S hS hAb pos anchor hn Q hReduction (chart a)) m

def original_target_inverse_frame_jets (m : ℕ) :=
  finite_dependent_coefficient_jet_sum (E := E4)
    (F := fun a => EuclideanSpace ℝ (Fin 12) →L[ℝ]
      (GG28Construction.selectedFibre x d n S hS hAb anchor hn Q.D7 (chart a) ×
       NativeAlternating 4 2 (GG28Construction.selectedFibre x d n S hS hAb anchor hn Q.D7 (chart a)))) (fun a => Q.D7.native.domain (chart a))
    (fun a => (originalFiniteCutoffs x d n S anchor hn Q chart K hK hKU a).outer.carrier)
    (fun a => originalPhysicalTargetInverse x d n S hS hAb pos anchor hn Q hReduction (chart a))
    (fun a => Q.D7.native.domain_open (chart a))
    (fun a => (originalFiniteCutoffs x d n S anchor hn Q chart K hK hKU a).outer.compact_carrier)
    (fun a => (originalFiniteCutoffs x d n S anchor hn Q chart K hK hKU a).outer.carrier_subset)
    (fun a => originalPhysicalTargetInverse_smooth x d n S hS hAb pos anchor hn Q hReduction (chart a)) m

def original_density_jets (m : ℕ) :=
  finite_coefficient_jet_sum (E := E4) (F := ℝ) (fun a => Q.D7.native.domain (chart a))
    (fun a => (originalFiniteCutoffs x d n S anchor hn Q chart K hK hKU a).outer.carrier)
    (fun a => originalHalfDensity x d n S anchor hn Q (chart a))
    (fun a => Q.D7.native.domain_open (chart a))
    (fun a => (originalFiniteCutoffs x d n S anchor hn Q chart K hK hKU a).outer.compact_carrier)
    (fun a => (originalFiniteCutoffs x d n S anchor hn Q chart K hK hKU a).outer.carrier_subset)
    (fun a => originalHalfDensity_smooth x d n S anchor hn Q (chart a)) m

def original_inverse_density_jets (m : ℕ) :=
  finite_coefficient_jet_sum (E := E4) (F := ℝ) (fun a => Q.D7.native.domain (chart a))
    (fun a => (originalFiniteCutoffs x d n S anchor hn Q chart K hK hKU a).outer.carrier)
    (fun a => originalInverseHalfDensity x d n S anchor hn Q (chart a))
    (fun a => Q.D7.native.domain_open (chart a))
    (fun a => (originalFiniteCutoffs x d n S anchor hn Q chart K hK hKU a).outer.compact_carrier)
    (fun a => (originalFiniteCutoffs x d n S anchor hn Q chart K hK hKU a).outer.carrier_subset)
    (fun a => originalInverseHalfDensity_smooth x d n S anchor hn Q (chart a)) m

end Original4D

section Boundary3D
open KnotHolonomy.ContractRevision20261125.P003
variable {Knot : Representative} {d : ImmersedDisk Knot} {n : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d n omega) (hS : S.GeometryConditions) (side : Bool)
  {ι : Type v} [Fintype ι]
  (chart : ι → (BoundaryActualAtlas.atlas S hS side).Chart)
  (K : ι → Set BoundaryI01Atlas.E3) (hK : ∀ a, IsCompact (K a))
  (hKU : ∀ a, K a ⊆ (BoundaryActualAtlas.atlas S hS side).domain (chart a))

def boundaryFiniteCutoffs (a : ι) :=
  boundaryNestedCutoffs S hS side (chart a) (K a) (hK a) (hKU a)

/-- Both sides use their own original native 3D atlas; the statement has
no character primitivity or extra boundary acyclicity restriction. -/
theorem boundary_finite_profile_uniform (r m : ℕ) (a : ι) :
    let c := boundaryFiniteCutoffs S hS side chart K hK hKU a
    c.inner.FixedProfileUniform r m ∧ c.middle.FixedProfileUniform r m ∧
      c.outer.FixedProfileUniform r m :=
  ⟨NativeCutoff.fixed_profile_uniform _ r m, NativeCutoff.fixed_profile_uniform _ r m,
    NativeCutoff.fixed_profile_uniform _ r m⟩

theorem boundary_fixed_supplier_call (m : ℕ) (a : ι) :
    let c := boundaryFiniteCutoffs S hS side chart K hK hKU a
    c.inner.FixedProfileUniform 12 m ∧ c.middle.FixedProfileUniform 12 m ∧
      c.outer.FixedProfileUniform 12 m :=
  P038.Cutoffs.boundary_actual_translate_profile S hS side
    (chart a) (K a) (hK a) (hKU a) m

theorem boundary_finite_cutoff_jets (m j : ℕ) (hj : j ≤ m)
    (shift : ι → BoundaryI01Atlas.E3) (z : BoundaryI01Atlas.E3) :
    let c := boundaryFiniteCutoffs S hS side chart K hK hKU
    (∑ a, (‖iteratedFDeriv ℝ j (fun y : BoundaryI01Atlas.E3 => (c a).inner.value (y-shift a)) z‖ +
      ‖iteratedFDeriv ℝ j (fun y : BoundaryI01Atlas.E3 => (c a).middle.value (y-shift a)) z‖ +
      ‖iteratedFDeriv ℝ j (fun y : BoundaryI01Atlas.E3 => (c a).outer.value (y-shift a)) z‖)) ≤
      finiteCutoffJetBudget (A := BoundaryActualAtlas.atlas S hS side) chart K c m :=
  finite_nested_cutoff_jet_sum (A := BoundaryActualAtlas.atlas S hS side) chart K (boundaryFiniteCutoffs S hS side chart K hK hKU)
    m j hj shift z

theorem boundary_finite_enlarged_overlap (z : BoundaryI01Atlas.E3) :
    let c := boundaryFiniteCutoffs S hS side chart K hK hKU
    (Finset.univ.filter (fun a => z ∈ (c a).outer.carrier)).card ≤ Fintype.card ι :=
  finite_enlarged_overlap (A := BoundaryActualAtlas.atlas S hS side) chart K (boundaryFiniteCutoffs S hS side chart K hK hKU) z

end Boundary3D
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P053E28

/-! The same metric determines the frame, its inverse and the physical
coefficient matrix. These helpers let the original product metric readback
supply a common profile without assuming a Sobolev estimate. -/
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P053E28MetricFrames
open P038Geometry
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open NativeFiniteJets
universe u v
section Pointwise
variable {X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup E] [NormedSpace ℝ E] {r : ℕ}
  {U W : Set X} {g h : X → E →L[ℝ] E →L[ℝ] ℝ}
  (gs : ∀ z ∈ U, ∀ v w, g z v w = g z w v)
  (gp : ∀ z ∈ U, ∀ v, v ≠ 0 → 0 < g z v v)
  (hs : ∀ z ∈ W, ∀ v w, h z v w = h z w v)
  (hp : ∀ z ∈ W, ∀ v, v ≠ 0 → 0 < h z v v)
  (b : Module.Basis (Fin r) ℝ E)

theorem coframe_eq_of_metric_value (z : X) (hz : z ∈ U) (hw : z ∈ W)
    (he : g z = h z) :
    coframeField U g gs gp b z = coframeField W h hs hp b z := by
  simp only [coframeField, dif_pos hz, dif_pos hw]
  congr 1

theorem sourceFrame_eq_of_metric_value
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {c : ℕ}
    (colour colour' : V ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin c)) (hc : colour = colour')
    (z : X) (hz : z ∈ U) (hw : z ∈ W) (he : g z = h z) :
    sourceFrameField U g gs gp b colour z = sourceFrameField W h hs hp b colour' z := by
  unfold sourceFrameField
  rw [coframe_eq_of_metric_value gs gp hs hp b z hz hw he, hc]

end Pointwise

section Native
variable {M : Type u} [TopologicalSpace M] [T2Space M] {A : NativeAtlasData M}
  {V : Type v} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  (g : NativeMetricData A) (B : NativeAdjointData A (fun _ => V))
  (b : Module.Basis (Fin 4) ℝ A.Model)
local notation "Y" => V × NativeAlternating A.dimension 2 V
local notation "W" => EuclideanSpace ℝ (Fin 12)

/-- The same finite colour map as the original GG37 supplier. -/
def colour (i : A.Chart) : V ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) :=
  Geometry.GG37.nativeColour A (fun _ => V) B i

def sourceFrame (i : A.Chart) (z : A.Model) :
    NativeOrdered A.dimension 1 V ≃L[ℝ] W :=
  sourceFrameField (A.domain i) (g.tensor i) (g.symmetric i) (g.positive i) b (colour B i) z

def twoFrame (i : A.Chart) (z : A.Model) :
    NativeAlternating A.dimension 2 V ≃L[ℝ] (Fin 6 → V) := by
  letI : FiniteDimensional ℝ V := B.finiteDimensional i
  exact twoFormFrameField (V := V)
    (fun y => (coframeField (A.domain i) (g.tensor i) (g.symmetric i) (g.positive i) b y).symm) z

def targetInverse (i : A.Chart) (z : A.Model) : W →L[ℝ] Y := by
  letI : FiniteDimensional ℝ V := B.finiteDimensional i
  let L := (normalizedTargetComponents (colour B i)).symm.toContinuousLinearMap
  exact ((ContinuousLinearMap.fst ℝ V (Fin 3 → V)).comp L).prod
    ((twoFrame g B b i z).symm.toContinuousLinearMap.comp
      ((plusCoefficientsCLM (V := V)).comp ((ContinuousLinearMap.snd ℝ V (Fin 3 → V)).comp L)))

def targetAmbient (i : A.Chart) (z : A.Model) : Y →L[ℝ] W := by
  letI : FiniteDimensional ℝ V := B.finiteDimensional i
  exact (normalizedTargetComponents (colour B i)).toContinuousLinearMap.comp
    ((ContinuousLinearMap.fst ℝ V (NativeAlternating A.dimension 2 V)).prod
      ((firstThreeCLM (V := V)).comp ((twoFrame g B b i z).toContinuousLinearMap.comp
        (ContinuousLinearMap.snd ℝ V (NativeAlternating A.dimension 2 V)))))

def physicalSource (i : A.Chart) (z : A.Model) : NativeOrdered A.dimension 1 V →L[ℝ] W :=
  halfDensity g i z • (sourceFrame g B b i z).toContinuousLinearMap

def physicalSourceInverse (i : A.Chart) (z : A.Model) : W →L[ℝ] NativeOrdered A.dimension 1 V :=
  inverseHalfDensity g i z • (sourceFrame g B b i z).symm.toContinuousLinearMap

def physicalTargetInverse (i : A.Chart) (z : A.Model) : W →L[ℝ] Y :=
  inverseHalfDensity g i z • targetInverse g B b i z

theorem sourceFrame_smooth (i : A.Chart) :
    ContDiffOn ℝ ∞ (fun z => (sourceFrame g B b i z).toContinuousLinearMap) (A.domain i) :=
  sourceFrameField_smooth _ _ _ _ _ _ (g.smooth i)

theorem sourceFrame_inverse_smooth (i : A.Chart) :
    ContDiffOn ℝ ∞ (fun z => (sourceFrame g B b i z).symm.toContinuousLinearMap) (A.domain i) :=
  sourceFrameField_inverse_smooth _ _ _ _ _ _ (g.smooth i)

theorem twoFrame_smooth (i : A.Chart) :
    ContDiffOn ℝ ∞ (fun z => (twoFrame g B b i z).toContinuousLinearMap) (A.domain i) := by
  letI : FiniteDimensional ℝ V := B.finiteDimensional i
  exact twoFormFrameField_smooth (A.domain i) _
    (coframeField_inverse_smooth _ _ _ _ _ (g.smooth i))

theorem twoFrame_inverse_smooth (i : A.Chart) :
    ContDiffOn ℝ ∞ (fun z => (twoFrame g B b i z).symm.toContinuousLinearMap) (A.domain i) := by
  letI : FiniteDimensional ℝ V := B.finiteDimensional i
  exact twoFormFrameField_inverse_smooth (A.domain i) _
    (coframeField_inverse_smooth _ _ _ _ _ (g.smooth i))

theorem targetInverse_smooth (i : A.Chart) :
    ContDiffOn ℝ ∞ (targetInverse g B b i) (A.domain i) := by
  apply contDiffOn_clm_apply.mpr
  intro w
  exact contDiffOn_const.prodMk
    ((twoFrame_inverse_smooth g B b i).clm_apply contDiffOn_const)

theorem targetAmbient_smooth (i : A.Chart) :
    ContDiffOn ℝ ∞ (targetAmbient g B b i) (A.domain i) := by
  letI : FiniteDimensional ℝ V := B.finiteDimensional i
  letI : FiniteDimensional ℝ (NativeAlternating A.dimension 2 V) :=
    FiniteDimensional.of_injective (twoFrame g B b i 0).toLinearMap (twoFrame g B b i 0).injective
  apply contDiffOn_clm_apply.mpr
  intro p
  exact (normalizedTargetComponents (colour B i)).contDiff.comp_contDiffOn
    (contDiffOn_const.prodMk ((firstThreeCLM (V := V)).contDiff.comp_contDiffOn
      ((twoFrame_smooth g B b i).clm_apply contDiffOn_const)))

private theorem smooth_smul_clm {X E F : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {U : Set X} {a : X → ℝ} {L : X → E →L[ℝ] F}
    (ha : ContDiffOn ℝ ∞ a U) (hL : ContDiffOn ℝ ∞ L U) :
    ContDiffOn ℝ ∞ (fun z => a z • L z) U := by
  letI : IsBoundedSMul ℝ (E →L[ℝ] F) := .of_norm_smul_le (fun c T => norm_smul_le c T)
  exact ha.smul hL

theorem physicalSource_smooth (i : A.Chart) :
    ContDiffOn ℝ ∞ (physicalSource g B b i) (A.domain i) :=
  smooth_smul_clm (halfDensity_smooth g i) (sourceFrame_smooth g B b i)

theorem physicalSourceInverse_smooth (i : A.Chart) :
    ContDiffOn ℝ ∞ (physicalSourceInverse g B b i) (A.domain i) :=
  smooth_smul_clm (inverseHalfDensity_smooth g i) (sourceFrame_inverse_smooth g B b i)

theorem physicalTargetInverse_smooth (i : A.Chart) :
    ContDiffOn ℝ ∞ (physicalTargetInverse g B b i) (A.domain i) :=
  smooth_smul_clm (inverseHalfDensity_smooth g i) (targetInverse_smooth g B b i)

theorem sourceFrame_congr (i j : A.Chart) (z : A.Model)
    (hi : z ∈ A.domain i) (hj : z ∈ A.domain j) (hg : g.tensor i z = g.tensor j z)
    (hc : colour B i = colour B j) : sourceFrame g B b i z = sourceFrame g B b j z :=
  sourceFrame_eq_of_metric_value _ _ _ _ b _ _ hc z hi hj hg

theorem twoFrame_congr (i j : A.Chart) (z : A.Model)
    (hi : z ∈ A.domain i) (hj : z ∈ A.domain j) (hg : g.tensor i z = g.tensor j z) :
    twoFrame g B b i z = twoFrame g B b j z := by
  have h := coframe_eq_of_metric_value (g.symmetric i) (g.positive i)
    (g.symmetric j) (g.positive j) b z hi hj hg
  unfold twoFrame twoFormFrameField
  simp only [h]

theorem targetInverse_congr (i j : A.Chart) (z : A.Model)
    (hi : z ∈ A.domain i) (hj : z ∈ A.domain j) (hg : g.tensor i z = g.tensor j z)
    (hc : colour B i = colour B j) : targetInverse g B b i z = targetInverse g B b j z := by
  unfold targetInverse
  rw [twoFrame_congr g B b i j z hi hj hg, hc]

theorem halfDensity_congr (i j : A.Chart) (z : A.Model)
    (hg : g.tensor i z = g.tensor j z) : halfDensity g i z = halfDensity g j z := by
  unfold halfDensity I06956.metricDensity NativeChartWeakJets.nativeMetricDensity
  rw [hg]

theorem physicalSource_congr (i j : A.Chart) (z : A.Model)
    (hi : z ∈ A.domain i) (hj : z ∈ A.domain j) (hg : g.tensor i z = g.tensor j z)
    (hc : colour B i = colour B j) : physicalSource g B b i z = physicalSource g B b j z := by
  unfold physicalSource
  rw [halfDensity_congr g i j z hg, sourceFrame_congr g B b i j z hi hj hg hc]

theorem physicalSourceInverse_congr (i j : A.Chart) (z : A.Model)
    (hi : z ∈ A.domain i) (hj : z ∈ A.domain j) (hg : g.tensor i z = g.tensor j z)
    (hc : colour B i = colour B j) : physicalSourceInverse g B b i z = physicalSourceInverse g B b j z := by
  unfold physicalSourceInverse inverseHalfDensity
  rw [halfDensity_congr g i j z hg, sourceFrame_congr g B b i j z hi hj hg hc]

theorem physicalTargetInverse_congr (i j : A.Chart) (z : A.Model)
    (hi : z ∈ A.domain i) (hj : z ∈ A.domain j) (hg : g.tensor i z = g.tensor j z)
    (hc : colour B i = colour B j) : physicalTargetInverse g B b i z = physicalTargetInverse g B b j z := by
  unfold physicalTargetInverse inverseHalfDensity
  rw [halfDensity_congr g i j z hg, targetInverse_congr g B b i j z hi hj hg hc]

end Native
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P053E28MetricFrames

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P053E28MetricFrames
open P038Geometry
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open NativeFiniteJets
universe u v
variable {M : Type u} [TopologicalSpace M] [T2Space M] {A : NativeAtlasData M}
  {V : Type v} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  (g : NativeMetricData A) (B : NativeAdjointData A (fun _ => V))
  (b : Module.Basis (Fin 4) ℝ A.Model)
  (C : LocalConnectionCoefficients A (fun _ => V))
local notation "Y" => V × NativeAlternating A.dimension 2 V
local notation "W" => EuclideanSpace ℝ (Fin 12)

def coordinate (k : Fin 4) : A.Model →L[ℝ] ℝ := (b.coord k).toContinuousLinearMap

def coefficient (i : A.Chart) (k : Fin 4) (z : A.Model) : W →L[ℝ] W :=
  (physicalSource g B b i z).comp
    ((nativeAdjointFirstJet (V := fun _ => V) g i z).comp
      ((ContinuousLinearMap.smulRightL ℝ A.Model Y (coordinate b k)).comp
        (physicalTargetInverse g B b i z)))

def zeroCoefficient (i : A.Chart) (z : A.Model) : W →L[ℝ] W :=
  (physicalSource g B b i z).comp
    (((nativeAdjointFirstJet (V := fun _ => V) g i z).comp
      (fderiv ℝ (physicalTargetInverse g B b i) z).flip) +
      ((nativeAdjointZeroJet B g C i z).comp (physicalTargetInverse g B b i z)))

def localizedAdjoint (i : A.Chart) (u : A.Model → W) (z : A.Model) : W :=
  physicalSource g B b i z (nativeNormalizedAdjoint g C i
    (fun y => physicalTargetInverse g B b i y (u y)) z)

private theorem derivative_basis_expansion {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] (L : A.Model →L[ℝ] F) :
    L = ∑ k : Fin 4, (coordinate b k).smulRight (L (b k)) := by
  ext v
  rw [ContinuousLinearMap.sum_apply]
  change L v = ∑ k : Fin 4, b.repr v k • L (b k)
  simp_rw [← map_smul]
  rw [← map_sum]
  exact congrArg L (b.sum_repr v).symm

theorem localizedAdjoint_coefficients (i : A.Chart) (u : A.Model → W)
    (z : A.Model) (hz : z ∈ A.domain i) (hu : DifferentiableAt ℝ u z) :
    localizedAdjoint g B b C i u z =
      (∑ k : Fin 4, coefficient g B b i k z (fderiv ℝ u z (b k))) +
      zeroCoefficient g B b C i z (u z) := by
  let T := physicalTargetInverse g B b i
  let L := physicalSource g B b i z
  let J := nativeAdjointFirstJet (V := fun _ => V) g i z
  let Z := nativeAdjointZeroJet B g C i z
  have ht : DifferentiableAt ℝ T z :=
    ((physicalTargetInverse_smooth g B b i).contDiffAt
      ((A.domain_open i).mem_nhds hz)).differentiableAt (by simp)
  have hj := nativeNormalizedAdjoint_firstJet B g C i
    (fun y => T y (u y)) z (ht.clm_apply hu)
  change L (nativeNormalizedAdjoint g C i (fun y => T y (u y)) z) = _
  rw [hj, fderiv_clm_apply ht hu]
  have he := derivative_basis_expansion b ((T z).comp (fderiv ℝ u z))
  rw [map_add,map_add,map_add,he,map_sum,map_sum]
  change _ = (∑ k : Fin 4, L (J ((coordinate b k).smulRight
    (T z (fderiv ℝ u z (b k)))))) +
      L (J ((fderiv ℝ T z).flip (u z)) + Z (T z (u z)))
  rw [map_add,add_assoc]
  rfl

theorem coefficient_smooth (i : A.Chart) (k : Fin 4) :
    ContDiffOn ℝ ∞ (coefficient g B b i k) (A.domain i) := by
  let T := physicalTargetInverse g B b i
  let K : Y →L[ℝ] (A.Model →L[ℝ] Y) :=
    ContinuousLinearMap.smulRightL ℝ A.Model Y (coordinate b k)
  apply contDiffOn_clm_apply.mpr
  intro v
  have ht : ContDiffOn ℝ ∞ (fun z => T z v) (A.domain i) :=
    (physicalTargetInverse_smooth g B b i).clm_apply contDiffOn_const
  have hk : ContDiffOn ℝ ∞ (fun z => K (T z v)) (A.domain i) := by
    apply contDiffOn_clm_apply.mpr
    intro w
    change ContDiffOn ℝ ∞ (fun z => coordinate b k w • T z v) (A.domain i)
    exact ht.const_smul (coordinate b k w)
  have hj := nativeAdjointFirstJet_apply_smooth B g i _ hk
  exact (physicalSource_smooth g B b i).clm_apply hj

theorem zeroCoefficient_smooth (i : A.Chart)
    (hC : ContDiffOn ℝ ∞ (C.coefficient i) (A.domain i))
    (hΓ : ContDiffOn ℝ ∞ (C.christoffel i) (A.domain i)) :
    ContDiffOn ℝ ∞ (zeroCoefficient g B b C i) (A.domain i) := by
  let T := physicalTargetInverse g B b i
  have ht : ContDiffOn ℝ ∞ T (A.domain i) := physicalTargetInverse_smooth g B b i
  have hdt := ht.fderiv_of_isOpen (m := ∞) (A.domain_open i) (by simp)
  apply contDiffOn_clm_apply.mpr
  intro v
  have hflip : ContDiffOn ℝ ∞ (fun z => (fderiv ℝ T z).flip v) (A.domain i) := by
    apply contDiffOn_clm_apply.mpr
    intro w
    change ContDiffOn ℝ ∞ (fun z => (fderiv ℝ T z) w v) (A.domain i)
    exact (hdt.clm_apply contDiffOn_const).clm_apply contDiffOn_const
  have hj := nativeAdjointFirstJet_apply_smooth B g i _ hflip
  have hz := nativeAdjointZeroJet_smooth B g C i hC hΓ
  exact (physicalSource_smooth g B b i).clm_apply
    (hj.add (hz.clm_apply (ht.clm_apply contDiffOn_const)))

theorem tangentFrame_congr (i j : A.Chart) (z : A.Model)
    (hi : z ∈ A.domain i) (hj : z ∈ A.domain j) (hg : g.tensor i z = g.tensor j z)
    (k : Fin A.dimension) : actualTangentFrame g i z k = actualTangentFrame g j z k := by
  rw [actualTangentFrame_on g i z hi k, actualTangentFrame_on g j z hj k]
  congr 1

theorem divergence_congr (i j : A.Chart) (z : A.Model)
    (hi : z ∈ A.domain i) (hj : z ∈ A.domain j) (hg : g.tensor i z = g.tensor j z) :
    nativeDivergenceContraction (V := fun _ => V) g i z =
      nativeDivergenceContraction (V := fun _ => V) g j z := by
  unfold nativeDivergenceContraction
  simp_rw [tangentFrame_congr g i j z hi hj hg]

theorem firstJet_congr (i j : A.Chart) (z : A.Model)
    (hi : z ∈ A.domain i) (hj : z ∈ A.domain j) (hg : g.tensor i z = g.tensor j z) :
    nativeAdjointFirstJet (V := fun _ => V) g i z = nativeAdjointFirstJet (V := fun _ => V) g j z := by
  unfold nativeAdjointFirstJet normalizedScalarLift normalizedFormLift
  rw [divergence_congr g i j z hi hj hg]

theorem connectionCorrection_congr (i j : A.Chart) (z : A.Model)
    (hc : C.coefficient i z = C.coefficient j z)
    (hΓ : C.christoffel i z = C.christoffel j z) (q : ℕ) :
    connectionCorrection B C q i z = connectionCorrection B C q j z := by
  ext T w
  change colourConnectionTensor C i z T w - tangentConnectionTensor C i z T w =
    colourConnectionTensor C j z T w - tangentConnectionTensor C j z T w
  simp only [colourConnectionTensor_apply,tangentConnectionTensor_slotSum]
  rw [hc,hΓ]

theorem zeroJet_congr (i j : A.Chart) (z : A.Model)
    (hi : z ∈ A.domain i) (hj : z ∈ A.domain j) (hg : g.tensor i z = g.tensor j z)
    (hc : C.coefficient i z = C.coefficient j z)
    (hΓ : C.christoffel i z = C.christoffel j z) :
    nativeAdjointZeroJet B g C i z = nativeAdjointZeroJet B g C j z := by
  unfold nativeAdjointZeroJet normalizedScalarLift normalizedFormLift
  rw [connectionCorrection_congr B C i j z hc hΓ 0,
    connectionCorrection_congr B C i j z hc hΓ 2, divergence_congr g i j z hi hj hg]

theorem coefficient_congr (i j : A.Chart) (z : A.Model)
    (hi : z ∈ A.domain i) (hj : z ∈ A.domain j) (hg : g.tensor i z = g.tensor j z)
    (hc : colour B i = colour B j) (k : Fin 4) :
    coefficient g B b i k z = coefficient g B b j k z := by
  unfold coefficient
  rw [physicalSource_congr g B b i j z hi hj hg hc, firstJet_congr g i j z hi hj hg,
    physicalTargetInverse_congr g B b i j z hi hj hg hc]

theorem targetInverse_germ (i j : A.Chart) (z : A.Model)
    (hi : z ∈ A.domain i) (hU : A.domain i = A.domain j)
    (hg : EqOn (g.tensor i) (g.tensor j) (A.domain i))
    (hc : colour B i = colour B j) :
    physicalTargetInverse g B b i =ᶠ[𝓝 z] physicalTargetInverse g B b j := by
  filter_upwards [(A.domain_open i).mem_nhds hi] with y hy
  exact physicalTargetInverse_congr g B b i j y hy (hU ▸ hy) (hg hy) hc

theorem zeroCoefficient_congr (i j : A.Chart) (z : A.Model)
    (hi : z ∈ A.domain i) (hU : A.domain i = A.domain j)
    (hg : EqOn (g.tensor i) (g.tensor j) (A.domain i))
    (hcolour : colour B i = colour B j)
    (hc : C.coefficient i z = C.coefficient j z)
    (hΓ : C.christoffel i z = C.christoffel j z) :
    zeroCoefficient g B b C i z = zeroCoefficient g B b C j z := by
  have hj : z ∈ A.domain j := hU ▸ hi
  have ht := (targetInverse_germ g B b i j z hi hU hg hcolour).fderiv_eq (𝕜 := ℝ)
  unfold zeroCoefficient
  rw [physicalSource_congr g B b i j z hi hj (hg hi) hcolour,
    firstJet_congr g i j z hi hj (hg hi), ht,
    zeroJet_congr g B C i j z hi hj (hg hi) hc hΓ,
    physicalTargetInverse_congr g B b i j z hi hj (hg hi) hcolour]

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P053E28MetricFrames

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P053E28
open P038.Cutoffs
universe u
variable {M : Type u} [TopologicalSpace M] [T2Space M] {A : NativeAtlasData M}

/-- Change only the original chart index when its coordinate domain is
literally the same. The cutoff function and all support/plateau sets are
kept, so no choice is repeated over the infinite translated chart family. -/
def rechartCutoff {i j : A.Chart} {K : Set A.Model} (c : NativeCutoff A i K)
    (hU : A.domain i = A.domain j)
    (hdeck : ∀ a : ZMod (A.order j), ∀ z ∈ A.domain j, A.deck j a z = z) :
    NativeCutoff A j K where
  value := c.value
  carrier := c.carrier
  plateau := c.plateau
  compact_carrier := c.compact_carrier
  carrier_subset := fun _ hz => hU ▸ c.carrier_subset hz
  open_plateau := c.open_plateau
  contains := c.contains
  plateau_subset := c.plateau_subset
  smooth := c.smooth
  support_subset := c.support_subset
  range := c.range
  one := c.one
  invariant a z hz := congrArg c.value (hdeck a z hz)

def rechartNested {i j : A.Chart} {K : Set A.Model} (c : NestedCutoffs A i K)
    (hU : A.domain i = A.domain j)
    (hdeck : ∀ a : ZMod (A.order j), ∀ z ∈ A.domain j, A.deck j a z = z) :
    NestedCutoffs A j K :=
  ⟨rechartCutoff c.inner hU hdeck, rechartCutoff c.middle hU hdeck,
    rechartCutoff c.outer hU hdeck⟩

theorem rechartNested_inner {i j : A.Chart} {K : Set A.Model} (c : NestedCutoffs A i K)
    (hU : A.domain i = A.domain j)
    (hd : ∀ a : ZMod (A.order j), ∀ z ∈ A.domain j, A.deck j a z = z) :
    (rechartNested c hU hd).inner.value = c.inner.value := rfl

theorem rechartNested_middle {i j : A.Chart} {K : Set A.Model} (c : NestedCutoffs A i K)
    (hU : A.domain i = A.domain j)
    (hd : ∀ a : ZMod (A.order j), ∀ z ∈ A.domain j, A.deck j a z = z) :
    (rechartNested c hU hd).middle.value = c.middle.value := rfl

theorem rechartNested_outer {i j : A.Chart} {K : Set A.Model} (c : NestedCutoffs A i K)
    (hU : A.domain i = A.domain j)
    (hd : ∀ a : ZMod (A.order j), ∀ z ∈ A.domain j, A.deck j a z = z) :
    (rechartNested c hU hd).outer.value = c.outer.value := rfl

/-- Insert just the middle cutoff between an actual fixed partition profile
and its actual fixed enlarged guard. The original enlarged support is
exactly retained; the middle choice is made only once per finite profile. -/
theorem guarded_nested_exists (i : A.Chart) (f η : A.Model → ℝ)
    (hf : ContDiff ℝ ∞ f) (hη : ContDiff ℝ ∞ η)
    (hfc : HasCompactSupport f) (hηc : HasCompactSupport η)
    (hfU : tsupport f ⊆ A.domain i) (hηU : tsupport η ⊆ A.domain i)
    (hfr : ∀ z, 0 ≤ f z ∧ f z ≤ 1) (hηr : ∀ z, 0 ≤ η z ∧ η z ≤ 1)
    (h1 : ∀ᶠ z in 𝓝ˢ (tsupport f), η z = 1)
    (hd : ∀ a : ZMod (A.order i), ∀ z ∈ A.domain i, A.deck i a z = z) :
    ∃ c : NestedCutoffs A i ∅,
      c.inner.value = f ∧ c.outer.value = η ∧ c.outer.carrier = tsupport η := by
  obtain ⟨N,hN,hfN,hN1⟩ := eventually_nhdsSet_iff_exists.mp h1
  have hNη : N ⊆ tsupport η := by
    intro z hz
    apply subset_tsupport η
    change η z ≠ 0
    rw [hN1 z hz]
    exact one_ne_zero
  obtain ⟨ε,hε,hQc,hQe,hce,heN,bump,guard,Nb,Ng,hb,hg,hbQ,hgQ,hr,hNb,hNg,hKN,hcNg,hb1,hg1⟩ :=
    originalBumpPair hN hfc hfN
  let Q := NativeMollifiers.inflatedSupport A.dimension (tsupport f) ε
  have hQN : Q ⊆ N := hce.trans heN
  have hNbQ : Nb ⊆ Q := by
    intro z hz
    apply hbQ
    apply subset_tsupport bump
    change bump z ≠ 0
    rw [hb1 z hz]
    exact one_ne_zero
  let inner : NativeCutoff A i ∅ := {
    value := f, carrier := tsupport f, plateau := ∅,
    compact_carrier := hfc, carrier_subset := hfU, open_plateau := isOpen_empty,
    contains := subset_rfl, plateau_subset := empty_subset _, smooth := hf,
    support_subset := subset_rfl, range := hfr, one := fun _ h => h.elim,
    invariant := fun a z hz => congrArg f (hd a z hz) }
  let middle : NativeCutoff A i inner.carrier := {
    value := bump, carrier := Q, plateau := Nb,
    compact_carrier := hQc, carrier_subset := hQN.trans (hNη.trans hηU),
    open_plateau := hNb, contains := hKN, plateau_subset := hNbQ, smooth := hb,
    support_subset := hbQ, range := fun z => ⟨(hr z).1,(hr z).2.1⟩,
    one := hb1, invariant := fun a z hz => congrArg bump (hd a z hz) }
  let outer : NativeCutoff A i middle.carrier := {
    value := η, carrier := tsupport η, plateau := N,
    compact_carrier := hηc, carrier_subset := hηU,
    open_plateau := hN, contains := hQN, plateau_subset := hNη, smooth := hη,
    support_subset := subset_rfl, range := hηr, one := hN1,
    invariant := fun a z hz => congrArg η (hd a z hz) }
  exact ⟨⟨inner,middle,outer⟩,rfl,rfl,rfl⟩

/-- Choice is at the finite original profile, before any translation index
exists. All infinite uses below transport this same record unchanged. -/
def guardedNested (i : A.Chart) (f η : A.Model → ℝ)
    (hf : ContDiff ℝ ∞ f) (hη : ContDiff ℝ ∞ η)
    (hfc : HasCompactSupport f) (hηc : HasCompactSupport η)
    (hfU : tsupport f ⊆ A.domain i) (hηU : tsupport η ⊆ A.domain i)
    (hfr : ∀ z, 0 ≤ f z ∧ f z ≤ 1) (hηr : ∀ z, 0 ≤ η z ∧ η z ≤ 1)
    (h1 : ∀ᶠ z in 𝓝ˢ (tsupport f), η z = 1)
    (hd : ∀ a : ZMod (A.order i), ∀ z ∈ A.domain i, A.deck i a z = z) :
    NestedCutoffs A i ∅ :=
  Classical.choose (guarded_nested_exists i f η hf hη hfc hηc hfU hηU hfr hηr h1 hd)

theorem guardedNested_readback (i : A.Chart) (f η : A.Model → ℝ)
    (hf : ContDiff ℝ ∞ f) (hη : ContDiff ℝ ∞ η)
    (hfc : HasCompactSupport f) (hηc : HasCompactSupport η)
    (hfU : tsupport f ⊆ A.domain i) (hηU : tsupport η ⊆ A.domain i)
    (hfr : ∀ z, 0 ≤ f z ∧ f z ≤ 1) (hηr : ∀ z, 0 ≤ η z ∧ η z ≤ 1)
    (h1 : ∀ᶠ z in 𝓝ˢ (tsupport f), η z = 1)
    (hd : ∀ a : ZMod (A.order i), ∀ z ∈ A.domain i, A.deck i a z = z) :
    let c := guardedNested i f η hf hη hfc hηc hfU hηU hfr hηr h1 hd
    c.inner.value = f ∧ c.outer.value = η ∧ c.outer.carrier = tsupport η :=
  Classical.choose_spec (guarded_nested_exists i f η hf hη hfc hηc hfU hηU hfr hηr h1 hd)
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P053E28

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P053E28
open Set Function Filter _root_.Topology
open scoped ContDiff Topology
section SignRestriction
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  (ε : E → ℝ) (σ : ℝ) (f : E → ℝ)

def signRestricted (z : E) : ℝ := if ε z = σ then f z else 0

theorem signRestricted_tsupport : tsupport (signRestricted ε σ f) ⊆ tsupport f := by
  apply closure_mono
  intro z hz
  by_contra hf
  exact hz (by simp [signRestricted,notMem_support.mp hf])

theorem signRestricted_compact (hf : HasCompactSupport f) :
    HasCompactSupport (signRestricted ε σ f) :=
  hf.of_isClosed_subset isClosed_closure (signRestricted_tsupport ε σ f)

variable {U : Set E}
  (hU : tsupport f ⊆ U)
  (hε : ∀ z ∈ U, ∀ᶠ y in 𝓝 z, ε y = ε z)

include hU hε in
theorem signRestricted_sign (z : E) (hz : z ∈ tsupport (signRestricted ε σ f)) : ε z = σ := by
  by_contra hs
  have hzU := hU (signRestricted_tsupport ε σ f hz)
  have he : signRestricted ε σ f =ᶠ[𝓝 z] 0 := by
    filter_upwards [hε z hzU] with y hy
    simp [signRestricted,hy,hs]
  exact (notMem_tsupport_iff_eventuallyEq.mpr he) hz

include hU hε in
theorem signRestricted_smooth (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (signRestricted ε σ f) := by
  apply contDiff_iff_contDiffAt.mpr
  intro z
  by_cases hz : z ∈ tsupport (signRestricted ε σ f)
  · have hzU := hU (signRestricted_tsupport ε σ f hz)
    have hs := signRestricted_sign ε σ f hU hε z hz
    apply hf.contDiffAt.congr_of_eventuallyEq
    filter_upwards [hε z hzU] with y hy
    simp [signRestricted,hy,hs]
  · exact (contDiffAt_const : ContDiffAt ℝ ∞ (fun _ : E => (0 : ℝ)) z).congr_of_eventuallyEq
      (notMem_tsupport_iff_eventuallyEq.mp hz)

include hU hε in
theorem signRestricted_one_nhds (η : E → ℝ)
    (hη : ∀ᶠ z in 𝓝ˢ (tsupport f), η z = 1) :
    ∀ᶠ z in 𝓝ˢ (tsupport (signRestricted ε σ f)), signRestricted ε σ η z = 1 := by
  rw [eventually_nhdsSet_iff_forall]
  intro z hz
  have hzf := signRestricted_tsupport ε σ f hz
  have hs := signRestricted_sign ε σ f hU hε z hz
  filter_upwards [hε z (hU hzf),hη.filter_mono (nhds_le_nhdsSet hzf)] with y hy hηy
  simp [signRestricted,hy,hs,hηy]

theorem signRestricted_range (hf : ∀ z, 0 ≤ f z ∧ f z ≤ 1) (z : E) :
    0 ≤ signRestricted ε σ f z ∧ signRestricted ε σ f z ≤ 1 := by
  by_cases h : ε z = σ
  · simpa only [signRestricted,if_pos h] using hf z
  · simp only [signRestricted,if_neg h]
    constructor <;> norm_num

theorem signRestricted_square (z : E) (hεz : ε z ^ 2 = 1) :
    signRestricted ε 1 f z ^ 2 + signRestricted ε (-1) f z ^ 2 = f z ^ 2 := by
  rcases sq_eq_one_iff.mp hεz with h | h
  · norm_num [signRestricted,h]
  · norm_num [signRestricted,h]
end SignRestriction
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P053E28

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P053E28
open Set Function Filter _root_.Topology
open scoped ContDiff Topology
section FixedLinearProfile
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  (e : E ≃L[ℝ] F) (f : E → ℝ) (hf : HasCompactSupport f)

include hf in
theorem linear_profile_tsupport :
    tsupport (fun z => f (e.symm z)) ⊆ e '' tsupport f := by
  apply closure_minimal _ (hf.image e.continuous).isClosed
  intro z hz
  exact ⟨e.symm z,subset_tsupport f hz,e.apply_symm_apply z⟩

include hf in
theorem linear_profile_one_nhds (η : E → ℝ)
    (hη : ∀ᶠ z in 𝓝ˢ (tsupport f), η z = 1) :
    ∀ᶠ z in 𝓝ˢ (tsupport (fun w => f (e.symm w))), η (e.symm z) = 1 := by
  rw [eventually_nhdsSet_iff_forall]
  intro z hz
  obtain ⟨x,hx,rfl⟩ := linear_profile_tsupport e f hf hz
  have h := hη.filter_mono (nhds_le_nhdsSet hx)
  have he : Tendsto e.symm (𝓝 (e x)) (𝓝 x) := by
    simpa only [ContinuousAt,e.symm_apply_apply] using (e.symm.continuous.continuousAt : ContinuousAt e.symm (e x))
  exact he.eventually h
end FixedLinearProfile
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P053E28
