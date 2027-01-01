import P053UniformProfilesOriginal
import P053E28ProductEllipticity
import P053E28ProductCutoffs

set_option quotPrecheck false
attribute [local instance] Classical.propDecidable

/-! Actual finite stationary profiles for the unchanged E27 operators. -/
noncomputable section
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
open scoped BigOperators Matrix ContDiff Matrix.Norms.Elementwise
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P053E28ProductUniform
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceActualCapSphereRegularity
open Geometry.GG41Original Geometry.GG41Product P037ActualNative
open Geometry.GG26CanonicalFibre Geometry.GG17 GG28Construction GG29Construction
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open KnotHolonomy.ContractRevision20261109.SourcePositiveMetricGram
open P038Geometry P053E28ProductFrames P046.SymbolMatrix P046.SymbolFourier
open I07FourierCore P053E28ProductCutoffs P053E28ProductEllipticity
open P038.Cutoffs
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


/-- Finite original labels and the unchanged integer GG39b grid. -/
abbrev IncomingProfileLabels := (IncomingChartIndex × IncomingChartIndex) × Bool
abbrev IncomingProfileIndices := IncomingProfileLabels × ℤ

def incomingProfileChart (j : IncomingProfileIndices) : (inA).Chart :=
  ((j.1.1.1,-(j.2 : ℝ)),j.1.2)

def incomingProfileSets (_j : IncomingProfileIndices) : Set E4 := ∅

def incomingProfileCuts (j : IncomingProfileIndices) :
    NestedCutoffs inA (incomingProfileChart j) (incomingProfileSets j) :=
  incomingNested n hn j.1 (-(j.2 : ℝ))

def incomingProfileLeading (j : IncomingProfileIndices) (a : Fin 4) : E4 → Matrix (Fin 12) (Fin 12) ℝ :=
  incomingRealLeading x d n hn S hS hAb anchor (j.1.1.1,j.1.2) (-(j.2 : ℝ)) a

theorem incomingProfileLeadingSmooth (j : IncomingProfileIndices) (a : Fin 4) :
    ContDiffOn ℝ ∞ (incomingProfileLeading x d n hn S hS hAb anchor j a) ((inA).domain (incomingProfileChart j)) :=
  incoming_realLeading_smooth x d n hn S hS hAb anchor (j.1.1.1,j.1.2) (-(j.2 : ℝ)) a

theorem incomingProfileInverse (j : IncomingProfileIndices) (z : E4)
    (hz : z ∈ (inA).domain (incomingProfileChart j)) (ξ : E4) (hξ : ξ ≠ 0) :
    IsUnit (p1dag (complexifyCoefficients (incomingProfileLeading x d n hn S hS hAb anchor j)) z ξ).det :=
  incoming_principal_det x d n hn S hS hAb anchor (j.1.1.1,j.1.2) (-(j.2 : ℝ)) z hz ξ hξ

def incomingProfileZero (j : IncomingProfileIndices) : E4 → Matrix (Fin 12) (Fin 12) ℝ :=
  incomingRealZero x d n hn S hS hAb anchor (j.1.1.1,j.1.2) (-(j.2 : ℝ))

theorem incomingProfileZeroSmooth (j : IncomingProfileIndices) :
    ContDiffOn ℝ ∞ (incomingProfileZero x d n hn S hS hAb anchor j) ((inA).domain (incomingProfileChart j)) :=
  incoming_realZero_smooth x d n hn S hS hAb anchor (j.1.1.1,j.1.2) (-(j.2 : ℝ))

def incomingProfileIndex (j : IncomingProfileIndices) : IncomingProfileLabels := j.1

def incomingProfileReference (v : IncomingProfileLabels) : IncomingProfileIndices := (v,0)

theorem incomingProfileDomains (j : IncomingProfileIndices) :
    (inA).domain (incomingProfileChart j) =
      (inA).domain (incomingProfileChart (incomingProfileReference (incomingProfileIndex j))) :=
  incoming_domain_translate j.1.1.1 (-(j.2 : ℝ)) (-((0 : ℤ) : ℝ)) j.1.2

theorem incomingProfileInner (j : IncomingProfileIndices) :
    (incomingProfileCuts n hn j).inner.value =
      (incomingProfileCuts n hn (incomingProfileReference (incomingProfileIndex j))).inner.value :=
  (incomingNested_same_profiles n hn j.1 (-(j.2 : ℝ))).1.trans
    (incomingNested_same_profiles n hn j.1 (-((0 : ℤ) : ℝ))).1.symm

theorem incomingProfileMiddle (j : IncomingProfileIndices) :
    (incomingProfileCuts n hn j).middle.value =
      (incomingProfileCuts n hn (incomingProfileReference (incomingProfileIndex j))).middle.value :=
  (incomingNested_same_profiles n hn j.1 (-(j.2 : ℝ))).2.1.trans
    (incomingNested_same_profiles n hn j.1 (-((0 : ℤ) : ℝ))).2.1.symm

theorem incomingProfileOuter (j : IncomingProfileIndices) :
    (incomingProfileCuts n hn j).outer.value =
      (incomingProfileCuts n hn (incomingProfileReference (incomingProfileIndex j))).outer.value :=
  (incomingNested_same_profiles n hn j.1 (-(j.2 : ℝ))).2.2.1.trans
    (incomingNested_same_profiles n hn j.1 (-((0 : ℤ) : ℝ))).2.2.1.symm

theorem incomingProfileLeadingStationary (j : IncomingProfileIndices) (a : Fin 4) :
    EqOn (incomingProfileLeading x d n hn S hS hAb anchor j a)
      (incomingProfileLeading x d n hn S hS hAb anchor (incomingProfileReference (incomingProfileIndex j)) a)
      ((inA).domain (incomingProfileChart j)) :=
  fun z hz => incoming_realLeading_translate x d n hn S hS hAb anchor (j.1.1.1,j.1.2)
    (-(j.2 : ℝ)) (-((0 : ℤ) : ℝ)) a z hz

theorem incomingProfileZeroStationary (j : IncomingProfileIndices) :
    EqOn (incomingProfileZero x d n hn S hS hAb anchor j)
      (incomingProfileZero x d n hn S hS hAb anchor (incomingProfileReference (incomingProfileIndex j)))
      ((inA).domain (incomingProfileChart j)) :=
  fun z hz => incoming_realZero_translate x d n hn S hS hAb anchor (j.1.1.1,j.1.2)
    (-(j.2 : ℝ)) (-((0 : ℤ) : ℝ)) z hz

/-- Named literal fields keep the original stationary-profile application
small. Every identity is supplied by the already constructed original data. -/
def incomingProfileType (s : ℤ) :=
  P053.E27Uniform.Profiles (A := inA) (κ := IncomingProfileLabels)
    incomingProfileChart incomingProfileSets (incomingProfileCuts n hn)
    (incomingProfileLeading x d n hn S hS hAb anchor) (incomingProfileLeadingSmooth x d n hn S hS hAb anchor) (incomingProfileInverse x d n hn S hS hAb anchor)
    (incomingProfileZero x d n hn S hS hAb anchor) (incomingProfileZeroSmooth x d n hn S hS hAb anchor) s

def incomingUniformProfiles (s : ℤ) : incomingProfileType x d n hn S hS hAb anchor s :=
  P053.E27Uniform.stationaryProfiles (A := inA) (r := 12)
    incomingProfileChart incomingProfileSets (incomingProfileCuts n hn)
    (incomingProfileLeading x d n hn S hS hAb anchor) (incomingProfileLeadingSmooth x d n hn S hS hAb anchor) (incomingProfileInverse x d n hn S hS hAb anchor)
    (incomingProfileZero x d n hn S hS hAb anchor) (incomingProfileZeroSmooth x d n hn S hS hAb anchor)
    incomingProfileIndex incomingProfileReference
    incomingProfileDomains
    (incomingProfileInner n hn)
    (incomingProfileMiddle n hn)
    (incomingProfileOuter n hn)
    (incomingProfileLeadingStationary x d n hn S hS hAb anchor)
    (incomingProfileZeroStationary x d n hn S hS hAb anchor) s

/-- Finite original labels and the unchanged integer GG39b grid. -/
abbrev OutgoingProfileLabels := (OutgoingChartIndex x d n hn × OutgoingChartIndex x d n hn) × Bool
abbrev OutgoingProfileIndices := (OutgoingProfileLabels x d n hn) × ℤ

def outgoingProfileChart (j : (OutgoingProfileIndices x d n hn)) : (outA).Chart :=
  ((j.1.1.1,-(j.2 : ℝ)),j.1.2)

def outgoingProfileSets (_j : (OutgoingProfileIndices x d n hn)) : Set E4 := ∅

def outgoingProfileCuts (j : (OutgoingProfileIndices x d n hn)) :
    NestedCutoffs outA (outgoingProfileChart x d n hn j) (outgoingProfileSets x d n hn j) :=
  outgoingNested x d n hn j.1 (-(j.2 : ℝ))

def outgoingProfileLeading (j : (OutgoingProfileIndices x d n hn)) (a : Fin 4) : E4 → Matrix (Fin 12) (Fin 12) ℝ :=
  outgoingRealLeading x d n hn S hS hAb anchor D (j.1.1.1,j.1.2) (-(j.2 : ℝ)) a

theorem outgoingProfileLeadingSmooth (j : (OutgoingProfileIndices x d n hn)) (a : Fin 4) :
    ContDiffOn ℝ ∞ (outgoingProfileLeading x d n hn S hS hAb anchor D j a) ((outA).domain (outgoingProfileChart x d n hn j)) :=
  outgoing_realLeading_smooth x d n hn S hS hAb anchor D (j.1.1.1,j.1.2) (-(j.2 : ℝ)) a

theorem outgoingProfileInverse (j : (OutgoingProfileIndices x d n hn)) (z : E4)
    (hz : z ∈ (outA).domain (outgoingProfileChart x d n hn j)) (ξ : E4) (hξ : ξ ≠ 0) :
    IsUnit (p1dag (complexifyCoefficients (outgoingProfileLeading x d n hn S hS hAb anchor D j)) z ξ).det :=
  outgoing_principal_det x d n hn S hS hAb anchor D (j.1.1.1,j.1.2) (-(j.2 : ℝ)) z hz ξ hξ

def outgoingProfileZero (j : (OutgoingProfileIndices x d n hn)) : E4 → Matrix (Fin 12) (Fin 12) ℝ :=
  outgoingRealZero x d n hn S hS hAb anchor D (j.1.1.1,j.1.2) (-(j.2 : ℝ))

theorem outgoingProfileZeroSmooth (j : (OutgoingProfileIndices x d n hn)) :
    ContDiffOn ℝ ∞ (outgoingProfileZero x d n hn S hS hAb anchor D j) ((outA).domain (outgoingProfileChart x d n hn j)) :=
  outgoing_realZero_smooth x d n hn S hS hAb anchor D (j.1.1.1,j.1.2) (-(j.2 : ℝ))

def outgoingProfileIndex (j : (OutgoingProfileIndices x d n hn)) : (OutgoingProfileLabels x d n hn) := j.1

def outgoingProfileReference (v : (OutgoingProfileLabels x d n hn)) : (OutgoingProfileIndices x d n hn) := (v,0)

theorem outgoingProfileDomains (j : (OutgoingProfileIndices x d n hn)) :
    (outA).domain (outgoingProfileChart x d n hn j) =
      (outA).domain (outgoingProfileChart x d n hn (outgoingProfileReference x d n hn (outgoingProfileIndex x d n hn j))) :=
  outgoing_domain_translate x d n hn j.1.1.1 (-(j.2 : ℝ)) (-((0 : ℤ) : ℝ)) j.1.2

theorem outgoingProfileInner (j : (OutgoingProfileIndices x d n hn)) :
    (outgoingProfileCuts x d n hn j).inner.value =
      (outgoingProfileCuts x d n hn (outgoingProfileReference x d n hn (outgoingProfileIndex x d n hn j))).inner.value :=
  (outgoingNested_same_profiles x d n hn j.1 (-(j.2 : ℝ))).1.trans
    (outgoingNested_same_profiles x d n hn j.1 (-((0 : ℤ) : ℝ))).1.symm

theorem outgoingProfileMiddle (j : (OutgoingProfileIndices x d n hn)) :
    (outgoingProfileCuts x d n hn j).middle.value =
      (outgoingProfileCuts x d n hn (outgoingProfileReference x d n hn (outgoingProfileIndex x d n hn j))).middle.value :=
  (outgoingNested_same_profiles x d n hn j.1 (-(j.2 : ℝ))).2.1.trans
    (outgoingNested_same_profiles x d n hn j.1 (-((0 : ℤ) : ℝ))).2.1.symm

theorem outgoingProfileOuter (j : (OutgoingProfileIndices x d n hn)) :
    (outgoingProfileCuts x d n hn j).outer.value =
      (outgoingProfileCuts x d n hn (outgoingProfileReference x d n hn (outgoingProfileIndex x d n hn j))).outer.value :=
  (outgoingNested_same_profiles x d n hn j.1 (-(j.2 : ℝ))).2.2.1.trans
    (outgoingNested_same_profiles x d n hn j.1 (-((0 : ℤ) : ℝ))).2.2.1.symm

theorem outgoingProfileLeadingStationary (j : (OutgoingProfileIndices x d n hn)) (a : Fin 4) :
    EqOn (outgoingProfileLeading x d n hn S hS hAb anchor D j a)
      (outgoingProfileLeading x d n hn S hS hAb anchor D (outgoingProfileReference x d n hn (outgoingProfileIndex x d n hn j)) a)
      ((outA).domain (outgoingProfileChart x d n hn j)) :=
  fun z hz => outgoing_realLeading_translate x d n hn S hS hAb anchor D (j.1.1.1,j.1.2)
    (-(j.2 : ℝ)) (-((0 : ℤ) : ℝ)) a z hz

theorem outgoingProfileZeroStationary (j : (OutgoingProfileIndices x d n hn)) :
    EqOn (outgoingProfileZero x d n hn S hS hAb anchor D j)
      (outgoingProfileZero x d n hn S hS hAb anchor D (outgoingProfileReference x d n hn (outgoingProfileIndex x d n hn j)))
      ((outA).domain (outgoingProfileChart x d n hn j)) :=
  fun z hz => outgoing_realZero_translate x d n hn S hS hAb anchor D (j.1.1.1,j.1.2)
    (-(j.2 : ℝ)) (-((0 : ℤ) : ℝ)) z hz

/-- Named literal fields keep the original stationary-profile application
small. Every identity is supplied by the already constructed original data. -/
def outgoingProfileType (s : ℤ) :=
  P053.E27Uniform.Profiles (A := outA) (κ := (OutgoingProfileLabels x d n hn))
    (outgoingProfileChart x d n hn) (outgoingProfileSets x d n hn) (outgoingProfileCuts x d n hn)
    (outgoingProfileLeading x d n hn S hS hAb anchor D) (outgoingProfileLeadingSmooth x d n hn S hS hAb anchor D) (outgoingProfileInverse x d n hn S hS hAb anchor D)
    (outgoingProfileZero x d n hn S hS hAb anchor D) (outgoingProfileZeroSmooth x d n hn S hS hAb anchor D) s

def outgoingUniformProfiles (s : ℤ) : outgoingProfileType x d n hn S hS hAb anchor D s :=
  P053.E27Uniform.stationaryProfiles (A := outA) (r := 12)
    (outgoingProfileChart x d n hn) (outgoingProfileSets x d n hn) (outgoingProfileCuts x d n hn)
    (outgoingProfileLeading x d n hn S hS hAb anchor D) (outgoingProfileLeadingSmooth x d n hn S hS hAb anchor D) (outgoingProfileInverse x d n hn S hS hAb anchor D)
    (outgoingProfileZero x d n hn S hS hAb anchor D) (outgoingProfileZeroSmooth x d n hn S hS hAb anchor D)
    (outgoingProfileIndex x d n hn) (outgoingProfileReference x d n hn)
    (outgoingProfileDomains x d n hn)
    (outgoingProfileInner x d n hn)
    (outgoingProfileMiddle x d n hn)
    (outgoingProfileOuter x d n hn)
    (outgoingProfileLeadingStationary x d n hn S hS hAb anchor D)
    (outgoingProfileZeroStationary x d n hn S hS hAb anchor D) s

#print axioms incomingUniformProfiles
#print axioms outgoingUniformProfiles
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P053E28ProductUniform
end

/-! Sum bounds use each actual chart's own coordinate lift of the same
physical point. The compact profile bounds are combined with guard overlap. -/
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
open Set Function Filter
open scoped BigOperators ContDiff Matrix.Norms.Elementwise
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P053E28ProductBudgets
open P053E28

theorem finite_stationary_pointwise_budget
    {E H ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup H] [NormedSpace ℝ H] [Fintype ι]
    (K : ι → Set E) (f : ι → ℝ → E → H) (m : ℕ)
    (h : ∃ C : ℝ, 0 ≤ C ∧ ∀ shift : ι → ℝ, ∀ j ≤ m, ∀ z : E,
      (∑ i, if z ∈ K i then ‖iteratedFDeriv ℝ j (f i (shift i)) z‖ else 0) ≤ C) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i a, ∀ j ≤ m, ∀ z ∈ K i,
      ‖iteratedFDeriv ℝ j (f i a) z‖ ≤ C := by
  classical
  obtain ⟨C,hC,hbound⟩ := h
  refine ⟨C,hC,?_⟩
  intro i a j hj z hz
  have hs : (if z ∈ K i then ‖iteratedFDeriv ℝ j (f i a) z‖ else 0) ≤
      ∑ q, if z ∈ K q then ‖iteratedFDeriv ℝ j (f q a) z‖ else 0 :=
    Finset.single_le_sum
      (f := fun q => if z ∈ K q then ‖iteratedFDeriv ℝ j (f q a) z‖ else 0)
      (fun q _ => by split_ifs <;> positivity) (Finset.mem_univ i)
  rw [if_pos hz] at hs
  exact hs.trans (hbound (fun _ => a) j hj z)

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P053E28ProductBudgets
end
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
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P053E28ProductBudgets
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceActualCapSphereRegularity
open Geometry.GG41Original Geometry.GG41Product P037ActualNative
open Geometry.GG26CanonicalFibre Geometry.GG17 GG28Construction GG29Construction
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open KnotHolonomy.ContractRevision20261109.SourcePositiveMetricGram
open P038Geometry P053E28ProductFrames P046.SymbolMatrix P046.SymbolFourier
open I07FourierCore P053E28ProductCutoffs P053E28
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


section incomingActive
local notation "VIndex" => (IncomingChartIndex × IncomingChartIndex) × Bool
local notation "IIndex" => VIndex × ℤ

def incomingActualCoordinate (p : IncomingCylinder) (vk : IIndex) : E4 :=
  if h : p ∈ incomingEnlarged n hn vk then Classical.choose h else 0

theorem incomingActualCoordinate_mem (p : IncomingCylinder) (vk : IIndex)
    (hvk : vk ∈ incomingActive n hn p) :
    incomingActualCoordinate n hn p vk ∈ (incomingFixedNested n hn vk.1).outer.carrier := by
  have h : p ∈ incomingEnlarged n hn vk := by simpa [incomingActive] using hvk
  simp only [incomingActualCoordinate,dif_pos h]
  exact (Classical.choose_spec h).1

theorem incomingActualCoordinate_projection (p : IncomingCylinder) (vk : IIndex)
    (hvk : vk ∈ incomingActive n hn p) :
    (inA).projection ((vk.1.1.1,-(vk.2 : ℝ)),vk.1.2) (incomingActualCoordinate n hn p vk) = p := by
  have h : p ∈ incomingEnlarged n hn vk := by simpa [incomingActive] using hvk
  simp only [incomingActualCoordinate,dif_pos h]
  exact (Classical.choose_spec h).2

theorem incoming_active_field_budget {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (f : VIndex → ℝ → E4 → H) (m : ℕ)
    (h : ∃ C : ℝ, 0 ≤ C ∧ ∀ shift : VIndex → ℝ, ∀ j ≤ m, ∀ z : E4,
      (∑ i, if z ∈ (incomingFixedNested n hn i).outer.carrier then
        ‖iteratedFDeriv ℝ j (f i (shift i)) z‖ else 0) ≤ C) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p : IncomingCylinder, ∀ j ≤ m,
      (∑ vk ∈ incomingActive n hn p,
        ‖iteratedFDeriv ℝ j (f vk.1 (-(vk.2 : ℝ))) (incomingActualCoordinate n hn p vk)‖) ≤ C := by
  obtain ⟨B,hB,hbound⟩ := finite_stationary_pointwise_budget
    (fun i => (incomingFixedNested n hn i).outer.carrier) f m h
  refine ⟨((Fintype.card VIndex * 7 : ℕ) : ℝ)*B,
    mul_nonneg (Nat.cast_nonneg _) hB,?_⟩
  intro p j hj
  exact finite_overlap_sum_bound (incomingActive n hn p) _ _ B hB (incomingActive_card n hn p)
    (fun vk hvk => hbound vk.1 (-(vk.2 : ℝ)) j hj _ (incomingActualCoordinate_mem n hn p vk hvk))

def incoming_active_zero_jets (m : ℕ) :=
  incoming_active_field_budget n hn
    (fun v a => incomingRealZero x d n hn S hS hAb anchor (v.1.1,v.2) a) m
    (incoming_actual_zero_finite_jets x d n hn S hS hAb anchor (fun v : VIndex => (v.1.1,v.2))
      (fun v => (incomingFixedNested n hn v).outer.carrier)
      (fun v => (incomingFixedNested n hn v).outer.compact_carrier)
      (fun v => (incomingFixedNested n hn v).outer.carrier_subset) m)

def incoming_active_source_jets (m : ℕ) :=
  incoming_active_field_budget n hn
    (fun v a => incomingPhysicalSource x d n hn S hS hAb anchor (v.1.1,v.2) a) m
    (incoming_actual_PhysicalSource_finite_jets x d n hn S hS hAb anchor (fun v : VIndex => (v.1.1,v.2))
      (fun v => (incomingFixedNested n hn v).outer.carrier)
      (fun v => (incomingFixedNested n hn v).outer.compact_carrier)
      (fun v => (incomingFixedNested n hn v).outer.carrier_subset) m)

def incoming_active_source_inverse_jets (m : ℕ) :=
  incoming_active_field_budget n hn
    (fun v a => incomingPhysicalSourceInverse x d n hn S hS hAb anchor (v.1.1,v.2) a) m
    (incoming_actual_PhysicalSourceInverse_finite_jets x d n hn S hS hAb anchor (fun v : VIndex => (v.1.1,v.2))
      (fun v => (incomingFixedNested n hn v).outer.carrier)
      (fun v => (incomingFixedNested n hn v).outer.compact_carrier)
      (fun v => (incomingFixedNested n hn v).outer.carrier_subset) m)

def incoming_active_target_inverse_jets (m : ℕ) :=
  incoming_active_field_budget n hn
    (fun v a => incomingPhysicalTargetInverse x d n hn S hS hAb anchor (v.1.1,v.2) a) m
    (incoming_actual_PhysicalTargetInverse_finite_jets x d n hn S hS hAb anchor (fun v : VIndex => (v.1.1,v.2))
      (fun v => (incomingFixedNested n hn v).outer.carrier)
      (fun v => (incomingFixedNested n hn v).outer.compact_carrier)
      (fun v => (incomingFixedNested n hn v).outer.carrier_subset) m)

theorem incoming_active_principal_jets (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p : IncomingCylinder, ∀ j ≤ m,
      (∑ vk ∈ incomingActive n hn p, ∑ a : Fin 4,
        ‖iteratedFDeriv ℝ j (incomingRealLeading x d n hn S hS hAb anchor (vk.1.1.1,vk.1.2) (-(vk.2 : ℝ)) a)
          (incomingActualCoordinate n hn p vk)‖) ≤ C := by
  obtain ⟨B,hB,hbound⟩ := finite_stationary_pointwise_budget
    (fun i : VIndex × Fin 4 => (incomingFixedNested n hn i.1).outer.carrier)
    (fun i a => incomingRealLeading x d n hn S hS hAb anchor (i.1.1.1,i.1.2) a i.2) m
    (incoming_actual_principal_finite_jets x d n hn S hS hAb anchor (fun v : VIndex => (v.1.1,v.2))
      (fun v => (incomingFixedNested n hn v).outer.carrier)
      (fun v => (incomingFixedNested n hn v).outer.compact_carrier)
      (fun v => (incomingFixedNested n hn v).outer.carrier_subset) m)
  refine ⟨((Fintype.card VIndex * 7 : ℕ) : ℝ)*(4*B),
    mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (by norm_num) hB),?_⟩
  intro p j hj
  apply finite_overlap_sum_bound (incomingActive n hn p) _ _ (4*B)
    (mul_nonneg (by norm_num) hB) (incomingActive_card n hn p)
  intro vk hvk
  calc
    _ ≤ ∑ _a : Fin 4, B := Finset.sum_le_sum (fun a _ =>
      hbound (vk.1,a) (-(vk.2 : ℝ)) j hj _ (incomingActualCoordinate_mem n hn p vk hvk))
    _ = 4*B := by simp

end incomingActive


section outgoingActive
local notation "VIndex" => (OutgoingChartIndex x d n hn × OutgoingChartIndex x d n hn) × Bool
local notation "IIndex" => VIndex × ℤ

def outgoingActualCoordinate (p : OutgoingCylinder x d n) (vk : IIndex) : E4 :=
  if h : p ∈ outgoingEnlarged x d n hn vk then Classical.choose h else 0

theorem outgoingActualCoordinate_mem (p : OutgoingCylinder x d n) (vk : IIndex)
    (hvk : vk ∈ outgoingActive x d n hn p) :
    outgoingActualCoordinate x d n hn p vk ∈ (outgoingFixedNested x d n hn vk.1).outer.carrier := by
  have h : p ∈ outgoingEnlarged x d n hn vk := by simpa [outgoingActive] using hvk
  simp only [outgoingActualCoordinate,dif_pos h]
  exact (Classical.choose_spec h).1

theorem outgoingActualCoordinate_projection (p : OutgoingCylinder x d n) (vk : IIndex)
    (hvk : vk ∈ outgoingActive x d n hn p) :
    (outA).projection ((vk.1.1.1,-(vk.2 : ℝ)),vk.1.2) (outgoingActualCoordinate x d n hn p vk) = p := by
  have h : p ∈ outgoingEnlarged x d n hn vk := by simpa [outgoingActive] using hvk
  simp only [outgoingActualCoordinate,dif_pos h]
  exact (Classical.choose_spec h).2

theorem outgoing_active_field_budget {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (f : VIndex → ℝ → E4 → H) (m : ℕ)
    (h : ∃ C : ℝ, 0 ≤ C ∧ ∀ shift : VIndex → ℝ, ∀ j ≤ m, ∀ z : E4,
      (∑ i, if z ∈ (outgoingFixedNested x d n hn i).outer.carrier then
        ‖iteratedFDeriv ℝ j (f i (shift i)) z‖ else 0) ≤ C) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p : OutgoingCylinder x d n, ∀ j ≤ m,
      (∑ vk ∈ outgoingActive x d n hn p,
        ‖iteratedFDeriv ℝ j (f vk.1 (-(vk.2 : ℝ))) (outgoingActualCoordinate x d n hn p vk)‖) ≤ C := by
  obtain ⟨B,hB,hbound⟩ := finite_stationary_pointwise_budget
    (fun i => (outgoingFixedNested x d n hn i).outer.carrier) f m h
  refine ⟨((Fintype.card VIndex * 7 : ℕ) : ℝ)*B,
    mul_nonneg (Nat.cast_nonneg _) hB,?_⟩
  intro p j hj
  exact finite_overlap_sum_bound (outgoingActive x d n hn p) _ _ B hB (outgoingActive_card x d n hn p)
    (fun vk hvk => hbound vk.1 (-(vk.2 : ℝ)) j hj _ (outgoingActualCoordinate_mem x d n hn p vk hvk))

def outgoing_active_zero_jets (m : ℕ) :=
  outgoing_active_field_budget x d n hn
    (fun v a => outgoingRealZero x d n hn S hS hAb anchor D (v.1.1,v.2) a) m
    (outgoing_actual_zero_finite_jets x d n hn S hS hAb anchor D (fun v : VIndex => (v.1.1,v.2))
      (fun v => (outgoingFixedNested x d n hn v).outer.carrier)
      (fun v => (outgoingFixedNested x d n hn v).outer.compact_carrier)
      (fun v => (outgoingFixedNested x d n hn v).outer.carrier_subset) m)

def outgoing_active_source_jets (m : ℕ) :=
  outgoing_active_field_budget x d n hn
    (fun v a => outgoingPhysicalSource x d n hn S hS hAb anchor D (v.1.1,v.2) a) m
    (outgoing_actual_PhysicalSource_finite_jets x d n hn S hS hAb anchor D (fun v : VIndex => (v.1.1,v.2))
      (fun v => (outgoingFixedNested x d n hn v).outer.carrier)
      (fun v => (outgoingFixedNested x d n hn v).outer.compact_carrier)
      (fun v => (outgoingFixedNested x d n hn v).outer.carrier_subset) m)

def outgoing_active_source_inverse_jets (m : ℕ) :=
  outgoing_active_field_budget x d n hn
    (fun v a => outgoingPhysicalSourceInverse x d n hn S hS hAb anchor D (v.1.1,v.2) a) m
    (outgoing_actual_PhysicalSourceInverse_finite_jets x d n hn S hS hAb anchor D (fun v : VIndex => (v.1.1,v.2))
      (fun v => (outgoingFixedNested x d n hn v).outer.carrier)
      (fun v => (outgoingFixedNested x d n hn v).outer.compact_carrier)
      (fun v => (outgoingFixedNested x d n hn v).outer.carrier_subset) m)

def outgoing_active_target_inverse_jets (m : ℕ) :=
  outgoing_active_field_budget x d n hn
    (fun v a => outgoingPhysicalTargetInverse x d n hn S hS hAb anchor D (v.1.1,v.2) a) m
    (outgoing_actual_PhysicalTargetInverse_finite_jets x d n hn S hS hAb anchor D (fun v : VIndex => (v.1.1,v.2))
      (fun v => (outgoingFixedNested x d n hn v).outer.carrier)
      (fun v => (outgoingFixedNested x d n hn v).outer.compact_carrier)
      (fun v => (outgoingFixedNested x d n hn v).outer.carrier_subset) m)

theorem outgoing_active_principal_jets (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p : OutgoingCylinder x d n, ∀ j ≤ m,
      (∑ vk ∈ outgoingActive x d n hn p, ∑ a : Fin 4,
        ‖iteratedFDeriv ℝ j (outgoingRealLeading x d n hn S hS hAb anchor D (vk.1.1.1,vk.1.2) (-(vk.2 : ℝ)) a)
          (outgoingActualCoordinate x d n hn p vk)‖) ≤ C := by
  obtain ⟨B,hB,hbound⟩ := finite_stationary_pointwise_budget
    (fun i : VIndex × Fin 4 => (outgoingFixedNested x d n hn i.1).outer.carrier)
    (fun i a => outgoingRealLeading x d n hn S hS hAb anchor D (i.1.1.1,i.1.2) a i.2) m
    (outgoing_actual_principal_finite_jets x d n hn S hS hAb anchor D (fun v : VIndex => (v.1.1,v.2))
      (fun v => (outgoingFixedNested x d n hn v).outer.carrier)
      (fun v => (outgoingFixedNested x d n hn v).outer.compact_carrier)
      (fun v => (outgoingFixedNested x d n hn v).outer.carrier_subset) m)
  refine ⟨((Fintype.card VIndex * 7 : ℕ) : ℝ)*(4*B),
    mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (by norm_num) hB),?_⟩
  intro p j hj
  apply finite_overlap_sum_bound (outgoingActive x d n hn p) _ _ (4*B)
    (mul_nonneg (by norm_num) hB) (outgoingActive_card x d n hn p)
  intro vk hvk
  calc
    _ ≤ ∑ _a : Fin 4, B := Finset.sum_le_sum (fun a _ =>
      hbound (vk.1,a) (-(vk.2 : ℝ)) j hj _ (outgoingActualCoordinate_mem x d n hn p vk hvk))
    _ = 4*B := by simp

end outgoingActive

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P053E28ProductBudgets
end

/-! The forward genuine target frame and the inverse physical density are
also retained, on the same enlarged product cutoff carriers. -/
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
open scoped ContDiff BigOperators Matrix.Norms.Elementwise
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P053E28MetricFrames
open P038Geometry NativeFiniteJets
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
universe u v
variable {M : Type u} [TopologicalSpace M] [T2Space M] {A : NativeAtlasData M}
  {V : Type v} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  (g : NativeMetricData A) (B : NativeAdjointData A (fun _ => V))
  (b : Module.Basis (Fin 4) ℝ (A).Model)

def physicalTarget (i : (A).Chart) (z : (A).Model) :
    (V × NativeAlternating (A).dimension 2 V) →L[ℝ] EuclideanSpace ℝ (Fin 12) :=
  halfDensity g i z • targetAmbient g B b i z

theorem physicalTarget_smooth (i : (A).Chart) :
    ContDiffOn ℝ ∞ (physicalTarget g B b i) ((A).domain i) := by
  letI : FiniteDimensional ℝ V := B.finiteDimensional i
  letI : FiniteDimensional ℝ (NativeAlternating A.dimension 2 V) :=
    FiniteDimensional.of_injective (twoFrame g B b i 0).toLinearMap (twoFrame g B b i 0).injective
  apply contDiffOn_clm_apply.mpr
  intro p
  exact (halfDensity_smooth g i).smul
    ((targetAmbient_smooth g B b i).clm_apply contDiffOn_const)

theorem targetAmbient_congr (i j : (A).Chart) (z : (A).Model)
    (hi : z ∈ (A).domain i) (hj : z ∈ (A).domain j) (hg : g.tensor i z = g.tensor j z)
    (hc : colour B i = colour B j) : targetAmbient g B b i z = targetAmbient g B b j z := by
  unfold targetAmbient
  rw [twoFrame_congr g B b i j z hi hj hg,hc]

theorem physicalTarget_congr (i j : (A).Chart) (z : (A).Model)
    (hi : z ∈ (A).domain i) (hj : z ∈ (A).domain j) (hg : g.tensor i z = g.tensor j z)
    (hc : colour B i = colour B j) : physicalTarget g B b i z = physicalTarget g B b j z := by
  unfold physicalTarget
  rw [halfDensity_congr g i j z hg,targetAmbient_congr g B b i j z hi hj hg hc]

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P053E28MetricFrames
end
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
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P053E28ProductBudgets
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceActualCapSphereRegularity
open Geometry.GG41Original Geometry.GG41Product P037ActualNative
open Geometry.GG26CanonicalFibre Geometry.GG17 GG28Construction GG29Construction
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open KnotHolonomy.ContractRevision20261109.SourcePositiveMetricGram
open P038Geometry P053E28ProductFrames P046.SymbolMatrix P046.SymbolFourier
open I07FourierCore P053E28ProductCutoffs P053E28 P053E28ActualCylinder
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


section incomingAdditionalFields
local notation "VIndex" => (IncomingChartIndex × IncomingChartIndex) × Bool

def incoming_active_density_jets (m : ℕ) :=
  incoming_active_field_budget n hn
    (fun v a => halfDensity inG ((v.1.1,a),v.2)) m
    (incoming_actual_density_finite_jets x d n hn S hS (fun v : VIndex => (v.1.1,v.2))
      (fun v => (incomingFixedNested n hn v).outer.carrier)
      (fun v => (incomingFixedNested n hn v).outer.compact_carrier)
      (fun v => (incomingFixedNested n hn v).outer.carrier_subset) m)

def incoming_active_inverse_density_jets (m : ℕ) :=
  incoming_active_field_budget n hn
    (fun v a => inverseHalfDensity inG ((v.1.1,a),v.2)) m
    (finite_stationary_coefficient_jets (E := E4) (H := ℝ)
      (fun v : VIndex => (inA).domain ((v.1.1,0),v.2))
      (fun v => (incomingFixedNested n hn v).outer.carrier)
      (fun v a => inverseHalfDensity inG ((v.1.1,a),v.2))
      (fun v => (inA).domain_open _)
      (fun v => (incomingFixedNested n hn v).outer.compact_carrier)
      (fun v => (incomingFixedNested n hn v).outer.carrier_subset)
      (fun v => inverseHalfDensity_smooth inG _)
      (fun v a z hz => by
        unfold inverseHalfDensity
        rw [P053E28MetricFrames.halfDensity_congr inG _ _ z
          (incoming_metric_translate x d n hn S hS v.1.1 a 0 v.2 z
            ((incoming_domain_translate  v.1.1 0 a v.2) ▸ hz))]) m)

def incoming_active_target_jets (m : ℕ) :=
  incoming_active_field_budget n hn
    (fun v a => P053E28MetricFrames.physicalTarget (A := inA)
      inG inB std ((v.1.1,a),v.2)) m
    (finite_stationary_coefficient_jets (E := E4)
      (fun v : VIndex => (inA).domain ((v.1.1,0),v.2))
      (fun v => (incomingFixedNested n hn v).outer.carrier)
      (fun v a => P053E28MetricFrames.physicalTarget (A := inA)
        inG inB std ((v.1.1,a),v.2))
      (fun v => (inA).domain_open _)
      (fun v => (incomingFixedNested n hn v).outer.compact_carrier)
      (fun v => (incomingFixedNested n hn v).outer.carrier_subset)
      (fun v => P053E28MetricFrames.physicalTarget_smooth (A := inA) inG inB std _)
      (fun v a z hz => P053E28MetricFrames.physicalTarget_congr (A := inA) inG inB std _ _ z
        ((incoming_domain_translate  v.1.1 0 a v.2) ▸ hz) hz
        (incoming_metric_translate x d n hn S hS v.1.1 a 0 v.2 z
          ((incoming_domain_translate  v.1.1 0 a v.2) ▸ hz))
        (incoming_colour_translate x d n S hS hAb anchor v.1.1 a 0 v.2)) m)

/-- The exact E17/E28 finite order is chosen anew for each signed order. -/
def incoming_requested_original_budgets (s : ℤ) :=
  And.intro (incoming_active_principal_jets x d n hn S hS hAb anchor (P046.FiniteBudget.coefficientJetBudget 4 s))
    (And.intro (incoming_active_zero_jets x d n hn S hS hAb anchor (P046.FiniteBudget.coefficientJetBudget 4 s))
    (And.intro (incoming_active_source_jets x d n hn S hS hAb anchor (P046.FiniteBudget.coefficientJetBudget 4 s))
    (And.intro (incoming_active_source_inverse_jets x d n hn S hS hAb anchor (P046.FiniteBudget.coefficientJetBudget 4 s))
    (And.intro (incoming_active_target_jets x d n hn S hS hAb anchor (P046.FiniteBudget.coefficientJetBudget 4 s))
    (And.intro (incoming_active_target_inverse_jets x d n hn S hS hAb anchor (P046.FiniteBudget.coefficientJetBudget 4 s))
    (And.intro (incoming_active_density_jets x d n hn S hS (P046.FiniteBudget.coefficientJetBudget 4 s))
    ((incoming_active_inverse_density_jets x d n hn S hS (P046.FiniteBudget.coefficientJetBudget 4 s)))))))))

end incomingAdditionalFields


section outgoingAdditionalFields
local notation "VIndex" => (OutgoingChartIndex x d n hn × OutgoingChartIndex x d n hn) × Bool

def outgoing_active_density_jets (m : ℕ) :=
  outgoing_active_field_budget x d n hn
    (fun v a => halfDensity outG ((v.1.1,a),v.2)) m
    (outgoing_actual_density_finite_jets x d n hn S anchor D (fun v : VIndex => (v.1.1,v.2))
      (fun v => (outgoingFixedNested x d n hn v).outer.carrier)
      (fun v => (outgoingFixedNested x d n hn v).outer.compact_carrier)
      (fun v => (outgoingFixedNested x d n hn v).outer.carrier_subset) m)

def outgoing_active_inverse_density_jets (m : ℕ) :=
  outgoing_active_field_budget x d n hn
    (fun v a => inverseHalfDensity outG ((v.1.1,a),v.2)) m
    (finite_stationary_coefficient_jets (E := E4) (H := ℝ)
      (fun v : VIndex => (outA).domain ((v.1.1,0),v.2))
      (fun v => (outgoingFixedNested x d n hn v).outer.carrier)
      (fun v a => inverseHalfDensity outG ((v.1.1,a),v.2))
      (fun v => (outA).domain_open _)
      (fun v => (outgoingFixedNested x d n hn v).outer.compact_carrier)
      (fun v => (outgoingFixedNested x d n hn v).outer.carrier_subset)
      (fun v => inverseHalfDensity_smooth outG _)
      (fun v a z hz => by
        unfold inverseHalfDensity
        rw [P053E28MetricFrames.halfDensity_congr outG _ _ z
          (outgoing_metric_translate x d n hn S anchor D v.1.1 a 0 v.2 z
            ((outgoing_domain_translate x d n hn v.1.1 0 a v.2) ▸ hz))]) m)

def outgoing_active_target_jets (m : ℕ) :=
  outgoing_active_field_budget x d n hn
    (fun v a => P053E28MetricFrames.physicalTarget (A := outA)
      outG outB std ((v.1.1,a),v.2)) m
    (finite_stationary_coefficient_jets (E := E4)
      (fun v : VIndex => (outA).domain ((v.1.1,0),v.2))
      (fun v => (outgoingFixedNested x d n hn v).outer.carrier)
      (fun v a => P053E28MetricFrames.physicalTarget (A := outA)
        outG outB std ((v.1.1,a),v.2))
      (fun v => (outA).domain_open _)
      (fun v => (outgoingFixedNested x d n hn v).outer.compact_carrier)
      (fun v => (outgoingFixedNested x d n hn v).outer.carrier_subset)
      (fun v => P053E28MetricFrames.physicalTarget_smooth (A := outA) outG outB std _)
      (fun v a z hz => P053E28MetricFrames.physicalTarget_congr (A := outA) outG outB std _ _ z
        ((outgoing_domain_translate x d n hn v.1.1 0 a v.2) ▸ hz) hz
        (outgoing_metric_translate x d n hn S anchor D v.1.1 a 0 v.2 z
          ((outgoing_domain_translate x d n hn v.1.1 0 a v.2) ▸ hz))
        (outgoing_colour_translate x d n hn S hS hAb anchor v.1.1 a 0 v.2)) m)

/-- The exact E17/E28 finite order is chosen anew for each signed order. -/
def outgoing_requested_original_budgets (s : ℤ) :=
  And.intro (outgoing_active_principal_jets x d n hn S hS hAb anchor D (P046.FiniteBudget.coefficientJetBudget 4 s))
    (And.intro (outgoing_active_zero_jets x d n hn S hS hAb anchor D (P046.FiniteBudget.coefficientJetBudget 4 s))
    (And.intro (outgoing_active_source_jets x d n hn S hS hAb anchor D (P046.FiniteBudget.coefficientJetBudget 4 s))
    (And.intro (outgoing_active_source_inverse_jets x d n hn S hS hAb anchor D (P046.FiniteBudget.coefficientJetBudget 4 s))
    (And.intro (outgoing_active_target_jets x d n hn S hS hAb anchor D (P046.FiniteBudget.coefficientJetBudget 4 s))
    (And.intro (outgoing_active_target_inverse_jets x d n hn S hS hAb anchor D (P046.FiniteBudget.coefficientJetBudget 4 s))
    (And.intro (outgoing_active_density_jets x d n hn S anchor D (P046.FiniteBudget.coefficientJetBudget 4 s))
    ((outgoing_active_inverse_density_jets x d n hn S anchor D (P046.FiniteBudget.coefficientJetBudget 4 s)))))))))

end outgoingAdditionalFields

#print axioms incoming_requested_original_budgets
#print axioms outgoing_requested_original_budgets
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P053E28ProductBudgets
end
