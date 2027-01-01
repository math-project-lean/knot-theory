import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25OriginalCartanIsLocallyGeneratedByTrueGlobalTestSections
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter
open scoped Topology ContDiff Manifold Matrix.Norms.Elementwise
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25Canonical
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.ContractRevision20261020 NativeEndParameterGeometry PositiveWeightSupply
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.Development ReferenceConnection SingularAnalysis.NormalCone
open GG17 GG20 GG22 GG24 GG01 GG13CoverNative
universe u


open GG13 GG14
variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) {n : ℕ}
  (S : ASDSetup.Raw.{u} d.disk n x.omega)
  (p₁ p₂ : Completion.Surface d.disk)
local notation "N" => normalUniformizingCoordinates n
set_option quotPrecheck false
local notation "C₁" => (S.atlas.charts p₁).chart
local notation "C₂" => (S.atlas.charts p₂).chart
local notation "F₁" => uniformizingMap S.completion n C₁
local notation "F₂" => uniformizingMap S.completion n C₂

open KnotHolonomy.ContractRevision20261109.SourceNativeProductAngleCover
open KnotHolonomy.ContractRevision20261020 NativeOriginalConeCoverMetric NativeNormalCoverMetricRegularity
local notation "m(" p ")" => actualCoverMetricTensor n (S.metricData.surfaceMetrics p) (S.metricData.normalConnections p)
open MeasureTheory
open GG26CanonicalFibre KnotHolonomy.FullContracts20261013.ASDNormalConventions
variable (hS : S.GeometryConditions) (hAb : AbelianBoundary S) (hPositive : PositiveNormalConvention S)
  (anchor : Circle) (D20 : GG20Data x d S anchor)
variable {a : axisPlane} {r : ℝ} (f : C(axisBox a r,Model 4)) (post : axisBoxPosting x d S p₁ p₂ f)




open GG21AdjointConjugation
local instance actualAmbientSectionFromTestsGNormedGroup : NormedAddCommGroup ActualModelEnd := ContinuousLinearMap.toNormedAddCommGroup
local instance actualAmbientSectionFromTestsGNormedSpace : NormedSpace ℝ ActualModelEnd := ContinuousLinearMap.toNormedSpace
local instance actualAmbientSectionFromTestsGOneNormedGroup : NormedAddCommGroup (Model 4 →L[ℝ] ActualModelEnd) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance actualAmbientSectionFromTestsGOneNormedSpace : NormedSpace ℝ (Model 4 →L[ℝ] ActualModelEnd) :=
  ContinuousLinearMap.toNormedSpace
open GG24 GG25Axis GG14 GG16 GG24Overlap
open GG13StrictEndLocation
variable {p : Completion.Surface d.disk}
open GG21PhysicalCoefficient
open GG21NativeTransportCoefficient GG21PhysicalODEReadback
open GG21ModelDerivative
open GG21EndMatrixDictionary GG21EndAlong GG21EndAdjoint
open KnotHolonomy.Analysis.SU2AngularConnection
open GG21EndFrame
open Bundle
def totalCartanSection : Section S.bundle := by
  classical
  exact fun y=>if h : y∈physicalEndOpen S.completion true then descendedOriginalCartan x d S hS hAb anchor ⟨y,h⟩ else 0
theorem totalCartanSection_on_end (q : physicalEndOpen S.completion true) :
    totalCartanSection x d S hS hAb anchor q.val=descendedOriginalCartan x d S hS hAb anchor q := by
  classical
  simp only [totalCartanSection,dif_pos q.property]
include hPositive D20 in
theorem actual_descended_Cartan_is_a_smooth_section_on_end [NeZero n] :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
    ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,AdjointModel)) ∞
      (fun y=>(⟨y,totalCartanSection x d S hS hAb anchor y⟩ : TotalSpace AdjointModel (Fiber S.bundle))) (physicalEndOpen S.completion true) := by
  classical
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  intro y hy
  let q : physicalEndOpen S.completion true := ⟨y,hy⟩
  obtain ⟨T,c,hT,hc,germ⟩ := genuine_Cartan_as_local_smooth_combination x d S hS hAb hPositive anchor D20 q
  let c' := fun j (p : ASDGeometry.Complement S.completion)=> if h : p∈physicalEndOpen S.completion true then c j ⟨p,h⟩ else 0
  have val (j) (p : physicalEndOpen S.completion true) : c' j p.val=c j p := by simp [c',p.property]
  have sc (j) : ContMDiffAt (𝓡 4) 𝓘(ℝ,ℝ) ∞ (c' j) y := by
    have h : ContMDiffAt (𝓡 4) 𝓘(ℝ,ℝ) ∞ (fun p : physicalEndOpen S.completion true=>c' j p.val) q :=
      (hc j).congr_of_eventuallyEq (Filter.Eventually.of_forall (val j))
    exact contMDiffAt_subtype_iff.mp h
  have sum_smooth (a : Finset (Fin (Module.finrank ℝ AdjointModel))) : ContMDiffAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,AdjointModel)) ∞
      (fun p=>(⟨p,∑ j∈a,c' j p • T j p⟩ : TotalSpace AdjointModel (Fiber S.bundle))) y := by
    induction a using Finset.induction with
    | empty =>
      simp only [Finset.sum_empty]
      first | exact contMDiffAt_zeroSection .. | exact (contMDiff_zeroSection (F:=AdjointModel) (E:=Fiber S.bundle) (IB:=𝓡 4) (n:=∞)) y | apply contMDiffAt_zeroSection
    | insert j a ja ih =>
      simp only [Finset.sum_insert ja]
      exact ((sc j).smul_section (hT j y)).add_section ih
  have local_eq : ∀ᶠ p in 𝓝 y, totalCartanSection x d S hS hAb anchor p=∑ j,c' j p • T j p := by
    rw [←(physicalEndOpen S.completion true).isOpen.isOpenEmbedding_subtypeVal.map_nhds_eq q]
    change ∀ᶠ p in 𝓝 q,totalCartanSection x d S hS hAb anchor p.val=∑ j,c' j p.val • T j p.val
    filter_upwards [germ] with p h
    rw [totalCartanSection_on_end]
    simpa only [val] using h.symm
  exact ((sum_smooth Finset.univ).congr_of_eventuallyEq (local_eq.mono (fun p e=>congrArg (fun v : Fiber S.bundle p=>(⟨p,v⟩ : TotalSpace AdjointModel (Fiber S.bundle))) e))).contMDiffWithinAt
include hPositive D20 in
theorem actual_global_smooth_Cartan_germ [NeZero n] (q : physicalEndOpen S.completion true) :
    ∃ T : Section S.bundle, SmoothSection S.bundle S.adjoint T ∧
      ∀ᶠ y in 𝓝 q,T y.val=descendedOriginalCartan x d S hS hAb anchor y := by
  classical
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  obtain ⟨χ,_,support⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I:=𝓡 4) q.val).mem_iff.mp
    ((physicalEndOpen S.completion true).isOpen.mem_nhds q.property)
  let T : Section S.bundle := (χ : ASDGeometry.Complement S.completion → ℝ) • totalCartanSection x d S hS hAb anchor
  have sm : SmoothSection S.bundle S.adjoint T := ContMDiffOn.smul_section_of_tsupport χ.contMDiff.contMDiffOn
    (physicalEndOpen S.completion true).isOpen support (actual_descended_Cartan_is_a_smooth_section_on_end x d S hS hAb hPositive anchor D20)
  refine ⟨T,sm,?_⟩
  have e : ∀ᶠ z in 𝓝 q,χ z.val=1 := continuous_subtype_val.continuousAt.eventually χ.eventuallyEq_one
  filter_upwards [e] with z hz
  change χ z.val • totalCartanSection x d S hS hAb anchor z.val=_
  rw [hz,one_smul,totalCartanSection_on_end]
#print axioms actual_descended_Cartan_is_a_smooth_section_on_end
#print axioms actual_global_smooth_Cartan_germ
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25Canonical
