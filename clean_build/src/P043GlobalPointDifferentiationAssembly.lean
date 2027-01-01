import P043GlobalPhysicalReadbacksAssembly
import P043EuclideanMetricPullback
import P043PhysicalGlobalFrameStep
import P043PhysicalGlobalFrameSmooth
set_option maxErrors 1 -- P043_GLOBAL_CONTINUATION_FIRST_ERROR_ONLY

/-! Preserved helper: P043GlobalOriginalPointLC. -/
section P043GlobalPointDifferentiationAssemblyPart1


/-! Levi-Civita covariance for the actual original metric pulled back
through an arbitrary genuine regular parameter. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 220000
set_option maxRecDepth 8192
open Set Function Filter Manifold
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043GlobalOriginalPointLC
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint
open KnotHolonomy.P002I02 P026LC
open KnotHolonomy.P043OriginalRegularTensor P043EuclideanMetricPullback
universe u
variable {K : Representative} {d : ImmersedDisk K} {n : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d n omega) (hS : S.GeometryConditions)
  (P : Model 4→Complement S.completion) (U : Set (Model 4)) (hU : IsOpen U)
  (hP : pointSmooth S P U)
  (g : Model 4→Model 4→L[ℝ]Model 4→L[ℝ]ℝ)
  (hg : ContDiffOn ℝ ∞ g U)
  (hgs : ∀z∈U,∀v t,g z v t=g z t v)
  (hgp : ∀z∈U,∀v,v≠0→0<g z v v)
  (hmetric : letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    ∀z∈U,∀v t,g z v t=S.metricData.metric.tensor (P z)
      (mfderiv (𝓡 4) (𝓡 4) P z v) (mfderiv (𝓡 4) (𝓡 4) P z t))

include hS hU hP hg hgs hgp hmetric in
theorem lc_fixed_chart (p : Complement S.completion) (z v t : Model 4)
    (hz : z∈U) (hreg : coordinates S P p z∈originalRegularDomain S p) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    P z∈(extChartAt (𝓡 4) p).source →
    fderiv ℝ (coordinates S P p) z (coefficient g z v t)=
      @HAdd.hAdd (Model 4) (Model 4) (Model 4) inferInstance
        (fderiv ℝ (fderiv ℝ (coordinates S P p)) z v t)
        ((originalNativeConnection S hS).christoffel (.inr p) (coordinates S P p z)
          (fderiv ℝ (coordinates S P p) z v) (fderiv ℝ (coordinates S P p) z t) : Model 4) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  intro hp
  change ContMDiffOn (𝓡 4) (𝓡 4) ∞ P U at hP
  let f := coordinates S P p
  have hf := coordinates_smooth S P U hU hP p z hz hp
  have hh := (originalPreferredChartTensor_smooth_regular S p).contDiffAt
    ((originalRegularDomain_open S p).mem_nhds hreg)
  have hnear := (hP.contMDiffAt (hU.mem_nhds hz)).continuousAt.eventually
    ((isOpen_extChartAt_source (I:=𝓡 4) p).mem_nhds hp)
  have hpull : ∀ᶠ y in 𝓝 z,∀a b,
      originalPreferredChartTensor S p (f y) (fderiv ℝ f y a) (fderiv ℝ f y b)=g y a b := by
    filter_upwards [hU.mem_nhds hz,hnear] with y hy hpy
    intro a b
    exact (P043GlobalOriginalPointReadbacks.metric_fixed_chart S P U hU hP p y a b hy hpy).trans
      (hmetric y hy a b).symm
  have H := coefficient_pullback g (originalPreferredChartTensor S p) f z hf
    (hg.contDiffAt (hU.mem_nhds hz)) hh (hgs z hz) (hgp z hz)
    (Eventually.of_forall (fun y=>originalPreferredChartTensor_symmetric S p y))
    (originalPreferredChartTensor_positive_regular S p (f z) hreg) hpull v t
  have he : coefficient (originalPreferredChartTensor S p) (f z)=
      (originalNativeConnection S hS).christoffel (.inr p) (f z) := by
    change coefficient ((originalNativeMetric S hS).tensor (.inr p)) (f z)=_
    rw [coefficient_native (originalNativeAtlas S) (originalNativeMetric S hS) (.inr p)]
    exact P043NativeMetricConnectionIdentity.nativeLC_eq_metricChristoffel
      (originalNativeAtlas S) (originalNativeMetric S hS) (.inr p) (f z) hreg
  rwa [he] at H

#print axioms lc_fixed_chart
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043GlobalOriginalPointLC

end
end P043GlobalPointDifferentiationAssemblyPart1

/-! Preserved helper: P043GlobalOriginalPointStep. -/
section P043GlobalPointDifferentiationAssemblyPart2


/-! Covariant differentiation of the literal original physical tensor
in a genuine varying parallel colour frame. This is the regular
parameter calculation used by the actual cylindrical columns. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 240000
set_option maxRecDepth 8192
open Set Function Filter Bundle Manifold
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043GlobalOriginalPointStep
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint
open KnotHolonomy.P002I02 P026TensorAllSlots P026Connection
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open KnotHolonomy.P043OriginalRegularTensor
universe u v
variable {K : Representative} {d : ImmersedDisk K} {n : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d n omega) (hS : S.GeometryConditions)
  {V : Type v} [NormedAddCommGroup V] [NormedSpace ℝ V]
local instance : FiberBundle AdjointModel (Fiber S.bundle) := S.adjoint.fiberBundle
local instance : VectorBundle ℝ AdjointModel (Fiber S.bundle) := S.adjoint.vectorBundle
local instance : ContMDiffVectorBundle ∞ AdjointModel (Fiber S.bundle) (𝓡 4) := S.adjoint.smoothBundle
variable (P : Model 4→Complement S.completion) (U : Set (Model 4)) (hU : IsOpen U)
  (hP : pointSmooth S P U)
  (g : Model 4→Model 4→L[ℝ]Model 4→L[ℝ]ℝ)
  (hg : ContDiffOn ℝ ∞ g U)
  (hgs : ∀z∈U,∀a b,g z a b=g z b a)
  (hgp : ∀z∈U,∀a,a≠0→0<g z a a)
  (hmetric : letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    ∀z∈U,∀a b,g z a b=S.metricData.metric.tensor (P z)
      (mfderiv (𝓡 4) (𝓡 4) P z a) (mfderiv (𝓡 4) (𝓡 4) P z b))
  (L : Model 4→V→L[ℝ]AdjointModel) (hL : ContDiffOn ℝ ∞ L U)
  (hparallel : letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    ∀z∈U,∀a c,fderiv ℝ L z a c+
      KnotHolonomy.ContractRevision20261117.SourceForward0306.P026Ordinary.actualOriginalCoefficients S.bundle S.adjoint S.reference S.nativeAdjoint (P z)
        (mfderiv (𝓡 4) (𝓡 4) P z a) (L z c)=0)
local notation "Γ" => P043EuclideanMetricPullback.coefficient g
local notation "Z" => (0 : Model 4→Model 4→L[ℝ]V→L[ℝ]V)

include hS hU hP hg hgs hgp hmetric hL hparallel in
theorem physical_step_in_chart {r : ℕ}
    (T : CovariantTensor S.bundle r) (hT : CovariantSobolev.SmoothTensor AdjointModel T)
    (s : Model 4→NativeOrdered 4 r V) (hs : ContDiffOn ℝ ∞ s U)
    (hread : ∀y∈U,∀a : Fin r→Model 4,L y (s y a)=value S T P y a)
    (p : Complement S.completion) (z : Model 4) (hz : z∈U)
    (hreg : coordinates S P p z∈originalRegularDomain S p) (a : Fin (r+1)→Model 4) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    P z∈(extChartAt (𝓡 4) p).source →
    L z (derivative Γ Z s z a)=
      value S (nativeCovariantTensor AdjointModel S.metricData.metric S.nativeAdjoint.val T hT) P z a := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  intro hp
  change ContMDiffOn (𝓡 4) (𝓡 4) ∞ P U at hP
  let f := coordinates S P p
  let t := KnotHolonomy.P043PhysicalGlobalFrame.tensor S T p
  let B := KnotHolonomy.P043PhysicalGlobalFrame.coefficient S p
  have hf := coordinates_smooth S P U hU hP p z hz hp
  have ht := KnotHolonomy.P043PhysicalGlobalFrame.tensor_smoothOn S T hT p
  have hnear := (hP.contMDiffAt (hU.mem_nhds hz)).continuousAt.eventually
    ((isOpen_extChartAt_source (I:=𝓡 4) p).mem_nhds hp)
  have hr : ∀ᶠ y in 𝓝 z,∀b : Fin r→Model 4,
      t (f y) (fun j=>fderiv ℝ f y (b j))=L y (s y b) := by
    filter_upwards [hU.mem_nhds hz,hnear] with y hy hpy
    intro b
    exact (P043GlobalOriginalPointReadbacks.tensor_readback S P U hU hP T p y hy b hpy).trans
      (hread y hy b).symm
  have hc (c : V) : L z (Z z (a 0) c)=
      fderiv ℝ L z (a 0) c+B (f z) (fderiv ℝ f z (a 0)) (L z c) := by
    have H := hparallel z hz (a 0) c
    rw [P043GlobalOriginalPointReadbacks.coefficient_read S P U hU hP p z (a 0) hz (L z c) hp] at H
    simpa only [Pi.zero_apply,ContinuousLinearMap.zero_apply,map_zero] using H.symm
  have hnatur := direction_natural Γ
    ((originalNativeConnection S hS).christoffel (.inr p)) Z B f L s t
    z (a 0) (Fin.tail a) (hf.differentiableAt (by simp))
    ((hf.fderiv_right (m:=1) (by simp)).differentiableAt (by simp))
    ((hL.contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp))
    ((hs.contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp))
    ((ht.contDiffAt ((originalRegularDomain_open S p).mem_nhds hreg)).differentiableAt (by simp))
    hr hc (fun b=>P043GlobalOriginalPointLC.lc_fixed_chart S hS P U hU hP
      g hg hgs hgp hmetric p z (a 0) b hz hreg hp)
  have hphys := KnotHolonomy.P043PhysicalGlobalFrame.physical_step S hS T hT p
    (originalRegularDomain S p) (originalRegularDomain_open S p) (fun _ h=>h)
    t ht (fun _ _=>rfl) (f z) hreg
  have hval := congrArg (fun R : NativeOrdered 4 (r+1) AdjointModel=>
    R (fun j=>fderiv ℝ f z (a j))) hphys
  change _=direction ((originalNativeConnection S hS).christoffel (.inr p)) B t
    (f z) (fderiv ℝ f z (a 0)) (fun j=>fderiv ℝ f z (Fin.tail a j)) at hval
  exact hnatur.symm.trans (hval.symm.trans
    (P043GlobalOriginalPointReadbacks.tensor_readback S P U hU hP
      (nativeCovariantTensor AdjointModel S.metricData.metric S.nativeAdjoint.val T hT) p z hz a hp))

#print axioms physical_step_in_chart
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043GlobalOriginalPointStep

end
end P043GlobalPointDifferentiationAssemblyPart2

/-! Preserved helper: P043GlobalOriginalPointJets. -/
section P043GlobalPointDifferentiationAssemblyPart3


/-! Every genuine original physical jet in a smooth parallel frame.
The original covariant iteration is proved by induction from its actual
first derivative, with no higher-jet readback supplied as an assumption. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 240000
set_option maxRecDepth 8192
open Set Function Filter Bundle Manifold
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043GlobalOriginalPointJets
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint
open KnotHolonomy.P002I02 P026TensorAllSlots P026Connection
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open KnotHolonomy.P043OriginalRegularTensor
universe u v
variable {K : Representative} {d : ImmersedDisk K} {n : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d n omega) (hS : S.GeometryConditions)
  {V : Type v} [NormedAddCommGroup V] [NormedSpace ℝ V]
local instance : FiberBundle AdjointModel (Fiber S.bundle) := S.adjoint.fiberBundle
local instance : VectorBundle ℝ AdjointModel (Fiber S.bundle) := S.adjoint.vectorBundle
local instance : ContMDiffVectorBundle ∞ AdjointModel (Fiber S.bundle) (𝓡 4) := S.adjoint.smoothBundle
variable (P : Model 4→Complement S.completion) (U : Set (Model 4)) (hU : IsOpen U)
  (hP : pointSmooth S P U)
  (g : Model 4→Model 4→L[ℝ]Model 4→L[ℝ]ℝ)
  (hg : ContDiffOn ℝ ∞ g U)
  (hgs : ∀z∈U,∀a b,g z a b=g z b a)
  (hgp : ∀z∈U,∀a,a≠0→0<g z a a)
  (hmetric : letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    ∀z∈U,∀a b,g z a b=S.metricData.metric.tensor (P z)
      (mfderiv (𝓡 4) (𝓡 4) P z a) (mfderiv (𝓡 4) (𝓡 4) P z b))
  (L : Model 4→V→L[ℝ]AdjointModel) (hL : ContDiffOn ℝ ∞ L U)
  (hparallel : letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    ∀z∈U,∀a c,fderiv ℝ L z a c+
      KnotHolonomy.ContractRevision20261117.SourceForward0306.P026Ordinary.actualOriginalCoefficients S.bundle S.adjoint S.reference S.nativeAdjoint (P z)
        (mfderiv (𝓡 4) (𝓡 4) P z a) (L z c)=0)
local notation "Γ" => P043EuclideanMetricPullback.coefficient g
local notation "Z" => (0 : Model 4→Model 4→L[ℝ]V→L[ℝ]V)

variable (hGamma : ContDiffOn ℝ ∞ (P043EuclideanMetricPullback.coefficient g) U)
open KnotHolonomy.P036OriginalAllJets

include hS hU hP hg hgs hgp hmetric hL hparallel hGamma in
theorem all_jets {r : ℕ} (T : SmoothTensor S r)
    (s : Model 4→NativeOrdered 4 r V) (hs : ContDiffOn ℝ ∞ s U)
    (hread : ∀y∈U,∀a : Fin r→Model 4,L y (s y a)=value S T.val P y a)
    (m : ℕ) (z : Model 4) (hz : z∈U) (v : Fin (r+m)→Model 4) :
    L z (P043NativeTensorAlgebra.jet Γ Z s m z v)=value S (jet S T m).val P z v := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  induction m generalizing z with
  | zero => exact hread z hz v
  | succ m ih =>
    let p := P z
    have hp : p∈(extChartAt (𝓡 4) p).source := mem_extChartAt_source p
    have hreg : coordinates S P p z∈originalRegularDomain S p := by
      simpa [coordinates,extChartAt] using originalRegularDomain_self S p
    have hj := P043NativeTensorAlgebra.jet_smoothOn Γ Z s hU hGamma contDiffOn_const hs m
    exact P043GlobalOriginalPointStep.physical_step_in_chart S hS P U hU hP
      g hg hgs hgp hmetric L hL hparallel (jet S T m).val (jet S T m).property
      (P043NativeTensorAlgebra.jet Γ Z s m) hj (fun y hy b=>ih y hy b) p z hz hreg v hp

#print axioms all_jets
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043GlobalOriginalPointJets

end
end P043GlobalPointDifferentiationAssemblyPart3

/-! Preserved helper: P043GlobalOriginalPointEnergy. -/
section P043GlobalPointDifferentiationAssemblyPart4


/-! Exact original physical energy in a genuine manifold chart carrying
a parallel orthonormal coefficient frame. This supplies all ranks for
both source and genuine scalar/self-dual forward target columns. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 260000
set_option maxRecDepth 8192
open Set Function Filter Bundle Manifold
open scoped Topology ContDiff Manifold BigOperators
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043GlobalOriginalPointEnergy
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint
open KnotHolonomy.P002I02 KnotHolonomy.P036OriginalNativePhysicalCore
open KnotHolonomy.P036OriginalAllJets NativeFiniteJets
open KnotHolonomy.ContractRevision20261020.NativeMetricPullbackTensorNorm
open KnotHolonomy.P043OriginalRegularTensor P037NativeAtlas
open P043NativeTensorAlgebra P043NativeMultiplierEnergy
universe u v w e h
variable {K : Representative} {d : ImmersedDisk K} {n : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d n omega) (hS : S.GeometryConditions)
  {M : Type w} [TopologicalSpace M] [T2Space M]
  {E : Type e} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type h} [TopologicalSpace H] [ChartedSpace H M]
  (I : ModelWithCorners ℝ E H) {Idx : Type w}
  (C : Idx→PartialDiffeomorph I (𝓡 4) M (Model 4) ∞)
  (cover : ∀p : M,∃i,p∈(C i).source)
  (g : NativeMetricData (ofDiffeomorphicCover I C cover)) (i : Idx)
  {V : Type v} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
local notation "A" => ofDiffeomorphicCover I C cover
local notation "Gamma" => P026LC.nativeLC A g i
local notation "Z" => (0 : Model 4→Model 4→L[ℝ]V→L[ℝ]V)
local instance : FiberBundle AdjointModel (Fiber S.bundle) := S.adjoint.fiberBundle
local instance : VectorBundle ℝ AdjointModel (Fiber S.bundle) := S.adjoint.vectorBundle
local instance : ContMDiffVectorBundle ∞ AdjointModel (Fiber S.bundle) (𝓡 4) := S.adjoint.smoothBundle
variable (P : Model 4→Complement S.completion) (U : Set (Model 4)) (hU : IsOpen U)
  (hUi : U⊆(C i).target) (hP : pointSmooth S P U)
  (hmetric : letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    ∀z∈U,∀a b,g.tensor i z a b=S.metricData.metric.tensor (P z)
      (mfderiv (𝓡 4) (𝓡 4) P z a) (mfderiv (𝓡 4) (𝓡 4) P z b))
  (L : Model 4→V≃ₗᵢ[ℝ]AdjointModel)
local notation "LF" => (fun z=>(L z).toContinuousLinearEquiv.toContinuousLinearMap)
local instance pointEnergyCanonicalCLMNormedAddCommGroup :
    NormedAddCommGroup (V →L[ℝ] AdjointModel) :=
  ContinuousLinearMap.toNormedAddCommGroup
    (𝕜 := ℝ) (𝕜₂ := ℝ) (E := V) (F := AdjointModel)
    (σ₁₂ := RingHom.id ℝ)
variable (hL : ContDiffOn ℝ ∞ (fun z : Model 4 => ((L z).toContinuousLinearEquiv.toContinuousLinearMap : V →L[ℝ] AdjointModel)) U)
  (hparallel : letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    ∀z∈U,∀a c,fderiv ℝ (fun z : Model 4 => ((L z).toContinuousLinearEquiv.toContinuousLinearMap : V →L[ℝ] AdjointModel)) z a c+
      KnotHolonomy.ContractRevision20261117.SourceForward0306.P026Ordinary.actualOriginalCoefficients S.bundle S.adjoint S.reference S.nativeAdjoint (P z)
        (mfderiv (𝓡 4) (𝓡 4) P z a) (L z c)=0)


include hmetric hUi in
theorem tangent_bijective (z : Model 4) (hz : z∈U) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    Bijective (mfderiv (𝓡 4) (𝓡 4) P z).toLinearMap := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  exact actualMetricPullback_bijective_of_positive S.metricData.metric (P z)
    (mfderiv (𝓡 4) (𝓡 4) P z).toLinearMap (fun v hv=>by
      change 0 < S.metricData.metric.tensor (P z)
        (mfderiv (𝓡 4) (𝓡 4) P z v)
        (mfderiv (𝓡 4) (𝓡 4) P z v)
      exact (congrArg (fun a : ℝ => 0 < a) (hmetric z hz v v)).mp
        (g.positive i z (hUi hz) v hv))

set_option maxHeartbeats 1200000 in -- P043_CP307_POINT_PAIRING_BUDGET
set_option diagnostics false in -- P043_CP307_POINT_PAIRING_BUDGET
include hS hU hUi hP hmetric hL hparallel in
theorem raw_pairing {r : ℕ} (T : SmoothTensor S r)
    (t : Model 4→NativeOrdered 4 r V) (ht : ContDiffOn ℝ ∞ t U)
    (hread : ∀y∈U,∀v : Fin r→Model 4,L y (t y v)=value S T.val P y v)
    (m : ℕ) (z : Model 4) (hz : z∈U) :
    coefficientEnergy (Geometry.GG37.nativeMetricFrame A g i z)
      (P043NativeTensorAlgebra.jet Gamma Z t m z)=
      ‖ContractRevision20261021.CovariantSobolev.weightedJet AdjointModel
        S.metricData.metric S.nativeAdjoint.val ASDDomains.coefficientBasis
        (fun _=>1) T.val m (P z)‖^2 := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.completion.ambientT2
  let J := KnotHolonomy.P036OriginalAllJets.jet S T m
  let j := P043NativeTensorAlgebra.jet Gamma Z t m z
  let D := mfderiv (𝓡 4) (𝓡 4) P z
  let F := (KnotHolonomy.ContractRevision20261117.SourceForward0306.P026Ordinary.actualOriginalFrame S.bundle (P z)).symm.trans (L z).symm
  have hreadJ (v : Fin (r+m)→Model 4) : j v=F (J.val (P z) (fun k=>D (v k))) := by
    apply (L z).injective
    change L z (j v)=L z ((L z).symm ((KnotHolonomy.ContractRevision20261117.SourceForward0306.P026Ordinary.actualOriginalFrame S.bundle (P z)).symm
      (J.val (P z) (fun k=>D (v k)))))
    rw [LinearIsometryEquiv.apply_symm_apply]
    letI : NormedAddCommGroup (V →L[ℝ] AdjointModel) :=
      ContinuousLinearMap.toNormedAddCommGroup
        (𝕜 := ℝ) (𝕜₂ := ℝ) (E := V) (F := AdjointModel)
        (σ₁₂ := RingHom.id ℝ)
    set_option backward.isDefEq.respectTransparency true in -- P043_CP329_POINT_ALL_JETS_TACTIC_ONLY
    have hJetsPrefix := @P043GlobalOriginalPointJets.all_jets K d n omega S hS V
      ‹NormedAddCommGroup V› (inferInstance : NormedSpace ℝ V)
      P U hU hP (g.tensor i)
      ((g.smooth i).mono hUi) (fun y hy=>g.symmetric i y (hUi hy))
      (fun y hy=>g.positive i y (hUi hy)) hmetric
      (fun z : Model 4 => ((L z).toContinuousLinearEquiv.toContinuousLinearMap : V →L[ℝ] AdjointModel))
    set_option backward.isDefEq.respectTransparency true in -- P043_CP331_POINT_REMAINING_ARGUMENTS_SAME_OPTION
    have hJets := @hJetsPrefix hL hparallel
      ((P026LC.nativeLC_smooth A g i).mono hUi) r T t ht hread m z hz v
    exact hJets -- P043_CP307_POINT_INFERRED_JETS
  have hnorm := actualWeightedTensor_norm_sq_of_pullback S.metricData.metric (P z) AdjointModel
    ASDDomains.coefficientBasis J.val D.toLinearMap
    (tangent_bijective S I C cover g i P U hUi hmetric z hz) F j hreadJ
  have hgram : actualTangentPullbackGram S.metricData.metric (P z) D.toLinearMap=
      KnotHolonomy.ContractRevision20261109.SourcePositiveMetricGram.metricGram
        (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis (g.tensor i z) := by
    ext b c
    exact (hmetric z hz (EuclideanSpace.basisFun (Fin 4) ℝ b)
      (EuclideanSpace.basisFun (Fin 4) ℝ c)).symm
  rw [hgram] at hnorm
  change ‖CovariantWeakSobolev.weightedTensor AdjointModel S.metricData.metric
    ASDDomains.coefficientBasis (fun _=>1) J.val (P z)‖^2=
      nativeOrderedPairing (V:=fun _=>V) g i z j j at hnorm
  have hEnergy :
      coefficientEnergy (Geometry.GG37.nativeMetricFrame A g i z) j=
        nativeOrderedPairing (V:=fun _=>V) g i z j j :=
    nativeOrderedEnergy_eq_intrinsic («A»:=A)
      (V:=fun _ : Idx=>V) (q:=r+m) g i z (hUi hz) j
  have hPhysical :
      ‖ContractRevision20261021.CovariantSobolev.weightedJet AdjointModel
        S.metricData.metric S.nativeAdjoint.val ASDDomains.coefficientBasis
        (fun _=>1) T.val m (P z)‖^2=
      ‖CovariantWeakSobolev.weightedTensor AdjointModel S.metricData.metric
        ASDDomains.coefficientBasis (fun _=>1) J.val (P z)‖^2 :=
    KnotHolonomy.P036OriginalJetNorm.revisedJet_weighted_norm_sq
      S T (fun _=>1) m (P z)
  have hPhysicalPairing :
      ‖ContractRevision20261021.CovariantSobolev.weightedJet AdjointModel
        S.metricData.metric S.nativeAdjoint.val ASDDomains.coefficientBasis
        (fun _=>1) T.val m (P z)‖^2=
        nativeOrderedPairing (V:=fun _=>V) g i z j j :=
    hPhysical.trans hnorm
  exact hEnergy.trans hPhysicalPairing.symm

include hS hU hUi hP hmetric hL hparallel in
theorem raw_energy {r : ℕ}
    (R : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S)
      (originalNativeAdjoint S) r) (s : OriginalCore S r R)
    (t : Model 4→NativeOrdered 4 r V) (ht : ContDiffOn ℝ ∞ t U)
    (hread : ∀y∈U,∀v : Fin r→Model 4,L y (t y v)=value S (physicalTensor S R s) P y v)
    (m : ℕ) (z : Model 4) (hz : z∈U) :
    jetEnergy Gamma Z t m (Geometry.GG37.nativeMetricFrame A g i z) z=
      nativeJetEnergy (originalNativeConnection S hS) (originalNativeMetric S hS) s m
        (.inr (P z)) (regularCenter S (P z)) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.completion.ambientT2
  rw [←nativeJetPairing_self_eq_energy (originalNativeConnection S hS) (originalNativeMetric S hS)
    s m (.inr (P z)) (regularCenter S (P z)) (regularCenter_mem S (P z))]
  unfold jetEnergy nativeJetPairing
  apply Finset.sum_congr rfl
  intro k hk
  exact (raw_pairing S hS I C cover g i P U hU hUi hP hmetric L hL hparallel
    ⟨physicalTensor S R s,physicalTensor_smooth S R s⟩ t ht hread k z hz).trans
      (KnotHolonomy.P036OriginalJetNorm.physical_weightedJet_norm_sq S hS R s k (P z))

#print axioms tangent_bijective
#print axioms raw_pairing
#print axioms raw_energy
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043GlobalOriginalPointEnergy

end
end P043GlobalPointDifferentiationAssemblyPart4
