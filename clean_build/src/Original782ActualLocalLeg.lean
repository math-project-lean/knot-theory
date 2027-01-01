import Original782NativeLengthAvoidance
import Reparam710LengthEquality
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.Native782
open GG25Canonical
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.ContractRevision20261020 NativeEndParameterGeometry PositiveWeightSupply
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.Development ReferenceConnection SingularAnalysis.NormalCone
open GG17 GG20 GG24 GG01 GG13CoverNative
universe u


open GG13 GG06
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
open GG02 Manifold
 theorem native782_speed (p : Completion.Surface d.disk) (γ : ℝ → Model 4) (t : ℝ) :
    ambientSpeed 𝓘(ℝ,Model 4) (m(p)) γ t = Real.sqrt (m(p) (γ t) (deriv γ t) (deriv γ t)) := by
  simp only [ambientSpeed, ambientVelocity, native739_velocity_identity]
  rfl
theorem native782_quadratic_continuous (hS : S.GeometryConditions) (p : Completion.Surface d.disk) :
    Continuous (fun z : TangentBundle 𝓘(ℝ,Model 4) (Model 4) => m(p) z.proj z.2 z.2) := by
  have cm := (actualCoverMetricTensor_contDiff n (S.metricData.surfaceMetrics p)
    (S.metricData.normalConnections p) (hS.metric.2.1.2.1 p)).continuous
  have h := (tangentBundleModelSpaceHomeomorph 𝓘(ℝ,Model 4)).continuous
  exact ((cm.comp (continuous_fst.comp h)).clm_apply (continuous_snd.comp h)).clm_apply (continuous_snd.comp h)
 theorem native782_local_leg_approx (hS : S.GeometryConditions) (p : Completion.Surface d.disk)
    {U : Set (Model 4)} (hU : IsOpen U) (γ : ℝ → Model 4)
    (hc : ∀ t∈Icc (0:ℝ) 1,ContMDiffAt 𝓘(ℝ,ℝ) 𝓘(ℝ,Model 4) 1 γ t)
    (hγ : MapsTo γ (Icc 0 1) U) (h0 : normalProjection (γ 0) ≠ 0) (h1 : normalProjection (γ 1) ≠ 0)
    {ε : ℝ} (hε : 0<ε) :
    ∃ δ : ℝ → Model 4, ContDiff ℝ 1 δ ∧ δ 0=γ 0 ∧ δ 1=γ 1 ∧
      MapsTo δ (Icc 0 1) (U ∩ {z | normalProjection z ≠ 0}) ∧
      ambientPathLength 𝓘(ℝ,Model 4) (m(p)) (U∩{z|normalProjection z≠0}) (γ 0) (γ 1)
        (nativePathLength x d S p δ) ∧
      |nativePathLength x d S p δ-nativePathLength x d S p γ|<ε := by
  have cg := native782_quadratic_continuous x d S hS p
  obtain ⟨sm,ins,e0,e1,_⟩ := smoothReparam_sameLeg 𝓘(ℝ,Model 4) (m(p)) cg U γ hc hγ
  have csm : ContDiff ℝ 1 (smoothReparam γ) := contMDiff_iff_contDiff.mp sm
  obtain ⟨δ,sd,d0,d1,ind,bd⟩ := nativeLength_puncture_approx x d S hS p hU
    (smoothReparam γ) csm (fun t _=>ins (mem_univ t)) (by rwa [e0]) (by rwa [e1]) hε
  have eqL : nativePathLength x d S p (smoothReparam γ)=nativePathLength x d S p γ := by
    simpa only [native782_speed,nativePathLength] using
      smoothReparam_physicalLength_eq 𝓘(ℝ,Model 4) (m(p)) cg γ hc
  rw [eqL] at bd
  rw [e0] at d0
  rw [e1] at d1
  refine ⟨δ,sd,d0,d1,ind,?_,bd⟩
  have leg := ambientPathLength.leg (I:=𝓘(ℝ,Model 4)) (G:=m(p)) δ
    (fun t _=>(contMDiff_iff_contDiff.mpr sd) t) ind
  simpa only [d0,d1,native782_speed,nativePathLength] using leg
#print axioms native782_local_leg_approx
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.Native782
