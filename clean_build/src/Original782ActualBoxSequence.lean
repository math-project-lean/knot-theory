import Original782ActualLocalLeg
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
def actual782BoxPosition (a : axisPlane) (r : ℝ) (q : axisBox a r) : Model 4 :=
  axisBoxJoin (q.1.val,q.2.val)
theorem actual782Box_range (a : axisPlane) (r : ℝ) :
    range (actual782BoxPosition a r) = originalSplitE4 '' (Metric.ball a r ×ˢ Metric.ball (0:E2) r) := by
  ext z
  constructor
  · rintro ⟨q,rfl⟩
    exact ⟨(q.1.val,q.2.val),⟨q.1.property,by simpa only [Metric.mem_ball,dist_zero_right] using q.2.property⟩,rfl⟩
  · rintro ⟨q,hq,rfl⟩
    exact ⟨(⟨q.1,hq.1⟩,⟨q.2,by simpa only [Metric.mem_ball,dist_zero_right] using hq.2⟩),rfl⟩
theorem actual782Box_open (a : axisPlane) (r : ℝ) : IsOpen (range (actual782BoxPosition a r)) := by
  rw [actual782Box_range]
  exact originalSplitE4.toHomeomorph.isOpenMap _ (Metric.isOpen_ball.prod Metric.isOpen_ball)
theorem actual782Box_axis (a : axisPlane) (r : ℝ) (q : axisBox a r) :
    normalProjection (actual782BoxPosition a r q)=q.2.val := join_normproj _
 theorem actual782Box_leg_approx (hS : S.GeometryConditions) (p : Completion.Surface d.disk)
    (a : axisPlane) (r : ℝ) (γ : ℝ → Model 4)
    (hc : ∀ t∈Icc (0:ℝ) 1,ContMDiffAt 𝓘(ℝ,ℝ) 𝓘(ℝ,Model 4) 1 γ t)
    (hγ : MapsTo γ (Icc 0 1) (range (actual782BoxPosition a r)))
    (h0 : normalProjection (γ 0) ≠ 0) (h1 : normalProjection (γ 1) ≠ 0)
    {ε : ℝ} (hε : 0<ε) :
    ∃ δ : ℝ → Model 4, ContDiff ℝ 1 δ ∧ δ 0=γ 0 ∧ δ 1=γ 1 ∧
      MapsTo δ (Icc 0 1) (range (actual782BoxPosition a r) ∩ {z | normalProjection z ≠ 0}) ∧
      ambientPathLength 𝓘(ℝ,Model 4) (m(p)) (range (actual782BoxPosition a r)∩{z|normalProjection z≠0}) (γ 0) (γ 1)
        (nativePathLength x d S p δ) ∧
      |nativePathLength x d S p δ-nativePathLength x d S p γ|<ε :=
  native782_local_leg_approx x d S hS p (actual782Box_open a r) γ hc hγ h0 h1 hε
 theorem actual782Box_leg_sequence (hS : S.GeometryConditions) (p : Completion.Surface d.disk)
    (a : axisPlane) (r : ℝ) (γ : ℝ → Model 4)
    (hc : ∀ t∈Icc (0:ℝ) 1,ContMDiffAt 𝓘(ℝ,ℝ) 𝓘(ℝ,Model 4) 1 γ t)
    (hγ : MapsTo γ (Icc 0 1) (range (actual782BoxPosition a r)))
    (h0 : normalProjection (γ 0) ≠ 0) (h1 : normalProjection (γ 1) ≠ 0) :
    ∃ δ : ℕ → ℝ → Model 4,
      (∀ k,ContDiff ℝ 1 (δ k) ∧ δ k 0=γ 0 ∧ δ k 1=γ 1 ∧
        MapsTo (δ k) (Icc 0 1) (range (actual782BoxPosition a r)∩{z|normalProjection z≠0}) ∧
        ambientPathLength 𝓘(ℝ,Model 4) (m(p)) (range (actual782BoxPosition a r)∩{z|normalProjection z≠0})
          (γ 0) (γ 1) (nativePathLength x d S p (δ k))) ∧
      Tendsto (fun k=>nativePathLength x d S p (δ k)) atTop (𝓝 (nativePathLength x d S p γ)) := by
  have ap (k:ℕ) := actual782Box_leg_approx x d S hS p a r γ hc hγ h0 h1
    (show 0<(1:ℝ)/(k+1) by positivity)
  choose δ hs he0 he1 hi hp hd using ap
  refine ⟨δ,fun k=>⟨hs k,he0 k,he1 k,hi k,hp k⟩,?_⟩
  apply tendsto_iff_dist_tendsto_zero.mpr
  have hbound : ∀ k,dist (nativePathLength x d S p (δ k)) (nativePathLength x d S p γ) ≤ (1:ℝ)/(k+1) :=
    fun k=>by simpa only [Real.dist_eq] using (hd k).le
  exact squeeze_zero (fun _=>dist_nonneg) hbound tendsto_one_div_add_atTop_nhds_zero_nat
#print axioms actual782Box_leg_sequence
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.Native782
