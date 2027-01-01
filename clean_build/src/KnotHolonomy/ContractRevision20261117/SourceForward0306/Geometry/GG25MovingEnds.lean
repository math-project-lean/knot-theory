import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25IntrinsicCost
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter
open scoped Topology ContDiff Manifold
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
def shiftPath (γ : ℝ→Model 4) (w : E2) (t : ℝ) := γ t+normalInclusion w
theorem dense_shift_off (γ : ℝ→Model 4) (hc : ContDiff ℝ 1 γ) :
    Dense {w | ∀ t∈Icc (0:ℝ) 1,normalProjection (shiftPath γ w t)≠0} := by
  let bad := fun t=> -normalProjection (γ t)
  have diff : Differentiable ℝ bad := (normalProjection.differentiable.comp (hc.differentiable (by simp))).neg
  have dh : dimH (Icc (0:ℝ) 1)<(Module.finrank ℝ E2 : ENNReal) := by
    apply lt_of_le_of_lt (dimH_mono (subset_univ _))
    rw [Real.dimH_univ_eq_finrank,Module.finrank_self,finrank_euclideanSpace_fin]; norm_num
  apply (diff.differentiableOn.dense_compl_image_of_dimH_lt_finrank dh).mono
  intro w hw t ht e
  apply hw
  refine ⟨t,ht,?_⟩
  change normalProjection (γ t+normalInclusion w)=0 at e
  rw [map_add,original_normalProjection_inclusion] at e
  exact (eq_neg_of_add_eq_zero_right e).symm

def chord (x y : Model 4) (t : ℝ) := x+t • (y-x)
theorem chord_ends (x y : Model 4) : chord x y 0=x ∧ chord x y 1=y := by simp [chord]
theorem chord_cost_cont (hS : S.GeometryConditions) (p : Completion.Surface d.disk) :
    Continuous (fun z : Model 4 × Model 4 => nativePathLength x d S p (chord z.1 z.2)) := by
  have der (z : Model 4 × Model 4) (t : ℝ) : deriv (chord z.1 z.2) t=z.2-z.1 := by
    unfold chord
    simpa only [zero_add,one_smul,Pi.add_def,id_eq] using ((hasDerivAt_const t z.1).add ((hasDerivAt_id t).smul_const (z.2-z.1))).deriv
  have cm := (actualCoverMetricTensor_contDiff n (S.metricData.surfaceMetrics p)
    (S.metricData.normalConnections p) (hS.metric.2.1.2.1 p)).continuous
  unfold nativePathLength
  simp only [der]
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' _ 0 1
  let Z (q : (Model 4 × Model 4) × ℝ) := chord q.1.1 q.1.2 q.2
  let V (q : (Model 4 × Model 4) × ℝ) := q.1.2-q.1.1
  have cz : Continuous Z := by dsimp [Z,chord]; fun_prop
  have cv : Continuous V := by dsimp [V]; fun_prop
  exact Real.continuous_sqrt.comp (((cm.comp cz).clm_apply cv).clm_apply cv)
theorem chord_cost_self (p : Completion.Surface d.disk) (z : Model 4) :
    nativePathLength x d S p (chord z z)=0 := by
  have eq : chord z z = fun _ => z := funext (fun t => by simp [chord])
  simp [nativePathLength,eq]
theorem compactPath_inside_open {T : Type*} [TopologicalSpace T] (W : T → C(ℝ,Model 4))
    (cw : Continuous (uncurry fun t s => W t s)) (u : T) {U : Set (Model 4)} (hU : IsOpen U)
    (hu : MapsTo (W u) (Icc 0 1) U) : ∀ᶠ z in 𝓝 u, MapsTo (W z) (Icc 0 1) U :=
  (ContinuousMap.continuous_of_continuous_uncurry W cw).continuousAt.preimage_mem_nhds
    ((ContinuousMap.isOpen_setOf_mapsTo isCompact_Icc hU).mem_nhds hu)
theorem nearby_chord (hS : S.GeometryConditions) (p : Completion.Surface d.disk)
    {V : Set (Model 4)} (hv : IsOpen V) (z : Model 4) (hz : z∈V) {ε : ℝ} (hε : 0<ε) :
    ∀ᶠ q in 𝓝 (z,z), MapsTo (chord q.1 q.2) (Icc 0 1) V ∧ nativePathLength x d S p (chord q.1 q.2)<ε := by
  let W (q : Model 4 × Model 4) : C(ℝ,Model 4) := ⟨chord q.1 q.2,by unfold chord; fun_prop⟩
  have inside := compactPath_inside_open W (by change Continuous (fun u : (Model 4 × Model 4) × ℝ=>chord u.1.1 u.1.2 u.2); unfold chord; fun_prop)
    (z,z) hv (fun t _ => by simpa [W,chord] using hz)
  exact inside.and ((chord_cost_cont x d S hS p).continuousAt.eventually (Iio_mem_nhds (by simpa only [chord_cost_self] using hε)))
theorem shift_cost_cont (hS : S.GeometryConditions) (p : Completion.Surface d.disk)
    (γ : ℝ→Model 4) (hc : ContDiff ℝ 1 γ) :
    Continuous (fun w=>nativePathLength x d S p (shiftPath γ w)) := by
  have der (w : E2) (t : ℝ) : deriv (shiftPath γ w) t=deriv γ t := by
    exact (((hc.differentiable (by simp) t).hasDerivAt).add_const (normalInclusion w)).deriv
  have cm := (actualCoverMetricTensor_contDiff n (S.metricData.surfaceMetrics p)
    (S.metricData.normalConnections p) (hS.metric.2.1.2.1 p)).continuous
  unfold nativePathLength
  simp only [der]
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' _ 0 1
  have cz : Continuous (fun q : E2 × ℝ=>shiftPath γ q.1 q.2) := (hc.continuous.comp continuous_snd).add (normalInclusion.continuous.comp continuous_fst)
  have cv := (hc.continuous_deriv (by simp)).comp (continuous_snd (X:=E2))
  exact Real.continuous_sqrt.comp (((cm.comp cz).clm_apply cv).clm_apply cv)
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25Canonical
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25Canonical.nearby_chord
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25Canonical.shift_cost_cont
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25Canonical.dense_shift_off
