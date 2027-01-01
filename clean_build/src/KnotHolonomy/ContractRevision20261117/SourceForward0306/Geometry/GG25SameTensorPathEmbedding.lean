import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25PhysicalSmoothSquaredDistance
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25ActualAllPointDistance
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
open GC03 GC04 GC05 GC06
variable (p : Completion.Surface d.disk) (e : Coord 4 ≃L[ℝ] Model 4)
local notation "g" => fun y => tensorMatrix (originalTensor x d S p e y)
theorem original_metricSquare (y v : Coord 4) :
    metricSquare g y v = m(p) (e y) (e v) (e v) := by
  let B := originalTensor x d S p e y
  change (∑ i, ∑ j, v i * tensorMatrix B i j * v j) = B v v
  have split : ∑ i, v i • axisVector i = v := by
    funext i; simp [Finset.sum_apply,axisVector,Pi.single_apply]
  conv_rhs => rw [←split]
  simp only [map_sum,map_smul,ContinuousLinearMap.sum_apply,ContinuousLinearMap.smul_apply,
    smul_eq_mul,Finset.mul_sum,tensorMatrix]
  apply Finset.sum_congr rfl; intro i _
  apply Finset.sum_congr rfl; intro j _
  have symm : B (axisVector j) (axisVector i) = B (axisVector i) (axisVector j) := actualCoverMetricTensor_symmetric n _ _ _ _ _
  rw [symm]; ring
theorem original_unit_length (γ : ℝ → Model 4) (X : ℝ → Coord 4)
    (same : ∀ t∈Icc (0:ℝ) 1, γ =ᶠ[𝓝 t] e ∘ X)
    (reg : ∀ t∈Icc (0:ℝ) 1, DifferentiableAt ℝ X t) :
    nativePathLength x d S p γ = pathLength g X 0 1 := by
  apply intervalIntegral.integral_congr
  intro t ht; rw [uIcc_of_le (by norm_num : (0:ℝ) ≤ 1)] at ht
  have der := (e.hasFDerivAt.comp_hasDerivAt t (reg t ht).hasDerivAt).deriv
  change Real.sqrt (m(p) (γ t) (deriv γ t) (deriv γ t)) = Real.sqrt (metricSquare g (X t) (deriv X t))
  rw [original_metricSquare,(same t ht).eq_of_nhds,(same t ht).deriv_eq,der]; rfl
theorem original_piece_to_box (U : Set (Model 4)) {a b : Model 4} {l : ℝ}
    (H : PieceCost x d S p U a b l) : PiecewiseLength g (e ⁻¹' U) (e.symm a) (e.symm b) l := by
  induction H with
  | arc h =>
    obtain ⟨γ,hγ,h0,h1,mem,rfl⟩ := h
    subst_vars
    let X := e.symm ∘ γ
    have sm : ContDiff ℝ 1 X := e.symm.contDiff.comp hγ
    rw [original_unit_length x d S p e γ X (fun _ _ => Filter.Eventually.of_forall (fun y => (e.apply_symm_apply (γ y)).symm)) (fun t _ => sm.differentiable (by simp) t)]
    exact .seg X 0 1 (by norm_num) (fun _ _ => sm.contDiffAt) (fun t ht => by simpa [X] using mem ht)
  | join _ _ h j => exact h.join j
#print axioms original_piece_to_box
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25Canonical
