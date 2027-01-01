import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25NativeLengthAvoidance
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

theorem puncturedBall_increment (c : Model 4) (r K : ℝ) (hk : 0 ≤ K)
    (F : Model 4 → P) (reg : ∀ z ∈ Metric.ball c r, normalProjection z ≠ 0 → DifferentiableAt ℝ F z)
    (bnd : ∀ z ∈ Metric.ball c r, normalProjection z ≠ 0 → ∀ v, ‖fderiv ℝ F z v‖ ≤ K*‖v‖)
    (x y : Model 4) (hx : x ∈ Metric.ball c r) (hy : y ∈ Metric.ball c r)
    (nx : normalProjection x ≠ 0) (ny : normalProjection y ≠ 0) :
    ‖F y - F x‖ ≤ (2*K)*‖y-x‖ := by
  by_cases eq : y=x
  · subst y; simp
  let γ := fun t : ℝ => x+t • (y-x)
  have e0 : γ 0 = x := by simp [γ]
  have e1 : γ 1 = y := by simp [γ]
  have rg : ContDiff ℝ 1 γ := by dsimp [γ]; fun_prop
  have dγ (t : ℝ) : HasDerivAt γ (y-x) t := by
    have h : HasDerivAt γ (0 + (1:ℝ) • (y-x)) t := (hasDerivAt_const t x).add ((hasDerivAt_id t).smul_const (y-x))
    simpa only [zero_add,one_smul] using h
  have gm : MapsTo γ (Icc 0 1) (Metric.ball c r) := by
    intro t ht
    have hh := (convex_ball c r) hx hy (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel (1:ℝ) t)
    convert hh using 1 <;> dsimp [γ] <;> simp [sub_smul,smul_sub] <;> abel
  have inside := wiggle_inside_open Metric.isOpen_ball γ rg.continuous gm
  have dpos : 0 < ‖y-x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr eq)
  have small : ∀ᶠ w in 𝓝 (0:E2), ‖normalInclusion w‖ < ‖y-x‖ :=
    normalInclusion.continuous.continuousAt.norm.eventually (gt_mem_nhds (by simpa using dpos))
  have den := dense_axisAvoiding_wiggle γ rg (e0 ▸ nx) (e1 ▸ ny)
  obtain ⟨w,⟨wi,ws⟩,wa⟩ := mem_closure_iff_nhds.mp (den (0:E2)) _ (inside.and small)
  let δ := wiggle γ w
  have der (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
      HasDerivAt (F ∘ δ) (fderiv ℝ F (δ t) (deriv δ t)) t := by
    have hδ : DifferentiableAt ℝ δ t := by change DifferentiableAt ℝ (fun s : ℝ => x+s • (y-x)+(s*(1-s)) • normalInclusion w) t; fun_prop
    exact (reg _ (wi ht) (wa t ht)).hasFDerivAt.comp_hasDerivAt t hδ.hasDerivAt
  have bd (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
      ‖fderiv ℝ F (δ t) (deriv δ t)‖ ≤ (2*K)*‖y-x‖ := by
    have hδ : deriv δ t = y-x + (1-2*t) • normalInclusion w :=
      (wiggle_deriv γ rg w t).trans (by rw [(dγ t).deriv])
    have abs : |1-2*t| ≤ 1 := abs_le.mpr ⟨by linarith [ht.2],by linarith [ht.1]⟩
    have velbd : ‖deriv δ t‖ ≤ ‖y-x‖+‖y-x‖ := by
      rw [hδ]
      apply (norm_add_le _ _).trans
      gcongr
      rw [norm_smul,Real.norm_eq_abs]
      exact (mul_le_of_le_one_left (norm_nonneg _) abs).trans ws.le
    exact (bnd _ (wi ht) (wa t ht) _).trans ((mul_le_mul_of_nonneg_left velbd hk).trans_eq (by ring))
  have mv := (convex_Icc (0:ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le (fun t ht => (der t ht).hasDerivWithinAt) bd
    (show 0 ∈ Icc (0:ℝ) 1 by norm_num) (show 1 ∈ Icc (0:ℝ) 1 by norm_num)
  simpa [Function.comp_def,δ,wiggle,γ] using mv
#print axioms puncturedBall_increment
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25Canonical
