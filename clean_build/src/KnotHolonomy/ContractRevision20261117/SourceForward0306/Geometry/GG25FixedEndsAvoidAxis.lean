import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25SeamMetric
import Mathlib.Topology.MetricSpace.HausdorffDimension
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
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
def wiggle (γ : ℝ → Model 4) (w : E2) (t : ℝ) :=
  γ t + (t*(1-t)) • normalInclusion w
theorem wiggle_ends (γ : ℝ → Model 4) (w : E2) :
    wiggle γ w 0=γ 0 ∧ wiggle γ w 1=γ 1 := by simp [wiggle]
theorem dense_axisAvoiding_wiggle (γ : ℝ → Model 4) (hc : ContDiff ℝ 1 γ)
    (h0 : normalProjection (γ 0) ≠ 0) (h1 : normalProjection (γ 1) ≠ 0) :
    Dense {w | ∀ t ∈ Icc (0:ℝ) 1,normalProjection (wiggle γ w t) ≠ 0} := by
  let k (t : ℝ) := t*(1-t)
  let bad (t : ℝ) := (k t)⁻¹ • (-normalProjection (γ t))
  have hk (t : ℝ) (ht : t∈Ioo (0:ℝ) 1) : k t ≠ 0 := (mul_pos ht.1 (sub_pos.mpr ht.2)).ne'
  have ck : Differentiable ℝ k := by unfold k; fun_prop
  have cb : DifferentiableOn ℝ bad (Ioo 0 1) := by
    intro t ht
    exact (((ck t).inv (hk t ht)).smul ((normalProjection.differentiableAt.comp t
      (hc.differentiable (by simp) t)).neg)).differentiableWithinAt
  have dh : dimH (Ioo (0:ℝ) 1) < (Module.finrank ℝ E2 : ENNReal) := by
    apply lt_of_le_of_lt (dimH_mono (subset_univ _))
    rw [Real.dimH_univ_eq_finrank,Module.finrank_self,finrank_euclideanSpace_fin]
    norm_num
  apply (cb.dense_compl_image_of_dimH_lt_finrank dh).mono
  intro w hw t ht
  rcases eq_or_lt_of_le ht.1 with eq|lt
  · subst t; simpa only [(wiggle_ends γ w).1] using h0
  rcases eq_or_lt_of_le ht.2 with eq|lt'
  · subst t; simpa only [(wiggle_ends γ w).2] using h1
  have hkt := hk t ⟨lt,lt'⟩
  intro e
  apply hw
  refine ⟨t,⟨lt,lt'⟩,?_⟩
  change normalProjection (γ t + k t • normalInclusion w)=0 at e
  rw [map_add,map_smul,original_normalProjection_inclusion] at e
  have ev : -normalProjection (γ t)=k t • w := by
    exact (eq_neg_of_add_eq_zero_right e).symm
  simp only [bad,ev,inv_smul_smul₀ hkt]

theorem wiggle_inside_open {U : Set (Model 4)} (hU : IsOpen U) (γ : ℝ → Model 4)
    (hc : Continuous γ) (hγ : MapsTo γ (Icc (0:ℝ) 1) U) :
    ∀ᶠ w in 𝓝 (0:E2),MapsTo (wiggle γ w) (Icc 0 1) U := by
  let W (w : E2) : C(ℝ,Model 4) := ⟨wiggle γ w,by unfold wiggle; fun_prop⟩
  have cW : Continuous W := ContinuousMap.continuous_of_continuous_uncurry W (by
    change Continuous (fun p : E2 × ℝ => γ p.2 + (p.2*(1-p.2)) • normalInclusion p.1); fun_prop)
  exact cW.continuousAt.preimage_mem_nhds ((ContinuousMap.isOpen_setOf_mapsTo isCompact_Icc hU).mem_nhds
    (show MapsTo (wiggle γ 0) _ _ by intro t ht; simpa [wiggle] using hγ ht))
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25Canonical
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25Canonical.dense_axisAvoiding_wiggle
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25Canonical.wiggle_inside_open
#check intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
