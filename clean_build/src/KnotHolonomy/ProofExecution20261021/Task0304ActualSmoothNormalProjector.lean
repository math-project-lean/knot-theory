import KnotHolonomy.ProofExecution20261021.Task0304ActualPacketNormalPlanes
import KnotHolonomy.ProofExecution20261021.Task0304ActualNormalLocalFrames
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Tactic

/-!
SOURCE ONLY, NOT ELABORATED OR KERNEL CHECKED.

The actual M319 normal projector is smooth in operator norm. In one FIXED
maximal chart its ordinary derivative has the actual tangent range; the accepted
private Gram formula identifies its canonical orthogonal-complement projector.
Smooth inner products, nonzero reciprocal denominators and rankOne operators
then prove genuine C-infinity regularity. No centre-varying tangent-space
identification, continuous-to-smooth relabeling, or projector provider is used.

The actual M327 projected FIXED seeds and algebra are reused through explicit
open-private access. On an open positive-Gram subset of the fixed chart target,
nonzero-vector norm regularity and reciprocal norm yield smooth normalization.
The total pairOperator is an isometry with actual normal range ONLY there.
No global frame, separation/metric assumption on X, tube, or unit-ball-contained
symmetric tube is asserted. Parent source/artifact pins and private scope are
recorded in the associated source-only handoff.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
universe u

open Set Function
open scoped Manifold ContDiff Topology InnerProductSpace
open KnotHolonomy.Geometry SurfaceLocalGeometry
open KnotHolonomy.Unknotting
open KnotHolonomy.Unknotting.SphereChart

namespace KnotHolonomy.ProofExecution20261021.Task0304ActualSmoothNormalProjector

open Task0304ActualPacketNormalPlanes

section ProjectorConstruction

-- These are actual declarations in the pinned accepted M319 parent. No copied
-- projection-equality proof or added projection assumption replaces them.
open private firstColumn gramResidual lineProjector tangentFormula
  actualNormalProjection firstColumn_ne_zero gramResidual_ne_zero
  actualNormalProjection_eq_formula from
  KnotHolonomy.ProofExecution20261021.Task0304ActualPacketNormalPlanes

private theorem contDiffOn_lineProjector
    (v : Plane → SphereChart.E4) (V : Set Plane)
    (hv : ContDiffOn ℝ ∞ v V) (hvn : ∀ y ∈ V, v y ≠ 0) :
    ContDiffOn ℝ ∞ (fun y => lineProjector (v y)) V := by
  have hden : ∀ y ∈ V, ⟪v y,v y⟫_ℝ ≠ 0 :=
    fun y hy => inner_self_ne_zero.mpr (hvn y hy)
  have hinv : ContDiffOn ℝ ∞ (fun y => (⟪v y,v y⟫_ℝ)⁻¹) V :=
    (hv.inner ℝ hv).inv hden
  have hrank : ContDiffOn ℝ ∞
      (fun y => InnerProductSpace.rankOne ℝ (v y) (v y)) V := by
    have hB : IsBoundedBilinearMap ℝ
        (fun p : SphereChart.E4 × SphereChart.E4 =>
          InnerProductSpace.rankOne ℝ p.1 p.2) := by
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · intro x1 x2 y
        apply ContinuousLinearMap.ext
        intro z
        change ⟪y,z⟫_ℝ • (x1 + x2) = ⟪y,z⟫_ℝ • x1 + ⟪y,z⟫_ℝ • x2
        exact smul_add _ _ _
      · intro c x y
        apply ContinuousLinearMap.ext
        intro z
        change ⟪y,z⟫_ℝ • (c • x) = c • (⟪y,z⟫_ℝ • x)
        exact smul_comm _ _ _
      · intro x y1 y2
        apply ContinuousLinearMap.ext
        intro z
        change ⟪y1 + y2,z⟫_ℝ • x = ⟪y1,z⟫_ℝ • x + ⟪y2,z⟫_ℝ • x
        rw [inner_add_left, add_smul]
      · intro c x y
        apply ContinuousLinearMap.ext
        intro z
        change ⟪c • y,z⟫_ℝ • x = c • (⟪y,z⟫_ℝ • x)
        rw [real_inner_smul_left, smul_smul]
      · refine ⟨1, zero_lt_one, ?_⟩
        intro x y
        rw [InnerProductSpace.norm_rankOne, one_mul]
    exact hB.contDiff.comp₂_contDiffOn hv hv
  exact hinv.smul hrank

private theorem contDiffOn_tangentFormula
    (L : Plane → Plane →L[ℝ] SphereChart.E4) (V : Set Plane)
    (hL : ContDiffOn ℝ ∞ L V) (hInj : ∀ y ∈ V, Injective (L y)) :
    ContDiffOn ℝ ∞ (fun y => tangentFormula (L y)) V := by
  have hu : ContDiffOn ℝ ∞ (fun y => firstColumn (L y)) V :=
    hL.clm_apply contDiffOn_const
  have hv : ContDiffOn ℝ ∞ (fun y => L y tangentVector) V :=
    hL.clm_apply contDiffOn_const
  have hden : ∀ y ∈ V, ⟪firstColumn (L y),firstColumn (L y)⟫_ℝ ≠ 0 :=
    fun y hy => inner_self_ne_zero.mpr (firstColumn_ne_zero (L y) (hInj y hy))
  have hcoef : ContDiffOn ℝ ∞
      (fun y => ⟪firstColumn (L y),L y tangentVector⟫_ℝ /
        ⟪firstColumn (L y),firstColumn (L y)⟫_ℝ) V :=
    (hu.inner ℝ hv).div (hu.inner ℝ hu) hden
  have hr : ContDiffOn ℝ ∞ (fun y => gramResidual (L y)) V :=
    hv.sub (hcoef.smul hu)
  exact (contDiffOn_lineProjector _ V hu
    (fun y hy => firstColumn_ne_zero (L y) (hInj y hy))).add
    (contDiffOn_lineProjector _ V hr
      (fun y hy => gramResidual_ne_zero (L y) (hInj y hy)))

private theorem fixedChart_normalProjector_contDiffOn
    (X : Type u) [TopologicalSpace X] [ChartedSpace Plane X]
    [IsManifold (𝓡 2) ∞ X] (i : X → SphereChart.E4)
    (hiSmooth : ContMDiff (𝓡 2) 𝓘(ℝ,SphereChart.E4) ∞ i)
    (hiImm : ∀ p : X, Injective (mfderiv (𝓡 2) 𝓘(ℝ,SphereChart.E4) i p))
    (d : OpenPartialHomeomorph X Plane)
    (hd : d ∈ IsManifold.maximalAtlas (𝓡 2) ∞ X) :
    ContDiffOn ℝ ∞ (fun y : Plane => normalProjector X i (d.symm y)) d.target := by
  have hParam : ContDiffOn ℝ ∞ (fun z : Plane => i (d.symm z)) d.target := by
    intro y hy
    have hs : ContMDiffAt (𝓡 2) (𝓡 2) ∞ d.symm y :=
      contMDiffAt_symm_of_mem_maximalAtlas hd hy
    exact (hiSmooth.contMDiffAt.comp y hs).contDiffAt.contDiffWithinAt
  let L : Plane → Plane →L[ℝ] SphereChart.E4 :=
    fun y => fderiv ℝ (fun z : Plane => i (d.symm z)) y
  have hL : ContDiffOn ℝ ∞ L d.target :=
    hParam.fderiv_of_isOpen d.open_target (by simp)
  have hInj : ∀ y ∈ d.target, Injective (L y) :=
    fun y hy => ((fixedChart_derivative_family X i hiSmooth hiImm d hd).2 y hy).1
  have hFormula : ContDiffOn ℝ ∞
      (fun y => ContinuousLinearMap.id ℝ SphereChart.E4 - tangentFormula (L y))
      d.target :=
    contDiffOn_const.sub (contDiffOn_tangentFormula L d.target hL hInj)
  apply hFormula.congr
  intro y hy
  calc
    normalProjector X i (d.symm y) = actualNormalProjection (L y) := by
      exact fixedChart_normalProjector_eq X i hiSmooth hiImm d hd y hy
    _ = ContinuousLinearMap.id ℝ SphereChart.E4 - tangentFormula (L y) :=
      actualNormalProjection_eq_formula (L y) (hInj y hy)

private theorem normalProjector_contMDiff
    (X : Type u) [TopologicalSpace X] [ChartedSpace Plane X]
    [IsManifold (𝓡 2) ∞ X] (i : X → SphereChart.E4)
    (hiSmooth : ContMDiff (𝓡 2) 𝓘(ℝ,SphereChart.E4) ∞ i)
    (hiImm : ∀ p : X, Injective (mfderiv (𝓡 2) 𝓘(ℝ,SphereChart.E4) i p)) :
    ContMDiff (𝓡 2) 𝓘(ℝ,SphereChart.E4 →L[ℝ] SphereChart.E4) ∞
      (normalProjector X i) := by
  intro p
  let d : OpenPartialHomeomorph X Plane := chartAt Plane p
  have hp : p ∈ d.source := mem_chart_source Plane p
  have hd : d ∈ IsManifold.maximalAtlas (𝓡 2) ∞ X :=
    IsManifold.chart_mem_maximalAtlas (I := 𝓡 2) (n := ∞) p
  have hFixed : ContDiffAt ℝ ∞
      (fun y : Plane => normalProjector X i (d.symm y)) (d p) :=
    (fixedChart_normalProjector_contDiffOn X i hiSmooth hiImm d hd).contDiffAt
      (d.open_target.mem_nhds (d.map_source hp))
  have hChart : ContMDiffAt (𝓡 2) (𝓡 2) ∞ d p :=
    contMDiffAt_of_mem_maximalAtlas hd hp
  have hComp : ContMDiffAt (𝓡 2) 𝓘(ℝ,SphereChart.E4 →L[ℝ] SphereChart.E4) ∞
      (fun q : X => normalProjector X i (d.symm (d q))) p :=
    hFixed.comp_contMDiffAt hChart
  exact hComp.congr_of_eventuallyEq
    ((d.eventually_left_inverse hp).mono fun q hq =>
      congrArg (normalProjector X i) hq.symm)

end ProjectorConstruction

namespace FrameConstruction

-- The M319 open-private aliases ended with ProjectorConstruction above. This
-- scope imports the M327 pair-vector gramResidual without an overlapping alias.
-- These are pinned M327 data/algebra, not a supplied smooth frame or a repeated
-- proof of the accepted isometry algebra.
open private gramDet gramResidual unitVector gram_pos_left_ne_zero
  gram_pos_residual_ne_zero gramResidual_inner unitVector_norm unitVector_inner
  pairOperator pairIsometry pairIsometry_toContinuousLinearMap pairIsometry_range from
  KnotHolonomy.ProofExecution20261021.Task0304ActualNormalLocalFrames

private theorem contDiffOn_gramResidual
    (a b : Plane → SphereChart.E4) (V : Set Plane)
    (ha : ContDiffOn ℝ ∞ a V) (hb : ContDiffOn ℝ ∞ b V)
    (han : ∀ y ∈ V, a y ≠ 0) :
    ContDiffOn ℝ ∞ (fun y => gramResidual (a y) (b y)) V := by
  have hc : ContDiffOn ℝ ∞ (fun y => ⟪a y,b y⟫_ℝ / ⟪a y,a y⟫_ℝ) V :=
    (ha.inner ℝ hb).div (ha.inner ℝ ha)
      (fun y hy => inner_self_ne_zero.mpr (han y hy))
  exact hb.sub (hc.smul ha)

private theorem contDiffOn_unitVector
    (v : Plane → SphereChart.E4) (V : Set Plane)
    (hv : ContDiffOn ℝ ∞ v V) (hvn : ∀ y ∈ V, v y ≠ 0) :
    ContDiffOn ℝ ∞ (fun y => unitVector (v y)) V := by
  have hnorm : ContDiffOn ℝ ∞ (fun y => ‖v y‖) V := hv.norm ℝ hvn
  have hinv : ContDiffOn ℝ ∞ (fun y => ‖v y‖⁻¹) V :=
    hnorm.inv (fun y hy => norm_ne_zero_iff.mpr (hvn y hy))
  exact hinv.smul hv

private theorem contDiffOn_pairOperator
    (a b : Plane → SphereChart.E4) (V : Set Plane)
    (ha : ContDiffOn ℝ ∞ a V) (hb : ContDiffOn ℝ ∞ b V) :
    ContDiffOn ℝ ∞ (fun y => pairOperator (a y) (b y)) V := by
  have h0 : ContDiffOn ℝ ∞
      (fun y => (PiLp.proj 2 (fun _ : Fin 2 => ℝ) 0).smulRight (a y)) V :=
    (((ContinuousLinearMap.smulRightL ℝ Plane SphereChart.E4)
      (PiLp.proj 2 (fun _ : Fin 2 => ℝ) 0)).contDiff).comp_contDiffOn ha
  have h1 : ContDiffOn ℝ ∞
      (fun y => (PiLp.proj 2 (fun _ : Fin 2 => ℝ) 1).smulRight (b y)) V :=
    (((ContinuousLinearMap.smulRightL ℝ Plane SphereChart.E4)
      (PiLp.proj 2 (fun _ : Fin 2 => ℝ) 1)).contDiff).comp_contDiffOn hb
  exact h0.add h1

private theorem fixedChart_smooth_local_frames
    (X : Type u) [TopologicalSpace X] [ChartedSpace Plane X]
    [IsManifold (𝓡 2) ∞ X] (i : X → SphereChart.E4)
    (hiSmooth : ContMDiff (𝓡 2) 𝓘(ℝ,SphereChart.E4) ∞ i)
    (hiImm : ∀ p : X, Injective (mfderiv (𝓡 2) 𝓘(ℝ,SphereChart.E4) i p))
    (d : OpenPartialHomeomorph X Plane)
    (hd : d ∈ IsManifold.maximalAtlas (𝓡 2) ∞ X)
    (y0 : Plane) (hy0 : y0 ∈ d.target) :
    ∃ V : Set Plane, IsOpen V ∧ y0 ∈ V ∧ V ⊆ d.target ∧
      ∃ A : Plane → (Plane →L[ℝ] SphereChart.E4),
        ContDiffOn ℝ ∞ A V ∧
        ∀ y ∈ V, Isometry (A y) ∧
          (A y).range = normalPlane X i (d.symm y) := by
  classical
  let p : X := d.symm y0
  let Np := normalPlane X i p
  have hfin : Module.finrank ℝ Np = 2 := normalPlane_finrank X i p (hiImm p)
  let B : OrthonormalBasis (Fin 2) ℝ Np :=
    (stdOrthonormalBasis ℝ Np).reindex (finCongr hfin)
  let v0 : SphereChart.E4 := B 0
  let v1 : SphereChart.E4 := B 1
  have h00 : ⟪v0,v0⟫_ℝ = 1 := B.inner_eq_one 0
  have h11 : ⟪v1,v1⟫_ℝ = 1 := B.inner_eq_one 1
  have h01 : ⟪v0,v1⟫_ℝ = 0 := B.inner_eq_zero (by decide : (0 : Fin 2) ≠ 1)
  have hfix (j : Fin 2) : normalProjector X i p (B j : SphereChart.E4) = B j := by
    letI : CompleteSpace Np := FiniteDimensional.complete ℝ Np
    change Np.starProjection (B j : SphereChart.E4) = (B j : SphereChart.E4)
    exact (Np.starProjection_eq_self_iff).mpr (B j).property
  let u : Plane → SphereChart.E4 := fun y => normalProjector X i (d.symm y) v0
  let v : Plane → SphereChart.E4 := fun y => normalProjector X i (d.symm y) v1
  have hP := fixedChart_normalProjector_contDiffOn X i hiSmooth hiImm d hd
  have hu : ContDiffOn ℝ ∞ u d.target := hP.clm_apply contDiffOn_const
  have hv : ContDiffOn ℝ ∞ v d.target := hP.clm_apply contDiffOn_const
  have hu0 : u y0 = v0 := hfix 0
  have hv0 : v y0 = v1 := hfix 1
  have hg : ContDiffOn ℝ ∞ (fun y => gramDet (u y) (v y)) d.target :=
    ((hu.inner ℝ hu).mul (hv.inner ℝ hv)).sub ((hu.inner ℝ hv).pow 2)
  let V : Set Plane := d.target ∩ (fun y => gramDet (u y) (v y)) ⁻¹' Ioi 0
  have hV : IsOpen V :=
    hg.continuousOn.isOpen_inter_preimage d.open_target isOpen_Ioi
  have hyV : y0 ∈ V := by
    refine ⟨hy0, ?_⟩
    change 0 < gramDet (u y0) (v y0)
    rw [hu0, hv0]
    rw [gramDet, h00, h11, h01]
    norm_num
  have hVsub : V ⊆ d.target := inter_subset_left
  have hun : ∀ y ∈ V, u y ≠ 0 :=
    fun y hy => gram_pos_left_ne_zero _ _ hy.2
  have hrn : ∀ y ∈ V, gramResidual (u y) (v y) ≠ 0 :=
    fun y hy => gram_pos_residual_ne_zero _ _ hy.2
  have huV : ContDiffOn ℝ ∞ u V := hu.mono hVsub
  have hvV : ContDiffOn ℝ ∞ v V := hv.mono hVsub
  have hrV : ContDiffOn ℝ ∞ (fun y => gramResidual (u y) (v y)) V :=
    contDiffOn_gramResidual u v V huV hvV hun
  let a : Plane → SphereChart.E4 := fun y => unitVector (u y)
  let b : Plane → SphereChart.E4 := fun y => unitVector (gramResidual (u y) (v y))
  have ha : ContDiffOn ℝ ∞ a V := contDiffOn_unitVector u V huV hun
  have hb : ContDiffOn ℝ ∞ b V := contDiffOn_unitVector _ V hrV hrn
  have han (y : Plane) (hy : y ∈ V) : ‖a y‖ = 1 := unitVector_norm _ (hun y hy)
  have hbn (y : Plane) (hy : y ∈ V) : ‖b y‖ = 1 := unitVector_norm _ (hrn y hy)
  have hab (y : Plane) (hy : y ∈ V) : ⟪a y,b y⟫_ℝ = 0 :=
    unitVector_inner _ _ (gramResidual_inner _ _ (hun y hy))
  have huN (y : Plane) : u y ∈ normalPlane X i (d.symm y) := by
    rw [← (projector_ranges X i (d.symm y)).2]
    exact ⟨v0,rfl⟩
  have hvN (y : Plane) : v y ∈ normalPlane X i (d.symm y) := by
    rw [← (projector_ranges X i (d.symm y)).2]
    exact ⟨v1,rfl⟩
  have haN (y : Plane) : a y ∈ normalPlane X i (d.symm y) :=
    (normalPlane X i (d.symm y)).smul_mem _ (huN y)
  have hbN (y : Plane) : b y ∈ normalPlane X i (d.symm y) := by
    apply (normalPlane X i (d.symm y)).smul_mem
    exact (normalPlane X i (d.symm y)).sub_mem (hvN y)
      ((normalPlane X i (d.symm y)).smul_mem _ (huN y))
  let A : Plane → Plane →L[ℝ] SphereChart.E4 := fun y => pairOperator (a y) (b y)
  have hA : ContDiffOn ℝ ∞ A V := contDiffOn_pairOperator a b V ha hb
  refine ⟨V, hV, hyV, hVsub, A, hA, ?_⟩
  intro y hy
  let Ay : Plane →ₗᵢ[ℝ] SphereChart.E4 :=
    pairIsometry (a y) (b y) (han y hy) (hbn y hy) (hab y hy)
  have hAy : Ay.toContinuousLinearMap = A y :=
    pairIsometry_toContinuousLinearMap (a y) (b y) (han y hy) (hbn y hy) (hab y hy)
  constructor
  · have hIso : Isometry (Ay.toContinuousLinearMap : Plane → SphereChart.E4) := Ay.isometry
    rw [hAy] at hIso
    exact hIso
  · rw [← hAy]
    exact pairIsometry_range (normalPlane X i (d.symm y))
      (normalPlane_finrank X i (d.symm y) (hiImm (d.symm y))) (a y) (b y)
      (han y hy) (hbn y hy) (hab y hy) (haN y) (hbN y)

end FrameConstruction

/-- Actual operator-smooth canonical normal projection and local smooth frames.
The SAME arbitrary-u manifold and immersion supply every construction. The frame
formula is total, but smoothness and isometry/range are asserted only on V. -/
theorem actual_smooth_normal_projector_and_local_frames :
    ∀ (X : Type u) [TopologicalSpace X] [ChartedSpace Plane X]
    [IsManifold (𝓡 2) ∞ X] (i : X → SphereChart.E4)
    (hiSmooth : ContMDiff (𝓡 2) 𝓘(ℝ,SphereChart.E4) ∞ i)
    (hiImm : ∀ p : X, Injective (mfderiv (𝓡 2) 𝓘(ℝ,SphereChart.E4) i p)),
  ContMDiff (𝓡 2) 𝓘(ℝ,SphereChart.E4 →L[ℝ] SphereChart.E4) ∞
    (normalProjector X i) ∧
  ∀ (d : OpenPartialHomeomorph X Plane),
    d ∈ IsManifold.maximalAtlas (𝓡 2) ∞ X →
    ∀ (y0 : Plane), y0 ∈ d.target →
      ∃ V : Set Plane, IsOpen V ∧ y0 ∈ V ∧ V ⊆ d.target ∧
        ∃ A : Plane → (Plane →L[ℝ] SphereChart.E4),
          ContDiffOn ℝ ∞ A V ∧
          ∀ y ∈ V, Isometry (A y) ∧
            (A y).range = normalPlane X i (d.symm y) := by
  intro X _ _ _ i hiSmooth hiImm
  refine ⟨normalProjector_contMDiff X i hiSmooth hiImm, ?_⟩
  intro d hd y0 hy0
  exact FrameConstruction.fixedChart_smooth_local_frames X i hiSmooth hiImm d hd y0 hy0

end KnotHolonomy.ProofExecution20261021.Task0304ActualSmoothNormalProjector
