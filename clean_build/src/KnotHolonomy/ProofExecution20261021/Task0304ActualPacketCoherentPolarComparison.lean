import KnotHolonomy.ProofExecution20261021.Task0304ActualPacketSmoothNormalFrame
import Mathlib.Analysis.Normed.Module.RCLike.Basic
import Mathlib.Topology.Algebra.GroupWithZero
import Mathlib.Topology.Covering.AddCircle
import Mathlib.Topology.Instances.ZMultiples
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Analysis.InnerProductSpace.Orientation
import Mathlib.Analysis.InnerProductSpace.Continuous
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.GroupTheory.QuotientGroup.Defs
import Mathlib.Tactic

/-!
SOURCE ONLY: actual original-packet JOINT continuous polar comparison.
The actual parent is used once. All old16958 conclusions remain verbatim as
one conjunct; ONE anchor epsilonTube/2 supplies the SAME Q/g/seeds/frame.
M398 and M399 private fragments are embedded below without body changes.
The literal joint radial complement map is built from SAME H/off-P.K data.
Its parameter-dependent covering HLP gives ONE continuous real comparison
throughout Ioo(0,epsilonTube) x Y, for ONE fixed canonical inner-coordinate phase.
No desired lift/phase provider, per-radius frame reselection, smooth real phase,
new exact-polar complement map, germ gluing, zero extension, unit-ball tube,
W/Gauss/core/03.06 conclusion is asserted. No native/printer/probe run yet.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
universe u
open Set Function CategoryTheory AlgebraicTopology unitInterval Module InnerProductSpace
open scoped Manifold ContDiff _root_.Topology InnerProductSpace RealInnerProductSpace

namespace KnotHolonomy.ProofExecution20261021.Task0304ActualPacketCoherentPolarComparison

open KnotHolonomy.Unknotting
open KnotHolonomy.Geometry
open SurfaceLocalGeometry
open KnotHolonomy.Handoff20261011.ClassicalGenusComparison
open KnotHolonomy.Handoff20261011.TargetConvention
open KnotHolonomy.Handoff20261011.IntegralSingularLoopClass
open Task0304BallSafeDependentPacket
open Task0304BallSafeNormalTransitions
open Task0304ActualGeometricPathAvoidance
open Task0304ActualLocalMeridianFunctional
open Task0304ActualProductBallMeridianIso
open Task0304ActualWholeOverlapRelativeAgreement
open Task0304ActualGlobalMeridianFunctional
open Task0304ActualGlobalMeridianMonodromy
open Task0304ActualConvexMeridianCocycle
open Task0304ActualCechPartitionCircle
open Task0304ActualCircleCharacterRealization
open Task0304ActualPacketCircleMeridianMap
open Task0304ActualSameCirclePatchLog
open Task0304ActualCutoffCircleHomotopy
open Task0304ActualPacketNormalPlanes
open Task0304ActualNormalTotalSpace
open KnotHolonomy.Topology.CircleFundamentalGroup
open KnotHolonomy.Topology.ComplexLinearLocalWinding
open KnotHolonomy.Handoff20261011.IntegralHurewiczBackward
open KnotHolonomy.Handoff20261011.IntegralHurewiczEquiv
open Task0304BallSafePositiveNormalCircle
open KnotHolonomy.Topology.FourPuncturedPlaneSinglePoint
open KnotHolonomy.Unknotting.SphereChart
open Task0304ActualSmoothNormalProjector

open scoped BigOperators
open Task0304ActualPacketSmoothNormalFrame

-- Embedded M398 private fragment: exact source body.
private theorem affine_seed_sub
    (v0 v1 : SphereChart.E4) (t : ℝ) :
    ((1-t) • v0 + t • v1) - v0 = t • (v1-v0) := by
  rw [sub_smul,one_smul,smul_sub]
  abel

private theorem affine_seed_norm_gt_half
    (v0 v1 : SphereChart.E4) (hv0 : ‖v0‖ = 1)
    (hclose : ‖v1-v0‖ < (1/2 : ℝ)) (t : I) :
    (1/2 : ℝ) < ‖(1-(t:ℝ)) • v0 + (t:ℝ) • v1‖ := by
  have hNear : ‖((1-(t:ℝ)) • v0 + (t:ℝ) • v1) - v0‖ < (1/2 : ℝ) := by
    rw [affine_seed_sub,norm_smul,Real.norm_eq_abs,
      abs_of_nonneg t.property.1]
    calc
      (t:ℝ) * ‖v1-v0‖ ≤ 1 * ‖v1-v0‖ :=
        mul_le_mul_of_nonneg_right t.property.2 (norm_nonneg _)
      _ < (1/2 : ℝ) := by simpa only [one_mul] using hclose
  have hReverse := norm_sub_norm_le v0 ((1-(t:ℝ)) • v0 + (t:ℝ) • v1)
  rw [hv0,norm_sub_rev] at hReverse
  linarith

/-- The SAME actual smoothed seed has a genuine continuous real g-phase,
constructed from the normalized straight homotopy and zero-initial covering HLP. -/
private theorem nearby_unit_normal_seed_phase_lift
    (X : Type u) [TopologicalSpace X] [ChartedSpace Plane X]
    (i : X → SphereChart.E4) (s0 sInfinity : C(X,SphereChart.E4))
    (h0 : ∀ p : X, s0 p ∈ normalPlane X i p ∧ ‖s0 p‖ = 1)
    (hInfinity : ∀ p : X, sInfinity p ∈ normalPlane X i p ∧ ‖sInfinity p‖ = 1)
    (hclose : ∀ p : X, ‖sInfinity p-s0 p‖ < (1/2 : ℝ))
    (g : C(unitNormalTotalSpace X i,AddCircle (1 : ℝ)))
    (hgZeroIff : ∀ v : unitNormalTotalSpace X i,
      g v = 0 ↔ v.val.2 = s0 v.val.1) :
    let Y := unitNormalTotalSpace X i
    let blend : I × X → SphereChart.E4 := fun sp =>
      (1-(sp.1:ℝ)) • s0 sp.2 + (sp.1:ℝ) • sInfinity sp.2
    (∀ sp : I × X, (1/2 : ℝ) < ‖blend sp‖) ∧
    ∃ V : C(I × X,Y),
      (∀ sp : I × X, (V sp).val = (sp.2,‖blend sp‖⁻¹ • blend sp)) ∧
      (∀ p : X, V (0,p) = ⟨(p,s0 p),h0 p⟩) ∧
      (∀ p : X, V (1,p) = ⟨(p,sInfinity p),hInfinity p⟩) ∧
      ∃ L : C(I × X,ℝ),
        (∀ sp : I × X, (L sp : AddCircle (1 : ℝ)) = g (V sp)) ∧
        (∀ p : X, L (0,p) = 0) ∧
        ∃ b : C(X,ℝ),
          (∀ p : X, b p = L (1,p)) ∧
          ∀ p : X, (b p : AddCircle (1 : ℝ)) =
            g (⟨(p,sInfinity p),hInfinity p⟩ : Y) := by
  let z : C(I × X,SphereChart.E4) :=
    ⟨fun sp => (1-(sp.1:ℝ)) • s0 sp.2 + (sp.1:ℝ) • sInfinity sp.2,
      ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
        (s0.continuous.comp continuous_snd)).add
          ((continuous_subtype_val.comp continuous_fst).smul
            (sInfinity.continuous.comp continuous_snd))⟩
  have hLower : ∀ sp : I × X, (1/2 : ℝ) < ‖z sp‖ := by
    intro sp
    exact affine_seed_norm_gt_half (s0 sp.2) (sInfinity sp.2)
      (h0 sp.2).2 (hclose sp.2) sp.1
  have hNZ : ∀ sp : I × X, z sp ≠ 0 := by
    intro sp
    apply norm_pos_iff.mp
    exact lt_trans (by norm_num : (0:ℝ) < 1/2) (hLower sp)
  have hNormal : ∀ sp : I × X, z sp ∈ normalPlane X i sp.2 := by
    intro sp
    exact (normalPlane X i sp.2).add_mem
      ((normalPlane X i sp.2).smul_mem _ (h0 sp.2).1)
      ((normalPlane X i sp.2).smul_mem _ (hInfinity sp.2).1)
  let u : I × X → SphereChart.E4 := fun sp => ‖z sp‖⁻¹ • z sp
  have hu : Continuous u := by
    have hNormNZ : ∀ sp : I × X, ‖z sp‖ ≠ 0 :=
      fun sp => norm_ne_zero_iff.mpr (hNZ sp)
    exact (z.continuous.norm.inv₀ hNormNZ).smul z.continuous
  have hMem : ∀ sp : I × X,
      (sp.2,u sp) ∈ {a : X × SphereChart.E4 |
        a.2 ∈ normalPlane X i a.1 ∧ ‖a.2‖ = 1} := by
    intro sp
    change u sp ∈ normalPlane X i sp.2 ∧ ‖u sp‖ = 1
    constructor
    · exact (normalPlane X i sp.2).smul_mem _ (hNormal sp)
    · exact norm_smul_inv_norm (𝕜 := ℝ) (hNZ sp)
  let V : C(I × X,unitNormalTotalSpace X i) :=
    ⟨fun sp => ⟨(sp.2,u sp),hMem sp⟩,
      (continuous_snd.prodMk hu).subtype_mk hMem⟩
  have hz0 : ∀ p : X, z (0,p) = s0 p := by
    intro p
    change (1-(0:ℝ)) • s0 p + (0:ℝ) • sInfinity p = s0 p
    simp
  have hz1 : ∀ p : X, z (1,p) = sInfinity p := by
    intro p
    change (1-(1:ℝ)) • s0 p + (1:ℝ) • sInfinity p = sInfinity p
    simp
  have hV0 : ∀ p : X, V (0,p) = ⟨(p,s0 p),h0 p⟩ := by
    intro p
    apply Subtype.ext
    change (p,u (0,p)) = (p,s0 p)
    apply Prod.ext
    · rfl
    · change ‖z (0,p)‖⁻¹ • z (0,p) = s0 p
      rw [hz0 p,(h0 p).2]
      simp
  have hV1 : ∀ p : X, V (1,p) = ⟨(p,sInfinity p),hInfinity p⟩ := by
    intro p
    apply Subtype.ext
    change (p,u (1,p)) = (p,sInfinity p)
    apply Prod.ext
    · rfl
    · change ‖z (1,p)‖⁻¹ • z (1,p) = sInfinity p
      rw [hz1 p,(hInfinity p).2]
      simp
  let H : C(I × X,AddCircle (1 : ℝ)) := g.comp V
  let initial : C(X,ℝ) := ContinuousMap.const X 0
  have hp : IsCoveringMap ((↑) : ℝ → AddCircle (1 : ℝ)) :=
    AddCircle.isCoveringMap_coe (1 : ℝ)
  have hH0 : ∀ p : X, H (0,p) = ((initial p : ℝ) : AddCircle (1 : ℝ)) := by
    intro p
    change g (V (0,p)) = ((0:ℝ) : AddCircle (1 : ℝ))
    rw [AddCircle.coe_zero,hV0 p]
    exact (hgZeroIff (⟨(p,s0 p),h0 p⟩ : unitNormalTotalSpace X i)).mpr rfl
  let L : C(I × X,ℝ) := hp.liftHomotopy H initial hH0
  have hLift : ((↑) : ℝ → AddCircle (1 : ℝ)) ∘ L = H :=
    hp.liftHomotopy_lifts H initial hH0
  have hL : ∀ sp : I × X, (L sp : AddCircle (1 : ℝ)) = g (V sp) :=
    fun sp => congr_fun hLift sp
  have hL0 : ∀ p : X, L (0,p) = 0 :=
    fun p => hp.liftHomotopy_zero H initial hH0 p
  let b : C(X,ℝ) :=
    L.comp ((ContinuousMap.const X (1:I)).prodMk (ContinuousMap.id X))
  refine ⟨hLower,V,fun _sp => rfl,hV0,hV1,L,hL,hL0,b,fun _p => rfl,?_⟩
  intro p
  calc
    (b p : AddCircle (1 : ℝ)) = (L (1,p) : AddCircle (1 : ℝ)) := rfl
    _ = g (V (1,p)) := hL (1,p)
    _ = g (⟨(p,sInfinity p),hInfinity p⟩ : unitNormalTotalSpace X i) :=
      congrArg g (hV1 p)


-- Embedded M399 private fragment: exact source body.
section PhaseFibre

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Reconstruct an actual normal-fibre vector with the given actual basis B. -/
private theorem given_basis_coordinates
    (N : Submodule ℝ E) (ν τ : E)
    (B : OrthonormalBasis (Fin 2) ℝ N)
    (hB0 : (B 0 : E) = ν) (hB1 : (B 1 : E) = τ)
    (w : E) (hw : w ∈ N) :
    w = ⟪ν, w⟫_ℝ • ν + ⟪τ, w⟫_ℝ • τ := by
  have hb : (⟪B 0, (⟨w, hw⟩ : N)⟫_ℝ • B 0 +
      ⟪B 1, (⟨w, hw⟩ : N)⟫_ℝ • B 1 : N) = ⟨w, hw⟩ := by
    simpa only [Fin.sum_univ_two] using B.sum_repr' (⟨w, hw⟩ : N)
  have hc := congrArg (fun z : N => (z : E)) hb
  change ⟪(B 0 : E), w⟫_ℝ • (B 0 : E) +
    ⟪(B 1 : E), w⟫_ℝ • (B 1 : E) = w at hc
  simpa only [hB0, hB1] using hc.symm

/-- Finite-two Parseval for these same two ambient inner coordinates. -/
private theorem given_basis_coordinate_squares
    (N : Submodule ℝ E) (ν τ : E)
    (B : OrthonormalBasis (Fin 2) ℝ N)
    (hB0 : (B 0 : E) = ν) (hB1 : (B 1 : E) = τ)
    (w : E) (hw : w ∈ N) :
    ⟪ν, w⟫_ℝ ^ 2 + ⟪τ, w⟫_ℝ ^ 2 = ‖w‖ ^ 2 := by
  have hs := B.sum_sq_inner_right (⟨w, hw⟩ : N)
  rw [Fin.sum_univ_two] at hs
  change ⟪(B 0 : E), w⟫_ℝ ^ 2 +
    ⟪(B 1 : E), w⟫_ℝ ^ 2 = ‖w‖ ^ 2 at hs
  simpa only [hB0, hB1] using hs

/-- Stable integration header: an actual unit normal has unit complex phase. -/
private theorem phase_mk_unit_norm
    (N : Submodule ℝ E) (ν τ : E)
    (B : OrthonormalBasis (Fin 2) ℝ N)
    (hB0 : (B 0 : E) = ν) (hB1 : (B 1 : E) = τ)
    (v : E) (hv : v ∈ N) (hnormv : ‖v‖ = 1) :
    ‖Complex.mk ⟪ν, v⟫_ℝ ⟪τ, v⟫_ℝ‖ = 1 := by
  let c : ℂ := Complex.mk ⟪ν, v⟫_ℝ ⟪τ, v⟫_ℝ
  change ‖c‖ = 1
  have hs := given_basis_coordinate_squares N ν τ B hB0 hB1 v hv
  have hc : ‖c‖ ^ 2 = ⟪ν, v⟫_ℝ ^ 2 + ⟪τ, v⟫_ℝ ^ 2 := by
    change ‖Complex.mk ⟪ν, v⟫_ℝ ⟪τ, v⟫_ℝ‖ ^ 2 = _
    rw [Complex.sq_norm, Complex.normSq_mk]
    ring
  have hunit : ‖c‖ ^ 2 = 1 := by
    calc
      ‖c‖ ^ 2 = ⟪ν, v⟫_ℝ ^ 2 + ⟪τ, v⟫_ℝ ^ 2 := hc
      _ = ‖v‖ ^ 2 := hs
      _ = 1 := by rw [hnormv, one_pow]
  have hp : (‖c‖ - 1) * (‖c‖ + 1) = 0 := by nlinarith [hunit]
  rcases mul_eq_zero.mp hp with hp | hp
  · linarith
  · have hn := norm_nonneg c
    linarith

/-- Stable integration header: the distinguished actual normal has phase one. -/
private theorem phase_mk_base_one
    (ν τ : E) (hνnorm : ‖ν‖ = 1) (hντ : ⟪ν, τ⟫_ℝ = 0) :
    Complex.mk ⟪ν, ν⟫_ℝ ⟪τ, ν⟫_ℝ = 1 := by
  have hνν : ⟪ν, ν⟫_ℝ = 1 := by
    rw [real_inner_self_eq_norm_sq, hνnorm, one_pow]
  have hτν : ⟪τ, ν⟫_ℝ = 0 := (real_inner_comm ν τ).trans hντ
  apply Complex.ext
  · change ⟪ν, ν⟫_ℝ = 1
    exact hνν
  · change ⟪τ, ν⟫_ℝ = 0
    exact hτν

/-- Stable integration header: actual J-rotation becomes complex multiplication. -/
private theorem phase_mk_complex_rotation
    (N : Submodule ℝ E) (ν τ : E)
    (hνnorm : ‖ν‖ = 1) (hτnorm : ‖τ‖ = 1)
    (hντ : ⟪ν, τ⟫_ℝ = 0)
    (B : OrthonormalBasis (Fin 2) ℝ N)
    (hB0 : (B 0 : E) = ν) (hB1 : (B 1 : E) = τ)
    (J : E →L[ℝ] E) (hJν : J ν = τ) (hJτ : J τ = -ν)
    (w : E) (hw : w ∈ N) (a b : ℝ) :
    Complex.mk ⟪ν, a • w + b • J w⟫_ℝ ⟪τ, a • w + b • J w⟫_ℝ =
      Complex.mk a b * Complex.mk ⟪ν, w⟫_ℝ ⟪τ, w⟫_ℝ := by
  have hνν : ⟪ν, ν⟫_ℝ = 1 := by
    rw [real_inner_self_eq_norm_sq, hνnorm, one_pow]
  have hττ : ⟪τ, τ⟫_ℝ = 1 := by
    rw [real_inner_self_eq_norm_sq, hτnorm, one_pow]
  have hτν : ⟪τ, ν⟫_ℝ = 0 := (real_inner_comm ν τ).trans hντ
  have hcoords := given_basis_coordinates N ν τ B hB0 hB1 w hw
  have hJw : J w = ⟪ν, w⟫_ℝ • τ - ⟪τ, w⟫_ℝ • ν := by
    calc
      J w = J (⟪ν, w⟫_ℝ • ν + ⟪τ, w⟫_ℝ • τ) := congrArg J hcoords
      _ = ⟪ν, w⟫_ℝ • τ - ⟪τ, w⟫_ℝ • ν := by
        simp only [map_add, map_smul, hJν, hJτ, smul_neg, sub_eq_add_neg]
  have hνJw : ⟪ν, J w⟫_ℝ = -⟪τ, w⟫_ℝ := by
    rw [hJw]
    simp only [inner_sub_right, real_inner_smul_right, hντ, hνν,
      mul_zero, mul_one, zero_sub]
  have hτJw : ⟪τ, J w⟫_ℝ = ⟪ν, w⟫_ℝ := by
    rw [hJw]
    simp only [inner_sub_right, real_inner_smul_right, hττ, hτν,
      mul_one, mul_zero, sub_zero]
  apply Complex.ext
  · change ⟪ν, a • w + b • J w⟫_ℝ =
      a * ⟪ν, w⟫_ℝ - b * ⟪τ, w⟫_ℝ
    simp only [inner_add_right, real_inner_smul_right, hνJw]
    ring
  · change ⟪τ, a • w + b • J w⟫_ℝ =
      a * ⟪τ, w⟫_ℝ + b * ⟪ν, w⟫_ℝ
    simp only [inner_add_right, real_inner_smul_right, hτJw]

/-- Optional rewrite to the equivalent explicit ofReal/I expression. -/
private theorem phase_mk_eq_inner_add_I (ν τ w : E) :
    Complex.mk ⟪ν, w⟫_ℝ ⟪τ, w⟫_ℝ =
      (⟪ν, w⟫_ℝ : ℂ) + Complex.I * (⟪τ, w⟫_ℝ : ℂ) := by
  rw [Complex.mk_eq_add_mul_I, mul_comm (⟪τ, w⟫_ℝ : ℂ) Complex.I]

end PhaseFibre


private def periodOneCircleHomeomorph : AddCircle (1 : ℝ) ≃ₜ Circle :=
  AddCircle.homeomorphCircle (T := (1 : ℝ)) one_ne_zero

private theorem periodOneCircleHomeomorph_zero :
    periodOneCircleHomeomorph (0 : AddCircle (1 : ℝ)) = 1 := by
  simp only [periodOneCircleHomeomorph, AddCircle.homeomorphCircle_apply,
    AddCircle.toCircle_zero]

private theorem periodOneCircleHomeomorph_add (a b : AddCircle (1 : ℝ)) :
    periodOneCircleHomeomorph (a + b) =
      periodOneCircleHomeomorph a * periodOneCircleHomeomorph b := by
  simp only [periodOneCircleHomeomorph, AddCircle.homeomorphCircle_apply,
    AddCircle.toCircle_add]

private theorem periodOneCircleHomeomorph_symm_one :
    periodOneCircleHomeomorph.symm (1 : Circle) = (0 : AddCircle (1 : ℝ)) := by
  apply periodOneCircleHomeomorph.injective
  simp only [periodOneCircleHomeomorph.apply_symm_apply,
    periodOneCircleHomeomorph_zero]

private theorem periodOneCircleHomeomorph_symm_mul (z w : Circle) :
    periodOneCircleHomeomorph.symm (z * w) =
      periodOneCircleHomeomorph.symm z + periodOneCircleHomeomorph.symm w := by
  apply periodOneCircleHomeomorph.injective
  simp only [periodOneCircleHomeomorph_add,
    periodOneCircleHomeomorph.apply_symm_apply]

private def phaseCircleTime (t : ℝ) : Circle :=
  periodOneCircleHomeomorph (t : AddCircle (1 : ℝ))

private def phaseFromCircle {Y : Type u} [TopologicalSpace Y]
    (psi : C(Y,Circle)) : C(Y,AddCircle (1 : ℝ)) :=
  (⟨periodOneCircleHomeomorph.symm,
    periodOneCircleHomeomorph.symm.continuous⟩ :
      C(Circle,AddCircle (1 : ℝ))).comp psi

private theorem phaseFromCircle_apply {Y : Type u} [TopologicalSpace Y]
    (psi : C(Y,Circle)) (y : Y) :
    phaseFromCircle psi y = periodOneCircleHomeomorph.symm (psi y) := rfl

private theorem phaseFromCircle_unit {Y : Type u} [TopologicalSpace Y]
    (psi : C(Y,Circle)) (nu : Y) (hnu : psi nu = 1) :
    phaseFromCircle psi nu = 0 := by
  rw [phaseFromCircle_apply, hnu, periodOneCircleHomeomorph_symm_one]

private theorem phaseFromCircle_equivariant {Y : Type u} [TopologicalSpace Y]
    (psi : C(Y,Circle)) (rho : Circle × Y → Y)
    (hpsi : ∀ (z : Circle) (y : Y), psi (rho (z,y)) = z * psi y)
    (t : ℝ) (y : Y) :
    phaseFromCircle psi (rho (phaseCircleTime t,y)) =
      (t : AddCircle (1 : ℝ)) + phaseFromCircle psi y := by
  change periodOneCircleHomeomorph.symm
      (psi (rho (periodOneCircleHomeomorph (t : AddCircle (1 : ℝ)),y))) =
    (t : AddCircle (1 : ℝ)) + periodOneCircleHomeomorph.symm (psi y)
  rw [hpsi, periodOneCircleHomeomorph_symm_mul,
    periodOneCircleHomeomorph.symm_apply_apply]

private theorem phaseFromCircle_properties {Y : Type u} [TopologicalSpace Y]
    (psi : C(Y,Circle)) (rho : Circle × Y → Y)
    (hpsi : ∀ (z : Circle) (y : Y), psi (rho (z,y)) = z * psi y) :
    let phi : C(Y,AddCircle (1 : ℝ)) := phaseFromCircle psi
    (∀ nu : Y, psi nu = 1 → phi nu = 0) ∧
      ∀ (t : ℝ) (y : Y),
        phi (rho (phaseCircleTime t,y)) =
          (t : AddCircle (1 : ℝ)) + phi y := by
  dsimp only
  constructor
  · intro nu hnu
    exact phaseFromCircle_unit psi nu hnu
  · intro t y
    exact phaseFromCircle_equivariant psi rho hpsi t y

private theorem actual_unit_normal_phase_coordinates
    (X : Type u) [TopologicalSpace X] [ChartedSpace Plane X]
    (i : X → SphereChart.E4)
    (nu tau : X → SphereChart.E4) (hNu : Continuous nu) (hTau : Continuous tau)
    (hNuUnit : ∀ p : X, nu p ∈ normalPlane X i p ∧ ‖nu p‖ = 1)
    (hTauUnitOrth : ∀ p : X, tau p ∈ normalPlane X i p ∧
      ‖tau p‖ = 1 ∧ ⟪nu p,tau p⟫_ℝ = 0)
    (oN : (p : X) → Orientation ℝ (normalPlane X i p) (Fin 2))
    (hBasis : ∀ p : X, ∃ B : OrthonormalBasis (Fin 2) ℝ (normalPlane X i p),
      (B 0 : SphereChart.E4) = nu p ∧ (B 1 : SphereChart.E4) = tau p ∧
        B.toBasis.orientation = oN p)
    (J : X → (SphereChart.E4 →L[ℝ] SphereChart.E4))
    (hJnu : ∀ p : X, J p (nu p) = tau p)
    (hSquare : ∀ p : X, (J p).comp (J p) = -(normalProjector X i p))
    (Ru : C(Circle × unitNormalTotalSpace X i,unitNormalTotalSpace X i))
    (hRu : ∀ (z : Circle) (v : unitNormalTotalSpace X i),
      unitNormalProjection X i (Ru (z,v)) = unitNormalProjection X i v ∧
      (Ru (z,v)).val.2 = (z : ℂ).re • v.val.2 + (z : ℂ).im • J v.val.1 v.val.2) :
    let Y := unitNormalTotalSpace X i
    let unitNu : X → Y := fun p => ⟨(p,nu p),hNuUnit p⟩
    let circleTime : ℝ → Circle := fun t =>
      AddCircle.homeomorphCircle (show (1 : ℝ) ≠ 0 from one_ne_zero)
        (t : AddCircle (1 : ℝ))
    ∃ psi : C(Y,Circle),
      (∀ v : Y, (psi v : ℂ) =
        Complex.mk ⟪nu v.val.1,v.val.2⟫_ℝ ⟪tau v.val.1,v.val.2⟫_ℝ) ∧
      (∀ p : X, psi (unitNu p) = 1) ∧
      (∀ (z : Circle) (v : Y), psi (Ru (z,v)) = z * psi v) ∧
      ∃ phi : C(Y,AddCircle (1 : ℝ)),
        (∀ v : Y, phi v =
          (AddCircle.homeomorphCircle (show (1 : ℝ) ≠ 0 from one_ne_zero)).symm (psi v)) ∧
        (∀ p : X, phi (unitNu p) = 0) ∧
        ∀ (t : ℝ) (v : Y), phi (Ru (circleTime t,v)) =
          (t : AddCircle (1 : ℝ)) + phi v := by
  dsimp only
  let Y := unitNormalTotalSpace X i
  let unitNu : X → Y := fun p => ⟨(p,nu p),hNuUnit p⟩
  let circleTime : ℝ → Circle := fun t =>
    AddCircle.homeomorphCircle (show (1 : ℝ) ≠ 0 from one_ne_zero)
      (t : AddCircle (1 : ℝ))
  have hJtau (p : X) : J p (tau p) = -nu p := by
    have hFix : normalProjector X i p (nu p) = nu p := by
      change (normalPlane X i p).starProjection (nu p) = nu p
      exact (normalPlane X i p).starProjection_eq_self_iff.mpr (hNuUnit p).1
    have hEval := congrArg (fun L : SphereChart.E4 →L[ℝ] SphereChart.E4 => L (nu p))
      (hSquare p)
    change J p (J p (nu p)) = -(normalProjector X i p (nu p)) at hEval
    rw [hFix] at hEval
    simpa only [hJnu p] using hEval
  let c : Y → ℂ := fun v =>
    Complex.mk ⟪nu v.val.1,v.val.2⟫_ℝ ⟪tau v.val.1,v.val.2⟫_ℝ
  have hNorm (v : Y) : ‖c v‖ = 1 := by
    obtain ⟨B,hB0,hB1,_hOrientation⟩ := hBasis v.val.1
    exact phase_mk_unit_norm (normalPlane X i v.val.1)
      (nu v.val.1) (tau v.val.1) B hB0 hB1 v.val.2 v.property.1 v.property.2
  have hBase : Continuous (fun v : Y => v.val.1) :=
    continuous_fst.comp continuous_subtype_val
  have hVec : Continuous (fun v : Y => v.val.2) :=
    continuous_snd.comp continuous_subtype_val
  have hReal : Continuous (fun v : Y => ⟪nu v.val.1,v.val.2⟫_ℝ) :=
    (hNu.comp hBase).inner hVec
  have hImag : Continuous (fun v : Y => ⟪tau v.val.1,v.val.2⟫_ℝ) :=
    (hTau.comp hBase).inner hVec
  have hc : Continuous c := by
    have hSum : Continuous (fun v : Y =>
        (⟪nu v.val.1,v.val.2⟫_ℝ : ℂ) + Complex.I *
          (⟪tau v.val.1,v.val.2⟫_ℝ : ℂ)) :=
      (Complex.continuous_ofReal.comp hReal).add
        (continuous_const.mul (Complex.continuous_ofReal.comp hImag))
    have hcEq : c = fun v : Y =>
        (⟪nu v.val.1,v.val.2⟫_ℝ : ℂ) + Complex.I *
          (⟪tau v.val.1,v.val.2⟫_ℝ : ℂ) := by
      funext v
      exact phase_mk_eq_inner_add_I (nu v.val.1) (tau v.val.1) v.val.2
    rw [hcEq]
    exact hSum
  let psi : C(Y,Circle) :=
    ⟨fun v => ⟨c v,mem_sphere_zero_iff_norm.mpr (hNorm v)⟩,
      hc.subtype_mk _⟩
  have hPsiBase (p : X) : psi (unitNu p) = 1 := by
    apply Circle.ext
    change Complex.mk ⟪nu p,nu p⟫_ℝ ⟪tau p,nu p⟫_ℝ = 1
    exact phase_mk_base_one (nu p) (tau p) (hNuUnit p).2 (hTauUnitOrth p).2.2
  have hPsiEquiv (z : Circle) (v : Y) : psi (Ru (z,v)) = z * psi v := by
    have hBaseEq := (hRu z v).1
    change (Ru (z,v)).val.1 = v.val.1 at hBaseEq
    obtain ⟨B,hB0,hB1,_hOrientation⟩ := hBasis v.val.1
    have hRotate := phase_mk_complex_rotation (normalPlane X i v.val.1)
      (nu v.val.1) (tau v.val.1) (hNuUnit v.val.1).2
      (hTauUnitOrth v.val.1).2.1 (hTauUnitOrth v.val.1).2.2
      B hB0 hB1 (J v.val.1) (hJnu v.val.1) (hJtau v.val.1)
      v.val.2 v.property.1 (z : ℂ).re (z : ℂ).im
    have hz : Complex.mk (z : ℂ).re (z : ℂ).im = (z : ℂ) := rfl
    apply Circle.ext
    change c (Ru (z,v)) = (z : ℂ) * c v
    simpa only [c,hBaseEq,(hRu z v).2,hz] using hRotate
  have hPhi := phaseFromCircle_properties psi Ru hPsiEquiv
  refine ⟨psi,?_,hPsiBase,hPsiEquiv,phaseFromCircle psi,?_,?_,?_⟩
  · intro v
    rfl
  · intro v
    rfl
  · intro p
    exact hPhi.1 (unitNu p) (hPsiBase p)
  · intro t v
    simpa only [circleTime,phaseCircleTime,periodOneCircleHomeomorph] using hPhi.2 t v


private theorem circle_time_surjective :
    Function.Surjective (fun t : ℝ =>
      AddCircle.homeomorphCircle (show (1 : ℝ) ≠ 0 from one_ne_zero)
        (t : AddCircle (1 : ℝ))) := by
  let e : AddCircle (1 : ℝ) ≃ₜ Circle :=
    AddCircle.homeomorphCircle (show (1 : ℝ) ≠ 0 from one_ne_zero)
  have hq : Function.Surjective ((↑) : ℝ → AddCircle (1 : ℝ)) := by
    exact QuotientAddGroup.mk'_surjective (AddSubgroup.zmultiples (1 : ℝ))
  intro z
  obtain ⟨a,ha⟩ := e.surjective z
  obtain ⟨t,ht⟩ := hq a
  refine ⟨t, ?_⟩
  change e (t : AddCircle (1 : ℝ)) = z
  exact (congrArg e ht).trans ha


private def radialComplementMap
    (X : Type u) [TopologicalSpace X] [ChartedSpace Plane X]
    (i : X → SphereChart.E4) (hi : Continuous i) (K : Set SphereChart.E4)
    (epsilon : ℝ)
    (hAvoid : ∀ r : ℝ, 0 < r → r < epsilon →
      ∀ v : unitNormalTotalSpace X i, i v.val.1 + r • v.val.2 ∉ K) :
    C((Set.Ioo (0 : ℝ) epsilon) × unitNormalTotalSpace X i,
      ULift.{u} {x : SphereChart.E4 // x ∉ K}) :=
  ⟨fun rv => ULift.up ⟨i rv.2.val.1 + rv.1.val • rv.2.val.2,
      hAvoid rv.1.val rv.1.property.1 rv.1.property.2 rv.2⟩,
    continuous_uliftUp.comp
      (((hi.comp (continuous_subtype_val.fst.comp continuous_snd)).add
        ((continuous_subtype_val.comp continuous_fst).smul
          (continuous_subtype_val.snd.comp continuous_snd))).subtype_mk _)⟩


/-- A circle-equivariant phase and g differ by the real phase of the SAME seed.
The real orbit parameter is used only inside this pointwise proof. -/
private theorem phase_comparison_from_transitivity
    (X : Type u) [TopologicalSpace X] [ChartedSpace Plane X]
    (i : X → SphereChart.E4)
    (Ru : C(Circle × unitNormalTotalSpace X i,unitNormalTotalSpace X i))
    (hTrans : ∀ v w : unitNormalTotalSpace X i,
      v.val.1 = w.val.1 → ∃! z : Circle, Ru (z,v) = w)
    (unitNu : C(X,unitNormalTotalSpace X i))
    (hBase : ∀ p : X, (unitNu p).val.1 = p)
    (g phi : C(unitNormalTotalSpace X i,AddCircle (1 : ℝ)))
    (b : C(X,ℝ))
    (hb : ∀ p : X, (b p : AddCircle (1 : ℝ)) = g (unitNu p))
    (hPhiUnit : ∀ p : X, phi (unitNu p) = 0)
    (hPhiEquiv : ∀ (t : ℝ) (v : unitNormalTotalSpace X i),
      phi (Ru (AddCircle.homeomorphCircle one_ne_zero (t : AddCircle (1 : ℝ)),v)) =
        (t : AddCircle (1 : ℝ)) + phi v)
    (hGEquiv : ∀ (t : ℝ) (v : unitNormalTotalSpace X i),
      g (Ru (AddCircle.homeomorphCircle one_ne_zero (t : AddCircle (1 : ℝ)),v)) =
        (t : AddCircle (1 : ℝ)) + g v) :
    ∀ v : unitNormalTotalSpace X i,
      phi v = g v - (b v.val.1 : AddCircle (1 : ℝ)) := by
  intro v
  obtain ⟨z,hz,_hUnique⟩ := hTrans (unitNu v.val.1) v (hBase v.val.1)
  obtain ⟨t,ht⟩ := circle_time_surjective z
  have hOrbit : Ru
      (AddCircle.homeomorphCircle one_ne_zero (t : AddCircle (1 : ℝ)),
        unitNu v.val.1) = v := by
    exact (congrArg (fun z : Circle => Ru (z,unitNu v.val.1)) ht).trans hz
  have hp := hPhiEquiv t (unitNu v.val.1)
  have hg := hGEquiv t (unitNu v.val.1)
  rw [hOrbit,hPhiUnit,add_zero] at hp
  rw [hOrbit,← hb v.val.1] at hg
  rw [hp,hg]
  abel

private theorem positive_affine_interval
    (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (s : I) :
    0 < (1-(s:ℝ))*a + (s:ℝ)*b := by
  by_cases hs : (s:ℝ) = 1
  · simpa only [hs,sub_self,zero_mul,one_mul,zero_add] using hb
  · have hslt : (s:ℝ) < 1 := by
      by_contra hNotLt
      have hEq : (s:ℝ) = 1 := by linarith [s.property.2]
      exact hs hEq
    exact add_pos_of_pos_of_nonneg
      (mul_pos (sub_pos.mpr hslt) ha)
      (mul_nonneg s.property.1 (le_of_lt hb))

/-- Actual parameter-HLP construction on the WHOLE punctured-radius interval.
Its initial real defect is proved from Q-b by the public actual consumer. -/
private theorem joint_radius_real_comparison
    {Y Z : Type u} [TopologicalSpace Y] [TopologicalSpace Z]
    (epsilon : ℝ) (r0 : Set.Ioo (0 : ℝ) epsilon)
    (Ejoint : C((Set.Ioo (0 : ℝ) epsilon) × Y,Z))
    (G : C(Z,AddCircle (1 : ℝ)))
    (phi : C(Y,AddCircle (1 : ℝ))) (D0 : C(Y,ℝ))
    (hD0 : ∀ v : Y, (D0 v : AddCircle (1 : ℝ)) =
      phi v - G (Ejoint (r0,v))) :
    ∃ Djoint : C((Set.Ioo (0 : ℝ) epsilon) × Y,ℝ),
      ∀ rv : (Set.Ioo (0 : ℝ) epsilon) × Y,
        phi rv.2 = G (Ejoint rv) + (Djoint rv : AddCircle (1 : ℝ)) := by
  let W := (Set.Ioo (0 : ℝ) epsilon) × Y
  let rValue : I × W → ℝ := fun sv =>
    (1-(sv.1:ℝ)) * r0.val + (sv.1:ℝ) * sv.2.1.val
  have hrMem : ∀ sv : I × W, rValue sv ∈ Set.Ioo (0 : ℝ) epsilon := by
    intro sv
    constructor
    · exact positive_affine_interval r0.val sv.2.1.val
        r0.property.1 sv.2.1.property.1 sv.1
    · have hPos := positive_affine_interval (epsilon-r0.val)
        (epsilon-sv.2.1.val) (sub_pos.mpr r0.property.2)
        (sub_pos.mpr sv.2.1.property.2) sv.1
      dsimp only [rValue]
      nlinarith
  let rH : I × W → Set.Ioo (0 : ℝ) epsilon := fun sv => ⟨rValue sv,hrMem sv⟩
  have hrValue : Continuous rValue :=
    ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
      continuous_const).add
        ((continuous_subtype_val.comp continuous_fst).mul
          (continuous_subtype_val.comp (continuous_fst.comp continuous_snd)))
  have hrH : Continuous rH := hrValue.subtype_mk hrMem
  have hrZero (rv : W) : rH (0,rv) = r0 := by
    apply Subtype.ext
    change (1-(0:ℝ)) * r0.val + (0:ℝ) * rv.1.val = r0.val
    simp
  have hrOne (rv : W) : rH (1,rv) = rv.1 := by
    apply Subtype.ext
    change (1-(1:ℝ)) * r0.val + (1:ℝ) * rv.1.val = rv.1.val
    simp
  let H : C(I × W,AddCircle (1 : ℝ)) :=
    ⟨fun sv => phi sv.2.2 - G (Ejoint (rH sv,sv.2.2)),
      (phi.continuous.comp (continuous_snd.comp continuous_snd)).sub
        (G.continuous.comp (Ejoint.continuous.comp
          (hrH.prodMk (continuous_snd.comp continuous_snd))))⟩
  let initial : C(W,ℝ) :=
    D0.comp (⟨Prod.snd,continuous_snd⟩ : C(W,Y))
  have hH0 : ∀ rv : W, H (0,rv) =
      ((initial rv : ℝ) : AddCircle (1 : ℝ)) := by
    intro rv
    change phi rv.2 - G (Ejoint (rH (0,rv),rv.2)) =
      (D0 rv.2 : AddCircle (1 : ℝ))
    rw [hrZero]
    exact (hD0 rv.2).symm
  have hp : IsCoveringMap ((↑) : ℝ → AddCircle (1 : ℝ)) :=
    AddCircle.isCoveringMap_coe (1 : ℝ)
  let L : C(I × W,ℝ) := hp.liftHomotopy H initial hH0
  have hLift : ((↑) : ℝ → AddCircle (1 : ℝ)) ∘ L = H :=
    hp.liftHomotopy_lifts H initial hH0
  let Djoint : C(W,ℝ) :=
    L.comp ((ContinuousMap.const W (1:I)).prodMk (ContinuousMap.id W))
  refine ⟨Djoint,?_⟩
  intro rv
  have hEnd := congr_fun hLift (1,rv)
  change (Djoint rv : AddCircle (1 : ℝ)) =
    phi rv.2 - G (Ejoint (rH (1,rv),rv.2)) at hEnd
  rw [hrOne] at hEnd
  rw [hEnd]
  abel

/-- All original packet outputs and ONE canonical phase with a joint real comparison on the whole punctured tube. -/
theorem ball_safe_packet_actual_coherent_polar_comparison :
∀ (e : (Plane × Plane) ≃L[ℝ] SphereChart.E4)
          (c : Plane ≃L[ℝ] ℂ)
          (m : ℕ) (hm : 0 < m) (h2 : 2 ≤ m)
          (w : ClassicalSliceWitness.{u} (targetKnot m))
          (P : BallSafeChosenPacket m hm h2 w),
          ∃ cSigma : ChartedSpace Plane P.Sigma,
            letI : ChartedSpace Plane P.Sigma := cSigma
            ∃ hM : IsManifold (𝓡 2) ∞ P.Sigma,
              letI : IsManifold (𝓡 2) ∞ P.Sigma := hM
              ContMDiff (𝓡 2) 𝓘(ℝ,SphereChart.E4) ∞ P.iSigma ∧
              (∀ p : P.Sigma, Injective
                (mfderiv (𝓡 2) 𝓘(ℝ,SphereChart.E4) P.iSigma p)) ∧
              ∃ C : Set (OpenPartialHomeomorph P.Sigma Plane),
                (∀ p : P.Sigma, ∃ d ∈ C, p ∈ d.source) ∧
                C ⊆ IsManifold.maximalAtlas (𝓡 2) ∞ P.Sigma ∧
                (∀ d1 ∈ C, ∀ d2 ∈ C,
                  ∀ y ∈ (d1.symm.trans d2).source,
                    0 < LinearMap.det (fderiv ℝ (d1.symm.trans d2) y).toLinearMap) ∧
                ∃ A : ∀ p : P.Sigma, LocalNormalChartData e P.iSigma C p,
                  ∃ hZero : ∀ p : P.Sigma, ∀ y ∈ (A p).E.source,
                      y ∈ P.K ↔ ((A p).E y).2 = 0,
                    (∀ p q : P.Sigma,
                      overlapRelativeFunctional.{u} c (A p).E (A q).E (A q).E P.K
                        (hZero q) (fun _ hx => hx.2) =
                      overlapRelativeFunctional.{u} c (A p).E (A q).E (A p).E P.K
                        (hZero p) (fun _ hx => hx.1)) ∧
                    ∃ mu : H1Z (ULift.{u} {x : SphereChart.E4 // x ∉ P.K}) →ₗ[ℤ] ℤ,
                      ∃ F : C(ULift.{u} {x : SphereChart.E4 // x ∉ P.K}, AddCircle (1 : ℝ)),
(
(
(((∀ (x : ULift.{u} {x : SphereChart.E4 // x ∉ P.K})
                                              (gamma : Path x x) (Gamma : C(I, ℝ)),
                                              (∀ s, (Gamma s : AddCircle (1 : ℝ)) = F (gamma s)) →
                                              Gamma 1 - Gamma 0 = (mu (loopClassZ gamma) : ℝ)) ∧
                                            ∀ (p : P.Sigma) (a : Plane) (D : ProductBallData c (A p).E a),
                                              mu (((H1ZFunctor.{u}).map (TopCat.ofHom
                                                  (globalPuncturedPatchInclusion.{u} c (A p).E P.K a D))).hom
                                                (loopClassZ (liftedPatchPositiveLoop.{u} c (A p).E P.K (hZero p) a D))) = 1 ∧
                                              let gamma := (liftedPatchPositiveLoop.{u} c (A p).E P.K (hZero p) a D).map
                                                (globalPuncturedPatchInclusion.{u} c (A p).E P.K a D).continuous
                                              ∀ (r : ℝ) (hr : F (gamma 0) = (r : AddCircle (1 : ℝ))),
                                                let Gamma := (AddCircle.isCoveringMap_coe (1 : ℝ)).liftPath
                                                  (F.comp gamma.toContinuousMap) r hr
                                                Gamma 0 = r ∧
                                                  (∀ s, (Gamma s : AddCircle (1 : ℝ)) = F (gamma s)) ∧
                                                  Gamma 1 - r = 1) ∧
                        ∀ (p : P.Sigma) (a : Plane) (D : ProductBallData c (A p).E a),
                          let theta : C(ULift.{u} (PuncturedPatch c (A p).E P.K a D), AddCircle (1 : ℝ)) :=
                            (AddCircle.homeomorphCircle (show (1 : ℝ) ≠ 0 from one_ne_zero)).symm.toContinuousMap.comp
                              ((⟨ULift.down, continuous_uliftDown⟩ : C(ULift.{u} Circle, Circle)).comp
                                (liftedPuncturedPatchCircleHomotopyEquiv c (A p).E P.K (hZero p) a D).toFun)
                          ∃ h : C(ULift.{u} (PuncturedPatch c (A p).E P.K a D), ℝ),
                            ∀ y : ULift.{u} (PuncturedPatch c (A p).E P.K a D),
                              (h y : AddCircle (1 : ℝ)) =
                                F ((globalPuncturedPatchInclusion.{u} c (A p).E P.K a D) y) - theta y) ∧
(∀ p : P.Sigma, Module.finrank ℝ (normalPlane P.Sigma P.iSigma p) = 2) ∧
(∀ p : P.Sigma, (normalProjector P.Sigma P.iSigma p).range =
  normalPlane P.Sigma P.iSigma p) ∧
Continuous (fun p : P.Sigma => normalProjector P.Sigma P.iSigma p) ∧
∀ (p : P.Sigma) (a : Plane) (D : ProductBallData c (A p).E a),
  let T : Type := ↥(Metric.ball a D.ρ)
  let R : Type := BoundedRadius D.η
  let r0 : R := ⟨D.η / 2, by constructor <;> linarith [D.normal_positive]⟩
  let theta : C(ULift.{u} (PuncturedPatch c (A p).E P.K a D), AddCircle (1 : ℝ)) :=
    (AddCircle.homeomorphCircle (show (1 : ℝ) ≠ 0 from one_ne_zero)).symm.toContinuousMap.comp
      ((⟨ULift.down, continuous_uliftDown⟩ : C(ULift.{u} Circle, Circle)).comp
        (liftedPuncturedPatchCircleHomotopyEquiv c (A p).E P.K (hZero p) a D).toFun)
  ∃ J : ((T × R) × AddCircle (1 : ℝ)) ≃ₜ
      ULift.{u} (PuncturedPatch c (A p).E P.K a D),
    (∀ (b : T × R) (z : AddCircle (1 : ℝ)),
      J (b,z) = ULift.up
        ((puncturedPatchHomeomorph c (A p).E P.K (hZero p) a D).symm
          (b.1,(puncturedDiskPolar D.η).symm
            ((AddCircle.homeomorphCircle (show (1 : ℝ) ≠ 0 from one_ne_zero)) z,b.2)))) ∧
    (∀ (b : T × R) (z : AddCircle (1 : ℝ)), theta (J (b,z)) = z) ∧
    ∃ h : C(ULift.{u} (PuncturedPatch c (A p).E P.K a D), ℝ),
      (∀ y : ULift.{u} (PuncturedPatch c (A p).E P.K a D),
        (h y : AddCircle (1 : ℝ)) =
          F ((globalPuncturedPatchInclusion.{u} c (A p).E P.K a D) y) - theta y) ∧
      ∃ k : C(T, ℝ),
        (∀ v : T, k v = h (J ((v,r0),0))) ∧
      (∀ v : T, (k v : AddCircle (1 : ℝ)) =
        F ((globalPuncturedPatchInclusion.{u} c (A p).E P.K a D) (J ((v,r0),0)))) ∧
      (∀ (v : T) (r : R) (z : AddCircle (1 : ℝ)),
        F ((globalPuncturedPatchInclusion.{u} c (A p).E P.K a D) (J ((v,r),z))) -
          (F ((globalPuncturedPatchInclusion.{u} c (A p).E P.K a D) (J ((v,r0),0))) + z) =
            ((h (J ((v,r),z)) - k v : ℝ) : AddCircle (1 : ℝ))) ∧
      ∃ H : C(I × ((T × R) × AddCircle (1 : ℝ)), AddCircle (1 : ℝ)),
        (∀ (t : I) (v : T) (r : R) (z : AddCircle (1 : ℝ)),
          H (t,((v,r),z)) =
            F ((globalPuncturedPatchInclusion.{u} c (A p).E P.K a D) (J ((v,r),z))) -
              (((t : ℝ) * (h (J ((v,r),z)) - k v) : ℝ) : AddCircle (1 : ℝ))) ∧
        (∀ (b : T × R) (z : AddCircle (1 : ℝ)), H (0,(b,z)) =
          F ((globalPuncturedPatchInclusion.{u} c (A p).E P.K a D) (J (b,z)))) ∧
        (∀ (v : T) (r : R) (z : AddCircle (1 : ℝ)), H (1,((v,r),z)) =
          F ((globalPuncturedPatchInclusion.{u} c (A p).E P.K a D) (J ((v,r0),0))) + z) ∧
        (∀ (v : T) (r : R) (z : AddCircle (1 : ℝ)),
          H (1,((v,r),z)) - z = (k v : AddCircle (1 : ℝ))) ∧
        (∀ (t : I) (v : T), H (t,((v,r0),0)) =
          F ((globalPuncturedPatchInclusion.{u} c (A p).E P.K a D) (J ((v,r0),0)))) ∧
        (∀ (v : T) (r : R) (z w : AddCircle (1 : ℝ)),
          H (1,((v,r),z+w)) = H (1,((v,r),z)) + w) ∧
        (∀ (v : T) (r1 r2 : R) (z : AddCircle (1 : ℝ)),
          H (1,((v,r1),z)) = H (1,((v,r2),z)))
) ∧
let columns : SphereChart.E4 → SphereChart.E4 → Plane →L[ℝ] SphereChart.E4 :=
  fun a b =>
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).smulRight a +
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).smulRight b
let detTN : OpenPartialHomeomorph P.Sigma Plane → P.Sigma →
    SphereChart.E4 → SphereChart.E4 → ℝ := fun d p a b =>
  LinearMap.det
    (e.symm.toContinuousLinearMap.comp
      ((fderiv ℝ (fun z : Plane => P.iSigma (d.symm z)) (d p)).comp
        (ContinuousLinearMap.fst ℝ Plane Plane) +
        (columns a b).comp (ContinuousLinearMap.snd ℝ Plane Plane))).toLinearMap
∃ (oN : (p : P.Sigma) → Orientation ℝ (normalPlane P.Sigma P.iSigma p) (Fin 2))
    (quarterTurn : P.Sigma → (SphereChart.E4 →L[ℝ] SphereChart.E4))
    (R : C(Circle × normalTotalSpace P.Sigma P.iSigma, normalTotalSpace P.Sigma P.iSigma))
    (Ru : C(Circle × unitNormalTotalSpace P.Sigma P.iSigma, unitNormalTotalSpace P.Sigma P.iSigma)),
(Continuous quarterTurn ∧
  (∀ (p : P.Sigma) (d : OpenPartialHomeomorph P.Sigma Plane), d ∈ C → p ∈ d.source →
    ∀ b : Basis (Fin 2) ℝ (normalPlane P.Sigma P.iSigma p),
      b.orientation = oN p ↔ 0 < detTN d p (b 0 : SphereChart.E4) (b 1 : SphereChart.E4)) ∧
  (∀ (p : P.Sigma) (b : OrthonormalBasis (Fin 2) ℝ (normalPlane P.Sigma P.iSigma p)),
    b.toBasis.orientation = oN p →
      quarterTurn p = InnerProductSpace.rankOne ℝ (b 1 : SphereChart.E4) (b 0 : SphereChart.E4) -
        InnerProductSpace.rankOne ℝ (b 0 : SphereChart.E4) (b 1 : SphereChart.E4)) ∧
  (∀ p : P.Sigma, (quarterTurn p).comp (quarterTurn p) = -(normalProjector P.Sigma P.iSigma p) ∧
    (quarterTurn p).range = normalPlane P.Sigma P.iSigma p ∧
    (∀ v ∈ tangentPlane P.Sigma P.iSigma p, quarterTurn p v = 0) ∧
    (∀ v w : SphereChart.E4, ⟪quarterTurn p v,w⟫_ℝ = -⟪v,quarterTurn p w⟫_ℝ) ∧
    (∀ v ∈ normalPlane P.Sigma P.iSigma p, ‖quarterTurn p v‖ = ‖v‖)) ∧
  (∀ (z : Circle) (v : normalTotalSpace P.Sigma P.iSigma),
    normalProjection P.Sigma P.iSigma (R (z,v)) = normalProjection P.Sigma P.iSigma v ∧
    (R (z,v)).val.2 = (z : ℂ).re • v.val.2 + (z : ℂ).im • quarterTurn v.val.1 v.val.2 ∧
    ‖(R (z,v)).val.2‖ = ‖v.val.2‖) ∧
  (∀ v : normalTotalSpace P.Sigma P.iSigma, R (1,v) = v) ∧
  (∀ (z w : Circle) (v : normalTotalSpace P.Sigma P.iSigma), R (z*w,v) = R (z,R (w,v))) ∧
  (∀ z : Circle, Bijective (fun v : normalTotalSpace P.Sigma P.iSigma => R (z,v))) ∧
  (∀ (z : Circle) (v : unitNormalTotalSpace P.Sigma P.iSigma),
    unitNormalProjection P.Sigma P.iSigma (Ru (z,v)) = unitNormalProjection P.Sigma P.iSigma v ∧
    (Ru (z,v)).val.2 = (z : ℂ).re • v.val.2 + (z : ℂ).im • quarterTurn v.val.1 v.val.2 ∧
    R (z,⟨v.val,v.property.1⟩) = ⟨(Ru (z,v)).val,(Ru (z,v)).property.1⟩) ∧
  (∀ v : unitNormalTotalSpace P.Sigma P.iSigma, Ru (1,v) = v) ∧
  (∀ (z w : Circle) (v : unitNormalTotalSpace P.Sigma P.iSigma), Ru (z*w,v) = Ru (z,Ru (w,v))) ∧
  (∀ z : Circle, Bijective (fun v : unitNormalTotalSpace P.Sigma P.iSigma => Ru (z,v))) ∧
  (∀ (v w : unitNormalTotalSpace P.Sigma P.iSigma),
    unitNormalProjection P.Sigma P.iSigma v = unitNormalProjection P.Sigma P.iSigma w →
      ∃! z : Circle, Ru (z,v) = w) ∧
  (∀ (z : Circle) (v : unitNormalTotalSpace P.Sigma P.iSigma), Ru (z,v) = v ↔ z = 1)) ∧
let cMatrix : Matrix (Fin 2) (Fin 2) ℝ :=
  LinearMap.toMatrix ((EuclideanSpace.basisFun (Fin 2) ℝ).toBasis)
    Complex.basisOneI c.toLinearEquiv.toLinearMap
let δc : ℝ := cMatrix.det
let «σ» : ℤ := if 0 < δc then 1 else -1
δc ≠ 0 ∧ («σ» = 1 ∨ «σ» = -1) ∧
∃ (muG : H1Z (ULift.{u} {x : SphereChart.E4 // x ∉ P.K}) →ₗ[ℤ] ℤ)
  (G : C(ULift.{u} {x : SphereChart.E4 // x ∉ P.K}, AddCircle (1 : ℝ))),
  (∀ y, G y = «σ» • F y) ∧
  (∀ z, muG z = «σ» * mu z) ∧
  LinearMap.ker muG = LinearMap.ker mu ∧
  (∀ (x : ULift.{u} {x : SphereChart.E4 // x ∉ P.K})
      (gamma : Path x x) (Gamma : C(I, ℝ)),
    (∀ s, (Gamma s : AddCircle (1 : ℝ)) = G (gamma s)) →
      Gamma 1 - Gamma 0 = (muG (loopClassZ gamma) : ℝ)) ∧
  (
  ∀ (p : P.Sigma) (D : ProductBallData c (A p).E (0 : Plane)),
    ∃ ε0 : ℝ, 0 < ε0 ∧
      ∀ (b : OrthonormalBasis (Fin 2) ℝ (normalPlane P.Sigma P.iSigma p)),
        b.toBasis.orientation = oN p →
        ∀ ε : ℝ, 0 < ε → ε < ε0 →
          ∃ nu : C(Circle, PuncturedPatch c (A p).E P.K (0 : Plane) D),
            (∀ z : Circle, (nu z).val = P.iSigma p + ε •
              ((z : ℂ).re • (b 0 : SphereChart.E4) +
                (z : ℂ).im • (b 1 : SphereChart.E4))) ∧
            quarterTurn p (b 0 : SphereChart.E4) = (b 1 : SphereChart.E4) ∧
            ∃ v0 : unitNormalTotalSpace P.Sigma P.iSigma,
              v0.val.1 = p ∧ v0.val.2 = (b 0 : SphereChart.E4) ∧
              (∀ z : Circle,
                (nu z).val = P.iSigma p + ε • (Ru (z,v0)).val.2 ∧
                (nu z).val = P.iSigma p + ε •
                  (R (z,⟨v0.val,v0.property.1⟩)).val.2) ∧
            let localGamma := (positiveLoop.map nu.continuous).map
              (continuous_uliftUp (X := PuncturedPatch c (A p).E P.K (0 : Plane) D))
            let gamma := localGamma.map
              (globalPuncturedPatchInclusion.{u} c (A p).E P.K (0 : Plane) D).continuous
            loopClassZ localGamma = «σ» • loopClassZ
              (liftedPatchPositiveLoop.{u} c (A p).E P.K (hZero p) (0 : Plane) D) ∧
            mu (loopClassZ gamma) = «σ» ∧ muG (loopClassZ gamma) = 1 ∧
            (∀ Gamma : C(I, ℝ),
              (∀ s, (Gamma s : AddCircle (1 : ℝ)) = F (gamma s)) →
                Gamma 1 - Gamma 0 = («σ» : ℝ)) ∧
            (∀ Gamma : C(I, ℝ),
              (∀ s, (Gamma s : AddCircle (1 : ℝ)) = G (gamma s)) →
                Gamma 1 - Gamma 0 = 1)
  ) ∧
let N := normalTotalSpace P.Sigma P.iSigma
let T : N → SphereChart.E4 := fun z => P.iSigma z.val.1 + z.val.2
∃ (epsilonTube : ℝ) (hEpsilonTube : 0 < epsilonTube),
  let D : Set N := {z | ‖z.val.2‖ < epsilonTube}
  ∃ hU : IsOpen (T '' D),
    let U : TopologicalSpace.Opens SphereChart.E4 := ⟨T '' D,hU⟩
    ∃ H : D ≃ₜ U,
      (∀ z : D, (H z).val = T z.val) ∧
      let piTube : U → P.Sigma := fun y => (H.symm y).val.val.1
      let nuTube : U → SphereChart.E4 := fun y => (H.symm y).val.val.2
      ContMDiff 𝓘(ℝ,SphereChart.E4) (𝓡 2) ∞ piTube ∧
      ContMDiff 𝓘(ℝ,SphereChart.E4) 𝓘(ℝ,SphereChart.E4) ∞ nuTube ∧
      (∀ y : U, nuTube y ∈ normalPlane P.Sigma P.iSigma (piTube y) ∧
        ‖nuTube y‖ < epsilonTube ∧ P.iSigma (piTube y) + nuTube y = y.val) ∧
      (∀ p : P.Sigma, ∃ hp : ‖(0 : SphereChart.E4)‖ < epsilonTube,
        let zp : D := ⟨⟨(p,0),(normalPlane P.Sigma P.iSigma p).zero_mem⟩,hp⟩
        (H zp).val = P.iSigma p ∧ piTube (H zp) = p ∧ nuTube (H zp) = 0) ∧
      (∀ z : D, z.val.val.2 ≠ 0 → (H z).val ∉ Set.range P.iSigma) ∧
      (∀ z : D, z.val.val.2 ≠ 0 → (H z).val ∉ P.K) ∧
      let Y := unitNormalTotalSpace P.Sigma P.iSigma
      let circleTime : ℝ → Circle := fun t =>
        AddCircle.homeomorphCircle (show (1 : ℝ) ≠ 0 from one_ne_zero)
          (t : AddCircle (1 : ℝ))
      let rho : ℝ → Y → Y := fun t v => Ru (circleTime t,v)
      Continuous (fun tv : ℝ × Y => rho tv.1 tv.2) ∧
      (∀ v : Y, rho 0 v = v) ∧
      (∀ s t : ℝ, ∀ v : Y, rho (s+t) v = rho s (rho t v)) ∧
      (∀ v : Y, rho 1 v = v) ∧
      (
      ∀ (r : ℝ), 0 < r → r < epsilonTube →
        ∃ E : C(Y, ULift.{u} {x : SphereChart.E4 // x ∉ P.K}),
          (∀ v : Y, (E v).down.val = P.iSigma v.val.1 + r • v.val.2) ∧
          (∀ v : Y, ∀ ell : C(I, ℝ),
            (∀ s : I, (ell s : AddCircle (1 : ℝ)) =
              G (E (rho (s : ℝ) v))) →
            ell 1 - ell 0 = 1) ∧
          let f : C(Y, AddCircle (1 : ℝ)) := G.comp E
          ∃ Q : C(Y, ℝ), ∃ g : C(Y, AddCircle (1 : ℝ)),
            (∀ v : Y, g v = f v + (Q v : AddCircle (1 : ℝ))) ∧
            (∀ t : ℝ, ∀ v : Y, g (rho t v) = (t : AddCircle (1 : ℝ)) + g v) ∧
             ∃ s0 : C(P.Sigma,SphereChart.E4),
               (∀ p : P.Sigma, s0 p ∈ normalPlane P.Sigma P.iSigma p ∧ ‖s0 p‖ = 1) ∧
               (∀ v : Y, g v = 0 ↔ v.val.2 = s0 v.val.1) ∧
               ∃ sInfinity : P.Sigma → SphereChart.E4,
                 ContMDiff (𝓡 2) 𝓘(ℝ,SphereChart.E4) ∞ sInfinity ∧
                 (∀ p : P.Sigma, sInfinity p ∈ normalPlane P.Sigma P.iSigma p ∧
                   ‖sInfinity p‖ = 1) ∧
                 (∀ p : P.Sigma, ‖sInfinity p - s0 p‖ < (1 / 2 : ℝ)) ∧
                  let tInfinity : P.Sigma → SphereChart.E4 :=
                    fun p => quarterTurn p (sInfinity p)
                  ContMDiff (𝓡 2) 𝓘(ℝ,SphereChart.E4) ∞ tInfinity ∧
                  (∀ p : P.Sigma, tInfinity p ∈ normalPlane P.Sigma P.iSigma p ∧
                    ‖tInfinity p‖ = 1 ∧ ⟪sInfinity p,tInfinity p⟫_ℝ = 0) ∧
                  ∀ p : P.Sigma,
                    ∃ B : OrthonormalBasis (Fin 2) ℝ (normalPlane P.Sigma P.iSigma p),
                      (B 0 : SphereChart.E4) = sInfinity p ∧
                      (B 1 : SphereChart.E4) = tInfinity p ∧
                        B.toBasis.orientation = oN p
      ) ∧
      let rAnchor : Set.Ioo (0 : ℝ) epsilonTube :=
        ⟨epsilonTube / 2, by constructor <;> linarith⟩
        ∃ E : C(Y, ULift.{u} {x : SphereChart.E4 // x ∉ P.K}),
          (∀ v : Y, (E v).down.val = P.iSigma v.val.1 + (rAnchor : ℝ) • v.val.2) ∧
          (∀ v : Y, ∀ ell : C(I, ℝ),
            (∀ s : I, (ell s : AddCircle (1 : ℝ)) =
              G (E (rho (s : ℝ) v))) →
            ell 1 - ell 0 = 1) ∧
          let f : C(Y, AddCircle (1 : ℝ)) := G.comp E
          ∃ Q : C(Y, ℝ), ∃ g : C(Y, AddCircle (1 : ℝ)),
            (∀ v : Y, g v = f v + (Q v : AddCircle (1 : ℝ))) ∧
            (∀ t : ℝ, ∀ v : Y, g (rho t v) = (t : AddCircle (1 : ℝ)) + g v) ∧
             ∃ s0 : C(P.Sigma,SphereChart.E4),
               (∀ p : P.Sigma, s0 p ∈ normalPlane P.Sigma P.iSigma p ∧ ‖s0 p‖ = 1) ∧
               (∀ v : Y, g v = 0 ↔ v.val.2 = s0 v.val.1) ∧
               ∃ sInfinity : P.Sigma → SphereChart.E4,
                 ContMDiff (𝓡 2) 𝓘(ℝ,SphereChart.E4) ∞ sInfinity ∧
                 (∀ p : P.Sigma, sInfinity p ∈ normalPlane P.Sigma P.iSigma p ∧
                   ‖sInfinity p‖ = 1) ∧
                 (∀ p : P.Sigma, ‖sInfinity p - s0 p‖ < (1 / 2 : ℝ)) ∧
                  let tInfinity : P.Sigma → SphereChart.E4 :=
                    fun p => quarterTurn p (sInfinity p)
                  ContMDiff (𝓡 2) 𝓘(ℝ,SphereChart.E4) ∞ tInfinity ∧
                  (∀ p : P.Sigma, tInfinity p ∈ normalPlane P.Sigma P.iSigma p ∧
                    ‖tInfinity p‖ = 1 ∧ ⟪sInfinity p,tInfinity p⟫_ℝ = 0) ∧
                  (
                  ∀ p : P.Sigma,
                    ∃ B : OrthonormalBasis (Fin 2) ℝ (normalPlane P.Sigma P.iSigma p),
                      (B 0 : SphereChart.E4) = sInfinity p ∧
                      (B 1 : SphereChart.E4) = tInfinity p ∧
                        B.toBasis.orientation = oN p
                  ) ∧
          ∃ unitNu : C(P.Sigma,Y),
            (∀ p : P.Sigma, (unitNu p).val = (p,sInfinity p)) ∧
          ∃ b : C(P.Sigma,ℝ),
            (∀ p : P.Sigma, (b p : AddCircle (1 : ℝ)) = g (unitNu p)) ∧
          ∃ psi : C(Y,Circle),
            (∀ v : Y, (psi v : ℂ) =
              Complex.mk ⟪sInfinity v.val.1,v.val.2⟫_ℝ
                ⟪tInfinity v.val.1,v.val.2⟫_ℝ) ∧
          ∃ phi : C(Y,AddCircle (1 : ℝ)),
            (∀ v : Y, phi v =
              (AddCircle.homeomorphCircle (show (1 : ℝ) ≠ 0 from one_ne_zero)).symm (psi v)) ∧
            (∀ p : P.Sigma, phi (unitNu p) = 0) ∧
            (∀ (t : ℝ) (v : Y), phi (rho t v) = (t : AddCircle (1 : ℝ)) + phi v) ∧
            (∀ v : Y, phi v = g v - (b v.val.1 : AddCircle (1 : ℝ))) ∧
          ∃ Ejoint : C((Set.Ioo (0 : ℝ) epsilonTube) × Y,
              ULift.{u} {x : SphereChart.E4 // x ∉ P.K}),
            (∀ rv : (Set.Ioo (0 : ℝ) epsilonTube) × Y,
              (Ejoint rv).down.val = P.iSigma rv.2.val.1 + rv.1.val • rv.2.val.2) ∧
            (∀ v : Y, Ejoint (rAnchor,v) = E v) ∧
          ∃ Djoint : C((Set.Ioo (0 : ℝ) epsilonTube) × Y,ℝ),
            ∀ rv : (Set.Ioo (0 : ℝ) epsilonTube) × Y,
              phi rv.2 = G (Ejoint rv) + (Djoint rv : AddCircle (1 : ℝ))
) := by
  intro e c m hm h2 w P
  obtain ⟨cSigma,hM,hiSmooth,hiImm,C,hCover,hMax,hPositive,A,hZero,hAgree,mu,F,
      hEarlier,oN,quarterTurn,R,Ru,hActions,hDelta,hSign,muG,G,hG,hMuG,hKer,hGAll,hLocal,
      epsilonTube,hEpsilonTube,hU,H,hForward,hPi,hNu,hCoordinates,hZeroSection,
      hOffRange,hOffK,hTimeContinuous,hTimeZero,hTimeAdd,hTimeOne,hRadius⟩ :=
    Task0304ActualPacketSmoothNormalFrame.ball_safe_packet_actual_smooth_normal_frame
      e c m hm h2 w P
  letI : ChartedSpace Plane P.Sigma := cSigma
  letI : IsManifold (𝓡 2) ∞ P.Sigma := hM
  let Y := unitNormalTotalSpace P.Sigma P.iSigma
  let circleTime : ℝ → Circle := fun t =>
    AddCircle.homeomorphCircle (show (1 : ℝ) ≠ 0 from one_ne_zero)
      (t : AddCircle (1 : ℝ))
  let rho : ℝ → Y → Y := fun t v => Ru (circleTime t,v)
  have hActionFacts := hActions
  rcases hActionFacts with ⟨hQuarter,hOrientation,hBasis,hQuarterLaws,
    hRFormula,hRIdentity,hRMul,hRBijective,hRuFormula,hRuIdentity,hRuMul,
    hRuBijective,hTransitive,hFree⟩
  refine ⟨cSigma,hM,hiSmooth,hiImm,C,hCover,hMax,hPositive,A,hZero,hAgree,mu,F,
    hEarlier,oN,quarterTurn,R,Ru,hActions,hDelta,hSign,muG,G,hG,hMuG,hKer,hGAll,hLocal,
    epsilonTube,hEpsilonTube,hU,H,hForward,hPi,hNu,hCoordinates,hZeroSection,
    hOffRange,hOffK,hTimeContinuous,hTimeZero,hTimeAdd,hTimeOne,hRadius,?_⟩
  let rAnchor : Set.Ioo (0 : ℝ) epsilonTube :=
    ⟨epsilonTube/2,by constructor <;> linarith⟩
  obtain ⟨E,hE,hDegree,Q,g,hCorrection,hEquiv,s0,hs0,hGZero,
      sInfinity,hsInfinity,hNormalInfinity,hApproxInfinity,
      hTauSmooth,hTauNormal,hPointBasis⟩ :=
    hRadius rAnchor.val rAnchor.property.1 rAnchor.property.2
  let sInfinityC : C(P.Sigma,SphereChart.E4) := ⟨sInfinity,hsInfinity.continuous⟩
  obtain ⟨_hLower,V,hVFormula,hV0,hV1,L,hL,hL0,b,hbEval,hb⟩ :=
    nearby_unit_normal_seed_phase_lift P.Sigma P.iSigma s0 sInfinityC
      hs0 hNormalInfinity hApproxInfinity g hGZero
  let unitNu : C(P.Sigma,Y) :=
    ⟨fun p => ⟨(p,sInfinity p),hNormalInfinity p⟩,
      (continuous_id.prodMk hsInfinity.continuous).subtype_mk
        (fun p => hNormalInfinity p)⟩
  have hUnitNu : ∀ p : P.Sigma, (unitNu p).val = (p,sInfinity p) := fun _ => rfl
  have hbUnit : ∀ p : P.Sigma, (b p : AddCircle (1 : ℝ)) = g (unitNu p) :=
    fun p => hb p
  obtain ⟨psi,hPsi,hPsiUnit,hPsiCircle,phi,hPhi,hPhiUnit,hPhiTime⟩ :=
    actual_unit_normal_phase_coordinates P.Sigma P.iSigma sInfinity
      (fun p => quarterTurn p (sInfinity p)) hsInfinity.continuous
      hTauSmooth.continuous hNormalInfinity hTauNormal oN hPointBasis
      quarterTurn (fun _ => rfl) (fun p => (hQuarterLaws p).1) Ru
      (fun z v => ⟨(hRuFormula z v).1,(hRuFormula z v).2.1⟩)
  have hPhiZero : ∀ p : P.Sigma, phi (unitNu p) = 0 := fun p => hPhiUnit p
  have hPhiEquiv : ∀ (t : ℝ) (v : Y), phi (rho t v) =
      (t : AddCircle (1 : ℝ)) + phi v := fun t v => hPhiTime t v
  have hCompare : ∀ v : Y, phi v = g v - (b v.val.1 : AddCircle (1 : ℝ)) :=
    phase_comparison_from_transitivity P.Sigma P.iSigma Ru
      (fun v w h => hTransitive v w h) unitNu (fun _ => rfl)
      g phi b hbUnit hPhiZero hPhiEquiv hEquiv
  have hAvoid : ∀ r : ℝ, 0 < r → r < epsilonTube →
      ∀ v : Y, P.iSigma v.val.1 + r • v.val.2 ∉ P.K := by
    intro r hr hrTube v
    have hNorm : ‖r • v.val.2‖ = r := by
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos hr,v.property.2,mul_one]
    let n : normalTotalSpace P.Sigma P.iSigma :=
      ⟨(v.val.1,r • v.val.2),(normalPlane P.Sigma P.iSigma v.val.1).smul_mem r v.property.1⟩
    have hn : ‖n.val.2‖ < epsilonTube := by
      change ‖r • v.val.2‖ < epsilonTube
      rw [hNorm]
      exact hrTube
    let z : {n : normalTotalSpace P.Sigma P.iSigma // ‖n.val.2‖ < epsilonTube} := ⟨n,hn⟩
    have hNZ : z.val.val.2 ≠ 0 := by
      change r • v.val.2 ≠ 0
      intro hz
      have heq : r = 0 := by
        calc
          r = ‖r • v.val.2‖ := hNorm.symm
          _ = 0 := by rw [hz,norm_zero]
      exact (ne_of_gt hr) heq
    have hOff := hOffK z hNZ
    rw [hForward z] at hOff
    exact hOff
  let Ejoint := radialComplementMap P.Sigma P.iSigma hiSmooth.continuous
    P.K epsilonTube hAvoid
  have hJointFormula : ∀ rv : (Set.Ioo (0 : ℝ) epsilonTube) × Y,
      (Ejoint rv).down.val = P.iSigma rv.2.val.1 + rv.1.val • rv.2.val.2 :=
    fun _ => rfl
  have hAnchor : ∀ v : Y, Ejoint (rAnchor,v) = E v := by
    intro v
    apply ULift.ext
    apply Subtype.ext
    exact (hJointFormula (rAnchor,v)).trans (hE v).symm
  let D0 : C(Y,ℝ) := Q - b.comp
    (⟨fun v : Y => v.val.1,continuous_fst.comp continuous_subtype_val⟩ : C(Y,P.Sigma))
  have hD0 : ∀ v : Y, (D0 v : AddCircle (1 : ℝ)) =
      phi v - G (Ejoint (rAnchor,v)) := by
    intro v
    change ((Q v-b v.val.1 : ℝ) : AddCircle (1 : ℝ)) =
      phi v - G (Ejoint (rAnchor,v))
    rw [AddCircle.coe_sub,hCompare,hAnchor,hCorrection]
    change (Q v : AddCircle (1 : ℝ)) - (b v.val.1 : AddCircle (1 : ℝ)) =
      ((G (E v) + (Q v : AddCircle (1 : ℝ))) -
        (b v.val.1 : AddCircle (1 : ℝ))) - G (E v)
    abel
  obtain ⟨Djoint,hJointCompare⟩ := joint_radius_real_comparison
    epsilonTube rAnchor Ejoint G phi D0 hD0
  exact ⟨E,hE,hDegree,Q,g,hCorrection,hEquiv,s0,hs0,hGZero,
    sInfinity,hsInfinity,hNormalInfinity,hApproxInfinity,
    hTauSmooth,hTauNormal,hPointBasis,unitNu,hUnitNu,b,hbUnit,
    psi,hPsi,phi,hPhi,hPhiZero,hPhiEquiv,hCompare,
    Ejoint,hJointFormula,hAnchor,Djoint,hJointCompare⟩

end KnotHolonomy.ProofExecution20261021.Task0304ActualPacketCoherentPolarComparison
