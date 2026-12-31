import KnotHolonomy.ProofExecution20261021.Task0304ActualCompactPageImmersion
import KnotHolonomy.Unknotting.SphereChart
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Module.RCLike.Basic
import Mathlib.Algebra.GroupWithZero.Action.Units
import Mathlib.Analysis.Calculus.FDeriv.Congr
import Mathlib.Topology.Constructions
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Orientation
import Mathlib.Geometry.Manifold.ContMDiff.Basic
import Mathlib.Geometry.Manifold.ContMDiff.Constructions
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Topology.Homeomorph.Defs
import Mathlib.Topology.Order.OrderClosed
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Algebra.Order.GroupWithZero.Basic
import Mathlib.Topology.ContinuousOn
import Mathlib.Topology.Separation.Basic
import Mathlib.Topology.PartitionOfUnity
import Mathlib.Topology.Compactness.Paracompact
import Mathlib.Topology.Separation.Regular
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

/-! M534 SOURCE_ONLY: ONE original-P producer, SAME W/cs/b and actual conormal. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
universe u v w
open Set Function Filter
open scoped Topology Manifold ContDiff InnerProductSpace BigOperators
open KnotHolonomy.Unknotting
open KnotHolonomy.Geometry SurfaceLocalGeometry

/- M534 private source integration: ActualPageCoorientationCoverFragment.lean -/
/-! M531 SOURCE ONLY. Same-file copies retain the actual proof bodies of M507,
M521 and the required M476 derivative helpers; they are private integration
material, not public imports. New bodies below derive the ENTIRE page's two-open
coorientation data from ONE retained geometry payload. No global alpha, desired
cover, desired overlap or global Db nonvanishing is an input. No native execution.
The original arbitrary ambient e and its orientation are never modified. -/
open Set Function Filter
open scoped Topology Manifold ContDiff InnerProductSpace
open KnotHolonomy.Unknotting

/- BEGIN exact selected private source body m507_actual_regular_phase_local_atan -/
namespace M507ActualRegularPhaseLocalAtan
open KnotHolonomy.Unknotting.SphereChart (E4)

private def phaseCircle (t : ℝ) : Circle :=
  AddCircle.homeomorphCircle (show (1 : ℝ) ≠ 0 from one_ne_zero) (t : AddCircle (1 : ℝ))

private def rotatedNu (s t : E4) (angle : ℝ) : E4 :=
  Real.cos (2 * Real.pi * angle) • s + Real.sin (2 * Real.pi * angle) • t

private def rotatedMate (s t : E4) (angle : ℝ) : E4 :=
  Real.cos (2 * Real.pi * angle) • t - Real.sin (2 * Real.pi * angle) • s

private abbrev UnitNormal {Sigma : Type u} (N : Sigma → Submodule ℝ E4) :=
  {z : Sigma × E4 // z.2 ∈ N z.1 ∧ ‖z.2‖ = 1}

private abbrev NormalTotal {Sigma : Type u} (N : Sigma → Submodule ℝ E4) :=
  {z : Sigma × E4 // z.2 ∈ N z.1}

private def TubeDisk {Sigma : Type u} (N : Sigma → Submodule ℝ E4) (eps : ℝ) :
    Set (NormalTotal N) := {z | ‖z.val.2‖ < eps}

private structure RetainedPhaseFields (Sigma : Type u) [TopologicalSpace Sigma] where
  N : Sigma → Submodule ℝ E4
  K : Set E4
  i : Sigma → E4
  s : Sigma → E4
  t : Sigma → E4
  angle : Sigma → ℝ
  eps : ℝ
  sigma : ℝ
  sigma_lt_eps : sigma < eps
  nu_continuous : Continuous (fun p => rotatedNu (s p) (t p) (angle p))
  nu_normal : ∀ p, rotatedNu (s p) (t p) (angle p) ∈ N p
  nu_unit : ∀ p, ‖rotatedNu (s p) (t p) (angle p)‖ = 1
  psi : UnitNormal N → Circle
  Ejoint : (Ioo (0 : ℝ) eps) × UnitNormal N → ULift.{u} {x : E4 // x ∉ K}
  PsiReg : ULift.{u} {x : E4 // x ∉ K} → Circle
  psi_coords : ∀ v, (psi v : ℂ) = Complex.mk ⟪s v.val.1,v.val.2⟫_ℝ ⟪t v.val.1,v.val.2⟫_ℝ
  Ejoint_value : ∀ rv, (Ejoint rv).down.val = i rv.2.val.1 + rv.1.val • rv.2.val.2
  «protected» : ∀ rv, rv.1.val < sigma →
    PsiReg (Ejoint rv) = phaseCircle (-angle rv.2.val.1) * psi rv.2
  ray_iff : ∀ rv, rv.1.val < sigma →
    (PsiReg (Ejoint rv) = 1 ↔ rv.2.val.2 = rotatedNu (s rv.2.val.1) (t rv.2.val.1) (angle rv.2.val.1))
  V : Set E4
  V_open : IsOpen V
  V_off : V ⊆ Kᶜ
  V_contains_level : ∀ x : {x : E4 // x ∉ K}, PsiReg (ULift.up x) = 1 → x.val ∈ V
  fReg : E4 → ℝ
  phase_value : ∀ x (hx : x ∈ V),
    phaseCircle (fReg x) = PsiReg (ULift.up (⟨x,V_off hx⟩ : {x : E4 // x ∉ K}))
  quarter : ∀ x, x ∈ V → |fReg x| < (1 / 4 : ℝ)

variable {Sigma : Type u} [TopologicalSpace Sigma]

private theorem phaseCircle_components (t : ℝ) :
    ((phaseCircle t : Circle) : ℂ).re = Real.cos (2 * Real.pi * t) ∧
      ((phaseCircle t : Circle) : ℂ).im = Real.sin (2 * Real.pi * t) := by
  constructor <;> simp only [phaseCircle,AddCircle.homeomorphCircle_apply,
    AddCircle.toCircle_apply_mk,div_one,Circle.coe_exp,
    Complex.exp_ofReal_mul_I_re,Complex.exp_ofReal_mul_I_im]

private theorem quarter_phase_atan (f a b r : ℝ) (hr : 0 < r) (ha : 0 < a)
    (hf : |f| < (1 / 4 : ℝ))
    (hre : Real.cos (2 * Real.pi * f) = a / r)
    (him : Real.sin (2 * Real.pi * f) = b / r) :
    f = Real.arctan (b / a) / (2 * Real.pi) := by
  have hratio : b / a = Real.tan (2 * Real.pi * f) := by
    rw [Real.tan_eq_sin_div_cos,him,hre]
    field_simp [ne_of_gt hr,ne_of_gt ha] <;> ring
  have hp : 0 < 2 * Real.pi := mul_pos (by norm_num) Real.pi_pos
  have hlo := mul_lt_mul_of_pos_left (abs_lt.mp hf).1 hp
  have hhi := mul_lt_mul_of_pos_left (abs_lt.mp hf).2 hp
  have hleft : -(Real.pi / 2) < 2 * Real.pi * f := by nlinarith
  have hright : 2 * Real.pi * f < Real.pi / 2 := by nlinarith
  rw [hratio,Real.arctan_tan hleft hright]
  field_simp [Real.pi_ne_zero] <;> ring

private theorem protected_complex_components
    (s t w : E4) (angle r : ℝ) (psi : Circle)
    (hpsi : (psi : ℂ) = Complex.mk ⟪s,r⁻¹ • w⟫_ℝ ⟪t,r⁻¹ • w⟫_ℝ) :
    (((phaseCircle (-angle) * psi : Circle) : ℂ).re =
      ⟪w,rotatedNu s t angle⟫_ℝ / r) ∧
    (((phaseCircle (-angle) * psi : Circle) : ℂ).im =
      ⟪w,rotatedMate s t angle⟫_ℝ / r) := by
  have hs : ⟪s,r⁻¹ • w⟫_ℝ = r⁻¹ * ⟪w,s⟫_ℝ := by
    rw [real_inner_comm (r⁻¹ • w) s,real_inner_smul_left]
  have ht : ⟪t,r⁻¹ • w⟫_ℝ = r⁻¹ * ⟪w,t⟫_ℝ := by
    rw [real_inner_comm (r⁻¹ • w) t,real_inner_smul_left]
  have ha : ⟪w,rotatedNu s t angle⟫_ℝ =
      Real.cos (2 * Real.pi * angle) * ⟪w,s⟫_ℝ +
        Real.sin (2 * Real.pi * angle) * ⟪w,t⟫_ℝ := by
    rw [real_inner_comm (rotatedNu s t angle) w,rotatedNu,inner_add_left,
      real_inner_smul_left,real_inner_smul_left,real_inner_comm w s,real_inner_comm w t]
  have hb : ⟪w,rotatedMate s t angle⟫_ℝ =
      Real.cos (2 * Real.pi * angle) * ⟪w,t⟫_ℝ -
        Real.sin (2 * Real.pi * angle) * ⟪w,s⟫_ℝ := by
    rw [real_inner_comm (rotatedMate s t angle) w,rotatedMate,inner_sub_left,
      real_inner_smul_left,real_inner_smul_left,real_inner_comm w t,real_inner_comm w s]
  obtain ⟨hc,hsi⟩ := phaseCircle_components (-angle)
  have hc' : ((phaseCircle (-angle) : Circle) : ℂ).re = Real.cos (2 * Real.pi * angle) := by
    simpa only [mul_neg,Real.cos_neg] using hc
  have hsi' : ((phaseCircle (-angle) : Circle) : ℂ).im = -Real.sin (2 * Real.pi * angle) := by
    simpa only [mul_neg,Real.sin_neg] using hsi
  constructor
  · simp only [Circle.coe_mul,Complex.mul_re,hpsi,hc',hsi']
    rw [hs,ht,ha]
    simp only [div_eq_mul_inv]
    ring
  · simp only [Circle.coe_mul,Complex.mul_im,hpsi,hc',hsi']
    rw [hs,ht,hb]
    simp only [div_eq_mul_inv]
    ring

private theorem protected_point_atan (B : RetainedPhaseFields Sigma)
    (p : Sigma) (w : E4) (hwN : w ∈ B.N p) (hbound : ‖w‖ < B.sigma)
    (hxV : B.i p + w ∈ B.V)
    (ha : 0 < ⟪w,rotatedNu (B.s p) (B.t p) (B.angle p)⟫_ℝ) :
    B.fReg (B.i p + w) =
      Real.arctan (⟪w,rotatedMate (B.s p) (B.t p) (B.angle p)⟫_ℝ /
        ⟪w,rotatedNu (B.s p) (B.t p) (B.angle p)⟫_ℝ) / (2 * Real.pi) := by
  have hw : w ≠ 0 := by intro hz; simpa [hz] using ha
  let r := ‖w‖
  let v : E4 := r⁻¹ • w
  have hr : 0 < r := norm_pos_iff.mpr hw
  have hvN : v ∈ B.N p := (B.N p).smul_mem _ hwN
  have hvNorm : ‖v‖ = 1 := by
    change ‖(r⁻¹ : ℝ) • w‖ = 1
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hr)]
    exact inv_mul_cancel₀ (ne_of_gt hr)
  have hrestore : r • v = w := smul_inv_smul₀ (norm_ne_zero_iff.mpr hw) w
  let rv : (Ioo (0 : ℝ) B.eps) × UnitNormal B.N :=
    (⟨r,⟨hr,hbound.trans B.sigma_lt_eps⟩⟩,⟨(p,v),⟨hvN,hvNorm⟩⟩)
  let z : ULift.{u} {x : E4 // x ∉ B.K} := ULift.up ⟨B.i p + w,B.V_off hxV⟩
  have heq : B.Ejoint rv = z := by
    apply ULift.ext
    apply Subtype.ext
    change (B.Ejoint rv).down.val = B.i p + w
    rw [B.Ejoint_value]
    exact congrArg (fun v => B.i p + v) hrestore
  have hprotected : B.PsiReg z = phaseCircle (-B.angle p) * B.psi rv.2 := by
    rw [← heq]
    exact B.«protected» rv hbound
  have hp := protected_complex_components (B.s p) (B.t p) w (B.angle p) r
    (B.psi rv.2) (B.psi_coords rv.2)
  have hphase := B.phase_value (B.i p + w) hxV
  obtain ⟨hcos,hsin⟩ := phaseCircle_components (B.fReg (B.i p + w))
  have hre : Real.cos (2 * Real.pi * B.fReg (B.i p + w)) =
      ⟪w,rotatedNu (B.s p) (B.t p) (B.angle p)⟫_ℝ / r := by
    calc
      _ = ((phaseCircle (B.fReg (B.i p + w)) : Circle) : ℂ).re := hcos.symm
      _ = (((phaseCircle (-B.angle p) * B.psi rv.2 : Circle) : ℂ).re) := by
        rw [hphase,hprotected]
      _ = _ := hp.1
  have him : Real.sin (2 * Real.pi * B.fReg (B.i p + w)) =
      ⟪w,rotatedMate (B.s p) (B.t p) (B.angle p)⟫_ℝ / r := by
    calc
      _ = ((phaseCircle (B.fReg (B.i p + w)) : Circle) : ℂ).im := hsin.symm
      _ = (((phaseCircle (-B.angle p) * B.psi rv.2 : Circle) : ℂ).im) := by
        rw [hphase,hprotected]
      _ = _ := hp.2
  exact quarter_phase_atan _ _ _ r hr ha (B.quarter _ hxV) hre him

private def tubeBase (B : RetainedPhaseFields Sigma) (U : TopologicalSpace.Opens E4)
    (H : ↥(TubeDisk B.N B.eps) ≃ₜ U) (x : U) : Sigma := (H.symm x).val.val.1

private def tubeVector (B : RetainedPhaseFields Sigma) (U : TopologicalSpace.Opens E4)
    (H : ↥(TubeDisk B.N B.eps) ≃ₜ U) (x : U) : E4 := (H.symm x).val.val.2

private def coordA (B : RetainedPhaseFields Sigma) (U : TopologicalSpace.Opens E4)
    (H : ↥(TubeDisk B.N B.eps) ≃ₜ U) (x : U) : ℝ :=
  ⟪tubeVector B U H x,rotatedNu (B.s (tubeBase B U H x))
    (B.t (tubeBase B U H x)) (B.angle (tubeBase B U H x))⟫_ℝ

private def coordB (B : RetainedPhaseFields Sigma) (U : TopologicalSpace.Opens E4)
    (H : ↥(TubeDisk B.N B.eps) ≃ₜ U) (x : U) : ℝ :=
  ⟪tubeVector B U H x,rotatedMate (B.s (tubeBase B U H x))
    (B.t (tubeBase B U H x)) (B.angle (tubeBase B U H x))⟫_ℝ

private def ambientScalar (U : TopologicalSpace.Opens E4) (f : U → ℝ) (x : E4) : ℝ := by
  classical
  exact if hx : x ∈ U then f ⟨x,hx⟩ else 0

private def ambientPhase (B : RetainedPhaseFields Sigma) (U : TopologicalSpace.Opens E4)
    (H : ↥(TubeDisk B.N B.eps) ≃ₜ U) (x : E4) : ℝ :=
  Real.arctan (ambientScalar U (coordB B U H) x / ambientScalar U (coordA B U H) x) /
    (2 * Real.pi)

private def protectedDomain (B : RetainedPhaseFields Sigma) (U : TopologicalSpace.Opens E4)
    (H : ↥(TubeDisk B.N B.eps) ≃ₜ U) : Set U :=
  {x | x.val ∈ B.V ∧ 0 < coordA B U H x ∧ ‖tubeVector B U H x‖ < B.sigma}

private theorem protected_open_atan (B : RetainedPhaseFields Sigma)
    (U : TopologicalSpace.Opens E4) (H : ↥(TubeDisk B.N B.eps) ≃ₜ U)
    (hH : ∀ z : ↥(TubeDisk B.N B.eps), (H z).val = B.i z.val.val.1 + z.val.val.2) :
    let G := (Subtype.val : U → E4) '' protectedDomain B U H
    IsOpen G ∧ EqOn B.fReg (ambientPhase B U H) G := by
  classical
  dsimp only
  have hc : Continuous (fun x : U => (H.symm x).val.val) :=
    continuous_subtype_val.comp (continuous_subtype_val.comp H.symm.continuous)
  have ha : Continuous (coordA B U H) := by
    have hb : Continuous (tubeBase B U H) := by
      change Continuous (fun x : U => (H.symm x).val.val.1)
      exact hc.fst
    have hv : Continuous (tubeVector B U H) := by
      change Continuous (fun x : U => (H.symm x).val.val.2)
      exact hc.snd
    have hn : Continuous (fun x : U =>
        rotatedNu (B.s (tubeBase B U H x))
          (B.t (tubeBase B U H x))
          (B.angle (tubeBase B U H x))) := by
      exact B.nu_continuous.comp hb
    have hip : Continuous (fun z : E4 × E4 => ⟪z.1,z.2⟫_ℝ) :=
      (contDiff_inner (𝕜 := ℝ) (n := ∞)).continuous
    change Continuous (fun x : U =>
      ⟪tubeVector B U H x,
        rotatedNu (B.s (tubeBase B U H x))
          (B.t (tubeBase B U H x))
          (B.angle (tubeBase B U H x))⟫_ℝ)
    exact hip.comp (hv.prodMk hn)
  have hD : IsOpen (protectedDomain B U H) :=
    (B.V_open.preimage continuous_subtype_val).inter
      ((isOpen_lt continuous_const ha).inter
        (isOpen_lt hc.snd.norm continuous_const))
  refine ⟨U.isOpen.isOpenMap_subtype_val _ hD,?_⟩
  rintro x ⟨y,hy,rfl⟩
  have hrec : B.i (tubeBase B U H y) + tubeVector B U H y = y.val :=
    (hH (H.symm y)).symm.trans (congrArg Subtype.val (H.apply_symm_apply y))
  have hwN : tubeVector B U H y ∈ B.N (tubeBase B U H y) := (H.symm y).val.property
  have hxV : B.i (tubeBase B U H y) + tubeVector B U H y ∈ B.V := by
    rw [hrec]
    exact hy.1
  have heq := protected_point_atan B (tubeBase B U H y) (tubeVector B U H y)
    hwN hy.2.2 hxV hy.2.1
  rw [hrec] at heq
  simpa only [ambientPhase,ambientScalar,dif_pos y.property,coordA,coordB] using heq

private theorem local_atan_germ (B : RetainedPhaseFields Sigma)
    (U : TopologicalSpace.Opens E4) (H : ↥(TubeDisk B.N B.eps) ≃ₜ U)
    (hH : ∀ z : ↥(TubeDisk B.N B.eps), (H z).val = B.i z.val.val.1 + z.val.val.2)
    (x : U) (hx : x ∈ protectedDomain B U H) :
    B.fReg =ᶠ[𝓝 x.val] ambientPhase B U H := by
  obtain ⟨hG,hEq⟩ := protected_open_atan B U H hH
  have hmem : x.val ∈ (Subtype.val : U → E4) '' protectedDomain B U H := ⟨x,hx,rfl⟩
  filter_upwards [hG.mem_nhds hmem] with y hy
  exact hEq hy

private theorem entire_fderiv_transfer (B : RetainedPhaseFields Sigma)
    (U : TopologicalSpace.Opens E4) (H : ↥(TubeDisk B.N B.eps) ≃ₜ U)
    (hH : ∀ z : ↥(TubeDisk B.N B.eps), (H z).val = B.i z.val.val.1 + z.val.val.2)
    (x : U) (hx : x ∈ protectedDomain B U H) :
    fderiv ℝ B.fReg x.val = fderiv ℝ (ambientPhase B U H) x.val :=
  (local_atan_germ B U H hH x hx).fderiv_eq

private theorem positive_ray_protectedDomain (B : RetainedPhaseFields Sigma)
    (U : TopologicalSpace.Opens E4) (H : ↥(TubeDisk B.N B.eps) ≃ₜ U)
    (hH : ∀ z : ↥(TubeDisk B.N B.eps), (H z).val = B.i z.val.val.1 + z.val.val.2)
    (p : Sigma) (r : ℝ) (hr : 0 < r) (hrSigma : r < B.sigma)
    (x : U) (hx : x.val = B.i p + r • rotatedNu (B.s p) (B.t p) (B.angle p)) :
    x ∈ protectedDomain B U H := by
  let nu := rotatedNu (B.s p) (B.t p) (B.angle p)
  have hu : ‖nu‖ = 1 := B.nu_unit p
  have hn : nu ∈ B.N p := B.nu_normal p
  have hnorm : ‖r • nu‖ = r := by
    rw [norm_smul,hu,mul_one,Real.norm_eq_abs,abs_of_pos hr]
  let z : ↥(TubeDisk B.N B.eps) :=
    ⟨⟨(p,r • nu),(B.N p).smul_mem r hn⟩,
      by
        change ‖r • nu‖ < B.eps
        rw [hnorm]
        exact hrSigma.trans B.sigma_lt_eps⟩
  have hHx : H z = x := Subtype.ext ((hH z).trans hx.symm)
  have hcoords : H.symm x = z := by rw [← hHx,H.symm_apply_apply]
  have hb : tubeBase B U H x = p := by
    change (H.symm x).val.val.1 = p
    exact congrArg (fun q : ↥(TubeDisk B.N B.eps) => q.val.val.1) hcoords
  have hv : tubeVector B U H x = r • nu := by
    change (H.symm x).val.val.2 = r • nu
    exact congrArg (fun q : ↥(TubeDisk B.N B.eps) => q.val.val.2) hcoords
  let rv : (Ioo (0 : ℝ) B.eps) × UnitNormal B.N :=
    (⟨r,⟨hr,hrSigma.trans B.sigma_lt_eps⟩⟩,⟨(p,nu),⟨hn,hu⟩⟩)
  have hray : B.PsiReg (B.Ejoint rv) = 1 := (B.ray_iff rv hrSigma).mpr rfl
  have hxV : x.val ∈ B.V := by
    have hh := B.V_contains_level (B.Ejoint rv).down hray
    have he : (B.Ejoint rv).down.val = x.val := by
      rw [B.Ejoint_value]
      exact hx.symm
    rwa [he] at hh
  have ha : coordA B U H x = r := by
    change ⟪tubeVector B U H x,
      rotatedNu (B.s (tubeBase B U H x)) (B.t (tubeBase B U H x))
        (B.angle (tubeBase B U H x))⟫_ℝ = r
    rw [hb,hv,real_inner_smul_left,real_inner_self_eq_norm_sq,hu]
    simp
  refine ⟨hxV,?_,?_⟩
  · rw [ha]; exact hr
  · rw [hv,hnorm]; exact hrSigma

private theorem positive_ray_germ_and_entire_fderiv (B : RetainedPhaseFields Sigma)
    (U : TopologicalSpace.Opens E4) (H : ↥(TubeDisk B.N B.eps) ≃ₜ U)
    (hH : ∀ z : ↥(TubeDisk B.N B.eps), (H z).val = B.i z.val.val.1 + z.val.val.2)
    (p : Sigma) (r : ℝ) (hr : 0 < r) (hrSigma : r < B.sigma)
    (x : U) (hx : x.val = B.i p + r • rotatedNu (B.s p) (B.t p) (B.angle p)) :
    (B.fReg =ᶠ[𝓝 x.val] ambientPhase B U H) ∧
      fderiv ℝ B.fReg x.val = fderiv ℝ (ambientPhase B U H) x.val := by
  have hmem := positive_ray_protectedDomain B U H hH p r hr hrSigma x hx
  exact ⟨local_atan_germ B U H hH x hmem,entire_fderiv_transfer B U H hH x hmem⟩

end M507ActualRegularPhaseLocalAtan
/- END selected private source body -/

/- BEGIN exact selected private source body m521_actual_boundary_signed_conormal -/
namespace M521ActualBoundarySignedConormal
open KnotHolonomy.Unknotting.SphereChart (E4)

variable {Sigma : Type u} [TopologicalSpace Sigma]
variable {Eb : Type v} [NormedAddCommGroup Eb] [NormedSpace ℝ Eb]
variable {Hb : Type w} [TopologicalSpace Hb] [ChartedSpace Hb Sigma]

private def frameMate (s t nu : Sigma → E4) (p : Sigma) : E4 :=
  ⟪nu p,s p⟫_ℝ • t p - ⟪nu p,t p⟫_ℝ • s p

private theorem frameMate_contMDiff
    (I : ModelWithCorners ℝ Eb Hb) (s t nu : Sigma → E4)
    (hs : ContMDiff I 𝓘(ℝ,E4) ∞ s)
    (ht : ContMDiff I 𝓘(ℝ,E4) ∞ t)
    (hnu : ContMDiff I 𝓘(ℝ,E4) ∞ nu) :
    ContMDiff I 𝓘(ℝ,E4) ∞ (frameMate s t nu) := by
  have hcs : ContMDiff I 𝓘(ℝ) ∞ (fun p => ⟪nu p,s p⟫_ℝ) := by
    simpa only [Function.comp_def] using
      (contDiff_inner (𝕜 := ℝ)).comp_contMDiff (hnu.prodMk_space hs)
  have hct : ContMDiff I 𝓘(ℝ) ∞ (fun p => ⟪nu p,t p⟫_ℝ) := by
    simpa only [Function.comp_def] using
      (contDiff_inner (𝕜 := ℝ)).comp_contMDiff (hnu.prodMk_space ht)
  have hsmul : ContDiff ℝ ∞ (fun z : ℝ × E4 => z.1 • z.2) := contDiff_smul
  have hleft : ContMDiff I 𝓘(ℝ,E4) ∞ (fun p => ⟪nu p,s p⟫_ℝ • t p) := by
    simpa only [Function.comp_def] using hsmul.comp_contMDiff (hcs.prodMk_space ht)
  have hright : ContMDiff I 𝓘(ℝ,E4) ∞ (fun p => ⟪nu p,t p⟫_ℝ • s p) := by
    simpa only [Function.comp_def] using hsmul.comp_contMDiff (hct.prodMk_space hs)
  have hsub : ContDiff ℝ ∞ (fun z : E4 × E4 => z.1 - z.2) :=
    contDiff_fst.sub contDiff_snd
  have hfinal : ContMDiff I 𝓘(ℝ,E4) ∞
      (fun p : Sigma => ⟪nu p,s p⟫_ℝ • t p - ⟪nu p,t p⟫_ℝ • s p) :=
    hsub.comp_contMDiff (hleft.prodMk_space hright)
  change ContMDiff I 𝓘(ℝ,E4) ∞
    (fun p : Sigma => ⟪nu p,s p⟫_ℝ • t p - ⟪nu p,t p⟫_ℝ • s p)
  exact hfinal

private theorem frameMate_eq_quarterTurn
    (N : Sigma → Submodule ℝ E4)
    (o : (p : Sigma) → Orientation ℝ (N p) (Fin 2))
    (tau : Sigma → (E4 →L[ℝ] E4)) (s t nu : Sigma → E4)
    (hPointBasis : ∀ p, ∃ B : OrthonormalBasis (Fin 2) ℝ (N p),
      (B 0 : E4) = s p ∧ (B 1 : E4) = t p ∧ B.toBasis.orientation = o p)
    (hFormula : ∀ p, ∀ B : OrthonormalBasis (Fin 2) ℝ (N p),
      B.toBasis.orientation = o p → tau p =
        InnerProductSpace.rankOne ℝ (B 1 : E4) (B 0 : E4) -
          InnerProductSpace.rankOne ℝ (B 0 : E4) (B 1 : E4)) :
    ∀ p, frameMate s t nu p = tau p (nu p) := by
  intro p
  obtain ⟨B,h0,h1,ho⟩ := hPointBasis p
  have hTau := hFormula p B ho
  rw [hTau]
  simp only [ContinuousLinearMap.sub_apply,InnerProductSpace.rankOne_apply,h0,h1]
  rw [real_inner_comm (nu p) (s p),real_inner_comm (nu p) (t p)]
  rfl

private abbrev NormalTotal (N : Sigma → Submodule ℝ E4) :=
  {z : Sigma × E4 // z.2 ∈ N z.1}

private def TubeDisk (N : Sigma → Submodule ℝ E4) (eps : ℝ) :
    Set (NormalTotal N) := {z | ‖z.val.2‖ < eps}

private def normalSigned (N : Sigma → Submodule ℝ E4) (nu : Sigma → E4)
    (z : NormalTotal N) : ℝ := ⟪z.val.2,nu z.val.1⟫_ℝ

private theorem normalSigned_on_all_real_rays
    (N : Sigma → Submodule ℝ E4) (nu : Sigma → E4)
    (hnuN : ∀ p, nu p ∈ N p) (hnuNorm : ∀ p, ‖nu p‖ = 1)
    (p : Sigma) (r : ℝ) :
    normalSigned N nu ⟨(p,r • nu p),(N p).smul_mem r (hnuN p)⟩ = r := by
  change ⟪r • nu p,nu p⟫_ℝ = r
  rw [real_inner_smul_left, real_inner_self_eq_norm_sq, hnuNorm]
  simp

private def tubeBase (N : Sigma → Submodule ℝ E4) (eps : ℝ)
    (U : TopologicalSpace.Opens E4) (H : ↥(TubeDisk N eps) ≃ₜ U) : U → Sigma :=
  fun x => (H.symm x).val.val.1

private def tubeVector (N : Sigma → Submodule ℝ E4) (eps : ℝ)
    (U : TopologicalSpace.Opens E4) (H : ↥(TubeDisk N eps) ≃ₜ U) : U → E4 :=
  fun x => (H.symm x).val.val.2

private def tubeSigned (N : Sigma → Submodule ℝ E4) (nu : Sigma → E4) (eps : ℝ)
    (U : TopologicalSpace.Opens E4) (H : ↥(TubeDisk N eps) ≃ₜ U) : U → ℝ :=
  fun x => normalSigned N nu (H.symm x).val

private theorem tubeSigned_contMDiff
    (I : ModelWithCorners ℝ Eb Hb)
    (N : Sigma → Submodule ℝ E4) (nu : Sigma → E4) (eps : ℝ)
    (U : TopologicalSpace.Opens E4) (H : ↥(TubeDisk N eps) ≃ₜ U)
    (hPi : ContMDiff 𝓘(ℝ,E4) I ∞ (tubeBase N eps U H))
    (hVector : ContMDiff 𝓘(ℝ,E4) 𝓘(ℝ,E4) ∞ (tubeVector N eps U H))
    (hNu : ContMDiff I 𝓘(ℝ,E4) ∞ nu) :
    ContMDiff 𝓘(ℝ,E4) 𝓘(ℝ) ∞ (tubeSigned N nu eps U H) := by
  have hp : ContMDiff 𝓘(ℝ,E4) 𝓘(ℝ,E4 × E4) ∞
      (fun x : U => (tubeVector N eps U H x,nu (tubeBase N eps U H x))) :=
    hVector.prodMk_space (hNu.comp hPi)
  have hinner : ContDiff ℝ ∞ (fun z : E4 × E4 => ⟪z.1,z.2⟫_ℝ) :=
    contDiff_inner (𝕜 := ℝ)
  have hsigned : ContMDiff 𝓘(ℝ,E4) 𝓘(ℝ) ∞
      (fun x : U => ⟪tubeVector N eps U H x,nu (tubeBase N eps U H x)⟫_ℝ) :=
    hinner.comp_contMDiff hp
  change ContMDiff 𝓘(ℝ,E4) 𝓘(ℝ) ∞
    (fun x : U => ⟪tubeVector N eps U H x,nu (tubeBase N eps U H x)⟫_ℝ)
  exact hsigned

private def ambientScalar (U : TopologicalSpace.Opens E4)
    (f : U → ℝ) (x : E4) : ℝ := by
  classical
  exact if hx : x ∈ U then f ⟨x,hx⟩ else 0

private theorem ambientScalar_agrees
    (U : TopologicalSpace.Opens E4) (f : U → ℝ) (x : U) :
    ambientScalar U f x.val = f x := by
  classical
  simp only [ambientScalar,dif_pos x.property]

private theorem ambientScalar_contDiffOn_image
    (U : TopologicalSpace.Opens E4) (f : U → ℝ) (D : Set U)
    (hf : ContMDiffOn 𝓘(ℝ,E4) 𝓘(ℝ,ℝ) ∞ f D) :
    ContDiffOn ℝ ∞ (ambientScalar U f) ((Subtype.val : U → E4) '' D) := by
  classical
  rintro x ⟨y,hy,rfl⟩
  let G : Set E4 := (Subtype.val : U → E4) '' D
  have hyG : y.val ∈ G := ⟨y,hy,rfl⟩
  let lift : E4 → U := fun z => if hz : z ∈ U then ⟨z,hz⟩ else y
  have hleft (z : U) : lift z.val = z := by
    apply Subtype.ext
    simp only [lift,dif_pos z.property]
  have hval : ∀ z ∈ G, (lift z).val = z := by
    rintro z ⟨w,hw,rfl⟩
    rw [hleft w]
  have hmaps : MapsTo lift G D := by
    rintro z ⟨w,hw,rfl⟩
    simpa only [hleft w] using hw
  have hid : ContMDiffWithinAt 𝓘(ℝ,E4) 𝓘(ℝ,E4) ∞ (id : E4 → E4) G y.val :=
    contMDiffWithinAt_id
  have hvalSmooth : ContMDiffWithinAt 𝓘(ℝ,E4) 𝓘(ℝ,E4) ∞
      (Subtype.val ∘ lift) G y.val :=
    hid.congr_of_mem (fun z hz => hval z hz) hyG
  have hlift : ContMDiffWithinAt 𝓘(ℝ,E4) 𝓘(ℝ,E4) ∞ lift G y.val :=
    (ContMDiffWithinAt.subtypeVal_comp_iff
      (I := 𝓘(ℝ,E4)) (I' := 𝓘(ℝ,E4)) U lift G y.val).mp hvalSmooth
  have hfy : ContMDiffWithinAt 𝓘(ℝ,E4) 𝓘(ℝ,ℝ) ∞ f D (lift y.val) := by
    rw [hleft y]
    exact hf y hy
  have hcomp : ContMDiffWithinAt 𝓘(ℝ,E4) 𝓘(ℝ,ℝ) ∞ (f ∘ lift) G y.val :=
    hfy.comp y.val hlift hmaps
  have heq : ∀ z ∈ G, ambientScalar U f z = (f ∘ lift) z := by
    rintro z ⟨w,hw,rfl⟩
    change ambientScalar U f w.val = f (lift w.val)
    rw [hleft w]
    exact ambientScalar_agrees U f w
  have hambient : ContMDiffWithinAt 𝓘(ℝ,E4) 𝓘(ℝ,ℝ) ∞
      (ambientScalar U f) G y.val :=
    hcomp.congr_of_mem heq hyG
  exact hambient.contDiffWithinAt

private theorem ambientScalar_contDiffOn_U
    (U : TopologicalSpace.Opens E4) (f : U → ℝ)
    (hf : ContMDiff 𝓘(ℝ,E4) 𝓘(ℝ) ∞ f) :
    ContDiffOn ℝ ∞ (ambientScalar U f) (U : Set E4) := by
  have h := ambientScalar_contDiffOn_image U f (Set.univ : Set U) hf.contMDiffOn
  have himage : (Subtype.val : U → E4) '' (Set.univ : Set U) = (U : Set E4) := by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      exact y.property
    · intro hx
      exact ⟨⟨x,hx⟩,Set.mem_univ _,rfl⟩
  rwa [himage] at h

private theorem tubeSigned_on_physical_signed_line
    (N : Sigma → Submodule ℝ E4) (i eta : Sigma → E4) (eps : ℝ)
    (U : TopologicalSpace.Opens E4) (H : ↥(TubeDisk N eps) ≃ₜ U)
    (hH : ∀ z : ↥(TubeDisk N eps), (H z).val = i z.val.val.1 + z.val.val.2)
    (hEtaN : ∀ p, eta p ∈ N p) (hEtaNorm : ∀ p, ‖eta p‖ = 1)
    (p : Sigma) (t : ℝ) (ht : |t| < eps) :
    i p + t • eta p ∈ U ∧
      ambientScalar U (tubeSigned N eta eps U H) (i p + t • eta p) = t := by
  have hnorm : ‖t • eta p‖ = |t| := by
    rw [norm_smul,hEtaNorm,mul_one,Real.norm_eq_abs]
  let z : ↥(TubeDisk N eps) :=
    ⟨⟨(p,t • eta p),(N p).smul_mem t (hEtaN p)⟩,by
      change ‖t • eta p‖ < eps
      rw [hnorm]
      exact ht⟩
  have hval : (H z).val = i p + t • eta p := hH z
  have hmem : i p + t • eta p ∈ U := by
    rw [← hval]
    exact (H z).property
  have hsigned : tubeSigned N eta eps U H (H z) = t := by
    change normalSigned N eta (H.symm (H z)).val = t
    rw [H.symm_apply_apply]
    exact normalSigned_on_all_real_rays N eta hEtaN hEtaNorm p t
  have hambient : ambientScalar U (tubeSigned N eta eps U H) (H z).val = t := by
    rw [ambientScalar_agrees]
    exact hsigned
  exact ⟨hmem,by simpa only [hval] using hambient⟩

/-- Honest private foundation: the differentiability premise is discharged below
from the actual signed tube coordinates, not assumed by the actual zero-section result. -/
private theorem fderiv_apply_eq_one_of_signed_line
    (b : E4 → ℝ) (x0 direction : E4) (eps : ℝ) (heps : 0 < eps)
    (hb : DifferentiableAt ℝ b x0)
    (hline : ∀ t : ℝ, |t| < eps → b (x0 + t • direction) = t) :
    (fderiv ℝ b x0) direction = 1 := by
  have hgamma : HasDerivAt (fun t : ℝ => x0 + t • direction) direction 0 := by
    simpa only [one_smul] using
      (hasDerivAt_const_add_iff x0).2 ((hasDerivAt_id' (0 : ℝ)).smul_const direction)
  have hcomp : HasDerivAt (fun t : ℝ => b (x0 + t • direction))
      ((fderiv ℝ b x0) direction) 0 := by
    simpa only [Function.comp_def] using
      hb.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hgamma (by simp)
  have heq : (fun t : ℝ => b (x0 + t • direction)) =ᶠ[𝓝 (0 : ℝ)] id := by
    filter_upwards [Ioo_mem_nhds (neg_lt_zero.mpr heps) heps] with t ht
    exact hline t (abs_lt.mpr ht)
  have hid : HasDerivAt (fun t : ℝ => b (x0 + t • direction)) 1 0 :=
    heq.hasDerivAt_iff.mpr (hasDerivAt_id (0 : ℝ))
  exact hcomp.unique hid

private theorem actual_signed_b_conormal_at_every_zero
    (I : ModelWithCorners ℝ Eb Hb)
    (N : Sigma → Submodule ℝ E4) (i s t nu : Sigma → E4)
    (o : (p : Sigma) → Orientation ℝ (N p) (Fin 2))
    (J : Sigma → (E4 →L[ℝ] E4))
    (eps : ℝ) (heps : 0 < eps)
    (U : TopologicalSpace.Opens E4) (H : ↥(TubeDisk N eps) ≃ₜ U)
    (hH : ∀ z : ↥(TubeDisk N eps), (H z).val = i z.val.val.1 + z.val.val.2)
    (hPi : ContMDiff 𝓘(ℝ,E4) I ∞ (tubeBase N eps U H))
    (hVector : ContMDiff 𝓘(ℝ,E4) 𝓘(ℝ,E4) ∞ (tubeVector N eps U H))
    (hs : ContMDiff I 𝓘(ℝ,E4) ∞ s) (ht : ContMDiff I 𝓘(ℝ,E4) ∞ t)
    (hnu : ContMDiff I 𝓘(ℝ,E4) ∞ nu)
    (hPointBasis : ∀ p, ∃ B : OrthonormalBasis (Fin 2) ℝ (N p),
      (B 0 : E4) = s p ∧ (B 1 : E4) = t p ∧ B.toBasis.orientation = o p)
    (hFormula : ∀ p, ∀ B : OrthonormalBasis (Fin 2) ℝ (N p),
      B.toBasis.orientation = o p → J p =
        InnerProductSpace.rankOne ℝ (B 1 : E4) (B 0 : E4) -
          InnerProductSpace.rankOne ℝ (B 0 : E4) (B 1 : E4))
    (hRotatedBasis : ∀ p, ∃ Bnu : OrthonormalBasis (Fin 2) ℝ (N p),
      (Bnu 0 : E4) = nu p ∧ (Bnu 1 : E4) = J p (nu p) ∧
      Bnu.toBasis.orientation = o p) :
    let eta := frameMate s t nu
    let b := tubeSigned N eta eps U H
    let bAmbient := ambientScalar U b
    ContMDiff 𝓘(ℝ,E4) 𝓘(ℝ) ∞ b ∧ ContDiffOn ℝ ∞ bAmbient (U : Set E4) ∧
      ∀ p, i p ∈ U ∧ bAmbient (i p) = 0 ∧
        (fderiv ℝ bAmbient (i p)) (J p (nu p)) = 1 ∧ fderiv ℝ bAmbient (i p) ≠ 0 := by
  dsimp only
  let eta := frameMate s t nu
  have hEtaJ : ∀ p, eta p = J p (nu p) :=
    frameMate_eq_quarterTurn N o J s t nu hPointBasis hFormula
  have hEtaN : ∀ p, eta p ∈ N p := by
    intro p
    obtain ⟨Bnu,h0,h1,ho⟩ := hRotatedBasis p
    rw [hEtaJ p,← h1]
    exact (Bnu 1).property
  have hEtaNorm : ∀ p, ‖eta p‖ = 1 := by
    intro p
    obtain ⟨Bnu,h0,h1,ho⟩ := hRotatedBasis p
    rw [hEtaJ p,← h1]
    change ‖Bnu 1‖ = 1
    exact Bnu.norm_eq_one 1
  have hEtaSmooth : ContMDiff I 𝓘(ℝ,E4) ∞ eta :=
    frameMate_contMDiff I s t nu hs ht hnu
  have hb := tubeSigned_contMDiff I N eta eps U H hPi hVector hEtaSmooth
  have hab := ambientScalar_contDiffOn_U U (tubeSigned N eta eps U H) hb
  refine ⟨hb,hab,?_⟩
  intro p
  have hline := tubeSigned_on_physical_signed_line N i eta eps U H hH hEtaN hEtaNorm p
  have hzero := hline 0 (by simpa using heps)
  have hmem : i p ∈ U := by simpa only [zero_smul,add_zero] using hzero.1
  have hvalue : ambientScalar U (tubeSigned N eta eps U H) (i p) = 0 := by
    simpa only [zero_smul,add_zero] using hzero.2
  have hdifferentiable : DifferentiableAt ℝ
      (ambientScalar U (tubeSigned N eta eps U H)) (i p) :=
    ((hab (i p) hmem).contDiffAt (U.isOpen.mem_nhds hmem)).differentiableAt (by norm_num)
  have hD := fderiv_apply_eq_one_of_signed_line
    (ambientScalar U (tubeSigned N eta eps U H)) (i p) (eta p) eps heps
    hdifferentiable (fun r hr => (hline r hr).2)
  have hDJ : (fderiv ℝ (ambientScalar U (tubeSigned N eta eps U H)) (i p))
      (J p (nu p)) = 1 := by rwa [hEtaJ p] at hD
  have hnonzero : fderiv ℝ (ambientScalar U (tubeSigned N eta eps U H)) (i p) ≠ 0 := by
    intro hz
    have hh := hDJ
    rw [hz] at hh
    norm_num at hh
  exact ⟨hmem,hvalue,hDJ,hnonzero⟩

end M521ActualBoundarySignedConormal
/- END selected private source body -/

/- BEGIN exact selected private source body m476_positive_phase_transverse_derivative -/
namespace KnotHolonomy.ProofExecution20261021.M476PositivePhaseTransverseDerivative

private def positivePhase (a b : SphereChart.E4 → ℝ) (y : SphereChart.E4) : ℝ :=
  Real.arctan (b y / a y) / (2 * Real.pi)

/-- At b=0 the derivative of the denominator drops out, and arctan has derivative
one. The remaining outer factor is the original POSITIVE inverse of 2*pi. -/
private theorem positivePhase_hasFDerivAt
    (a b : SphereChart.E4 → ℝ) (x : SphereChart.E4)
    (ha : DifferentiableAt ℝ a x) (hb : DifferentiableAt ℝ b x)
    (hax : 0 < a x) (hbx : b x = 0) :
    HasFDerivAt (positivePhase a b)
      ((1 / (2 * Real.pi * a x)) • fderiv ℝ b x) x := by
  have hinv := (hasDerivAt_inv (ne_of_gt hax)).comp_hasFDerivAt x ha.hasFDerivAt
  have hquot : HasFDerivAt (fun y => b y / a y)
      ((a x)⁻¹ • fderiv ℝ b x) x := by
    have hmul := hb.hasFDerivAt.mul hinv
    simp only [hbx,zero_smul,zero_add] at hmul
    change HasFDerivAt (fun y => b y * (a y)⁻¹)
      ((a x)⁻¹ • fderiv ℝ b x) x
    exact hmul
  have hatan : HasFDerivAt (fun y => Real.arctan (b y / a y))
      ((a x)⁻¹ • fderiv ℝ b x) x := by
    simpa [hbx] using hquot.arctan
  have hCoefficient : (2 * Real.pi)⁻¹ * (a x)⁻¹ = 1 / (2 * Real.pi * a x) := by
    simp only [one_div,mul_inv_rev]
    ring
  have hfinal := hatan.mul_const ((2 * Real.pi)⁻¹)
  rw [smul_smul,hCoefficient] at hfinal
  change HasFDerivAt (fun y => Real.arctan (b y / a y) * (2 * Real.pi)⁻¹)
    ((1 / (2 * Real.pi * a x)) • fderiv ℝ b x) x
  exact hfinal

private theorem positivePhase_fderiv
    (a b : SphereChart.E4 → ℝ) (x : SphereChart.E4)
    (ha : DifferentiableAt ℝ a x) (hb : DifferentiableAt ℝ b x)
    (hax : 0 < a x) (hbx : b x = 0) :
    fderiv ℝ (positivePhase a b) x =
      (1 / (2 * Real.pi * a x)) • fderiv ℝ b x :=
  (positivePhase_hasFDerivAt a b x ha hb hax hbx).fderiv

private theorem positivePhase_radial_fderiv
    (a b : SphereChart.E4 → ℝ) (x : SphereChart.E4) (r : ℝ)
    (ha : DifferentiableAt ℝ a x) (hb : DifferentiableAt ℝ b x)
    (hr : 0 < r) (haValue : a x = r) (hbx : b x = 0) :
    fderiv ℝ (positivePhase a b) x = (1 / (2 * Real.pi * r)) • fderiv ℝ b x := by
  have hax : 0 < a x := haValue.symm ▸ hr
  simpa only [haValue] using positivePhase_fderiv a b x ha hb hax hbx

end KnotHolonomy.ProofExecution20261021.M476PositivePhaseTransverseDerivative
/- END selected private source body -/

namespace M531ActualPageCoorientationCover
open KnotHolonomy.Unknotting.SphereChart (E4)
open M507ActualRegularPhaseLocalAtan

variable {Sigma : Type u} [TopologicalSpace Sigma]
variable {Eb : Type v} [NormedAddCommGroup Eb] [NormedSpace ℝ Eb]
variable {Hb : Type w} [TopologicalSpace Hb] [ChartedSpace Hb Sigma]

private def actualNu (B : RetainedPhaseFields Sigma) (p : Sigma) : E4 :=
  rotatedNu (B.s p) (B.t p) (B.angle p)

/-- Only retained M442 tube/regular-level and M501/M510 frame facts. All fields
refer to the SAME B,H,nu,J. None is the new page-cover/coorientation conclusion. -/
private structure RetainedGeometry (I : ModelWithCorners ℝ Eb Hb)
    (B : RetainedPhaseFields Sigma) where
  U : TopologicalSpace.Opens E4
  H : ↥(TubeDisk B.N B.eps) ≃ₜ U
  H_value : ∀ z, (H z).val = B.i z.val.val.1 + z.val.val.2
  sigma_pos : 0 < B.sigma
  K_compact : IsCompact B.K
  range_i : Set.range B.i = B.K
  fReg_smooth : ContDiffOn ℝ ∞ B.fReg B.V
  fReg_zero : ∀ x (hx : x ∈ B.V), B.fReg x = 0 ↔
    B.PsiReg (ULift.up (⟨x,B.V_off hx⟩ : {x : E4 // x ∉ B.K})) = 1
  fReg_regular : ∀ x, x ∈ B.V → B.fReg x = 0 → fderiv ℝ B.fReg x ≠ 0
  base_smooth : ContMDiff 𝓘(ℝ,E4) I ∞ (tubeBase B U H)
  vector_smooth : ContMDiff 𝓘(ℝ,E4) 𝓘(ℝ,E4) ∞ (tubeVector B U H)
  s_smooth : ContMDiff I 𝓘(ℝ,E4) ∞ B.s
  t_smooth : ContMDiff I 𝓘(ℝ,E4) ∞ B.t
  nu_smooth : ContMDiff I 𝓘(ℝ,E4) ∞ (actualNu B)
  o : (p : Sigma) → Orientation ℝ (B.N p) (Fin 2)
  J : Sigma → (E4 →L[ℝ] E4)
  pointBasis : ∀ p, ∃ F : OrthonormalBasis (Fin 2) ℝ (B.N p),
    (F 0 : E4) = B.s p ∧ (F 1 : E4) = B.t p ∧ F.toBasis.orientation = o p
  J_formula : ∀ p, ∀ F : OrthonormalBasis (Fin 2) ℝ (B.N p),
    F.toBasis.orientation = o p → J p =
      InnerProductSpace.rankOne ℝ (F 1 : E4) (F 0 : E4) -
        InnerProductSpace.rankOne ℝ (F 0 : E4) (F 1 : E4)
  rotatedBasis : ∀ p, ∃ F : OrthonormalBasis (Fin 2) ℝ (B.N p),
    (F 0 : E4) = actualNu B p ∧ (F 1 : E4) = J p (actualNu B p) ∧
      F.toBasis.orientation = o p

variable {I : ModelWithCorners ℝ Eb Hb}

private def actualPage (B : RetainedPhaseFields Sigma) : Set E4 :=
  B.K ∪ {x | ∃ hx : x ∉ B.K, B.PsiReg (ULift.up ⟨x,hx⟩) = 1}

private abbrev ActualW (B : RetainedPhaseFields Sigma) := ULift.{u} ↥(actualPage B)

private def physical (B : RetainedPhaseFields Sigma) (x : ActualW B) : E4 := x.down.val

private theorem physical_continuous (B : RetainedPhaseFields Sigma) :
    Continuous (physical B) := continuous_subtype_val.comp continuous_uliftDown

private def aAmbient (B : RetainedPhaseFields Sigma) (G : RetainedGeometry I B) : E4 → ℝ :=
  ambientScalar G.U (coordA B G.U G.H)

private def bAmbient (B : RetainedPhaseFields Sigma) (G : RetainedGeometry I B) : E4 → ℝ :=
  ambientScalar G.U (coordB B G.U G.H)

private def smallTube (B : RetainedPhaseFields Sigma) (G : RetainedGeometry I B) : Set E4 :=
  (Subtype.val : G.U → E4) '' {x | ‖tubeVector B G.U G.H x‖ < B.sigma}

private def nonzeroTube (B : RetainedPhaseFields Sigma) (G : RetainedGeometry I B) : Set E4 :=
  (G.U : Set E4) ∩ (fderiv ℝ (bAmbient B G)) ⁻¹' {L | L ≠ 0}

private def pageDomain (B : RetainedPhaseFields Sigma) (G : RetainedGeometry I B) :
    Bool → Set (ActualW B)
  | false => {x | physical B x ∉ B.K}
  | true => {x | physical B x ∈ smallTube B G ∩ nonzeroTube B G}

private def pageCovector (B : RetainedPhaseFields Sigma) (G : RetainedGeometry I B) :
    Bool → ActualW B → (E4 →L[ℝ] ℝ)
  | false => fun x => fderiv ℝ B.fReg (physical B x)
  | true => fun x => fderiv ℝ (bAmbient B G) (physical B x)

private theorem actual_mate_eq (B : RetainedPhaseFields Sigma)
    (G : RetainedGeometry I B) (p : Sigma) :
    M521ActualBoundarySignedConormal.frameMate B.s B.t (actualNu B) p =
      rotatedMate (B.s p) (B.t p) (B.angle p) := by
  obtain ⟨F,h0,h1,ho⟩ := G.pointBasis p
  have hF (j k : Fin 2) : ⟪(F j : E4),(F k : E4)⟫_ℝ = if j=k then 1 else 0 :=
    F.inner_eq_ite j k
  have hss : ⟪B.s p,B.s p⟫_ℝ = 1 := by simpa [h0,h1] using hF 0 0
  have htt : ⟪B.t p,B.t p⟫_ℝ = 1 := by simpa [h0,h1] using hF 1 1
  have hst : ⟪B.s p,B.t p⟫_ℝ = 0 := by simpa [h0,h1] using hF 0 1
  have hts : ⟪B.t p,B.s p⟫_ℝ = 0 := by simpa [h0,h1] using hF 1 0
  simp only [M521ActualBoundarySignedConormal.frameMate,actualNu,rotatedNu,
    rotatedMate,inner_add_left,real_inner_smul_left,hss,htt,hst,hts,
    mul_one,mul_zero,add_zero,zero_add]

private theorem signed_coordinate_identification (B : RetainedPhaseFields Sigma)
    (G : RetainedGeometry I B) :
    coordA B G.U G.H =
      M521ActualBoundarySignedConormal.tubeSigned B.N (actualNu B) B.eps G.U G.H ∧
    coordB B G.U G.H = M521ActualBoundarySignedConormal.tubeSigned B.N
      (M521ActualBoundarySignedConormal.frameMate B.s B.t (actualNu B))
        B.eps G.U G.H := by
  constructor
  · rfl
  · funext x
    change ⟪tubeVector B G.U G.H x,
      rotatedMate (B.s (tubeBase B G.U G.H x)) (B.t (tubeBase B G.U G.H x))
        (B.angle (tubeBase B G.U G.H x))⟫_ℝ = _
    rw [← actual_mate_eq B G (tubeBase B G.U G.H x)]
    rfl

/-- Signed coordinates are smooth on U; at every actual K point Db(Jnu)=1.
This is a consequence of the signed real line, not an atan formula at r=0. -/
private theorem actual_signed_coordinates (B : RetainedPhaseFields Sigma)
    (G : RetainedGeometry I B) :
    ContDiffOn ℝ ∞ (aAmbient B G) (G.U : Set E4) ∧
    ContDiffOn ℝ ∞ (bAmbient B G) (G.U : Set E4) ∧
    ∀ p, B.i p ∈ G.U ∧ bAmbient B G (B.i p) = 0 ∧
      (fderiv ℝ (bAmbient B G) (B.i p)) (G.J p (actualNu B p)) = 1 ∧
      fderiv ℝ (bAmbient B G) (B.i p) ≠ 0 := by
  have heps : 0 < B.eps := G.sigma_pos.trans B.sigma_lt_eps
  have ha := M521ActualBoundarySignedConormal.tubeSigned_contMDiff I B.N
    (actualNu B) B.eps G.U G.H G.base_smooth G.vector_smooth G.nu_smooth
  have ha' := M521ActualBoundarySignedConormal.ambientScalar_contDiffOn_U G.U
    (M521ActualBoundarySignedConormal.tubeSigned B.N (actualNu B) B.eps G.U G.H) ha
  have hb := M521ActualBoundarySignedConormal.actual_signed_b_conormal_at_every_zero
    I B.N B.i B.s B.t (actualNu B) G.o G.J B.eps heps G.U G.H G.H_value
      G.base_smooth G.vector_smooth G.s_smooth G.t_smooth G.nu_smooth
        G.pointBasis G.J_formula G.rotatedBasis
  rcases signed_coordinate_identification B G with ⟨hA,hB⟩
  have hScalar (f : G.U → ℝ) : ambientScalar G.U f =
      M521ActualBoundarySignedConormal.ambientScalar G.U f := by
    funext x
    rfl
  refine ⟨?_,?_,?_⟩
  · rw [aAmbient,hA,hScalar]
    exact ha'
  · rw [bAmbient,hB,hScalar]
    exact hb.2.1
  · rw [bAmbient,hB,hScalar]
    exact hb.2.2

private theorem smallTube_open (B : RetainedPhaseFields Sigma)
    (G : RetainedGeometry I B) : IsOpen (smallTube B G) := by
  have hc : Continuous (fun x : G.U => (G.H.symm x).val.val) :=
    continuous_subtype_val.comp (continuous_subtype_val.comp G.H.symm.continuous)
  have ho : IsOpen {x : G.U | ‖tubeVector B G.U G.H x‖ < B.sigma} :=
    isOpen_lt hc.snd.norm continuous_const
  exact G.U.isOpen.isOpenMap_subtype_val _ ho

private theorem K_mem_smallTube (B : RetainedPhaseFields Sigma)
    (G : RetainedGeometry I B) : B.K ⊆ smallTube B G := by
  intro x hx
  obtain ⟨p,rfl⟩ := G.range_i.symm ▸ hx
  let z : ↥(TubeDisk B.N B.eps) :=
    ⟨⟨(p,0),(B.N p).zero_mem⟩,by
      change ‖(0 : E4)‖ < B.eps
      simpa only [norm_zero] using G.sigma_pos.trans B.sigma_lt_eps⟩
  have hz : (G.H z).val = B.i p := by
    have h := G.H_value z
    change (G.H z).val = B.i p + 0 at h
    exact h.trans (add_zero _)
  refine ⟨G.H z,?_,hz⟩
  change ‖(G.H.symm (G.H z)).val.val.2‖ < B.sigma
  rw [G.H.symm_apply_apply]
  change ‖(0 : E4)‖ < B.sigma
  simpa only [norm_zero] using G.sigma_pos

private theorem nonzeroTube_open_and_contains_K (B : RetainedPhaseFields Sigma)
    (G : RetainedGeometry I B) :
    IsOpen (nonzeroTube B G) ∧ B.K ⊆ nonzeroTube B G := by
  obtain ⟨ha,hb,hzero⟩ := actual_signed_coordinates B G
  have hDb := hb.continuousOn_fderiv_of_isOpen G.U.isOpen (by simp)
  refine ⟨hDb.isOpen_inter_preimage G.U.isOpen (isOpen_ne : IsOpen {L : E4 →L[ℝ] ℝ | L ≠ 0}),?_⟩
  intro x hx
  obtain ⟨p,rfl⟩ := G.range_i.symm ▸ hx
  exact ⟨(hzero p).1,(hzero p).2.2.2⟩

private theorem offK_actual_level (B : RetainedPhaseFields Sigma)
    (G : RetainedGeometry I B) (x : ActualW B) (hx : physical B x ∉ B.K) :
    physical B x ∈ B.V ∧ B.fReg (physical B x) = 0 := by
  have hlevel : B.PsiReg (ULift.up ⟨physical B x,hx⟩) = 1 := by
    rcases x.down.property with hK | ⟨h,hlevel⟩
    · exact (hx hK).elim
    · exact hlevel
  have hV := B.V_contains_level ⟨physical B x,hx⟩ hlevel
  exact ⟨hV,(G.fReg_zero _ hV).mpr hlevel⟩

/-- ENTIRE fibre in the actual small tube is a positive ray off K. The base,
vector and radius come from THIS H inverse; no chosen component is substituted. -/
private theorem actual_near_page_positive_ray (B : RetainedPhaseFields Sigma)
    (G : RetainedGeometry I B) (x : ActualW B)
    (hx : physical B x ∉ B.K) (hsmall : physical B x ∈ smallTube B G) :
    ∃ (p : Sigma) (r : ℝ) (y : G.U),
      y.val = physical B x ∧ 0 < r ∧ r < B.sigma ∧
        y.val = B.i p + r • actualNu B p := by
  rcases hsmall with ⟨y,hy,hyx⟩
  let p := tubeBase B G.U G.H y
  let w := tubeVector B G.U G.H y
  have hwN : w ∈ B.N p := (G.H.symm y).val.property
  have hrec : B.i p + w = y.val :=
    (G.H_value (G.H.symm y)).symm.trans
      (congrArg Subtype.val (G.H.apply_symm_apply y))
  have hw : w ≠ 0 := by
    intro hw
    apply hx
    rw [← hyx,← hrec,hw,add_zero]
    rw [← G.range_i]
    exact ⟨p,rfl⟩
  have hr : 0 < ‖w‖ := norm_pos_iff.mpr hw
  let v : E4 := ‖w‖⁻¹ • w
  have hvN : v ∈ B.N p := (B.N p).smul_mem _ hwN
  have hvnorm : ‖v‖ = 1 := by
    change ‖‖w‖⁻¹ • w‖ = 1
    rw [norm_smul,Real.norm_eq_abs,abs_inv,abs_of_pos hr,inv_mul_cancel₀ (ne_of_gt hr)]
  have hrestore : ‖w‖ • v = w := by
    change ‖w‖ • (‖w‖⁻¹ • w) = w
    rw [smul_smul,mul_inv_cancel₀ (ne_of_gt hr),one_smul]
  let rv : (Ioo (0 : ℝ) B.eps) × UnitNormal B.N :=
    (⟨‖w‖,⟨hr,hy.trans B.sigma_lt_eps⟩⟩,⟨(p,v),⟨hvN,hvnorm⟩⟩)
  have hpoint : (B.Ejoint rv).down.val = physical B x := by
    rw [B.Ejoint_value]
    change B.i p + ‖w‖ • v = physical B x
    rw [hrestore,hrec,hyx]
  have hlevel : B.PsiReg (B.Ejoint rv) = 1 := by
    have h := (G.fReg_zero _ (offK_actual_level B G x hx).1).mp
      (offK_actual_level B G x hx).2
    have he : B.Ejoint rv = ULift.up ⟨physical B x,hx⟩ := by
      apply ULift.ext
      exact Subtype.ext hpoint
    simpa only [he] using h
  have hvnu : v = actualNu B p := (B.ray_iff rv hy).mp hlevel
  refine ⟨p,‖w‖,y,hyx,hr,hy,?_⟩
  rw [← hrec,← hvnu,hrestore]

private theorem actual_ray_signed_values (B : RetainedPhaseFields Sigma)
    (G : RetainedGeometry I B) (p : Sigma) (r : ℝ)
    (hr : 0 < r) (hrSigma : r < B.sigma) (y : G.U)
    (hy : y.val = B.i p + r • actualNu B p) :
    aAmbient B G y.val = r ∧ bAmbient B G y.val = 0 := by
  have hNuN : actualNu B p ∈ B.N p := by
    exact B.nu_normal p
  have hNuUnit : ‖actualNu B p‖ = 1 := by
    exact B.nu_unit p
  let z : ↥(TubeDisk B.N B.eps) :=
    ⟨⟨(p,r • actualNu B p),(B.N p).smul_mem r hNuN⟩,by
      change ‖r • actualNu B p‖ < B.eps
      rw [norm_smul,hNuUnit,Real.norm_eq_abs,abs_of_pos hr,mul_one]
      exact hrSigma.trans B.sigma_lt_eps⟩
  have hHy : G.H z = y := Subtype.ext ((G.H_value z).trans hy.symm)
  have hcoords : G.H.symm y = z := by rw [← hHy,G.H.symm_apply_apply]
  have hp : tubeBase B G.U G.H y = p := by
    change (G.H.symm y).val.val.1 = p
    rw [hcoords]
  have hw : tubeVector B G.U G.H y = r • actualNu B p := by
    change (G.H.symm y).val.val.2 = r • actualNu B p
    rw [hcoords]
  have horth : ⟪actualNu B p,
      M521ActualBoundarySignedConormal.frameMate B.s B.t (actualNu B) p⟫_ℝ = 0 := by
    simp only [M521ActualBoundarySignedConormal.frameMate,inner_sub_right,
      real_inner_smul_right]
    exact sub_eq_zero.mpr (mul_comm _ _)
  constructor
  · change ambientScalar G.U (coordA B G.U G.H) y.val = r
    simp only [ambientScalar,dif_pos y.property,coordA]
    change ⟪tubeVector B G.U G.H y,actualNu B (tubeBase B G.U G.H y)⟫_ℝ = r
    rw [hp,hw,real_inner_smul_left,real_inner_self_eq_norm_sq,hNuUnit]
    simp
  · change ambientScalar G.U (coordB B G.U G.H) y.val = 0
    simp only [ambientScalar,dif_pos y.property,coordB]
    rw [hp,hw,← actual_mate_eq B G p,real_inner_smul_left,horth,mul_zero]

/-- The actual whole ambient covectors agree by a positive scalar on the
actual overlap; r is strictly positive here and atan is never used at K. -/
private theorem actual_overlap_positive (B : RetainedPhaseFields Sigma)
    (G : RetainedGeometry I B) (x : ActualW B)
    (hx0 : x ∈ pageDomain B G false) (hx1 : x ∈ pageDomain B G true) :
    ∃ c : ℝ, 0 < c ∧ pageCovector B G false x = c • pageCovector B G true x := by
  obtain ⟨p,r,y,hyx,hr,hrSigma,hy⟩ :=
    actual_near_page_positive_ray B G x hx0 hx1.1
  obtain ⟨ha,hb,hzero⟩ := actual_signed_coordinates B G
  have had : DifferentiableAt ℝ (aAmbient B G) y.val :=
    ((ha y.val y.property).contDiffAt (G.U.isOpen.mem_nhds y.property)).differentiableAt (by simp)
  have hbd : DifferentiableAt ℝ (bAmbient B G) y.val :=
    ((hb y.val y.property).contDiffAt (G.U.isOpen.mem_nhds y.property)).differentiableAt (by simp)
  obtain ⟨haval,hbval⟩ := actual_ray_signed_values B G p r hr hrSigma y hy
  have hphase := M507ActualRegularPhaseLocalAtan.positive_ray_germ_and_entire_fderiv
    B G.U G.H G.H_value p r hr hrSigma y hy
  have hderiv :=
    KnotHolonomy.ProofExecution20261021.M476PositivePhaseTransverseDerivative.positivePhase_radial_fderiv
      (aAmbient B G) (bAmbient B G) y.val r had hbd hr haval hbval
  have hphaseEq : ambientPhase B G.U G.H =
      KnotHolonomy.ProofExecution20261021.M476PositivePhaseTransverseDerivative.positivePhase
        (aAmbient B G) (bAmbient B G) := rfl
  refine ⟨1 / (2 * Real.pi * r),
    div_pos (by norm_num) (mul_pos (mul_pos (by norm_num) Real.pi_pos) hr),?_⟩
  change fderiv ℝ B.fReg (physical B x) =
    (1 / (2 * Real.pi * r)) • fderiv ℝ (bAmbient B G) (physical B x)
  rw [← hyx,hphase.2,hphaseEq,hderiv]

/-- Complete private two-open consumer data, with cover/local continuity/NZ and
ALL ordered pair positive-overlap comparisons proved from ONE retained payload.
The literal original-P tuple -> RetainedGeometry constructor is not written here. -/
private theorem actual_page_two_open_coorientation (B : RetainedPhaseFields Sigma)
    (G : RetainedGeometry I B) :
    (∀ j, IsOpen (pageDomain B G j)) ∧
    (∀ x : ActualW B, ∃ j, x ∈ pageDomain B G j) ∧
    (∀ j, ContinuousOn (pageCovector B G j) (pageDomain B G j)) ∧
    (∀ j x, x ∈ pageDomain B G j → pageCovector B G j x ≠ 0) ∧
    (∀ j k x, x ∈ pageDomain B G j ∩ pageDomain B G k →
      ∃ c : ℝ, 0 < c ∧ pageCovector B G j x = c • pageCovector B G k x) := by
  have hphys := physical_continuous B
  obtain ⟨hNZopen,hKNZ⟩ := nonzeroTube_open_and_contains_K B G
  have hsmallopen := smallTube_open B G
  have hKsmall := K_mem_smallTube B G
  obtain ⟨ha,hb,hzero⟩ := actual_signed_coordinates B G
  have hDf := G.fReg_smooth.continuousOn_fderiv_of_isOpen B.V_open (by simp)
  have hDb := hb.continuousOn_fderiv_of_isOpen G.U.isOpen (by simp)
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro j
    cases j with
    | false => exact G.K_compact.isClosed.isOpen_compl.preimage hphys
    | true => exact (hsmallopen.inter hNZopen).preimage hphys
  · intro x
    by_cases hx : physical B x ∈ B.K
    · exact ⟨true,hKsmall hx,hKNZ hx⟩
    · exact ⟨false,hx⟩
  · intro j
    cases j with
    | false =>
      exact hDf.comp hphys.continuousOn (fun x hx => (offK_actual_level B G x hx).1)
    | true =>
      exact hDb.comp hphys.continuousOn (fun x hx => hx.2.1)
  · intro j x hx
    cases j with
    | false =>
      obtain ⟨hV,hf⟩ := offK_actual_level B G x hx
      exact G.fReg_regular _ hV hf
    | true => exact hx.2.2
  · intro j k x hx
    cases j <;> cases k
    · exact ⟨1,zero_lt_one,by simp only [one_smul]⟩
    · exact actual_overlap_positive B G x hx.1 hx.2
    · obtain ⟨c,hc,heq⟩ := actual_overlap_positive B G x hx.2 hx.1
      refine ⟨c⁻¹,inv_pos.mpr hc,?_⟩
      rw [heq,smul_smul,inv_mul_cancel₀ (ne_of_gt hc),one_smul]
    · exact ⟨1,zero_lt_one,by simp only [one_smul]⟩

end M531ActualPageCoorientationCover

/- M534 private source integration: PositiveCovectorGluingFragment.lean -/
/-! M524 SOURCE_ONLY private gluing primitive.
The global covector is the actual locally finite weighted sum. It is not an input.
Only positive multiples are combined, preserving every local positive ray/kernel.
Continuity uses actual tsupport-subordinate partitions, not mere support inclusion.
Actual W domains/fields/nonvanishing/positive-overlap suppliers remain to instantiate.
No native/import/printer/probe/tests/registration/kernel/oriented-W/core claim.
-/
open Set Function
open scoped BigOperators Topology
open KnotHolonomy.Unknotting

namespace M524PositiveCovectorGluing

private abbrev Covector := SphereChart.E4 →L[ℝ] ℝ

/-- A complete finite algebra lemma. Coefficients for zero weights are harmless;
strict positivity follows from sum(weights)=1 and at least one positive weight. -/
private theorem finite_weighted_covector_positive_ray
    {ι : Type v} (s : Finset ι) (w : ι → ℝ) (a : ι → Covector) (b : Covector)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hsum : ∑ i ∈ s, w i = 1)
    (hcol : ∀ i ∈ s, w i ≠ 0 → ∃ c : ℝ, 0 < c ∧ a i = c • b) :
    ∃ c : ℝ, 0 < c ∧ (∑ i ∈ s, w i • a i) = c • b := by
  classical
  have hcoeff (i : ι) : ∃ c : ℝ, 0 < c ∧
      (i ∈ s → w i • a i = (w i * c) • b) := by
    by_cases hi : i ∈ s
    · by_cases hwi : w i = 0
      · exact ⟨1, zero_lt_one, fun _ => by simp only [hwi, zero_smul, zero_mul]⟩
      · obtain ⟨c, hc, ha⟩ := hcol i hi hwi
        refine ⟨c, hc, fun _ => ?_⟩
        rw [ha, smul_smul]
    · exact ⟨1, zero_lt_one, fun his => (hi his).elim⟩
  let c : ι → ℝ := fun i => (hcoeff i).choose
  have hc (i : ι) : 0 < c i := (hcoeff i).choose_spec.1
  have hca (i : ι) (hi : i ∈ s) : w i • a i = (w i * c i) • b :=
    (hcoeff i).choose_spec.2 hi
  have hwpos : 0 < ∑ i ∈ s, w i := by rw [hsum]; exact zero_lt_one
  obtain ⟨i, hi, hwi⟩ := (Finset.sum_pos_iff_of_nonneg hw).mp hwpos
  have hpos : 0 < ∑ i ∈ s, w i * c i :=
    Finset.sum_pos' (fun j hj => mul_nonneg (hw j hj) (hc j).le)
      ⟨i, hi, mul_pos hwi (hc i)⟩
  refine ⟨∑ i ∈ s, w i * c i, hpos, ?_⟩
  calc
    (∑ i ∈ s, w i • a i) = ∑ i ∈ s, (w i * c i) • b :=
      Finset.sum_congr rfl (fun j hj => hca j hj)
    _ = (∑ i ∈ s, w i * c i) • b := by rw [Finset.sum_smul]

private theorem positive_multiple_covector_kernel
    (a b : Covector) (c : ℝ) (hc : 0 < c) (hab : a = c • b) :
    (∀ v : SphereChart.E4, 0 < a v ↔ 0 < b v) ∧
      (∀ v : SphereChart.E4, a v = 0 ↔ b v = 0) ∧
      LinearMap.ker a.toLinearMap = LinearMap.ker b.toLinearMap := by
  have heval (v : SphereChart.E4) : a v = c * b v := by rw [hab]; rfl
  have hpos (v : SphereChart.E4) : 0 < a v ↔ 0 < b v := by
    rw [heval v]
    exact mul_pos_iff_of_pos_left hc
  have hzero (v : SphereChart.E4) : a v = 0 ↔ b v = 0 := by
    rw [heval v]
    simp only [mul_eq_zero, ne_of_gt hc, false_or]
  refine ⟨hpos, hzero, ?_⟩
  ext v
  change a v = 0 ↔ b v = 0
  exact hzero v

private def partitionCovector {ι : Type v} {X : Type u} [TopologicalSpace X]
    (ρ : PartitionOfUnity ι X Set.univ) (a : ι → X → Covector) (x : X) : Covector :=
  ∑ᶠ i, ρ i x • a i x

/-- Every chart domain is eligible as the reference, even when its own PU
weight is zero. Positive proportionality on actual overlaps is enough. -/
private theorem partition_covector_positive_ray
    {ι : Type v} {X : Type u} [TopologicalSpace X]
    (U : ι → Set X) (ρ : PartitionOfUnity ι X Set.univ) (hsub : ρ.IsSubordinate U)
    (a : ι → X → Covector)
    (hcol : ∀ i j x, x ∈ U i → x ∈ U j →
      ∃ c : ℝ, 0 < c ∧ a i x = c • a j x)
    (j : ι) (x : X) (hx : x ∈ U j) :
    ∃ c : ℝ, 0 < c ∧ partitionCovector ρ a x = c • a j x := by
  classical
  have hactive (i : ι) (hi : ρ i x ≠ 0) : x ∈ U i :=
    hsub i (subset_closure (show x ∈ Function.support (ρ i) from hi))
  have hfinite := finite_weighted_covector_positive_ray (ρ.finsupport x)
    (fun i => ρ i x) (fun i => a i x) (a j x)
    (fun i _ => ρ.nonneg i x) (ρ.sum_finsupport (Set.mem_univ x))
    (fun i _ hi => hcol i j x (hactive i hi) hx)
  obtain ⟨c, hc, heq⟩ := hfinite
  refine ⟨c, hc, ?_⟩
  change (∑ᶠ i, ρ i x • a i x) = c • a j x
  rw [← ρ.sum_finsupport_smul_eq_finsum (x₀ := x) a]
  exact heq

/-- Actual gluing for any subordinate PU, including arbitrary index types.
The global sum is continuous from local continuity only, via tsupport⊆U. -/
private theorem partition_covector_gluing
    {ι : Type v} {X : Type u} [TopologicalSpace X]
    (U : ι → Set X) (ho : ∀ i, IsOpen (U i))
    (ρ : PartitionOfUnity ι X Set.univ) (hsub : ρ.IsSubordinate U)
    (a : ι → X → Covector)
    (ha : ∀ i, ContinuousOn (a i) (U i))
    (hnz : ∀ i x, x ∈ U i → a i x ≠ 0)
    (hcol : ∀ i j x, x ∈ U i → x ∈ U j →
      ∃ c : ℝ, 0 < c ∧ a i x = c • a j x) :
    ∃ A : X → Covector, Continuous A ∧ (∀ x, A x ≠ 0) ∧
      ∀ i x, x ∈ U i → ∃ c : ℝ, 0 < c ∧ A x = c • a i x ∧
        LinearMap.ker (A x).toLinearMap = LinearMap.ker (a i x).toLinearMap ∧
        (∀ v : SphereChart.E4, 0 < A x v ↔ 0 < a i x v) := by
  classical
  let A := partitionCovector ρ a
  have hcont : Continuous A :=
    PartitionOfUnity.IsSubordinate.continuous_finsum_smul ho hsub ha
  have hray := partition_covector_positive_ray U ρ hsub a hcol
  refine ⟨A, hcont, ?_, ?_⟩
  · intro x
    obtain ⟨i, hi⟩ := ρ.exists_pos (Set.mem_univ x)
    have hUi : x ∈ U i :=
      hsub i (subset_closure (show x ∈ Function.support (ρ i) from ne_of_gt hi))
    obtain ⟨c, hc, heq⟩ := hray i x hUi
    change partitionCovector ρ a x ≠ 0
    rw [heq]
    exact smul_ne_zero (ne_of_gt hc) (hnz i x hUi)
  · intro i x hx
    obtain ⟨c, hc, heq⟩ := hray i x hx
    have h := positive_multiple_covector_kernel (A x) (a i x) c hc heq
    exact ⟨c, hc, heq, h.2.2, h.1⟩

/-- The PU itself is obtained from the actual open cover; global A is not a premise. -/
private theorem exists_global_cooriented_covector
    {ι : Type v} {X : Type u} [TopologicalSpace X]
    [NormalSpace X] [ParacompactSpace X]
    (U : ι → Set X) (ho : ∀ i, IsOpen (U i)) (hcover : ∀ x, ∃ i, x ∈ U i)
    (a : ι → X → Covector) (ha : ∀ i, ContinuousOn (a i) (U i))
    (hnz : ∀ i x, x ∈ U i → a i x ≠ 0)
    (hcol : ∀ i j x, x ∈ U i → x ∈ U j →
      ∃ c : ℝ, 0 < c ∧ a i x = c • a j x) :
    ∃ A : X → Covector, Continuous A ∧ (∀ x, A x ≠ 0) ∧
      ∀ i x, x ∈ U i → ∃ c : ℝ, 0 < c ∧ A x = c • a i x ∧
        LinearMap.ker (A x).toLinearMap = LinearMap.ker (a i x).toLinearMap ∧
        (∀ v : SphereChart.E4, 0 < A x v ↔ 0 < a i x v) := by
  classical
  have hU : (Set.univ : Set X) ⊆ ⋃ i, U i := by
    intro x _
    obtain ⟨i, hi⟩ := hcover x
    exact Set.mem_iUnion.mpr ⟨i, hi⟩
  obtain ⟨ρ, hρ⟩ := PartitionOfUnity.exists_isSubordinate isClosed_univ U ho hU
  exact partition_covector_gluing U ho ρ hρ a ha hnz hcol

/-- Actual compact Hausdorff spaces supply NormalSpace and ParacompactSpace
through existing instances; no global covector/nonzero input is introduced. -/
private theorem exists_global_cooriented_covector_of_compact
    {ι : Type v} {X : Type u} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    (U : ι → Set X) (ho : ∀ i, IsOpen (U i)) (hcover : ∀ x, ∃ i, x ∈ U i)
    (a : ι → X → Covector) (ha : ∀ i, ContinuousOn (a i) (U i))
    (hnz : ∀ i x, x ∈ U i → a i x ≠ 0)
    (hcol : ∀ i j x, x ∈ U i → x ∈ U j →
      ∃ c : ℝ, 0 < c ∧ a i x = c • a j x) :
    ∃ A : X → Covector, Continuous A ∧ (∀ x, A x ≠ 0) ∧
      ∀ i x, x ∈ U i → ∃ c : ℝ, 0 < c ∧ A x = c • a i x ∧
        LinearMap.ker (A x).toLinearMap = LinearMap.ker (a i x).toLinearMap ∧
        (∀ v : SphereChart.E4, 0 < A x v ↔ 0 < a i x v) := by
  exact exists_global_cooriented_covector U ho hcover a ha hnz hcol

end M524PositiveCovectorGluing

/- M534 private source integration: PositiveRotatedNormalBasisFragment.lean -/
/-! M510 SOURCE ONLY private fragment.
두 열의 실제 회전식으로 ONB DATA와 원래 방향을 구성한다.
이 파일은 미등록·미실행 초안이며, 원래 packet의 새 입력이나
점별 ONB DATA family의 연속성·매끄러움을 주장하지 않는다. -/
open Module
open scoped InnerProductSpace

namespace M510PositiveRotatedNormalBasis

variable {N : Type u} [NormedAddCommGroup N] [InnerProductSpace ℝ N]

private def rotatedPair (B : OrthonormalBasis (Fin 2) ℝ N) (theta : ℝ) : Fin 2 → N :=
  ![Real.cos theta • B 0 + Real.sin theta • B 1,
    (-Real.sin theta) • B 0 + Real.cos theta • B 1]

private theorem rotatedPair_orthonormal
    (B : OrthonormalBasis (Fin 2) ℝ N) (theta : ℝ) :
    Orthonormal ℝ (rotatedPair B theta) := by
  rw [orthonormal_iff_ite]
  intro i j
  have h00 : ⟪B 0,B 0⟫_ℝ = 1 := B.inner_eq_one 0
  have h11 : ⟪B 1,B 1⟫_ℝ = 1 := B.inner_eq_one 1
  have h01 : ⟪B 0,B 1⟫_ℝ = 0 := B.inner_eq_zero (by decide)
  have h10 : ⟪B 1,B 0⟫_ℝ = 0 := B.inner_eq_zero (by decide)
  fin_cases i <;> fin_cases j
  · change ⟪Real.cos theta • B 0 + Real.sin theta • B 1,
      Real.cos theta • B 0 + Real.sin theta • B 1⟫_ℝ = 1
    simp only [inner_add_left,inner_add_right,
      real_inner_smul_left,real_inner_smul_right,h00,h11,h01,h10]
    convert Real.cos_sq_add_sin_sq theta using 1 <;> ring
  · change ⟪Real.cos theta • B 0 + Real.sin theta • B 1,
      (-Real.sin theta) • B 0 + Real.cos theta • B 1⟫_ℝ = 0
    simp only [inner_add_left,inner_add_right,
      real_inner_smul_left,real_inner_smul_right,h00,h11,h01,h10]
    ring
  · change ⟪(-Real.sin theta) • B 0 + Real.cos theta • B 1,
      Real.cos theta • B 0 + Real.sin theta • B 1⟫_ℝ = 0
    simp only [inner_add_left,inner_add_right,
      real_inner_smul_left,real_inner_smul_right,h00,h11,h01,h10]
    ring
  · change ⟪(-Real.sin theta) • B 0 + Real.cos theta • B 1,
      (-Real.sin theta) • B 0 + Real.cos theta • B 1⟫_ℝ = 1
    simp only [inner_add_left,inner_add_right,
      real_inner_smul_left,real_inner_smul_right,h00,h11,h01,h10]
    convert Real.cos_sq_add_sin_sq theta using 1 <;> ring

variable [FiniteDimensional ℝ N]

private def rotatedONB (hfin : Module.finrank ℝ N = 2)
    (B : OrthonormalBasis (Fin 2) ℝ N) (theta : ℝ) :
    OrthonormalBasis (Fin 2) ℝ N := by
  classical
  let v : Fin 2 → N := rotatedPair B theta
  have hv : Orthonormal ℝ v := rotatedPair_orthonormal B theta
  let b : Basis (Fin 2) ℝ N := basisOfOrthonormalOfCardEqFinrank hv
    (by simpa only [Fintype.card_fin] using hfin.symm)
  exact b.toOrthonormalBasis (by
    simpa only [b,coe_basisOfOrthonormalOfCardEqFinrank] using hv)

private theorem rotatedONB_coe (hfin : Module.finrank ℝ N = 2)
    (B : OrthonormalBasis (Fin 2) ℝ N) (theta : ℝ) :
    (rotatedONB hfin B theta : Fin 2 → N) = rotatedPair B theta := by
  unfold rotatedONB
  simp only [Module.Basis.coe_toOrthonormalBasis,
    coe_basisOfOrthonormalOfCardEqFinrank]

private theorem rotatedONB_zero (hfin : Module.finrank ℝ N = 2)
    (B : OrthonormalBasis (Fin 2) ℝ N) (theta : ℝ) :
    rotatedONB hfin B theta 0 = Real.cos theta • B 0 + Real.sin theta • B 1 := by
  simpa only [rotatedPair,Matrix.cons_val_zero] using
    congrFun (rotatedONB_coe hfin B theta) 0

private theorem rotatedONB_one (hfin : Module.finrank ℝ N = 2)
    (B : OrthonormalBasis (Fin 2) ℝ N) (theta : ℝ) :
    rotatedONB hfin B theta 1 = (-Real.sin theta) • B 0 + Real.cos theta • B 1 := by
  simpa only [rotatedPair,Matrix.cons_val_one,Matrix.cons_val_zero] using
    congrFun (rotatedONB_coe hfin B theta) 1

private theorem rotatedONB_changeMatrix (hfin : Module.finrank ℝ N = 2)
    (B : OrthonormalBasis (Fin 2) ℝ N) (theta : ℝ) :
    B.toBasis.toMatrix (rotatedONB hfin B theta) =
      !![Real.cos theta,-Real.sin theta; Real.sin theta,Real.cos theta] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Module.Basis.toMatrix_apply,OrthonormalBasis.coe_toBasis_repr_apply,
      OrthonormalBasis.repr_apply_apply,rotatedONB_zero,rotatedONB_one,
      inner_add_right,real_inner_smul_right,OrthonormalBasis.inner_eq_ite]

private theorem rotatedONB_det (hfin : Module.finrank ℝ N = 2)
    (B : OrthonormalBasis (Fin 2) ℝ N) (theta : ℝ) :
    B.toBasis.det (rotatedONB hfin B theta) = 1 := by
  rw [Module.Basis.det_apply,rotatedONB_changeMatrix,Matrix.det_fin_two]
  dsimp
  nlinarith [Real.sin_sq_add_cos_sq theta]

private theorem rotatedONB_orientation (hfin : Module.finrank ℝ N = 2)
    (B : OrthonormalBasis (Fin 2) ℝ N) (theta : ℝ) :
    (rotatedONB hfin B theta).toBasis.orientation = B.toBasis.orientation := by
  have hp : 0 < B.toBasis.det (rotatedONB hfin B theta).toBasis := by
    change 0 < B.toBasis.det (rotatedONB hfin B theta)
    rw [rotatedONB_det]
    exact zero_lt_one
  exact ((B.toBasis.orientation_eq_iff_det_pos
    (rotatedONB hfin B theta).toBasis).2 hp).symm

private def positiveRotatedBasisData (hfin : Module.finrank ℝ N = 2)
    (o : Orientation ℝ N (Fin 2))
    (B : OrthonormalBasis (Fin 2) ℝ N) (hB : B.toBasis.orientation = o)
    (theta : ℝ) :
    {Bnew : OrthonormalBasis (Fin 2) ℝ N //
      Bnew 0 = Real.cos theta • B 0 + Real.sin theta • B 1 ∧
      Bnew 1 = (-Real.sin theta) • B 0 + Real.cos theta • B 1 ∧
      Bnew.toBasis.orientation = o} :=
  ⟨rotatedONB hfin B theta,rotatedONB_zero hfin B theta,
    rotatedONB_one hfin B theta,(rotatedONB_orientation hfin B theta).trans hB⟩

/-- Pointwise actual-normal consumer: the two columns are the given SAME nu and J nu.
The rank-one formula and the genuine rotated nu formula are essential inputs here;
unit length and orthogonality alone do not determine the orientation. -/
private def samePositiveRotatedNormalBasis
    {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (Np : Submodule ℝ E) [FiniteDimensional ℝ Np]
    (hfin : Module.finrank ℝ Np = 2)
    (o : Orientation ℝ Np (Fin 2))
    (B : OrthonormalBasis (Fin 2) ℝ Np) (hB : B.toBasis.orientation = o)
    (J : E →L[ℝ] E)
    (hJ : J = InnerProductSpace.rankOne ℝ (B 1 : E) (B 0 : E) -
      InnerProductSpace.rankOne ℝ (B 0 : E) (B 1 : E))
    (theta : ℝ) (nu : E)
    (hnu : nu = Real.cos theta • (B 0 : E) + Real.sin theta • (B 1 : E)) :
    {Bnu : OrthonormalBasis (Fin 2) ℝ Np //
      (Bnu 0 : E) = nu ∧ (Bnu 1 : E) = J nu ∧ Bnu.toBasis.orientation = o} := by
  have h00 : ⟪(B 0 : E),(B 0 : E)⟫_ℝ = 1 := B.inner_eq_one 0
  have h11 : ⟪(B 1 : E),(B 1 : E)⟫_ℝ = 1 := B.inner_eq_one 1
  have h01 : ⟪(B 0 : E),(B 1 : E)⟫_ℝ = 0 := B.inner_eq_zero (by decide)
  have h10 : ⟪(B 1 : E),(B 0 : E)⟫_ℝ = 0 := B.inner_eq_zero (by decide)
  have hJnu : J nu = (-Real.sin theta) • (B 0 : E) + Real.cos theta • (B 1 : E) := by
    rw [hJ]
    simp only [ContinuousLinearMap.sub_apply,InnerProductSpace.rankOne_apply,hnu,
      inner_add_right,real_inner_smul_right,h00,h11,h01,h10,
      mul_one,mul_zero,add_zero,zero_add]
    rw [sub_eq_add_neg,← neg_smul,add_comm]
  refine ⟨rotatedONB hfin B theta,?_,?_,?_⟩
  · rw [rotatedONB_zero]
    change Real.cos theta • (B 0 : E) + Real.sin theta • (B 1 : E) = nu
    exact hnu.symm
  · rw [rotatedONB_one]
    change (-Real.sin theta) • (B 0 : E) + Real.cos theta • (B 1 : E) = J nu
    exact hJnu.symm
  · exact (rotatedONB_orientation hfin B theta).trans hB

private theorem samePositiveRotatedNormalBasis_at_all_points
    {Sigma : Type u} {E : Type v}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (normal : Sigma → Submodule ℝ E) [∀ p, FiniteDimensional ℝ (normal p)]
    (hfin : ∀ p, Module.finrank ℝ (normal p) = 2)
    (o : (p : Sigma) → Orientation ℝ (normal p) (Fin 2))
    (J : Sigma → (E →L[ℝ] E)) (s t nu : Sigma → E) (theta : Sigma → ℝ)
    (hPointBasis : ∀ p, ∃ B : OrthonormalBasis (Fin 2) ℝ (normal p),
      (B 0 : E) = s p ∧ (B 1 : E) = t p ∧ B.toBasis.orientation = o p)
    (hJ : ∀ p, ∀ B : OrthonormalBasis (Fin 2) ℝ (normal p),
      B.toBasis.orientation = o p → J p =
        InnerProductSpace.rankOne ℝ (B 1 : E) (B 0 : E) -
          InnerProductSpace.rankOne ℝ (B 0 : E) (B 1 : E))
    (hnu : ∀ p, nu p = Real.cos (theta p) • s p + Real.sin (theta p) • t p) :
    ∀ p, ∃ Bnu : OrthonormalBasis (Fin 2) ℝ (normal p),
      (Bnu 0 : E) = nu p ∧ (Bnu 1 : E) = J p (nu p) ∧
      Bnu.toBasis.orientation = o p := by
  intro p
  obtain ⟨B,h0,h1,hBo⟩ := hPointBasis p
  let R := samePositiveRotatedNormalBasis (normal p) (hfin p) (o p) B hBo
    (J p) (hJ p B hBo) (theta p) (nu p) (by
      simpa only [h0,h1] using hnu p)
  exact ⟨R.val,R.property⟩

end M510PositiveRotatedNormalBasis

run_elab do
  let err ← IO.getStderr
  err.putStrLn "M545 stage M510-complete"
  err.flush

/- M534 private source integration: ActualPageLocalScalarSupportFragment.lean -/
/-! M535 SOURCE ONLY append fragment.
Append AFTER the exact M531 source in the SAME future consumer file, so its
private declarations remain accessible. This is not a standalone import module.
No original-P constructor, chosen-chart recovery, manifold chain rule, global
covector, native execution or kernel claim is provided here. -/

namespace M531ActualPageCoorientationCover
open KnotHolonomy.Unknotting.SphereChart (E4)
open M507ActualRegularPhaseLocalAtan

variable {Sigma : Type u} [TopologicalSpace Sigma]
variable {Eb : Type v} [NormedAddCommGroup Eb] [NormedSpace ℝ Eb]
variable {Hb : Type w} [TopologicalSpace Hb] [ChartedSpace Hb Sigma]
variable {I : ModelWithCorners ℝ Eb Hb}

private def localPageScalar (B : RetainedPhaseFields Sigma)
    (G : RetainedGeometry I B) : Bool → E4 → ℝ
  | false => B.fReg
  | true => bAmbient B G

private def scalarAmbientDomain (B : RetainedPhaseFields Sigma)
    (G : RetainedGeometry I B) : Bool → Set E4
  | false => B.V
  | true => (G.U : Set E4)

/-- Signed b vanishes on EVERY point of the near-page domain, including K.
At K use the signed-line result; only the off-K case uses the positive ray. -/
private theorem actual_near_page_signed_scalar_zero
    (B : RetainedPhaseFields Sigma) (G : RetainedGeometry I B)
    (x : ActualW B) (hx : x ∈ pageDomain B G true) :
    bAmbient B G (physical B x) = 0 := by
  classical
  by_cases hxK : physical B x ∈ B.K
  · obtain ⟨p,hp⟩ := G.range_i.symm ▸ hxK
    rw [← hp]
    exact ((actual_signed_coordinates B G).2.2 p).2.1
  · obtain ⟨p,r,y,hyx,hr,hrSigma,hy⟩ :=
      actual_near_page_positive_ray B G x hxK hx.1
    have hzero := (actual_ray_signed_values B G p r hr hrSigma y hy).2
    rwa [hyx] at hzero

/-- Explicit SAME ambient scalar data for the two actual domains. The zero
relations are proved here, rather than added to the retained payload. -/
private theorem actual_page_local_scalar_support
    (B : RetainedPhaseFields Sigma) (G : RetainedGeometry I B) :
    (∀ j, IsOpen (scalarAmbientDomain B G j) ∧
      ContDiffOn ℝ ∞ (localPageScalar B G j) (scalarAmbientDomain B G j) ∧
      MapsTo (physical B) (pageDomain B G j) (scalarAmbientDomain B G j)) ∧
    (∀ j x, x ∈ pageDomain B G j →
      ContDiffAt ℝ ∞ (localPageScalar B G j) (physical B x)) ∧
    (∀ j x, pageCovector B G j x =
      fderiv ℝ (localPageScalar B G j) (physical B x)) ∧
    (∀ j q, q ∈ pageDomain B G j →
      localPageScalar B G j (physical B q) = 0) := by
  have hAmbient : ∀ j, IsOpen (scalarAmbientDomain B G j) ∧
      ContDiffOn ℝ ∞ (localPageScalar B G j) (scalarAmbientDomain B G j) ∧
      MapsTo (physical B) (pageDomain B G j) (scalarAmbientDomain B G j) := by
    intro j
    cases j with
    | false =>
      exact ⟨B.V_open,G.fReg_smooth,fun x hx => (offK_actual_level B G x hx).1⟩
    | true =>
      exact ⟨G.U.isOpen,(actual_signed_coordinates B G).2.1,fun x hx => hx.2.1⟩
  refine ⟨hAmbient,?_,?_,?_⟩
  · intro j x hx
    exact (hAmbient j).2.1.contDiffAt ((hAmbient j).1.mem_nhds ((hAmbient j).2.2 hx))
  · intro j x
    cases j <;> rfl
  · intro j q hq
    cases j with
    | false => exact (offK_actual_level B G q hq).2
    | true => exact actual_near_page_signed_scalar_zero B G q hq

/-- Every actual boundary point lies in the near domain. Its local covector
has the literal value 1 on SAME Jnu, so the positive multiple returned by M524
will evaluate positively there. No global covector is assumed in this result. -/
private theorem actual_boundary_signed_scalar_support
    (B : RetainedPhaseFields Sigma) (G : RetainedGeometry I B)
    (p : Sigma) (x : ActualW B) (hx : physical B x = B.i p) :
    x ∈ pageDomain B G true ∧
    pageCovector B G true x (G.J p (actualNu B p)) = 1 ∧
    localPageScalar B G true (physical B x) = 0 := by
  have hpK : B.i p ∈ B.K := by
    rw [← G.range_i]
    exact ⟨p,rfl⟩
  have hxK : physical B x ∈ B.K := hx.symm ▸ hpK
  have hsmall := K_mem_smallTube B G hxK
  have hNZ := (nonzeroTube_open_and_contains_K B G).2 hxK
  refine ⟨⟨hsmall,hNZ⟩,?_,?_⟩
  · change (fderiv ℝ (bAmbient B G) (physical B x)) (G.J p (actualNu B p)) = 1
    rw [hx]
    exact ((actual_signed_coordinates B G).2.2 p).2.2.1
  · change bAmbient B G (physical B x) = 0
    rw [hx]
    exact ((actual_signed_coordinates B G).2.2 p).2.1

end M531ActualPageCoorientationCover

/- M534 private source integration: LocalZeroAnnihilatorFragment.lean -/
/-! M534 SOURCE ONLY: private local-zero -> tangent annihilator fragment.
The actual main consumer supplies its SAME smooth inclusion and the actual
U/D/g/local-zero facts. This script constructs the annihilator identity; it
does not assume an annihilator, a normal covector, or a desired provider.
No native, import execution, printer, probe, or tests have been run.
-/
open Set Function Filter
open scoped Manifold ContDiff Topology
open KnotHolonomy.Unknotting.SphereChart (E4)

namespace M534LocalZeroAnnihilator

private abbrev H3 := EuclideanHalfSpace 3
private abbrev I3 := 𝓡∂ 3
private abbrev I4 := 𝓘(ℝ,E4)
private abbrev IR := 𝓘(ℝ)

/-- For self-models the written-in-chart function and source chart reduce to
identity. We use the cast-free abuse formula only in this explicit self-model
case, and prove its full source range directly. No tangent cast is identified
with an identity map by proof irrelevance. -/
private theorem ambient_self_mfderiv_eq_fderiv
    (g : E4 → ℝ) (x : E4) (hgm : MDifferentiableAt I4 IR g x) :
    mfderiv I4 IR g x = fderiv ℝ g x := by
  have h := hgm.mfderiv_abuse
  change mfderiv I4 IR g x = fderivWithin ℝ g (Set.range I4) x at h
  have hRange : Set.range I4 = (Set.univ : Set E4) := by
    ext y
    constructor
    · intro _; trivial
    · intro _; exact ⟨y,rfl⟩
  simpa only [hRange,fderivWithin_univ] using h

/-- Openness is in the ACTUAL topology of X. In particular this argument also
holds at a boundary point of the halfspace model. The eventual equality API
returns a tangentSpaceCast composed with the constant derivative; comp_zero
removes that entire expression without any cast simplification assumption. -/
private theorem mfderiv_eq_zero_on_open
    (X : Type u) [TopologicalSpace X] [ChartedSpace H3 X]
    (U : Set X) (hU : IsOpen U) (f : X → ℝ)
    (hZero : ∀ w ∈ U, f w = 0) :
    ∀ w ∈ U, mfderiv I3 IR f w = 0 := by
  intro w hw
  have hLoc : f =ᶠ[𝓝 w] (fun _ : X => (0 : ℝ)) :=
    Filter.eventuallyEq_of_mem (hU.mem_nhds hw) (fun z hz => hZero z hz)
  have hDeriv := hLoc.mfderiv_eq (I := I3) (I' := IR)
  simpa only [mfderiv_const,ContinuousLinearMap.comp_zero] using hDeriv

/-- This is an internal generic assembly lemma, with U/D/g supplied by the
later actual local-defining-function construction. Only actual smoothness,
open domains, MapsTo and local vanishing are inputs. No compactness, rank,
orientation, framing, Nonempty X or extra manifold structure is required. -/
private theorem local_zero_annihilates_actual_tangent
    (X : Type u) [TopologicalSpace X] [ChartedSpace H3 X]
    [IsManifold I3 ∞ X]
    (incl : X → E4) (hIncl : ContMDiff I3 I4 ∞ incl)
    (U : Set X) (hU : IsOpen U) (D : Set E4) (hD : IsOpen D)
    (g : E4 → ℝ) (hg : ContDiffOn ℝ ∞ g D)
    (hUD : MapsTo incl U D) (hZero : ∀ w ∈ U, g (incl w) = 0) :
    ∀ w ∈ U,
      (fderiv ℝ g (incl w)).comp (mfderiv I3 I4 incl w) = 0 := by
  have hCompZero : ∀ w ∈ U, mfderiv I3 IR (g ∘ incl) w = 0 :=
    mfderiv_eq_zero_on_open X U hU (g ∘ incl) (fun z hz => hZero z hz)
  intro w hw
  have hgAt : ContDiffAt ℝ ∞ g (incl w) := hg.contDiffAt (hD.mem_nhds (hUD hw))
  have hgm : MDifferentiableAt I4 IR g (incl w) :=
    hgAt.contMDiffAt.mdifferentiableAt (by simp)
  have him : MDifferentiableAt I3 I4 incl w := hIncl.mdifferentiableAt (by simp)
  have hChain : mfderiv I3 IR (g ∘ incl) w =
      (mfderiv I4 IR g (incl w)).comp (mfderiv I3 I4 incl w) :=
    mfderiv_comp w hgm him
  rw [ambient_self_mfderiv_eq_fderiv g (incl w) hgm] at hChain
  exact hChain.symm.trans (hCompZero w hw)

end M534LocalZeroAnnihilator

/- M534 private source integration: OriginalTupleRetainedConstructorTail.lean -/
/- M534 SOURCE ONLY; append after M531 and M510 private prefixes in the SAME file. -/
namespace M534ActualRetainedConstructor
open Set Function
open KnotHolonomy.Unknotting
open KnotHolonomy.Unknotting.SphereChart (E4)
open KnotHolonomy.ProofExecution20261021.Task0304ActualPacketNormalPlanes
open M507ActualRegularPhaseLocalAtan M531ActualPageCoorientationCover
open scoped Topology Manifold ContDiff InnerProductSpace
universe u_ret

/-- Literal retained DATA from one original tuple. All phase proof arguments come directly
from the ONE original M520 tuple; M535 consumes these records downstream. -/
private def actualRetainedPhaseFieldsFromOriginalTuple
    (Sigma : Type u_ret) [TopologicalSpace Sigma] [ChartedSpace Plane Sigma]
    (i s : Sigma → E4) (J : Sigma → (E4 →L[ℝ] E4)) (angle : Sigma → ℝ)
    (K : Set E4) (eps sigma : ℝ) (hSigmaLt : sigma < eps)
    (psi : UnitNormal (normalPlane Sigma i) → Circle)
    (Ejoint : (Ioo (0 : ℝ) eps) × UnitNormal (normalPlane Sigma i) →
      ULift.{u_ret} {x : E4 // x ∉ K})
    (PsiReg : ULift.{u_ret} {x : E4 // x ∉ K} → Circle)
    (hNuSmooth : ContMDiff (𝓡 2) 𝓘(ℝ,E4) ∞
      (fun p => rotatedNu (s p) (J p (s p)) (angle p)))
    (hNuNormal : ∀ p, rotatedNu (s p) (J p (s p)) (angle p) ∈ normalPlane Sigma i p ∧
      ‖rotatedNu (s p) (J p (s p)) (angle p)‖ = 1)
    (hPsi : ∀ v, (psi v : ℂ) =
      Complex.mk ⟪s v.val.1,v.val.2⟫_ℝ ⟪J v.val.1 (s v.val.1),v.val.2⟫_ℝ)
    (hJoint : ∀ rv, (Ejoint rv).down.val = i rv.2.val.1 + rv.1.val • rv.2.val.2)
    (hProtected : ∀ rv, rv.1.val < sigma →
      PsiReg (Ejoint rv) = phaseCircle (-angle rv.2.val.1) * psi rv.2)
    (hRay : ∀ rv, rv.1.val < sigma →
      (PsiReg (Ejoint rv) = 1 ↔
        rv.2.val.2 = rotatedNu (s rv.2.val.1) (J rv.2.val.1 (s rv.2.val.1)) (angle rv.2.val.1)))
    (V : Set E4) (hV : IsOpen V) (hVO : V ⊆ Kᶜ)
    (hFibre : ∀ x : {x : E4 // x ∉ K}, PsiReg (ULift.up x) = 1 → x.val ∈ V)
    (fReg : E4 → ℝ)
    (hPhaseValue : ∀ x (hx : x ∈ V),
      phaseCircle (fReg x) = PsiReg (ULift.up (⟨x,hVO hx⟩ : {x : E4 // x ∉ K})))
    (hBound : ∀ x, x ∈ V → |fReg x| < (1 / 4 : ℝ)) :
    RetainedPhaseFields Sigma where
  N := normalPlane Sigma i
  K := K
  i := i
  s := s
  t := fun p => J p (s p)
  angle := angle
  eps := eps
  sigma := sigma
  sigma_lt_eps := hSigmaLt
  nu_continuous := hNuSmooth.continuous
  nu_normal := fun p => (hNuNormal p).1
  nu_unit := fun p => (hNuNormal p).2
  psi := psi
  Ejoint := Ejoint
  PsiReg := PsiReg
  psi_coords := hPsi
  Ejoint_value := hJoint
  «protected» := hProtected
  ray_iff := hRay
  V := V
  V_open := hV
  V_off := hVO
  V_contains_level := hFibre
  fReg := fReg
  phase_value := hPhaseValue
  quarter := hBound

end M534ActualRetainedConstructor

/- M534 private source integration: ACTUAL_GEOMETRY_CONSTRUCTOR.lean -/
namespace M534ActualRetainedConstructor
open Set Function
open KnotHolonomy.Unknotting
open KnotHolonomy.Unknotting.SphereChart (E4)
open KnotHolonomy.Geometry SurfaceLocalGeometry
open M507ActualRegularPhaseLocalAtan M531ActualPageCoorientationCover

/-- Literal SAME geometry. Only the rotated positive ONbasis is derived here;
all geometric/scalar proof arguments are actual retained tuple fields. -/
private def actualRetainedGeometryFromActualFields
    {Sigma : Type u} [TopologicalSpace Sigma] [ChartedSpace Plane Sigma]
    (B : RetainedPhaseFields Sigma)
    (U : TopologicalSpace.Opens E4) (H : ↥(TubeDisk B.N B.eps) ≃ₜ U)
    (hH : ∀ z, (H z).val = B.i z.val.val.1 + z.val.val.2)
    (hSigma : 0 < B.sigma) (hKCompact : IsCompact B.K)
    (hRange : Set.range B.i = B.K)
    (hf : ContDiffOn ℝ ∞ B.fReg B.V)
    (hfZero : ∀ x (hx : x ∈ B.V), B.fReg x = 0 ↔
      B.PsiReg (ULift.up (⟨x,B.V_off hx⟩ : {x : E4 // x ∉ B.K})) = 1)
    (hfRegular : ∀ x, x ∈ B.V → B.fReg x = 0 → fderiv ℝ B.fReg x ≠ 0)
    (hPi : ContMDiff 𝓘(ℝ,E4) (𝓡 2) ∞ (tubeBase B U H))
    (hVector : ContMDiff 𝓘(ℝ,E4) 𝓘(ℝ,E4) ∞ (tubeVector B U H))
    (hs : ContMDiff (𝓡 2) 𝓘(ℝ,E4) ∞ B.s)
    (ht : ContMDiff (𝓡 2) 𝓘(ℝ,E4) ∞ B.t)
    (hnu : ContMDiff (𝓡 2) 𝓘(ℝ,E4) ∞ (actualNu B))
    (o : (p : Sigma) → Orientation ℝ (B.N p) (Fin 2))
    (J : Sigma → (E4 →L[ℝ] E4))
    (hPointBasis : ∀ p, ∃ F : OrthonormalBasis (Fin 2) ℝ (B.N p),
      (F 0 : E4) = B.s p ∧ (F 1 : E4) = B.t p ∧ F.toBasis.orientation = o p)
    (hJ : ∀ p, ∀ F : OrthonormalBasis (Fin 2) ℝ (B.N p),
      F.toBasis.orientation = o p → J p =
        InnerProductSpace.rankOne ℝ (F 1 : E4) (F 0 : E4) -
          InnerProductSpace.rankOne ℝ (F 0 : E4) (F 1 : E4))
    (hfin : ∀ p, Module.finrank ℝ (B.N p) = 2) :
    RetainedGeometry (𝓡 2) B where
  U := U
  H := H
  H_value := hH
  sigma_pos := hSigma
  K_compact := hKCompact
  range_i := hRange
  fReg_smooth := hf
  fReg_zero := hfZero
  fReg_regular := hfRegular
  base_smooth := hPi
  vector_smooth := hVector
  s_smooth := hs
  t_smooth := ht
  nu_smooth := hnu
  o := o
  J := J
  pointBasis := hPointBasis
  J_formula := hJ
  rotatedBasis := by
    letI : ∀ p : Sigma, FiniteDimensional ℝ (B.N p) := fun _ => inferInstance
    exact M510PositiveRotatedNormalBasis.samePositiveRotatedNormalBasis_at_all_points
      B.N hfin o J B.s B.t (actualNu B) (fun p => 2 * Real.pi * B.angle p)
      hPointBasis hJ (by intro p; rfl)

end M534ActualRetainedConstructor

/- M534 private source integration: ACTUAL_GLOBAL_GLUE.lean -/
namespace M534ActualGlobalCoorientation
open Set Function
open KnotHolonomy.Unknotting.SphereChart (E4)
open M507ActualRegularPhaseLocalAtan M531ActualPageCoorientationCover
open M524PositiveCovectorGluing M534LocalZeroAnnihilator

private abbrev I3 := 𝓡∂ 3
private abbrev I4 := 𝓘(ℝ,E4)

/-- Actual M531/M535 suppliers discharge every local input of M524; the global
covector is constructed by its actual subordinate-PU weighted sum. -/
private theorem actual_global_page_conormal
    {Sigma : Type u} [TopologicalSpace Sigma]
    {Eb : Type v} [NormedAddCommGroup Eb] [NormedSpace ℝ Eb]
    {Hb : Type w} [TopologicalSpace Hb] [ChartedSpace Hb Sigma]
    (Ibase : ModelWithCorners ℝ Eb Hb)
    (B : RetainedPhaseFields Sigma) (G : RetainedGeometry Ibase B)
    [ChartedSpace (EuclideanHalfSpace 3) (ActualW B)]
    [IsManifold I3 ∞ (ActualW B)] [CompactSpace (ActualW B)]
    (hPhys : ContMDiff I3 I4 ∞ (physical B)) :
    ∃ A : ActualW B → (E4 →L[ℝ] ℝ), Continuous A ∧
      (∀ x, A x ≠ 0) ∧
      (∀ x, (A x).comp (mfderiv I3 I4 (physical B) x) = 0) ∧
      ∀ p x, physical B x = B.i p → 0 < A x (G.J p (actualNu B p)) := by
  classical
  letI : T2Space (ActualW B) := inferInstance
  obtain ⟨ho,hcover,hcont,hnz,hcol⟩ := actual_page_two_open_coorientation B G
  obtain ⟨A,hAcont,hAnz,hAfactor⟩ := exists_global_cooriented_covector_of_compact
    (pageDomain B G) ho hcover (pageCovector B G) hcont hnz
    (by intro j k x hxj hxk; exact hcol j k x ⟨hxj,hxk⟩)
  obtain ⟨hAmbient,hAt,hDerivative,hZero⟩ := actual_page_local_scalar_support B G
  have hLocal (j : Bool) (x : ActualW B) (hx : x ∈ pageDomain B G j) :
      (pageCovector B G j x).comp (mfderiv I3 I4 (physical B) x) = 0 := by
    rw [hDerivative j x]
    exact local_zero_annihilates_actual_tangent (ActualW B) (physical B) hPhys
      (pageDomain B G j) (ho j) (scalarAmbientDomain B G j) (hAmbient j).1
      (localPageScalar B G j) (hAmbient j).2.1 (hAmbient j).2.2
      (fun y hy => hZero j y hy) x hx
  refine ⟨A,hAcont,hAnz,?_,?_⟩
  · intro x
    obtain ⟨j,hx⟩ := hcover x
    obtain ⟨c,hc,heq,_hker,_hpos⟩ := hAfactor j x hx
    ext v
    have hz := congrArg (fun L : TangentSpace I3 x →L[ℝ] ℝ => L v) (hLocal j x hx)
    change A x ((mfderiv I3 I4 (physical B) x) v) = 0
    rw [heq]
    change c * (pageCovector B G j x) ((mfderiv I3 I4 (physical B) x) v) = 0
    have hz' : (pageCovector B G j x) ((mfderiv I3 I4 (physical B) x) v) = 0 := by
      change (pageCovector B G j x) ((mfderiv I3 I4 (physical B) x) v) = 0 at hz
      exact hz
    rw [hz',mul_zero]
  · intro p x hx
    obtain ⟨hNear,hEval,_hzero⟩ := actual_boundary_signed_scalar_support B G p x hx
    obtain ⟨c,hc,heq,hker,hpos⟩ := hAfactor true x hNear
    apply (hpos (G.J p (actualNu B p))).2
    rw [hEval]
    exact zero_lt_one

end M534ActualGlobalCoorientation

open Set Function Filter CategoryTheory AlgebraicTopology unitInterval Module InnerProductSpace
open MeasureTheory MeasureTheory.Measure
open scoped Manifold ContDiff _root_.Topology InnerProductSpace RealInnerProductSpace BigOperators
open KnotHolonomy.Unknotting
open KnotHolonomy.Geometry
open SurfaceLocalGeometry
open KnotHolonomy.Handoff20261011.ClassicalGenusComparison
open KnotHolonomy.Handoff20261011.TargetConvention
open KnotHolonomy.Handoff20261011.IntegralSingularLoopClass
open KnotHolonomy.ProofExecution20261021.Task0304BallSafeDependentPacket
open KnotHolonomy.ProofExecution20261021.Task0304BallSafeNormalTransitions
open KnotHolonomy.ProofExecution20261021.Task0304ActualGeometricPathAvoidance
open KnotHolonomy.ProofExecution20261021.Task0304ActualLocalMeridianFunctional
open KnotHolonomy.ProofExecution20261021.Task0304ActualProductBallMeridianIso
open KnotHolonomy.ProofExecution20261021.Task0304ActualWholeOverlapRelativeAgreement
open KnotHolonomy.ProofExecution20261021.Task0304ActualGlobalMeridianFunctional
open KnotHolonomy.ProofExecution20261021.Task0304ActualGlobalMeridianMonodromy
open KnotHolonomy.ProofExecution20261021.Task0304ActualConvexMeridianCocycle
open KnotHolonomy.ProofExecution20261021.Task0304ActualCechPartitionCircle
open KnotHolonomy.ProofExecution20261021.Task0304ActualCircleCharacterRealization
open KnotHolonomy.ProofExecution20261021.Task0304ActualPacketCircleMeridianMap
open KnotHolonomy.ProofExecution20261021.Task0304ActualSameCirclePatchLog
open KnotHolonomy.ProofExecution20261021.Task0304ActualCutoffCircleHomotopy
open KnotHolonomy.ProofExecution20261021.Task0304ActualPacketNormalPlanes
open KnotHolonomy.ProofExecution20261021.Task0304ActualNormalTotalSpace
open KnotHolonomy.Topology.CircleFundamentalGroup
open KnotHolonomy.Topology.ComplexLinearLocalWinding
open KnotHolonomy.Handoff20261011.IntegralHurewiczBackward
open KnotHolonomy.Handoff20261011.IntegralHurewiczEquiv
open KnotHolonomy.ProofExecution20261021.Task0304BallSafePositiveNormalCircle
open KnotHolonomy.Topology.FourPuncturedPlaneSinglePoint
open KnotHolonomy.Unknotting.SphereChart
open KnotHolonomy.ProofExecution20261021.Task0304ActualSmoothNormalProjector
open KnotHolonomy.ProofExecution20261021.Task0304ActualPacketSmoothNormalFrame
open KnotHolonomy.ProofExecution20261021.Task0304ActualPacketCoherentPolarComparison
open KnotHolonomy.ProofExecution20261021.Task0304ActualPacketPolarCircleGerm
open KnotHolonomy.ProofExecution20261021.Task0304ActualPacketBoundarySafeCircle

namespace KnotHolonomy.ProofExecution20261021.Task0304ActualCompactPageCoorientation
open M507ActualRegularPhaseLocalAtan M531ActualPageCoorientationCover
open M534ActualRetainedConstructor M534ActualGlobalCoorientation

run_elab do
  let err ← IO.getStderr
  err.putStrLn "M545 stage all-private-complete"
  err.flush

theorem ball_safe_packet_actual_compact_page_coorientation :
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
            (
            ∀ rv : (Set.Ioo (0 : ℝ) epsilonTube) × Y,
              phi rv.2 = G (Ejoint rv) + (Djoint rv : AddCircle (1 : ℝ))
            ) ∧
          let Z := ULift.{u} {x : SphereChart.E4 // x ∉ P.K}
          let Cinner : Set SphereChart.E4 :=
            (fun z : P.Sigma × SphereChart.E4 => P.iSigma z.1 + z.2) ''
              {z : P.Sigma × SphereChart.E4 |
                z.2 ∈ normalPlane P.Sigma P.iSigma z.1 ∧ ‖z.2‖ ≤ epsilonTube / 2}
          IsCompact Cinner ∧ IsClosed Cinner ∧ Cinner ⊆ (T '' D) ∧
          ∃ B : C(Z,ℝ),
            (∀ x : Z, x.down.val ∉ Cinner → B x = 0) ∧
            (∀ rv : (Set.Ioo (0 : ℝ) epsilonTube) × Y,
              B (Ejoint rv) =
                max 0 (min 1 ((epsilonTube / 2 - (rv.1 : ℝ)) / (epsilonTube / 4))) *
                  Djoint rv) ∧
          ∃ Gpolar : C(Z,AddCircle (1 : ℝ)),
            (∀ x : Z, Gpolar x = G x + (B x : AddCircle (1 : ℝ))) ∧
            (∀ x : Z, x.down.val ∉ Cinner → Gpolar x = G x) ∧
          ∃ hom : ContinuousMap.Homotopy G Gpolar,
            (∀ sx : I × Z, hom sx = G sx.2 +
              (((sx.1 : ℝ) * B sx.2 : ℝ) : AddCircle (1 : ℝ))) ∧
            (∀ rv : (Set.Ioo (0 : ℝ) epsilonTube) × Y,
              (rv.1 : ℝ) < epsilonTube / 4 → Gpolar (Ejoint rv) = phi rv.2) ∧
          ∃ PsiPolar : C(Z,Circle),
            (∀ x : Z, PsiPolar x =
              AddCircle.homeomorphCircle (show (1 : ℝ) ≠ 0 from one_ne_zero) (Gpolar x)) ∧
            (
            ∀ rv : (Set.Ioo (0 : ℝ) epsilonTube) × Y,
              (rv.1 : ℝ) < epsilonTube / 4 → PsiPolar (Ejoint rv) = psi rv.2
            ) ∧
          ∃ hClosedK : IsClosed P.K,
          let O : TopologicalSpace.Opens SphereChart.E4 := ⟨P.Kᶜ,hClosedK.isOpen_compl⟩
          let Csmall : Set SphereChart.E4 :=
            (fun z : P.Sigma × SphereChart.E4 => P.iSigma z.1 + z.2) ''
              {z : P.Sigma × SphereChart.E4 |
                z.2 ∈ normalPlane P.Sigma P.iSigma z.1 ∧ ‖z.2‖ ≤ epsilonTube / 8}
          let S : Set O := {x | x.val ∈ Csmall}
          let N : Set O := {x | ∃ hx : x.val ∈ (T '' D),
            ‖nuTube ⟨x.val,hx⟩‖ < epsilonTube / 4}
          IsCompact Csmall ∧ IsClosed Csmall ∧ Csmall ⊆ (T '' D) ∧
          IsClosed S ∧ IsOpen N ∧ S ⊆ N ∧ N ∈ 𝓝ˢ S ∧
          ContMDiffOn 𝓘(ℝ,SphereChart.E4) 𝓘(ℝ,ℂ) ∞
            (fun x : O => (PsiPolar (ULift.up x) : ℂ)) N ∧
          ∃ a : C(O,ℂ),
            ContMDiff 𝓘(ℝ,SphereChart.E4) 𝓘(ℝ,ℂ) ∞ a ∧
            (∀ x : O, dist (a x) (PsiPolar (ULift.up x) : ℂ) < (1/4 : ℝ)) ∧
            EqOn a (fun x : O => (PsiPolar (ULift.up x) : ℂ)) S ∧
            (∀ x : O, a x ≠ 0) ∧
          ∃ PsiSmooth : C(Z,Circle),
            ContMDiff 𝓘(ℝ,SphereChart.E4) (𝓡 1) ∞
              (fun x : O => PsiSmooth (ULift.up x)) ∧
            (∀ x : O, (PsiSmooth (ULift.up x) : ℂ) = (‖a x‖⁻¹ : ℝ) • a x) ∧
            (∀ x : O, x ∈ S → PsiSmooth (ULift.up x) = PsiPolar (ULift.up x)) ∧
            (∀ rv : (Set.Ioo (0 : ℝ) epsilonTube) × Y,
              (rv.1 : ℝ) < epsilonTube / 8 → PsiSmooth (Ejoint rv) = psi rv.2) ∧
          ∃ homSmooth : ContinuousMap.Homotopy PsiPolar PsiSmooth,
            (∀ sx : I × Z, (homSmooth sx : ℂ) =
              (‖(PsiPolar sx.2 : ℂ) + (sx.1 : ℝ) •
                  (a sx.2.down - (PsiPolar sx.2 : ℂ))‖⁻¹ : ℝ) •
                ((PsiPolar sx.2 : ℂ) + (sx.1 : ℝ) •
                  (a sx.2.down - (PsiPolar sx.2 : ℂ)))) ∧
            (∀ (t : I) (x : Z), x.down ∈ S → homSmooth (t,x) = PsiPolar x) ∧
           let Contact : Set P.Sigma := {p | ‖P.iSigma p‖ = 1}
           let Outside : Type u := ULift.{u} {x : SphereChart.E4 // 1 < ‖x‖}
           ∃ outIncl : C(Outside,Z),
             (∀ x : Outside, (outIncl x).down.val = x.down.val) ∧
           ∃ L : C(Outside,ℝ),
             (∀ x : Outside, (L x : AddCircle (1 : ℝ)) = Gpolar (outIncl x)) ∧
           ∃ push : C(Contact,Outside),
             (∀ p : Contact,
               (push p).down.val = (1 + epsilonTube / 8) • P.iSigma p.val) ∧
           ∃ angleInfinity : P.Sigma → ℝ,
             ContMDiff (𝓡 2) 𝓘(ℝ) ∞ angleInfinity ∧
             (∀ p : Contact,
               |angleInfinity p.val - (L (push p) + (1 / 2 : ℝ))| < (1 / 8 : ℝ)) ∧
             let nuInward : P.Sigma → SphereChart.E4 := fun p =>
               Real.cos (2 * Real.pi * angleInfinity p) • sInfinity p +
                 Real.sin (2 * Real.pi * angleInfinity p) • tInfinity p
             ContMDiff (𝓡 2) 𝓘(ℝ,SphereChart.E4) ∞ nuInward ∧
             (∀ p : P.Sigma,
               nuInward p ∈ normalPlane P.Sigma P.iSigma p ∧ ‖nuInward p‖ = 1) ∧
             (∀ p : P.Sigma, ‖P.iSigma p‖ = 1 → ⟪P.iSigma p,nuInward p⟫_ℝ < 0) ∧
             ∃ delta : ℝ, 0 < delta ∧ delta < epsilonTube / 4 ∧
               (∀ p : P.Sigma, ∀ t : ℝ, 0 < t → t < delta →
                 ‖P.iSigma p + t • nuInward p‖ < 1) ∧
             let ExteriorClosed : Type := {x : O // 1 ≤ ‖x.val‖}
             ∃ Lbar : C(ExteriorClosed,ℝ),
               (∀ x : ExteriorClosed, (Lbar x : AddCircle (1 : ℝ)) =
                 Gpolar (ULift.up x.val)) ∧
               (∀ x : ExteriorClosed, ∀ y : Outside,
                 (outIncl y).down = x.val → Lbar x = L y) ∧
             ∃ Mbar : C(ExteriorClosed,ℝ),
               (∀ x : ExteriorClosed,
                 AddCircle.homeomorphCircle (show (1 : ℝ) ≠ 0 from one_ne_zero)
                   (Mbar x : AddCircle (1 : ℝ)) = PsiSmooth (ULift.up x.val)) ∧
               (∀ x : ExteriorClosed, x.val ∈ S → Mbar x = Lbar x) ∧
             ∃ rho : ℝ, 0 < rho ∧ rho < delta / 2 ∧ rho < epsilonTube / 32 ∧
             let Cprotect : Set SphereChart.E4 :=
               (fun z : P.Sigma × SphereChart.E4 => P.iSigma z.1 + z.2) ''
                 {z : P.Sigma × SphereChart.E4 |
                   z.2 ∈ normalPlane P.Sigma P.iSigma z.1 ∧ ‖z.2‖ ≤ rho}
             ∃ gauge : SphereChart.E4 → ℝ,
               ContDiff ℝ ∞ gauge ∧
               (∀ p : P.Sigma, ∀ v : SphereChart.E4,
                 v ∈ normalPlane P.Sigma P.iSigma p → ‖v‖ ≤ epsilonTube / 16 →
                   gauge (P.iSigma p + v) = angleInfinity p) ∧
               (∀ x : SphereChart.E4, x ∉ Csmall → gauge x = 0) ∧
             ∃ dSmooth : O → ℝ,
               ContMDiff 𝓘(ℝ,SphereChart.E4) 𝓘(ℝ) ∞ dSmooth ∧
               (∀ x : O, x.val ∈ Cprotect → dSmooth x = 0) ∧
             ∃ PsiRot : C(Z,Circle),
               (∀ x : Z, PsiRot x =
                 AddCircle.homeomorphCircle (show (1 : ℝ) ≠ 0 from one_ne_zero)
                   ((-gauge x.down.val : ℝ) : AddCircle (1 : ℝ)) * PsiSmooth x) ∧
             ∃ PsiSafe : C(Z,Circle),
               ContMDiff 𝓘(ℝ,SphereChart.E4) (𝓡 1) ∞
                 (fun x : O => PsiSafe (ULift.up x)) ∧
               (∀ x : Z, PsiSafe x =
                 AddCircle.homeomorphCircle (show (1 : ℝ) ≠ 0 from one_ne_zero)
                   ((dSmooth x.down - gauge x.down.val : ℝ) : AddCircle (1 : ℝ)) *
                     PsiSmooth x) ∧
               (∀ rv : (Set.Ioo (0 : ℝ) epsilonTube) × Y,
                 (rv.1 : ℝ) < rho → PsiSafe (Ejoint rv) =
                   AddCircle.homeomorphCircle (show (1 : ℝ) ≠ 0 from one_ne_zero)
                     ((-angleInfinity rv.2.val.1 : ℝ) : AddCircle (1 : ℝ)) * psi rv.2) ∧
               (∀ rv : (Set.Ioo (0 : ℝ) epsilonTube) × Y,
                 (rv.1 : ℝ) < rho →
                   (PsiSafe (Ejoint rv) = 1 ↔ rv.2.val.2 = nuInward rv.2.val.1)) ∧
               (∀ x : O, 1 ≤ ‖x.val‖ → PsiSafe (ULift.up x) ≠ 1) ∧
             ∃ Lsafe : C(ExteriorClosed,ℝ),
               (∀ x : ExteriorClosed,
                 AddCircle.homeomorphCircle (show (1 : ℝ) ≠ 0 from one_ne_zero)
                   (Lsafe x : AddCircle (1 : ℝ)) = PsiSafe (ULift.up x.val)) ∧
               (∀ x : ExteriorClosed,
                 -(63 / 64 : ℝ) < Lsafe x ∧ Lsafe x < -(1 / 64 : ℝ)) ∧
             ∃ homRotate : ContinuousMap.Homotopy PsiSmooth PsiRot,
               (∀ tx : I × Z, homRotate tx =
                 AddCircle.homeomorphCircle (show (1 : ℝ) ≠ 0 from one_ne_zero)
                   ((-(tx.1 : ℝ) * gauge tx.2.down.val : ℝ) : AddCircle (1 : ℝ)) *
                     PsiSmooth tx.2) ∧
             ∃ homSafe : ContinuousMap.Homotopy PsiRot PsiSafe,
               (∀ tx : I × Z, homSafe tx =
                 AddCircle.homeomorphCircle (show (1 : ℝ) ≠ 0 from one_ne_zero)
                   (((tx.1 : ℝ) * dSmooth tx.2.down : ℝ) : AddCircle (1 : ℝ)) *
                     PsiRot tx.2) ∧
               (∀ (t : I) (x : Z), x.down.val ∈ Cprotect → homSafe (t,x) = PsiRot x) ∧
               ∃ sigmaProtect : ℝ, 0 < sigmaProtect ∧ 2 * sigmaProtect < rho ∧
               let Csigma : Set SphereChart.E4 :=
                 (fun z : P.Sigma × SphereChart.E4 => P.iSigma z.1 + z.2) ''
                   {z : P.Sigma × SphereChart.E4 |
                     z.2 ∈ normalPlane P.Sigma P.iSigma z.1 ∧ ‖z.2‖ ≤ sigmaProtect}
               let Usigma : Set SphereChart.E4 :=
                 (fun z : P.Sigma × SphereChart.E4 => P.iSigma z.1 + z.2) ''
                   {z : P.Sigma × SphereChart.E4 |
                     z.2 ∈ normalPlane P.Sigma P.iSigma z.1 ∧ ‖z.2‖ < sigmaProtect}
               IsCompact Csigma ∧ IsClosed Csigma ∧ IsOpen Usigma ∧
               ∃ kappa : SphereChart.E4 → ℝ,
                 ContDiff ℝ ∞ kappa ∧ HasCompactSupport kappa ∧
                 tsupport kappa ⊆ {x : SphereChart.E4 | ‖x‖ < 1 ∧ x ∉ Csigma} ∧
                 (∀ x : SphereChart.E4, 1 ≤ ‖x‖ → kappa x = 0) ∧
                 (∀ x : SphereChart.E4, x ∈ Usigma → kappa x = 0) ∧
               ∃ PsiReg : C(Z,Circle),
                 ContMDiff 𝓘(ℝ,SphereChart.E4) (𝓡 1) ∞
                   (fun x : O => PsiReg (ULift.up x)) ∧
                 (∀ x : Z, PsiReg x =
                   AddCircle.homeomorphCircle (show (1 : ℝ) ≠ 0 from one_ne_zero)
                     ((-kappa x.down.val : ℝ) : AddCircle (1 : ℝ)) * PsiSafe x) ∧
                 (∀ x : Z, (1 ≤ ‖x.down.val‖ ∨ x.down.val ∈ Usigma) →
                   PsiReg x = PsiSafe x) ∧
                 (∀ rv : (Set.Ioo (0 : ℝ) epsilonTube) × Y,
                   (rv.1 : ℝ) < sigmaProtect → PsiReg (Ejoint rv) =
                     AddCircle.homeomorphCircle (show (1 : ℝ) ≠ 0 from one_ne_zero)
                       ((-angleInfinity rv.2.val.1 : ℝ) : AddCircle (1 : ℝ)) * psi rv.2) ∧
                 (∀ rv : (Set.Ioo (0 : ℝ) epsilonTube) × Y,
                   (rv.1 : ℝ) < sigmaProtect →
                     (PsiReg (Ejoint rv) = 1 ↔ rv.2.val.2 = nuInward rv.2.val.1)) ∧
                 (∀ x : O, 1 ≤ ‖x.val‖ → PsiReg (ULift.up x) ≠ 1) ∧
               ∃ homReg : ContinuousMap.Homotopy PsiSafe PsiReg,
                 (∀ tx : I × Z, homReg tx =
                   AddCircle.homeomorphCircle (show (1 : ℝ) ≠ 0 from one_ne_zero)
                     ((-(tx.1 : ℝ) * kappa tx.2.down.val : ℝ) : AddCircle (1 : ℝ)) *
                       PsiSafe tx.2) ∧
                 (∀ (t : I) (x : Z), (1 ≤ ‖x.down.val‖ ∨ x.down.val ∈ Usigma) →
                   homReg (t,x) = PsiSafe x) ∧
               ∃ (V : Set SphereChart.E4) (hV : IsOpen V) (hVO : V ⊆ P.Kᶜ),
                 (∀ x : O, PsiReg (ULift.up x) = 1 → x.val ∈ V) ∧
               ∃ fReg : SphereChart.E4 → ℝ,
                 ContDiffOn ℝ ∞ fReg V ∧
                 (∀ (x : SphereChart.E4) (hx : x ∈ V),
                   AddCircle.homeomorphCircle (show (1 : ℝ) ≠ 0 from one_ne_zero)
                     (fReg x : AddCircle (1 : ℝ)) =
                       PsiReg (ULift.up (⟨x,hVO hx⟩ : O))) ∧
                 (∀ x : SphereChart.E4, x ∈ V → |fReg x| < (1/4 : ℝ)) ∧
                 (∀ (x : SphereChart.E4) (hx : x ∈ V),
                   fReg x = 0 ↔ PsiReg (ULift.up (⟨x,hVO hx⟩ : O)) = 1) ∧
                 (∀ x : SphereChart.E4, x ∈ V → fReg x = 0 →
                   fderiv ℝ fReg x ≠ 0) ∧
                 let S : Set SphereChart.E4 :=
                   P.K ∪ {x : SphereChart.E4 | ∃ hx : x ∉ P.K,
                     PsiReg (ULift.up (⟨x,hx⟩ : {x : SphereChart.E4 // x ∉ P.K})) = 1}
                 let W : Type u := ULift.{u} ↥S
                 let incl : W → SphereChart.E4 := fun w => w.down.val
                 IsClosed S ∧ IsCompact S ∧
                 S ⊆ Metric.closedBall (0 : SphereChart.E4) 1 ∧
                 CompactSpace W ∧ _root_.Topology.IsEmbedding incl ∧
                 ∃ csW : ChartedSpace (EuclideanHalfSpace 3) W,
                   letI : ChartedSpace (EuclideanHalfSpace 3) W := csW
                   IsManifold (𝓡∂ 3) ∞ W ∧
                   ContMDiff (𝓡∂ 3) 𝓘(ℝ,SphereChart.E4) ∞ incl ∧
                   (∀ p : W, Function.Injective
                     (mfderiv (𝓡∂ 3) 𝓘(ℝ,SphereChart.E4) incl p)) ∧
                   ModelWithCorners.boundary («I» := (𝓡∂ 3)) W =
                     {w : W | incl w ∈ P.K} ∧
                   ∃ b : P.Sigma ≃ₜ ↥(ModelWithCorners.boundary («I» := (𝓡∂ 3)) W),
                     (∀ p : P.Sigma, incl (b p).val = P.iSigma p) ∧
                     ∃ A : W → (SphereChart.E4 →L[ℝ] ℝ),
                       Continuous A ∧ (∀ w : W, A w ≠ 0) ∧
                       (∀ w : W, (A w).comp
                         (mfderiv (𝓡∂ 3) 𝓘(ℝ,SphereChart.E4) incl w) = 0) ∧
                       ∀ p : P.Sigma,
                         0 < A ((b p).val) (quarterTurn p (nuInward p))
) := by
  classical
  intro e c m hm h2 w P
  run_tac do
    let err ← IO.getStderr
    err.putStrLn "M545 stage public-start"
    err.flush
  have hParent :=
    Task0304ActualCompactPageImmersion.ball_safe_packet_actual_compact_page_immersion
      e c m hm h2 w P
  rcases hParent with ⟨cSigma,hParent⟩
  letI : ChartedSpace Plane P.Sigma := cSigma
  refine ⟨cSigma,?_⟩
  rcases hParent with ⟨hM,hParent⟩
  letI : IsManifold (𝓡 2) ∞ P.Sigma := hM
  refine ⟨hM,?_⟩
  rcases hParent with ⟨hiSmooth,hiImm,C,hCover,hMax,hPositive,A,hZero,hAgree,mu,F,hParent⟩
  refine ⟨hiSmooth,hiImm,C,hCover,hMax,hPositive,A,hZero,?_⟩
  refine ⟨hAgree,mu,F,?_⟩
  rcases hParent with ⟨hEarlier,oN,quarterTurn,R,Ru,hActions,hDeltaC,hSign,muG,G,hG,hMuG,hKer,hGAll,hLocal,epsilonTube,hParent⟩
  refine ⟨hEarlier,oN,quarterTurn,R,Ru,hActions,hDeltaC,hSign,?_⟩
  refine ⟨muG,G,hG,hMuG,hKer,hGAll,hLocal,epsilonTube,?_⟩
  rcases hParent with ⟨hEpsilonTube,hU,H,hForward,hPi,hNu,hCoordinates,hZeroSection,hOffRange,hOffK,hTimeContinuous,hTimeZero,hTimeAdd,hTimeOne,hRadius,E,hParent⟩
  refine ⟨hEpsilonTube,hU,H,hForward,hPi,hNu,hCoordinates,hZeroSection,?_⟩
  refine ⟨hOffRange,hOffK,hTimeContinuous,hTimeZero,hTimeAdd,hTimeOne,hRadius,E,?_⟩
  rcases hParent with ⟨hE,hDegree,Q,g,hCorrection,hEquiv,s0,hs0,hGZero,sInfinity,hsInfinity,hNormalInfinity,hApproxInfinity,hTauSmooth,hTauNormal,hPointBasis,hParent⟩
  refine ⟨hE,hDegree,Q,g,hCorrection,hEquiv,s0,hs0,?_⟩
  refine ⟨hGZero,sInfinity,hsInfinity,hNormalInfinity,hApproxInfinity,hTauSmooth,hTauNormal,hPointBasis,?_⟩
  rcases hParent with ⟨unitNu,hUnitNu,b,hbUnit,psi,hPsi,phi,hPhi,hPhiZero,hPhiEquiv,hPhaseCompare,Ejoint,hJointFormula,hAnchor,Djoint,hJointCompare,hParent⟩
  refine ⟨unitNu,hUnitNu,b,hbUnit,psi,hPsi,phi,hPhi,?_⟩
  refine ⟨hPhiZero,hPhiEquiv,hPhaseCompare,Ejoint,hJointFormula,hAnchor,Djoint,hJointCompare,?_⟩
  rcases hParent with ⟨hCarrierCompact,hCarrierClosed,hCarrierSubset,B,hBzero,hBradial,Gpolar,hGpolar,hGpolarOutside,hom,hHom,hNear,PsiPolar,hPsiPolar,hNearPsi,hClosedK,hParent⟩
  refine ⟨hCarrierCompact,hCarrierClosed,hCarrierSubset,B,hBzero,hBradial,Gpolar,hGpolar,?_⟩
  refine ⟨hGpolarOutside,hom,hHom,hNear,PsiPolar,hPsiPolar,hNearPsi,hClosedK,?_⟩
  rcases hParent with ⟨hCcompact,hCclosed,hCsubset,hSclosed,hNopen,hSN,hNS,hNearSmooth,aComplex,haSmooth,haClose,haEq,haNZ,PsiSmooth,hPsiSmooth,hPsiNorm,hParent⟩
  refine ⟨hCcompact,hCclosed,hCsubset,hSclosed,hNopen,hSN,hNS,hNearSmooth,?_⟩
  refine ⟨aComplex,haSmooth,haClose,haEq,haNZ,PsiSmooth,hPsiSmooth,hPsiNorm,?_⟩
  rcases hParent with ⟨hPsiEq,hNearSmoothPsi,homSmooth,hHomLiteral,hHomFixed,outIncl,hOutIncl,L,hL,push,hPush,angleInfinity,hAngleSmooth,hAngleContact,hNuSmooth,hNuNormal,hParent⟩
  refine ⟨hPsiEq,hNearSmoothPsi,homSmooth,hHomLiteral,hHomFixed,outIncl,hOutIncl,L,?_⟩
  refine ⟨hL,push,hPush,angleInfinity,hAngleSmooth,hAngleContact,hNuSmooth,hNuNormal,?_⟩
  rcases hParent with ⟨hNuInward,delta,hDeltaPos,hDeltaQuarter,hPage,Lbar,hLbar,hLbarAgree,Mbar,hMbar,hMbarFixed,rho,hRho,hRhoDelta,hRhoEps,gauge,hParent⟩
  refine ⟨hNuInward,delta,hDeltaPos,hDeltaQuarter,hPage,Lbar,hLbar,hLbarAgree,?_⟩
  refine ⟨Mbar,hMbar,hMbarFixed,rho,hRho,hRhoDelta,hRhoEps,gauge,?_⟩
  rcases hParent with ⟨hGaugeSmooth,hGaugePoint,hGaugeOutside,dSmooth,hDSmooth,hDprotect,PsiRot,hPsiRotLiteral,PsiSafe,hSafeSmooth,hSafeLiteral,hSafeGerm,hSafeRay,hAvoid,Lsafe,hLsafePhase,hParent⟩
  refine ⟨hGaugeSmooth,hGaugePoint,hGaugeOutside,dSmooth,hDSmooth,hDprotect,PsiRot,hPsiRotLiteral,?_⟩
  refine ⟨PsiSafe,hSafeSmooth,hSafeLiteral,hSafeGerm,hSafeRay,hAvoid,Lsafe,hLsafePhase,?_⟩
  rcases hParent with ⟨hSafeSheet,homRotate,hHomRotateLiteral,homSafe,hHomSafeLiteral,hHomSafeFixed,
    sigmaProtect,hSigma,hTwoSigma,hCsigma,hCsigmaClosed,hUsigma,kappa,hKappa,hKappaCompact,
    hKappaSupport,hParent⟩
  refine ⟨hSafeSheet,homRotate,hHomRotateLiteral,homSafe,hHomSafeLiteral,hHomSafeFixed,sigmaProtect,hSigma,?_⟩
  refine ⟨hTwoSigma,hCsigma,hCsigmaClosed,hUsigma,kappa,hKappa,hKappaCompact,hKappaSupport,?_⟩
  rcases hParent with ⟨hKappaExterior,hKappaProtected,PsiReg,hRegSmooth,hRegLiteral,hRegFixed,
    hRegGerm,hRegRay,hRegAvoid,homReg,hHomRegLiteral,hHomRegFixed,V,hV,hVO,hFibre,hParent⟩
  refine ⟨hKappaExterior,hKappaProtected,PsiReg,hRegSmooth,hRegLiteral,hRegFixed,hRegGerm,hRegRay,?_⟩
  refine ⟨hRegAvoid,homReg,hHomRegLiteral,hHomRegFixed,V,hV,hVO,hFibre,?_⟩
  rcases hParent with ⟨fReg,hfReg,hfPhase,hfBound,hZeroiff,hRegDf,hParent⟩
  refine ⟨fReg,hfReg,hfPhase,hfBound,hZeroiff,hRegDf,?_⟩
  as_aux_lemma =>
    run_tac do
      let err ← IO.getStderr
      err.putStrLn "M545 stage page-tail-start"
      err.flush
    let S : Set SphereChart.E4 := P.K ∪ {x : SphereChart.E4 | ∃ hx : x ∉ P.K,
      PsiReg (ULift.up (⟨x,hx⟩ : {x : SphereChart.E4 // x ∉ P.K})) = 1}
    let W : Type u := ULift.{u} ↥S
    let incl : W → SphereChart.E4 := fun w => w.down.val
    rcases hParent with ⟨hClosedPage,hCompactPage,hBallPage,hCompactW,hEmbeddingW,csW,hParent⟩
    letI : ChartedSpace (EuclideanHalfSpace 3) W := csW
    refine ⟨hClosedPage,hCompactPage,hBallPage,hCompactW,hEmbeddingW,csW,?_⟩
    rcases hParent with ⟨hManifoldW,hSmoothIncl,hImmersionW,hBoundaryW,boundaryMap,hBoundaryMap⟩
    letI : IsManifold (𝓡∂ 3) ∞ W := hManifoldW
    letI : CompactSpace W := hCompactW
    refine ⟨hManifoldW,hSmoothIncl,hImmersionW,hBoundaryW,boundaryMap,?_⟩
    refine ⟨hBoundaryMap,?_⟩
    let Nt := normalTotalSpace P.Sigma P.iSigma
    let T : Nt → SphereChart.E4 := fun z => P.iSigma z.val.1 + z.val.2
    let D : Set Nt := {z | ‖z.val.2‖ < epsilonTube}
    let U : TopologicalSpace.Opens SphereChart.E4 := ⟨T '' D,hU⟩
    let O : TopologicalSpace.Opens SphereChart.E4 := ⟨P.Kᶜ,hClosedK.isOpen_compl⟩
    have hSigmaEps : sigmaProtect < epsilonTube := by
      have hrho : rho < epsilonTube := by linarith
      linarith
    have hRange : Set.range P.iSigma = P.K := by
      ext x
      constructor
      · rintro ⟨p,rfl⟩
        exact p.down.property
      · intro hx
        exact ⟨ULift.up (⟨x,hx⟩ : ↥P.K),rfl⟩
    have hKCompact : IsCompact P.K :=
      hCompactPage.of_isClosed_subset hClosedK (fun _ hx => Or.inl hx)
    let B0 := actualRetainedPhaseFieldsFromOriginalTuple P.Sigma
      P.iSigma sInfinity quarterTurn angleInfinity P.K epsilonTube sigmaProtect hSigmaEps
      psi Ejoint PsiReg hNuSmooth hNuNormal hPsi hJointFormula hRegGerm hRegRay
      V hV hVO (fun x hx => hFibre (⟨x.val,x.property⟩ : O) hx)
      fReg (fun x hx => hfPhase x hx) hfBound
    let B : RetainedPhaseFields P.Sigma := { B0 with K := P.K, PsiReg := PsiReg }
    run_tac do
      let err ← IO.getStderr
      err.putStrLn "M545 stage retained-fields-built"
      err.flush
    have hFin : ∀ p : P.Sigma, Module.finrank ℝ (B.N p) = 2 := by
      intro p
      exact Task0304ActualPacketNormalPlanes.normalPlane_finrank P.Sigma P.iSigma p (hiImm p)
    let G : RetainedGeometry (𝓡 2) B := actualRetainedGeometryFromActualFields B
      U H hForward hSigma hKCompact hRange hfReg hZeroiff hRegDf hPi hNu
      hsInfinity hTauSmooth hNuSmooth oN quarterTurn hPointBasis
      (fun p F hF => hActions.2.2.1 p F hF) hFin
    run_tac do
      let err ← IO.getStderr
      err.putStrLn "M545 stage geometry-built"
      err.flush
    letI : ChartedSpace (EuclideanHalfSpace 3) (ActualW B) := csW
    letI : IsManifold (𝓡∂ 3) ∞ (ActualW B) := hManifoldW
    letI : CompactSpace (ActualW B) := hCompactW
    have hPhys : ContMDiff (𝓡∂ 3) 𝓘(ℝ,SphereChart.E4) ∞ (physical B) := by
      exact hSmoothIncl
    run_tac do
      let err ← IO.getStderr
      err.putStrLn "M545 stage same-cs-physical-smooth"
      err.flush
    obtain ⟨alpha,hAlphaCont,hAlphaNZ,hAlphaAnn,hAlphaPositive⟩ :=
      actual_global_page_conormal (𝓡 2) B G hPhys
    run_tac do
      let err ← IO.getStderr
      err.putStrLn "M545 stage global-conormal-built"
      err.flush
    refine ⟨alpha,hAlphaCont,hAlphaNZ,hAlphaAnn,?_⟩
    intro p
    exact hAlphaPositive p ((boundaryMap p).val) (hBoundaryMap p)

run_elab do
  let err ← IO.getStderr
  err.putStrLn "M545 stage public-command-complete"
  err.flush

end KnotHolonomy.ProofExecution20261021.Task0304ActualCompactPageCoorientation
