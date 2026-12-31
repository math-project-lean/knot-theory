import KnotHolonomy.ProofExecution20261113.OriginalBoundarySignedHolonomyAtomHasItsActualBanachDerivative

/-! The Banach inverse step for the native disk-field Volterra identity.
The public native assembly must produce that identity on the original transport;
this abstract helper does not assert it. -/
noncomputable section
open Set Filter Topology
open scoped ContDiff

namespace KnotHolonomy.ProofExecution20261113.OriginalBoundaryDiskTransportHasItsActualBanachSmoothness

section Resolvent
variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Left inversion is in the actual continuous-linear endomorphism algebra. -/
theorem frozen_resolvent_apply [CompleteSpace Y]
    (K : X →L[ℝ] (Y →L[ℝ] Y)) (h : X) (y₀ y₁ : Y)
    (he : y₁ - y₀ = K h y₁) (hs : ‖K h‖ < 1) :
    y₁ = Ring.inverse (1 - K h) y₀ := by
  let T : Y →L[ℝ] Y := 1 - K h
  have hT : IsUnit T := isUnit_one_sub_of_norm_lt_one (x := K h) hs
  have hEq : T y₁ = y₀ := by
    change y₁ - K h y₁ = y₀
    rw [← he]
    abel
  have hInv : Ring.inverse T * T = 1 := Ring.inverse_mul_cancel T hT
  calc
    y₁ = (Ring.inverse T * T) y₁ := by simp only [hInv, ContinuousLinearMap.one_apply]
    _ = Ring.inverse T (T y₁) := rfl
    _ = Ring.inverse T y₀ := congrArg (fun y => Ring.inverse T y) hEq

/-- Local smoothness requires exact neighboring identities, not merely
pointwise-in-disk smoothness or continuity of moving evaluation operators. -/
theorem frozen_resolvent_contDiffAt [CompleteSpace Y]
    (F : X → Y) (u : X) (K : X →L[ℝ] (Y →L[ℝ] Y))
    (hF : ∀ h : X, F (u+h) - F u = K h (F (u+h))) :
    ContDiffAt ℝ ∞ F u := by
  let T : X → (Y →L[ℝ] Y) := fun v => 1 - K (v-u)
  have hT : T u = 1 := by simp [T]
  have hTa : ContDiffAt ℝ ∞ T u := by
    have hShift : ContDiffAt ℝ ∞ (fun v : X => v-u) u :=
      contDiffAt_id.sub contDiffAt_const
    exact contDiffAt_const.sub (K.contDiff.contDiffAt.comp u hShift)
  have hi : ContDiffAt ℝ ∞ Ring.inverse (T u) := by
    rw [hT]
    exact contDiffAt_ringInverse (R := Y →L[ℝ] Y) ℝ (1 : (Y →L[ℝ] Y)ˣ)
  have hCandidate : ContDiffAt ℝ ∞ (fun v : X => Ring.inverse (T v) (F u)) u :=
    (hi.comp u hTa).clm_apply (contDiffAt_const (c := F u))
  have hOpen : IsOpen {v : X | ‖K (v-u)‖ < (1 : ℝ)} :=
    isOpen_lt (K.continuous.comp (continuous_id.sub continuous_const)).norm continuous_const
  have hu : u ∈ {v : X | ‖K (v-u)‖ < (1 : ℝ)} := by
    change ‖K (u-u)‖ < (1 : ℝ)
    rw [sub_self, map_zero, norm_zero]
    norm_num
  apply hCandidate.congr_of_eventuallyEq
  filter_upwards [hOpen.mem_nhds hu] with v hv
  change F v = Ring.inverse (1-K (v-u)) (F u)
  have huv : u+(v-u) = v := by abel
  have hh : F v - F u = K (v-u) (F v) := by
    simpa only [huv] using hF (v-u)
  exact frozen_resolvent_apply K (v-u) (F u) (F v) hh hv

end Resolvent

end KnotHolonomy.ProofExecution20261113.OriginalBoundaryDiskTransportHasItsActualBanachSmoothness

open scoped ContDiff
namespace KnotHolonomy.ProofExecution20261113.OriginalBoundaryDiskTransportHasItsActualBanachSmoothness

example :
  ∀ {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    (K : X →L[ℝ] (Y →L[ℝ] Y)) (h : X) (v w : Y),
    w - v = K h w → ‖K h‖ < 1 → w = Ring.inverse (1 - K h) v := @frozen_resolvent_apply

example :
  ∀ {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    (F : X → Y) (u : X) (K : X →L[ℝ] (Y →L[ℝ] Y)),
    (∀ h : X, F (u+h) - F u = K h (F (u+h))) → ContDiffAt ℝ ∞ F u := @frozen_resolvent_contDiffAt

#print axioms frozen_resolvent_apply
#print axioms frozen_resolvent_contDiffAt
end KnotHolonomy.ProofExecution20261113.OriginalBoundaryDiskTransportHasItsActualBanachSmoothness

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option debug.skipKernelTC false

open scoped Matrix Matrix.Norms.Elementwise unitInterval ContDiff Manifold
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development.BoundaryTransport
open KnotHolonomy.Dots.Development.FlatCorrespondence
open KnotHolonomy.Dots.Development.HolonomyPerturbation
open KnotHolonomy.ProofExecution20261113.OriginalSignedNativeTransportDuhamel
open KnotHolonomy.ProofExecution20261113.OriginalBoundarySignedHolonomyAtomHasItsActualBanachDerivative
attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology

open private actual_su2_norm_le_one from
  KnotHolonomy.ProofExecution20261113.OriginalBoundaryIntrinsicGeneratorHasItsActualAmbientClassDerivative
open private actual_mul_norm_le_two actual_adjoint_norm_le from
  KnotHolonomy.ProofExecution20261113.OriginalBoundaryGlobalSobolevPerturbationExtension

namespace KnotHolonomy.ProofExecution20261113.OriginalBoundaryDiskTransportHasItsActualBanachSmoothness

/-- Continuous in the disk coordinate with values in the entire compact native
time path. The norm is the genuine uniform norm over both inputs. -/
abbrev NativeDiskTransportField := C(ClosedAtomDisk, MatrixTimePath)

private instance nativeClosedAtomDiskCompact : CompactSpace ClosedAtomDisk := by
  change CompactSpace {z : ℂ // ‖z‖ ≤ 1}
  have he : {z : ℂ | ‖z‖ ≤ 1} = Metric.closedBall (0 : ℂ) 1 := by
    ext z
    simp [Metric.mem_closedBall,dist_zero_right]
  exact isCompact_iff_compactSpace.mp
    (Eq.mpr (congrArg (fun s : Set ℂ => IsCompact s) he) (isCompact_closedBall (0 : ℂ) 1))

private instance nativeDiskEndomorphismHasItsActualOpNorm :
    Norm (NativeDiskTransportField →L[ℝ] NativeDiskTransportField) :=
  ContinuousLinearMap.hasOpNorm (E := NativeDiskTransportField) (F := NativeDiskTransportField)
    (σ₁₂ := RingHom.id ℝ)

section DiskOperations
local notation "Y" => NativeDiskTransportField

example : NormedAddCommGroup Y := inferInstance
example : NormedSpace ℝ Y := inferInstance
example : Norm (Y →L[ℝ] Y) := inferInstance
example : CompleteSpace Y := inferInstance

def diskPathProduct (f g : Y) : Y :=
  ⟨fun z => matrixPathApply (matrixMultiplicationPathCLM (f z)) (g z),
    (matrixPathApplyCLM.continuous.comp
      (matrixMultiplicationPathCLM.continuous.comp f.continuous)).clm_apply g.continuous⟩

@[simp] theorem diskPathProduct_apply (f g : Y) (z : ClosedAtomDisk) (t : I) :
    diskPathProduct f g z t = f z t * g z t := rfl

theorem diskPathProduct_norm_le (f g : Y) :
    ‖diskPathProduct f g‖ ≤ 2 * ‖f‖ * ‖g‖ := by
  apply (ContinuousMap.norm_le _ (by positivity : 0 ≤ 2 * ‖f‖ * ‖g‖)).2
  intro z
  apply (ContinuousMap.norm_le _ (by positivity : 0 ≤ 2 * ‖f‖ * ‖g‖)).2
  intro t
  rw [diskPathProduct_apply]
  exact (actual_mul_norm_le_two _ _).trans <| mul_le_mul
    (mul_le_mul_of_nonneg_left (((f z).norm_coe_le_norm t).trans (f.norm_coe_le_norm z))
      (by norm_num))
    (((g z).norm_coe_le_norm t).trans (g.norm_coe_le_norm z)) (norm_nonneg _) (by positivity)

private def diskPathProductLinear : Y →ₗ[ℝ] (Y →ₗ[ℝ] Y) where
  toFun f :=
    { toFun := diskPathProduct f
      map_add' := by
        intro g h
        apply ContinuousMap.ext; intro z
        apply ContinuousMap.ext; intro t
        change f z t * (g z t + h z t) = f z t * g z t + f z t * h z t
        exact mul_add _ _ _
      map_smul' := by
        intro a g
        apply ContinuousMap.ext; intro z
        apply ContinuousMap.ext; intro t
        change f z t * (a • g z t) = a • (f z t * g z t)
        exact Matrix.mul_smul _ _ _ }
  map_add' f g := by
    apply LinearMap.ext; intro h
    apply ContinuousMap.ext; intro z
    apply ContinuousMap.ext; intro t
    change (f z t + g z t) * h z t = f z t * h z t + g z t * h z t
    exact add_mul _ _ _
  map_smul' a f := by
    apply LinearMap.ext; intro g
    apply ContinuousMap.ext; intro z
    apply ContinuousMap.ext; intro t
    change (a • f z t) * g z t = a • (f z t * g z t)
    exact Matrix.smul_mul _ _ _

def diskPathProductCLM : Y →L[ℝ] (Y →L[ℝ] Y) :=
  LinearMap.mkContinuous₂ (𝕜 := ℝ) (𝕜₂ := ℝ) (𝕜₃ := ℝ) (E := Y) (F := Y) (G := Y)
    (σ₁₃ := RingHom.id ℝ) (σ₂₃ := RingHom.id ℝ) diskPathProductLinear 2 diskPathProduct_norm_le

@[simp] theorem diskPathProductCLM_apply (f g : Y) (z : ClosedAtomDisk) (t : I) :
    diskPathProductCLM f g z t = f z t * g z t := rfl

def diskTimePrimitive : Y →L[ℝ] Y :=
  ContinuousLinearMap.compLeftContinuous ℝ ClosedAtomDisk matrixTimePrimitiveCLM

@[simp] theorem diskTimePrimitive_apply (f : Y) (z : ClosedAtomDisk) :
    diskTimePrimitive f z = matrixTimePrimitive (f z) := rfl

theorem diskTimePrimitive_norm_le (f : Y) : ‖diskTimePrimitive f‖ ≤ ‖f‖ := by
  apply (ContinuousMap.norm_le (diskTimePrimitive f) (norm_nonneg f)).2
  intro z
  rw [diskTimePrimitive_apply]
  exact (matrixTimePrimitive_norm_le (f z)).trans (f.norm_coe_le_norm z)

def frozenDiskVolterra (U A : Y) : Y →L[ℝ] (Y →L[ℝ] Y) :=
  let left := (diskPathProductCLM U).comp
    (diskTimePrimitive.comp (diskPathProductCLM A))
  Neg.neg ((ContinuousLinearMap.compL ℝ Y Y Y left).comp diskPathProductCLM)

@[simp] theorem frozenDiskVolterra_apply (U A D W : Y) :
    frozenDiskVolterra U A D W =
      -(diskPathProduct U (diskTimePrimitive (diskPathProduct A (diskPathProduct D W)))) := rfl

theorem frozenDiskVolterra_norm_apply_le (U A D : Y) (hU : ‖U‖ ≤ 1) (hA : ‖A‖ ≤ 1) :
    ‖frozenDiskVolterra U A D‖ ≤ 8 * ‖D‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro W
  rw [frozenDiskVolterra_apply]
  let X := diskPathProduct A (diskPathProduct D W)
  have h1 : ‖diskPathProduct D W‖ ≤ 2 * ‖D‖ * ‖W‖ := diskPathProduct_norm_le D W
  have h2 : ‖X‖ ≤ 4 * ‖D‖ * ‖W‖ := by
    calc
      _ ≤ 2 * ‖A‖ * ‖diskPathProduct D W‖ := diskPathProduct_norm_le _ _
      _ ≤ 2 * 1 * (2 * ‖D‖ * ‖W‖) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hA (by norm_num)) h1
          (norm_nonneg (diskPathProduct D W)) (by norm_num)
      _ = _ := by ring
  have h3 : ‖diskTimePrimitive X‖ ≤ 4 * ‖D‖ * ‖W‖ :=
    (diskTimePrimitive_norm_le X).trans h2
  calc
    ‖-(diskPathProduct U (diskTimePrimitive X))‖ = ‖diskPathProduct U (diskTimePrimitive X)‖ :=
      norm_neg (diskPathProduct U (diskTimePrimitive X) : Y)
    _ ≤ 2 * ‖U‖ * ‖diskTimePrimitive X‖ := diskPathProduct_norm_le _ _
    _ ≤ 2 * 1 * (4 * ‖D‖ * ‖W‖) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hU (by norm_num)) h3 (norm_nonneg (diskTimePrimitive X)) (by norm_num)
    _ = _ := by ring

/-- The restriction map is bounded for the entire disk, not an operator-norm
continuity claim about varying single-point evaluations. -/
private def jointDiskCoefficientSlicesLinear :
    C(ClosedAtomDisk × I, Matrix2) →ₗ[ℝ] Y where
  toFun f := ⟨fun z => actualAtomDiskSlice z f, by
    apply ContinuousMap.continuous_of_continuous_uncurry
    exact f.continuous⟩
  map_add' := by
    intro f g
    apply ContinuousMap.ext; intro z; apply ContinuousMap.ext; intro t; rfl
  map_smul' := by
    intro a f
    apply ContinuousMap.ext; intro z; apply ContinuousMap.ext; intro t; rfl

private theorem jointDiskCoefficientSlicesLinear_norm_le (f : C(ClosedAtomDisk × I, Matrix2)) :
    ‖jointDiskCoefficientSlicesLinear f‖ ≤ ‖f‖ := by
  apply (ContinuousMap.norm_le (jointDiskCoefficientSlicesLinear f) (norm_nonneg f)).2
  intro z
  apply (ContinuousMap.norm_le (jointDiskCoefficientSlicesLinear f z) (norm_nonneg f)).2
  intro t
  change ‖f (z,t)‖ ≤ ‖f‖
  exact f.norm_coe_le_norm (z,t)

def jointDiskCoefficientSlices :
    C(ClosedAtomDisk × I, Matrix2) →L[ℝ] Y where
  toLinearMap := jointDiskCoefficientSlicesLinear
  cont := by
    change Continuous (fun f : C(ClosedAtomDisk × I, Matrix2) => jointDiskCoefficientSlicesLinear f)
    apply ContinuousMap.continuous_of_continuous_uncurry
    apply ContinuousMap.continuous_of_continuous_uncurry
    change Continuous (fun x : (C(ClosedAtomDisk × I, Matrix2) × ClosedAtomDisk) × I =>
      x.1.1 (x.1.2,x.2))
    have hg : Continuous (fun x : (C(ClosedAtomDisk × I, Matrix2) × ClosedAtomDisk) × I =>
        (x.1.1,(x.1.2,x.2))) :=
      continuous_fst.fst.prodMk (continuous_fst.snd.prodMk continuous_snd)
    exact continuous_eval.comp hg

@[simp] theorem jointDiskCoefficientSlices_apply
    (f : C(ClosedAtomDisk × I, Matrix2)) (z : ClosedAtomDisk) :
    jointDiskCoefficientSlices f z = actualAtomDiskSlice z f := rfl

theorem jointDiskCoefficientSlices_norm_le (f : C(ClosedAtomDisk × I, Matrix2)) :
    ‖jointDiskCoefficientSlices f‖ ≤ ‖f‖ :=
  jointDiskCoefficientSlicesLinear_norm_le f

end DiskOperations

end KnotHolonomy.ProofExecution20261113.OriginalBoundaryDiskTransportHasItsActualBanachSmoothness

namespace KnotHolonomy.ProofExecution20261113.OriginalBoundaryDiskTransportHasItsActualBanachSmoothness
example : (∀ (F G : NativeDiskTransportField) (z : ClosedAtomDisk) (t : I),
      diskPathProductCLM F G z t = F z t * G z t) ∧
    (∀ (F : NativeDiskTransportField) z, diskTimePrimitive F z = matrixTimePrimitive (F z)) ∧
    (∀ (F : C(ClosedAtomDisk × I, Matrix2)) z, jointDiskCoefficientSlices F z = actualAtomDiskSlice z F) ∧
    (∀ (F : C(ClosedAtomDisk × I, Matrix2)), ‖jointDiskCoefficientSlices F‖ ≤ ‖F‖) :=
  ⟨diskPathProductCLM_apply,diskTimePrimitive_apply,jointDiskCoefficientSlices_apply,jointDiskCoefficientSlices_norm_le⟩
example : ∀ (U A D : NativeDiskTransportField), ‖U‖ ≤ 1 → ‖A‖ ≤ 1 →
    ‖frozenDiskVolterra U A D‖ ≤ 8 * ‖D‖ ∧
    ∀ (V : NativeDiskTransportField), frozenDiskVolterra U A D V =
      -(diskPathProduct U (diskTimePrimitive (diskPathProduct A (diskPathProduct D V)))) :=
  fun U A D hU hA => ⟨frozenDiskVolterra_norm_apply_le U A D hU hA,frozenDiskVolterra_apply U A D⟩
#print axioms diskPathProductCLM_apply
#print axioms diskTimePrimitive_apply
#print axioms frozenDiskVolterra_apply
#print axioms frozenDiskVolterra_norm_apply_le
#print axioms jointDiskCoefficientSlices_norm_le
end KnotHolonomy.ProofExecution20261113.OriginalBoundaryDiskTransportHasItsActualBanachSmoothness

open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.FullContracts20261013.FloerPerturbations
open KnotHolonomy.FullContracts20261013.FloerGeometricContracts
open KnotHolonomy.ProofExecution20261113.OriginalBoundaryIntrinsicGeneratorHasItsActualJointCoefficientPaths
open KnotHolonomy.ProofExecution20261113.OriginalBoundaryIntrinsicGeneratorHasItsActualIntegratedSecondVariation

open private actualCompactTransportAdjoint_dist_le from
  KnotHolonomy.ProofExecution20261113.OriginalBoundarySignedHolonomyAtomHasItsActualBanachDerivative

namespace KnotHolonomy.ProofExecution20261113.OriginalBoundaryDiskTransportHasItsActualBanachSmoothness

section GenuineDisk
variable (K : Representative) (n ell : ℕ) (hn : 0 < (n : ℝ)) (R : SmoothConnection K)
  (k : ℕ) (g : IntrinsicGenerator K)
local notation "Y" => NativeDiskTransportField
variable (L : Fin g.arity → (BanachConfiguration K n ell hn.ne' R k) →L[ℝ] C(ClosedAtomDisk × I, Matrix2))
variable (hSu : ∀ (u : (BanachConfiguration K n ell hn.ne' R k)) j z t, actualCompletedDiskCoefficient n ell hn R k g L u j z t ∈ su2)
variable (hBc : ∀ (u : (BanachConfiguration K n ell hn.ne' R k)) j, Continuous (actualCompletedDiskCoefficient n ell hn R k g L u j))

/-- This is the native entire original compact time path, at every disk point
and every actual loop. There is no separate subdivision choice by disk point. -/
def nativeCompletedTransportField (u : (BanachConfiguration K n ell hn.ne' R k)) (j : Fin g.arity) : Y :=
  ⟨fun z => actualCompactTransport (actualCompletedDiskCoefficient n ell hn R k g L u j z)
    (hSu u j z),
    actualCompactTransport_continuous_of_coefficients
      (actualCompletedDiskCoefficient n ell hn R k g L u j) (hSu u j) (hBc u j)⟩

@[simp] theorem nativeCompletedTransportField_apply (u : (BanachConfiguration K n ell hn.ne' R k)) (j : Fin g.arity)
    (z : ClosedAtomDisk) (t : I) :
    nativeCompletedTransportField K n ell hn R k g L hSu hBc u j z t =
      nonflatMatrixTransport (actualCompletedDiskCoefficient n ell hn R k g L u j z)
        (hSu u j z) (t : ℝ) := rfl

private def nativeCompletedAdjointField (u : (BanachConfiguration K n ell hn.ne' R k)) (j : Fin g.arity) : Y :=
  ⟨fun z => actualCompactTransportAdjoint (actualCompletedDiskCoefficient n ell hn R k g L u j z)
    (hSu u j z), by
    have hc : Continuous (fun z => actualCompactTransport
        (actualCompletedDiskCoefficient n ell hn R k g L u j z) (hSu u j z)) :=
      actualCompactTransport_continuous_of_coefficients
        (actualCompletedDiskCoefficient n ell hn R k g L u j) (hSu u j) (hBc u j)
    apply Metric.continuous_iff.mpr
    intro z ε hε
    obtain ⟨δ,hδ,h⟩ := Metric.continuous_iff.mp hc z ε hε
    exact ⟨δ,hδ,fun w hw =>
      (actualCompactTransportAdjoint_dist_le (hSu u j w) (hSu u j z)).trans_lt (h w hw)⟩⟩

private theorem nativeCompletedTransportField_norm_le (u : (BanachConfiguration K n ell hn.ne' R k)) (j : Fin g.arity) :
    ‖nativeCompletedTransportField K n ell hn R k g L hSu hBc u j‖ ≤ 1 := by
  apply (ContinuousMap.norm_le _ (by norm_num : (0 : ℝ) ≤ 1)).2
  intro z
  apply (ContinuousMap.norm_le _ (by norm_num : (0 : ℝ) ≤ 1)).2
  intro t
  rw [nativeCompletedTransportField_apply]
  exact actual_su2_norm_le_one
    ⟨_,nonflatMatrixTransport_mem_SU2 (actualCompletedDiskCoefficient n ell hn R k g L u j z)
      (hSu u j z) t.property⟩

private theorem nativeCompletedAdjointField_norm_le (u : (BanachConfiguration K n ell hn.ne' R k)) (j : Fin g.arity) :
    ‖nativeCompletedAdjointField K n ell hn R k g L hSu hBc u j‖ ≤ 1 := by
  apply (ContinuousMap.norm_le _ (by norm_num : (0 : ℝ) ≤ 1)).2
  intro z
  apply (ContinuousMap.norm_le _ (by norm_num : (0 : ℝ) ≤ 1)).2
  intro t
  let U := nativeCompletedTransportField K n ell hn R k g L hSu hBc u j
  change ‖(U z t)ᴴ‖ ≤ 1
  exact (actual_adjoint_norm_le _).trans
    ((((U z).norm_coe_le_norm t).trans (U.norm_coe_le_norm z)).trans
      (nativeCompletedTransportField_norm_le K n ell hn R k g L hSu hBc u j))

/-- Actual frozen Volterra operator on the joint disk/time space, not a family
of pointwise operators for which norm-continuity was merely presumed. -/
def nativeCompletedFrozenOperator (u : (BanachConfiguration K n ell hn.ne' R k)) (j : Fin g.arity) :
    (BanachConfiguration K n ell hn.ne' R k) →L[ℝ] (Y →L[ℝ] Y) :=
  (frozenDiskVolterra (nativeCompletedTransportField K n ell hn R k g L hSu hBc u j)
    (nativeCompletedAdjointField K n ell hn R k g L hSu hBc u j)).comp
      (jointDiskCoefficientSlices.comp (L j))

theorem nativeCompletedFrozenOperator_norm_apply_le (u h : (BanachConfiguration K n ell hn.ne' R k)) (j : Fin g.arity) :
    ‖nativeCompletedFrozenOperator K n ell hn R k g L hSu hBc u j h‖ ≤ (8 * ‖L j‖) * ‖h‖ := by
  let U := nativeCompletedTransportField K n ell hn R k g L hSu hBc u j
  let A := nativeCompletedAdjointField K n ell hn R k g L hSu hBc u j
  let D := jointDiskCoefficientSlices (L j h)
  change ‖frozenDiskVolterra U A D‖ ≤ _
  calc
    _ ≤ 8 * ‖D‖ := frozenDiskVolterra_norm_apply_le _ _ _
      (nativeCompletedTransportField_norm_le K n ell hn R k g L hSu hBc u j)
      (nativeCompletedAdjointField_norm_le K n ell hn R k g L hSu hBc u j)
    _ ≤ 8 * (‖L j‖ * ‖h‖) := mul_le_mul_of_nonneg_left
      ((jointDiskCoefficientSlices_norm_le _).trans ((L j).le_opNorm h)) (by norm_num)
    _ = _ := by ring

/-- The original same-unitary Duhamel identity lifted without changing
any coefficient, loop, initial data, or ordinary matrix sign. -/
theorem nativeCompletedTransportField_frozen_equation (u h : (BanachConfiguration K n ell hn.ne' R k)) (j : Fin g.arity) :
    nativeCompletedTransportField K n ell hn R k g L hSu hBc (u+h) j
      - nativeCompletedTransportField K n ell hn R k g L hSu hBc u j =
    nativeCompletedFrozenOperator K n ell hn R k g L hSu hBc u j h
      (nativeCompletedTransportField K n ell hn R k g L hSu hBc (u+h) j) := by
  let U := nativeCompletedTransportField K n ell hn R k g L hSu hBc u j
  let A := nativeCompletedAdjointField K n ell hn R k g L hSu hBc u j
  let V := nativeCompletedTransportField K n ell hn R k g L hSu hBc (u+h) j
  let D := jointDiskCoefficientSlices (L j h)
  change V - U = frozenDiskVolterra U A D V
  apply ContinuousMap.ext; intro z
  apply ContinuousMap.ext; intro t
  let B := actualCompletedDiskCoefficient n ell hn R k g L u j z
  let C := actualCompletedDiskCoefficient n ell hn R k g L (u+h) j z
  have hC : C = B+D z := by
    change actualOriginalDiskCurve K g R j z + actualAtomDiskSlice z (L j (u+h)) =
      (actualOriginalDiskCurve K g R j z + actualAtomDiskSlice z (L j u)) + actualAtomDiskSlice z (L j h)
    rw [map_add,map_add,add_assoc]
  have hD : B-C = -(D z) := by rw [hC]; abel
  have hIns : actualOrderedInsertion (A z) (V z) (B-C) =
      -(diskPathProduct A (diskPathProduct D V) z) := by
    apply ContinuousMap.ext; intro r
    simp only [hD,actualOrderedInsertion_apply,ContinuousMap.neg_apply,diskPathProduct_apply,
      mul_neg,neg_mul,mul_assoc]
  change V z t - U z t = _
  calc
    _ = U z t * matrixTimePrimitive (actualOrderedInsertion (A z) (V z) (B-C)) t :=
      the_actual_unitary_transport_difference_is_its_ordered_volterra_integral
        B C (hSu u j z) (hSu (u+h) j z) t
    _ = (frozenDiskVolterra U A D V) z t := by
      rw [hIns]
      simp only [frozenDiskVolterra_apply,ContinuousMap.neg_apply,diskPathProduct_apply,diskTimePrimitive_apply]
      simp only [← matrixTimePrimitiveCLM_apply, map_neg, ContinuousMap.neg_apply, mul_neg]

/-- Entire disk/time sup-norm smoothness, simultaneously in the actual
finite generator's loops. -/
theorem nativeCompletedTransportField_contDiff :
    ContDiff ℝ ∞ (nativeCompletedTransportField K n ell hn R k g L hSu hBc) := by
  apply contDiff_pi.2
  intro j
  apply contDiff_iff_contDiffAt.mpr
  intro u
  exact frozen_resolvent_contDiffAt
    (fun v => nativeCompletedTransportField K n ell hn R k g L hSu hBc v j) u
    (nativeCompletedFrozenOperator K n ell hn R k g L hSu hBc u j)
    (fun h => nativeCompletedTransportField_frozen_equation K n ell hn R k g L hSu hBc u h j)

end GenuineDisk

end KnotHolonomy.ProofExecution20261113.OriginalBoundaryDiskTransportHasItsActualBanachSmoothness

namespace KnotHolonomy.ProofExecution20261113.OriginalBoundaryDiskTransportHasItsActualBanachSmoothness
example : ∀ (K : Representative) (n ell : ℕ) (hn : 0 < (n : ℝ)) (R : SmoothConnection K)
    (k : ℕ) (g : IntrinsicGenerator K),
    let X := BanachConfiguration K n ell hn.ne' R k
    ∀ (L : Fin g.arity → X →L[ℝ] C(ClosedAtomDisk × I, Matrix2))
      (hSu : ∀ (u : X) j z t, actualCompletedDiskCoefficient n ell hn R k g L u j z t ∈ su2)
      (hBc : ∀ (u : X) j, Continuous (actualCompletedDiskCoefficient n ell hn R k g L u j)),
      let U := nativeCompletedTransportField K n ell hn R k g L hSu hBc
      let V := nativeCompletedFrozenOperator K n ell hn R k g L hSu hBc
      ∀ (u h : X) (j : Fin g.arity),
        ‖V u j h‖ ≤ (8 * ‖L j‖) * ‖h‖ ∧
        U (u+h) j - U u j = V u j h (U (u+h) j) :=
  fun K n ell hn R k g L hSu hBc u h j => ⟨
    nativeCompletedFrozenOperator_norm_apply_le K n ell hn R k g L hSu hBc u h j,
    nativeCompletedTransportField_frozen_equation K n ell hn R k g L hSu hBc u h j⟩
example : ∀ (K : Representative) (n ell : ℕ) (hn : 0 < (n : ℝ)) (R : SmoothConnection K)
    (k : ℕ) (g : IntrinsicGenerator K),
    let X := BanachConfiguration K n ell hn.ne' R k
    ∀ (L : Fin g.arity → X →L[ℝ] C(ClosedAtomDisk × I, Matrix2))
      (hSu : ∀ (u : X) j z t, actualCompletedDiskCoefficient n ell hn R k g L u j z t ∈ su2)
      (hBc : ∀ (u : X) j, Continuous (actualCompletedDiskCoefficient n ell hn R k g L u j)),
      ContDiff ℝ ∞ (nativeCompletedTransportField K n ell hn R k g L hSu hBc) := nativeCompletedTransportField_contDiff
#print axioms nativeCompletedTransportField_apply
#print axioms nativeCompletedFrozenOperator_norm_apply_le
#print axioms nativeCompletedTransportField_frozen_equation
#print axioms nativeCompletedTransportField_contDiff
end KnotHolonomy.ProofExecution20261113.OriginalBoundaryDiskTransportHasItsActualBanachSmoothness

open private actualFiberEndpoint_eq_of_coefficient_eq actualQuadraticError_gives_fderiv from
  KnotHolonomy.ProofExecution20261113.OriginalBoundarySignedHolonomyAtomHasItsActualBanachDerivative

namespace KnotHolonomy.ProofExecution20261113.OriginalBoundaryDiskTransportHasItsActualBanachSmoothness

/-- Simultaneous endpoint evaluation of every original loop over the closed
disk is one continuous-linear read on the joint sup-norm transport field. -/
private def jointDiskEndpointLinear (m : ℕ) :
    (Fin m → NativeDiskTransportField) →ₗ[ℝ] C(ClosedAtomDisk, Fin m → Matrix2) where
  toFun F :=
    ⟨fun z j => F j z (1 : I), continuous_pi fun j =>
      (continuous_eval_const (1 : I)).comp (F j).continuous⟩
  map_add' := by
    intro F G; apply ContinuousMap.ext; intro z; funext j; rfl
  map_smul' := by
    intro r F; apply ContinuousMap.ext; intro z; funext j; rfl

private theorem jointDiskEndpointLinear_norm_le (m : ℕ) (F : Fin m → NativeDiskTransportField) :
    ‖jointDiskEndpointLinear m F‖ ≤ ‖F‖ := by
  apply (ContinuousMap.norm_le (jointDiskEndpointLinear m F) (norm_nonneg F)).2
  intro z
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg F)).2
  intro j
  change ‖F j z (1 : I)‖ ≤ ‖F‖
  exact (((F j z).norm_coe_le_norm (1 : I)).trans ((F j).norm_coe_le_norm z)).trans
    (norm_le_pi_norm F j)

def jointDiskEndpointCLM (m : ℕ) :
    (Fin m → NativeDiskTransportField) →L[ℝ] C(ClosedAtomDisk, Fin m → Matrix2) where
  toLinearMap := jointDiskEndpointLinear m
  cont := by
    change Continuous (fun F : Fin m → NativeDiskTransportField => jointDiskEndpointLinear m F)
    apply ContinuousMap.continuous_of_continuous_uncurry
    change Continuous (fun p : (Fin m → NativeDiskTransportField) × ClosedAtomDisk =>
      fun j => p.1 j p.2 (1 : I))
    apply continuous_pi
    intro j
    have h : Continuous (fun p : (Fin m → NativeDiskTransportField) × ClosedAtomDisk =>
        (p.1 j,p.2)) :=
      ((continuous_apply j).comp continuous_fst).prodMk continuous_snd
    exact (continuous_eval_const (1 : I)).comp (continuous_eval.comp h)

@[simp] theorem jointDiskEndpointCLM_apply (m : ℕ) (F : Fin m → NativeDiskTransportField)
    (z : ClosedAtomDisk) (j : Fin m) :
    jointDiskEndpointCLM m F z j = F j z (1 : I) := rfl

section EntireEndpoint
variable (K : Representative) (n ell : ℕ) (hn : 0 < (n : ℝ)) (R : SmoothConnection K)
  (k : ℕ) (g : IntrinsicGenerator K)
variable (L : Fin g.arity → (BanachConfiguration K n ell hn.ne' R k) →L[ℝ] C(ClosedAtomDisk × I, Matrix2))
variable (hSu : ∀ (u : (BanachConfiguration K n ell hn.ne' R k)) j z t, actualCompletedDiskCoefficient n ell hn R k g L u j z t ∈ su2)
variable (hBc : ∀ (u : (BanachConfiguration K n ell hn.ne' R k)) j, Continuous (actualCompletedDiskCoefficient n ell hn R k g L u j))

def nativeCompletedEndpointField (u : (BanachConfiguration K n ell hn.ne' R k)) : C(ClosedAtomDisk, Fin g.arity → Matrix2) :=
  jointDiskEndpointCLM g.arity (nativeCompletedTransportField K n ell hn R k g L hSu hBc u)

@[simp] theorem nativeCompletedEndpointField_apply (u : (BanachConfiguration K n ell hn.ne' R k)) (z : ClosedAtomDisk)
    (i : Fin g.arity) :
    nativeCompletedEndpointField K n ell hn R k g L hSu hBc u z i =
      (actualCompletedDiskHolonomy K n ell hn R k g L hSu u z i : Matrix2) := rfl

theorem nativeCompletedEndpointField_contDiff :
    ContDiff ℝ ∞ (nativeCompletedEndpointField K n ell hn R k g L hSu hBc) := by
  let ev : (Fin g.arity → NativeDiskTransportField) →L[ℝ] C(ClosedAtomDisk, Fin g.arity → Matrix2) :=
    jointDiskEndpointCLM g.arity
  change ContDiff ℝ ∞ (ev ∘ nativeCompletedTransportField K n ell hn R k g L hSu hBc)
  have hev : ContDiff ℝ ∞ (fun x : Fin g.arity → NativeDiskTransportField => ev x) :=
    ContinuousLinearMap.contDiff (𝕜 := ℝ) (E := Fin g.arity → NativeDiskTransportField)
      (F := C(ClosedAtomDisk, Fin g.arity → Matrix2)) ev
  exact hev.comp (nativeCompletedTransportField_contDiff K n ell hn R k g L hSu hBc)

private theorem nativeCompletedEndpoint_core_render
    (hCore : ∀ (a : Core K n ell hn.ne' R k) i z,
      actualCompletedDiskCoefficient n ell hn R k g L (coreToBanach K n ell hn.ne' R k a) i z =
        actualOriginalDiskCurve K g (coreConnection R a.val) i z)
    (a : Core K n ell hn.ne' R k) (z : ClosedAtomDisk) (i : Fin g.arity) :
    nativeCompletedEndpointField K n ell hn R k g L hSu hBc
      (coreToBanach K n ell hn.ne' R k a) z i =
        (intrinsicHolonomyTuple g (coreConnection R a.val) z.val z.property i : Matrix2) := by
  rw [nativeCompletedEndpointField_apply]
  let A := coreConnection R a.val
  let C := actualOriginalDiskCurve K g A i z
  have hC (t : I) : C t ∈ su2 := by
    simpa only [C,actualOriginalDiskCurve,curveCoefficientPath_apply] using
      A.property.1 (g.tori.curve i z.val t.val)
        (KnotHolonomy.Dots.Development.GaugeGeometry.realCurveTangent (𝓡 3) (g.tori.curve i z.val) t.val)
  have hOld : intrinsicHolonomyTuple g A z.val z.property i = nonflatMatrixHolonomy C hC := by
    unfold intrinsicHolonomyTuple curveHolonomy C actualOriginalDiskCurve <;> rfl
  change ((nonflatMatrixHolonomy
    (actualCompletedDiskCoefficient n ell hn R k g L (coreToBanach K n ell hn.ne' R k a) i z)
      (hSu _ _ _) : SU2) : Matrix2) = ((intrinsicHolonomyTuple g A z.val z.property i : SU2) : Matrix2)
  rw [hOld]
  exact actualFiberEndpoint_eq_of_coefficient_eq (hSu _ _ _) hC (hCore a i z)

/-- The derivative of the entire endpoint field, after one genuine
evaluation, is exactly the earlier same-space signed Duhamel operator. -/
theorem nativeCompletedEndpointField_fderiv_eval
    (M : ℝ) (hM : 0 ≤ M) (hL : ∀ i, ‖L i‖ ≤ M) (u : (BanachConfiguration K n ell hn.ne' R k)) (z : ClosedAtomDisk) (h : (BanachConfiguration K n ell hn.ne' R k)) :
    (fderiv ℝ (nativeCompletedEndpointField K n ell hn R k g L hSu hBc) u h) z =
      actualCompletedDiskHolonomyDifferential K n ell hn R k g L hSu u z h := by
  let E := nativeCompletedEndpointField K n ell hn R k g L hSu hBc
  let Dz := actualCompletedDiskHolonomyDifferential K n ell hn R k g L hSu u z
  let ev : C(ClosedAtomDisk, Fin g.arity → Matrix2) →L[ℝ] (Fin g.arity → Matrix2) :=
    ContinuousMap.evalCLM ℝ z
  have hSmooth : ContDiff ℝ ∞ E := nativeCompletedEndpointField_contDiff K n ell hn R k g L hSu hBc
  have hD : HasFDerivAt E (fderiv ℝ E u) u :=
    (hSmooth.differentiable (by simp) u).hasFDerivAt
  have hs : HasFDerivAt (fun v : (BanachConfiguration K n ell hn.ne' R k) => E v z) (ev.comp (fderiv ℝ E u)) u :=
    ev.hasFDerivAt.comp u hD
  have ht : HasFDerivAt (fun v : (BanachConfiguration K n ell hn.ne' R k) => E v z) Dz u := by
    apply actualQuadraticError_gives_fderiv _ _ _ (64 * M^2) (by positivity)
    intro v
    have hR := (actualCompletedDiskEndpointUniformEstimates K n ell hn R k g L hSu M hM hL u v z).2.2
    have he (w : (BanachConfiguration K n ell hn.ne' R k)) : E w z = fun i => (actualCompletedDiskHolonomy K n ell hn R k g L hSu w z i : Matrix2) :=
      funext (nativeCompletedEndpointField_apply K n ell hn R k g L hSu hBc w z)
    rw [he (u+v), he u]
    exact hR
  exact congrArg (fun A : (BanachConfiguration K n ell hn.ne' R k) →L[ℝ] (Fin g.arity → Matrix2) => A h) (hs.unique ht)

end EntireEndpoint

/-- Actual original compact-disk unitary transport and closed-disk endpoint
smoothness on one native completed Sobolev space. No claim about the entire
weighted perturbation family or an infinite-order tame sum. -/
theorem the_same_original_completed_atom_has_its_joint_smooth_transport :
  ∀ (K : Representative) (n ell : ℕ) (hn : 0 < (n : ℝ))
    (R : SmoothConnection K) (k : ℕ), 3 ≤ k → ∀ (g : IntrinsicGenerator K),
    let X := BanachConfiguration K n ell hn.ne' R k
    ∃ (L : Fin g.arity → X →L[ℝ] C(ClosedAtomDisk × I, Matrix2)) (M : ℝ),
      0 ≤ M ∧ (∀ i, ‖L i‖ ≤ M) ∧
      ∃ (hSu : ∀ (u : X) i z t,
            actualCompletedDiskCoefficient n ell hn R k g L u i z t ∈ su2)
        (hBc : ∀ (u : X) i,
            Continuous (actualCompletedDiskCoefficient n ell hn R k g L u i)),
        let U : X → Fin g.arity → NativeDiskTransportField :=
          nativeCompletedTransportField K n ell hn R k g L hSu hBc
        let E : X → C(ClosedAtomDisk, Fin g.arity → Matrix2) :=
          nativeCompletedEndpointField K n ell hn R k g L hSu hBc
        (∀ u i z t,
           U u i z t =
             nonflatMatrixTransport (actualCompletedDiskCoefficient n ell hn R k g L u i z)
               (hSu u i z) (t : ℝ)) ∧
        ContDiff ℝ ∞ U ∧ ContDiff ℝ ∞ E ∧
        (∀ u z i, E u z i =
          (actualCompletedDiskHolonomy K n ell hn R k g L hSu u z i : Matrix2)) ∧
        (∀ (a : Core K n ell hn.ne' R k) z i,
          E (coreToBanach K n ell hn.ne' R k a) z i =
            (intrinsicHolonomyTuple g (coreConnection R a.val) z.val z.property i : Matrix2)) ∧
        (∀ u z h,
          (fderiv ℝ E u h) z = actualCompletedDiskHolonomyDifferential K n ell hn R k g L hSu u z h) :=
by
  intro K n ell hn R k hk g
  dsimp only
  obtain ⟨L,M,hM,hL,hSu,hDir,hBc,hCore⟩ :=
    the_actual_completed_boundary_disk_has_its_affine_su2_coefficient_paths K n ell hn R k hk g
  refine ⟨L,M,hM,hL,hSu,hBc,?_,?_,?_,?_,?_,?_⟩
  · exact nativeCompletedTransportField_apply K n ell hn R k g L hSu hBc
  · exact nativeCompletedTransportField_contDiff K n ell hn R k g L hSu hBc
  · exact nativeCompletedEndpointField_contDiff K n ell hn R k g L hSu hBc
  · exact nativeCompletedEndpointField_apply K n ell hn R k g L hSu hBc
  · exact nativeCompletedEndpoint_core_render K n ell hn R k g L hSu hBc hCore
  · exact nativeCompletedEndpointField_fderiv_eval K n ell hn R k g L hSu hBc M hM hL

end KnotHolonomy.ProofExecution20261113.OriginalBoundaryDiskTransportHasItsActualBanachSmoothness

namespace KnotHolonomy.ProofExecution20261113.OriginalBoundaryDiskTransportHasItsActualBanachSmoothness
example : ∀ (K : Representative) (n ell : ℕ) (hn : 0 < (n : ℝ))
    (R : SmoothConnection K) (k : ℕ), 3 ≤ k → ∀ (g : IntrinsicGenerator K),
    let X := BanachConfiguration K n ell hn.ne' R k
    ∃ (L : Fin g.arity → X →L[ℝ] C(ClosedAtomDisk × I, Matrix2)) (M : ℝ),
      0 ≤ M ∧ (∀ i, ‖L i‖ ≤ M) ∧
      ∃ (hSu : ∀ (u : X) i z t,
            actualCompletedDiskCoefficient n ell hn R k g L u i z t ∈ su2)
        (hBc : ∀ (u : X) i,
            Continuous (actualCompletedDiskCoefficient n ell hn R k g L u i)),
        let U : X → Fin g.arity → NativeDiskTransportField :=
          nativeCompletedTransportField K n ell hn R k g L hSu hBc
        let E : X → C(ClosedAtomDisk, Fin g.arity → Matrix2) :=
          nativeCompletedEndpointField K n ell hn R k g L hSu hBc
        (∀ u i z t,
           U u i z t =
             nonflatMatrixTransport (actualCompletedDiskCoefficient n ell hn R k g L u i z)
               (hSu u i z) (t : ℝ)) ∧
        ContDiff ℝ ∞ U ∧ ContDiff ℝ ∞ E ∧
        (∀ u z i, E u z i =
          (actualCompletedDiskHolonomy K n ell hn R k g L hSu u z i : Matrix2)) ∧
        (∀ (a : Core K n ell hn.ne' R k) z i,
          E (coreToBanach K n ell hn.ne' R k a) z i =
            (intrinsicHolonomyTuple g (coreConnection R a.val) z.val z.property i : Matrix2)) ∧
        (∀ u z h,
          (fderiv ℝ E u h) z = actualCompletedDiskHolonomyDifferential K n ell hn R k g L hSu u z h) := the_same_original_completed_atom_has_its_joint_smooth_transport
#print axioms jointDiskEndpointCLM_apply
#print axioms nativeCompletedEndpointField_apply
#print axioms nativeCompletedEndpointField_contDiff
#print axioms nativeCompletedEndpointField_fderiv_eval
#print axioms the_same_original_completed_atom_has_its_joint_smooth_transport
end KnotHolonomy.ProofExecution20261113.OriginalBoundaryDiskTransportHasItsActualBanachSmoothness
