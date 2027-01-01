import KnotHolonomy.FullContracts20261013.ASDNormalConventions
import Mathlib.Topology.VectorBundle.FiniteDimensional
import Mathlib.Analysis.Normed.Module.Multilinear.Curry
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
The actual determinant identifies the kernel of the original Hermitian
rank-one projection with the complex continuous dual of its actual range.
The construction uses the original bundle, projection and determinant at
every point, including the surface. No splitting of the global bundle,
chosen Euler value, connection comparison or holonomy is assumed.
-/
noncomputable section
open Set Function Bundle Manifold
open scoped Topology ContDiff Manifold
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

namespace KnotHolonomy.ContractRevision20261025.NativeNormalDeterminantDuality

open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open ASDNormalConventions

universe u v

section LinearAlgebra

variable {V : Type v} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [FiniteDimensional ℂ V]

/-- Currying the actual alternating determinant, in its original order. -/
def determinantBilinear (D : V [⋀^Fin 2]→L[ℂ] ℂ) : V →L[ℂ] V →L[ℂ] ℂ :=
  (continuousMultilinearCurryFin1 ℂ V ℂ).toContinuousLinearEquiv.toContinuousLinearMap.comp
    D.toContinuousMultilinearMap.curryLeft

theorem determinantBilinear_apply (D : V [⋀^Fin 2]→L[ℂ] ℂ) (v w : V) :
    determinantBilinear D v w = D ![v,w] := by
  change D (Fin.cons v (Fin.snoc 0 w)) = D ![v,w]
  congr 1
  funext i
  fin_cases i <;> rfl

/-- The actual map w ↦ (v ↦ det(v,w)), restricted to ker(P) and range(P). -/
def determinantKernelMap (P : V →L[ℂ] V) (D : V [⋀^Fin 2]→L[ℂ] ℂ) :
    LinearMap.ker P.toLinearMap →ₗ[ℂ]
      (LinearMap.range P.toLinearMap →L[ℂ] ℂ) where
  toFun w := ((determinantBilinear D).flip w.val).comp
    (LinearMap.range P.toLinearMap).subtypeL
  map_add' := by
    intro w₁ w₂
    ext v
    exact map_add (determinantBilinear D v.val) w₁.val w₂.val
  map_smul' := by
    intro c w
    ext v
    exact map_smul (determinantBilinear D v.val) c w.val

theorem determinantKernelMap_apply (P : V →L[ℂ] V)
    (D : V [⋀^Fin 2]→L[ℂ] ℂ) (w : LinearMap.ker P.toLinearMap)
    (v : LinearMap.range P.toLinearMap) :
    determinantKernelMap P D w v = D ![v.val,w.val] :=
  determinantBilinear_apply D v.val w.val

theorem determinantKernelMap_injective (P : V →L[ℂ] V)
    (D : V [⋀^Fin 2]→L[ℂ] ℂ)
    (hid : ∀ v, P (P v) = P v)
    (hHerm : ∀ v w, inner ℂ (P v) w = inner ℂ v (P w))
    (hrank : Module.finrank ℂ (LinearMap.range P.toLinearMap) = 1)
    (hD : ∀ v w, ‖D ![v,w]‖ ^ 2 =
      ‖v‖ ^ 2 * ‖w‖ ^ 2 - ‖inner ℂ v w‖ ^ 2) :
    Injective (determinantKernelMap P D) := by
  haveI : Nontrivial (LinearMap.range P.toLinearMap) :=
    Module.nontrivial_of_finrank_pos (by rw [hrank]; norm_num)
  obtain ⟨v, hv⟩ := exists_ne (0 : LinearMap.range P.toLinearMap)
  have hvval : (v : V) ≠ 0 := by
    intro h
    exact hv (Subtype.ext h)
  have hvfix : P v.val = v.val := by
    obtain ⟨a, ha⟩ := v.property
    change P a = v.val at ha
    rw [← ha]
    exact hid a
  apply LinearMap.ker_eq_bot.mp
  apply le_antisymm _ bot_le
  intro w hw
  change w = 0
  have hwmap : determinantKernelMap P D w = 0 := hw
  have hdet : D ![v.val,w.val] = 0 := by
    rw [← determinantKernelMap_apply P D w v, hwmap]
    rfl
  have hwP : P w.val = 0 := w.property
  have horth : inner ℂ v.val w.val = 0 := by
    calc
      inner ℂ v.val w.val = inner ℂ (P v.val) w.val := by rw [hvfix]
      _ = inner ℂ v.val (P w.val) := hHerm v.val w.val
      _ = 0 := by rw [hwP]; exact inner_zero_right _
  have hnorm := hD v.val w.val
  rw [hdet, horth, norm_zero] at hnorm
  have hvpos : 0 < ‖v.val‖ := norm_pos_iff.mpr hvval
  have hwzero : ‖w.val‖ = 0 := by
    have hprod : ‖v.val‖ ^ 2 * ‖w.val‖ ^ 2 = 0 := by simpa using hnorm.symm
    exact (pow_eq_zero_iff (by decide : 2 ≠ 0)).mp
      ((mul_eq_zero.mp hprod).resolve_left (pow_ne_zero 2 hvpos.ne'))
  apply Subtype.ext
  exact norm_eq_zero.mp hwzero

theorem determinantKernelMap_bijective (P : V →L[ℂ] V)
    (D : V [⋀^Fin 2]→L[ℂ] ℂ)
    (hdim : Module.finrank ℂ V = 2)
    (hid : ∀ v, P (P v) = P v)
    (hHerm : ∀ v w, inner ℂ (P v) w = inner ℂ v (P w))
    (hrank : Module.finrank ℂ (LinearMap.range P.toLinearMap) = 1)
    (hD : ∀ v w, ‖D ![v,w]‖ ^ 2 =
      ‖v‖ ^ 2 * ‖w‖ ^ 2 - ‖inner ℂ v w‖ ^ 2) :
    Bijective (determinantKernelMap P D) := by
  have hker : Module.finrank ℂ (LinearMap.ker P.toLinearMap) = 1 := by
    have h := P.toLinearMap.finrank_range_add_finrank_ker
    rw [hrank, hdim] at h
    omega
  have hdual : Module.finrank ℂ (LinearMap.range P.toLinearMap →L[ℂ] ℂ) = 1 := by
    calc
      Module.finrank ℂ (LinearMap.range P.toLinearMap →L[ℂ] ℂ) =
          Module.finrank ℂ (Module.Dual ℂ (LinearMap.range P.toLinearMap)) :=
        (LinearMap.toContinuousLinearMap :
          Module.Dual ℂ (LinearMap.range P.toLinearMap) ≃ₗ[ℂ]
            (LinearMap.range P.toLinearMap →L[ℂ] ℂ)).finrank_eq.symm
      _ = Module.finrank ℂ (LinearMap.range P.toLinearMap) :=
        Subspace.dual_finrank_eq
      _ = 1 := hrank
  have hi := determinantKernelMap_injective P D hid hHerm hrank hD
  exact ⟨hi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (hker.trans hdual.symm)).mp hi⟩

def determinantKernelEquiv (P : V →L[ℂ] V)
    (D : V [⋀^Fin 2]→L[ℂ] ℂ)
    (hdim : Module.finrank ℂ V = 2)
    (hid : ∀ v, P (P v) = P v)
    (hHerm : ∀ v w, inner ℂ (P v) w = inner ℂ v (P w))
    (hrank : Module.finrank ℂ (LinearMap.range P.toLinearMap) = 1)
    (hD : ∀ v w, ‖D ![v,w]‖ ^ 2 =
      ‖v‖ ^ 2 * ‖w‖ ^ 2 - ‖inner ℂ v w‖ ^ 2) :
    LinearMap.ker P.toLinearMap ≃L[ℂ]
      (LinearMap.range P.toLinearMap →L[ℂ] ℂ) :=
  (LinearEquiv.ofBijective (determinantKernelMap P D)
    (determinantKernelMap_bijective P D hdim hid hHerm hrank hD)).toContinuousLinearEquiv

theorem determinantKernelEquiv_apply (P : V →L[ℂ] V)
    (D : V [⋀^Fin 2]→L[ℂ] ℂ)
    (hdim : Module.finrank ℂ V = 2)
    (hid : ∀ v, P (P v) = P v)
    (hHerm : ∀ v w, inner ℂ (P v) w = inner ℂ v (P w))
    (hrank : Module.finrank ℂ (LinearMap.range P.toLinearMap) = 1)
    (hD : ∀ v w, ‖D ![v,w]‖ ^ 2 =
      ‖v‖ ^ 2 * ‖w‖ ^ 2 - ‖inner ℂ v w‖ ^ 2)
    (w : LinearMap.ker P.toLinearMap) (v : LinearMap.range P.toLinearMap) :
    determinantKernelEquiv P D hdim hid hHerm hrank hD w v = D ![v.val,w.val] :=
  determinantKernelMap_apply P D w v

end LinearAlgebra

variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}

theorem actualAmbientFiber_finrank (S : ASDSetup.Raw.{u} d nu omega)
    (q : Completion.Ambient d) : Module.finrank ℂ (S.bundle.AmbientFiber q) = 2 := by
  letI := S.completion.ambientCharts
  simpa [ASDSectors.SU2Model] using
    (VectorBundle.finrank_eq ℂ ASDSectors.SU2Model S.bundle.AmbientFiber q)

/-- Every fiber map is the actual determinant pairing, not an arbitrary equivalence. -/
def actualNormalDual (S : ASDSetup.Raw.{u} d nu omega)
    (q : S.normalReduction.neighborhood) :
    LinearMap.ker (S.normalReduction.projection q).toLinearMap ≃L[ℂ]
      (LinearMap.range (S.normalReduction.projection q).toLinearMap →L[ℂ] ℂ) := by
  letI := S.completion.ambientCharts
  letI : FiniteDimensional ℂ (S.bundle.AmbientFiber q.val) :=
    VectorBundle.finiteDimensional ℂ ASDSectors.SU2Model S.bundle.AmbientFiber q.val
  exact determinantKernelEquiv (S.normalReduction.projection q)
    (S.bundle.bundle.determinant q.val) (actualAmbientFiber_finrank S q.val)
    (S.normalReduction.idempotent q) (S.normalReduction.hermitian q)
    (S.normalReduction.rank_one q) (S.bundle.bundle.determinant_normalized q.val)

theorem actualNormalDual_evaluation (S : ASDSetup.Raw.{u} d nu omega)
    (q : S.normalReduction.neighborhood)
    (w : LinearMap.ker (S.normalReduction.projection q).toLinearMap)
    (v : LinearMap.range (S.normalReduction.projection q).toLinearMap) :
    letI := S.completion.ambientCharts
    actualNormalDual S q w v = S.bundle.bundle.determinant q.val ![v.val,w.val] := by
  letI := S.completion.ambientCharts
  letI : FiniteDimensional ℂ (S.bundle.AmbientFiber q.val) :=
    VectorBundle.finiteDimensional ℂ ASDSectors.SU2Model S.bundle.AmbientFiber q.val
  exact determinantKernelEquiv_apply _ _ _ _ _ _ _ w v

theorem actualNormalDual_frame_compatibility (S : ASDSetup.Raw.{u} d nu omega)
    (F : NativeLocalFrame S) (q : F.domain)
    (hq : q.val.val ∈ S.normalReduction.neighborhood)
    (v : LinearMap.range (S.normalReduction.projection ⟨q.val.val,hq⟩).toLinearMap)
    (w : LinearMap.ker (S.normalReduction.projection ⟨q.val.val,hq⟩).toLinearMap) :
    actualNormalDual S ⟨q.val.val,hq⟩ w v =
      F.coordinates q (v.val : S.bundle.Fiber q.val) 0 *
        F.coordinates q (w.val : S.bundle.Fiber q.val) 1 := by
  letI := S.completion.ambientCharts
  rw [actualNormalDual_evaluation, F.determinant]
  have hwP : S.normalReduction.projection ⟨q.val.val,hq⟩ w.val = 0 := w.property
  have hw := congrArg (fun z : ASDSectors.SU2Model => z 0)
    (F.native_first q hq (w.val : S.bundle.Fiber q.val))
  rw [hwP, map_zero] at hw
  have hwzero : F.coordinates q (w.val : S.bundle.Fiber q.val) 0 = 0 := by
    simpa using hw.symm
  rw [hwzero, mul_zero, sub_zero]

def actualNormalDeterminantDuality (S : ASDSetup.Raw.{u} d nu omega) :
    NormalDeterminantDualityOutput S where
  dual := actualNormalDual S
  evaluation := actualNormalDual_evaluation S
  frame_compatibility := actualNormalDual_frame_compatibility S

/-- The original named output is supplied for the same arbitrary Raw S. -/
theorem original_normal_determinant_duality (S : ASDSetup.Raw.{u} d nu omega) :
    NormalDeterminantDualityConstructionGoal S :=
  ⟨actualNormalDeterminantDuality S⟩

end KnotHolonomy.ContractRevision20261025.NativeNormalDeterminantDuality
