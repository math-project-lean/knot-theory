import SplittingColumns036
import P040NE02SignedCount
import SectionCoordinates036
import NormalCover036
import CenterDerivative036
import PostedDerivative
import OutgoingWindow
import TestRegion036
import SubtypeRoots036
import OutsideRule
import RetainedLift
import CapGapOutside
import SourceMatch
import RetainedClosedIntegral
import RetainedEndIntegral
import PhysicalControls
import OriginalSamples
import RightCapTarget
import ReverseCapBound
import CapSamples
import RankTurn
import ClosedTargetFrame
import IncomingWeighted
import IncomingProjected
import OutgoingProjected
import OutgoingWeighted
import BothSlices
import AddedData
import CapTangentSquare
import OrdinaryProjected
import OutgoingCentre
import FlatSlots
import IncomingSlots
import OutgoingZone
import OutgoingSlots

noncomputable section

set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option maxRecDepth 4000

open Set Metric Function Filter CategoryTheory DifferentialGeometry.Topology
open scoped Topology unitInterval

namespace Knot036.Two

open KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.Dots.SharedGeometry DG01 DG01.RationalCap

local notation "E₂" => EuclideanSpace ℝ (Fin 2)

private theorem linearization_avoids_zero
    (f : C(E₂, E₂)) (A : E₂ ≃L[ℝ] E₂) (hf0 : f 0 = 0)
    (hd : HasFDerivAt f A.toContinuousLinearMap 0) :
    ∃ r > 0, ∀ x ∈ ball (0 : E₂) r, x ≠ 0 → ∀ t ∈ Icc (0 : ℝ) 1,
      A x + t • (f x - A x) ≠ 0 := by
  have hComp : A.symm.toContinuousLinearMap.comp A.toContinuousLinearMap =
      ContinuousLinearMap.id ℝ E₂ := by
    apply ContinuousLinearMap.ext
    intro x
    exact A.symm_apply_apply x
  have hDeriv : HasFDerivAt (fun x => A.symm (f x)) (ContinuousLinearMap.id ℝ E₂) 0 := by
    rw [← hComp]
    exact A.symm.toContinuousLinearMap.hasFDerivAt.comp 0 hd
  have hError : ∀ᶠ x in 𝓝 (0 : E₂), ‖A.symm (f x) - x‖ ≤ (1 / 2 : ℝ) * ‖x‖ := by
    have hHalf : 0 < (1 / 2 : ℝ) := by norm_num
    filter_upwards [(hasFDerivAt_iff_isLittleO.mp hDeriv).bound hHalf] with x hx
    simpa only [hf0, map_zero, sub_zero, ContinuousLinearMap.id_apply] using hx
  obtain ⟨r, hr, hBound⟩ := Metric.eventually_nhds_iff_ball.mp hError
  refine ⟨r, hr, ?_⟩
  intro x hx hx₀ t ht hzero
  have hzero' : x + t • (A.symm (f x) - x) = 0 := by
    simpa only [map_add, map_smul, map_sub, map_zero, A.symm_apply_apply] using
      congrArg (fun y : E₂ => A.symm y) hzero
  have hEq : x = -(t • (A.symm (f x) - x)) := by
    simpa only [add_sub_cancel_right, zero_sub] using
      congrArg (fun y : E₂ => y - t • (A.symm (f x) - x)) hzero'
  have hNorm : ‖x‖ ≤ (1 / 2 : ℝ) * ‖x‖ := calc
    ‖x‖ = ‖-(t • (A.symm (f x) - x))‖ := congrArg norm hEq
    _ = t * ‖A.symm (f x) - x‖ := by
      rw [norm_neg, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
    _ ≤ ‖A.symm (f x) - x‖ := mul_le_of_le_one_left (norm_nonneg _) ht.2
    _ ≤ (1 / 2 : ℝ) * ‖x‖ := hBound x hx
  have hPos : 0 < ‖x‖ := norm_pos_iff.mpr hx₀
  linarith

theorem rationalCohomologyMap_eq_derivative
    (f : C(E₂, E₂)) (A : E₂ ≃L[ℝ] E₂) (hf0 : f 0 = 0)
    (hd : HasFDerivAt f A.toContinuousLinearMap 0)
    (hf : MapsTo f ({(0 : E₂)}ᶜ) ({(0 : E₂)}ᶜ)) (k : ℕ) :
    (TopPair.singularCohomologyMap (R := coeff) (k := ℚ) (M := coeff)
      (TopPair.ofSubsetMap (TopCat.ofHom f) hf) k) =
    TopPair.singularCohomologyMap A.complZeroPairIso.hom k := by
  obtain ⟨r, hr, avoid⟩ := linearization_avoids_zero f A hf0 hd
  let U := ball (0 : E₂) r
  let i := TopPair.excisionMap (X := TopCat.of E₂) U ({(0 : E₂)}ᶜ)
  let L : C(U, E₂) := (A : C(E₂, E₂)).comp (singularSubspaceInclusion U)
  let F : C(U, E₂) := f.comp (singularSubspaceInclusion U)
  let H : L.Homotopy F := {
    toFun := fun p => A p.2.val + (p.1 : ℝ) • (f p.2.val - A p.2.val)
    continuous_toFun := by
      have ht : Continuous (fun p : I × U => (p.1 : ℝ)) :=
        continuous_subtype_val.comp continuous_fst
      have hx : Continuous (fun p : I × U => p.2.val) :=
        continuous_subtype_val.comp continuous_snd
      exact (A.continuous.comp hx).add (ht.smul ((f.continuous.comp hx).sub (A.continuous.comp hx)))
    map_zero_left := by
      intro w
      change A w.val + (0 : ℝ) • (f w.val - A w.val) = A w.val
      rw [zero_smul, add_zero]
    map_one_left := by
      intro w
      change A w.val + (1 : ℝ) • (f w.val - A w.val) = f w.val
      rw [one_smul]
      abel }
  have hH : ∀ t : I, ∀ w : U,
      w ∈ (Subtype.val ⁻¹' ({(0 : E₂)}ᶜ : Set E₂)) → H (t, w) ∈ ({(0 : E₂)}ᶜ : Set E₂) := by
    intro t w hw
    change A w.val + (t : ℝ) • (f w.val - A w.val) ≠ 0
    exact avoid w.val w.property hw t t.property
  have he := (TopPair.ofSubsetHomotopy (X := TopCat.of U) (Y := TopCat.of E₂)
    (B := Subtype.val ⁻¹' ({(0 : E₂)}ᶜ : Set E₂)) (B' := ({(0 : E₂)}ᶜ : Set E₂))
    (g₀ := TopCat.ofHom L) (g₁ := TopCat.ofHom F) H hH).congr_singularCohomologyMap coeff ℚ coeff k
  have comm : TopPair.singularCohomologyMap (R := coeff) (k := ℚ) (M := coeff)
      (i ≫ A.complZeroPairIso.hom) k =
      TopPair.singularCohomologyMap (i ≫ TopPair.ofSubsetMap (TopCat.ofHom f) hf) k :=
    he
  letI : IsIso (TopPair.singularCohomologyMap (R := coeff) (k := ℚ) (M := coeff) i k) :=
    relativeCohomologyMap_isIso_of_rationalHomology i
      (fun n => TopPair.isIso_singularHomologyMap_excisionMap_of_isClosed_subset
        coeff (X := TopCat.of E₂) (U := U) (K := {(0 : E₂)})
          isOpen_ball isClosed_singleton (singleton_subset_iff.mpr (mem_ball_self hr)) n) k
  apply (cancel_mono (TopPair.singularCohomologyMap (R := coeff) (k := ℚ) (M := coeff) i k)).1
  simpa only [TopPair.singularCohomologyMap_comp] using comm.symm

#print axioms rationalCohomologyMap_eq_derivative

end Knot036.Two

end
