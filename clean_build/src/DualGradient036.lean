import GradientTestLift036
import FrameFactsCap036
import CoordinateSymbol
import NativeStokes036
import PlusPhysical036
import ChartIntegrable036

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option quotPrecheck false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2700000
set_option maxRecDepth 13300
set_option synthInstance.maxHeartbeats 420000

namespace Knot036.Tail

open Set Filter Function MeasureTheory Topology
open scoped ContDiff Topology BigOperators Matrix
open Knot036.Chart Knot036.Cutoff
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.FullContracts20261013.ASDGeometry
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.P007I13.GaugeTrace KnotHolonomy.P007I13.OperatorNormalization
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open NativeFiniteJets NativeInvariantSmoothing P038Geometry
open Knot036.Coh Knot036.Gaussian

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
local notation "TT" => W × NativeAlternating 4 2 W
variable {U : Set Plane} {ρ : Plane → ℝ} {R : Plane → Frame4} {Γ : TangentConn}
  {H : Plane → NativeAlternating 4 2 W →L[ℝ] NativeAlternating 4 2 W}
  {P : (Plane → NativeOrdered 4 1 W) → Plane → W × NativeAlternating 4 2 W}
  {T : Plane → (W × NativeAlternating 4 2 W) →L[ℝ] Fibre}

theorem dual_gradient [CompleteSpace W] (d : flat_patch U ρ R Γ H P T)
    (b : Plane → TT) (hb : ContDiffOn ℝ ∞ b U)
    (hs : ∀ z ∈ U, H z (b z).2 = (b z).2) (hp : local_dual_eq U ρ P T b) (L : W →L[ℝ] ℂ) :
    ∀ f : Plane → ℂ, ContDiff ℝ ∞ f → HasCompactSupport f → tsupport f ⊆ U →
      (∫ z in U, ρ z * ∑ j, inner ℝ (fderiv ℝ f z (R z (unit j)))
        (fderiv ℝ (L ∘ (fun y => (b y).1)) z (R z (unit j)))) = 0 := by
  intro f hf hk hu
  let φ (z : Plane) : W := (b z).1
  let g : Plane → W := L.adjoint ∘ f
  let s := fderiv ℝ g
  let v (j : Fin 4) (z : Plane) := R z (unit j)
  let weight (z : Plane) := (Real.sqrt (ρ z)) ^ 2
  let trace (z : Plane) : W := -∑ j, (fderiv ℝ s z (v j z) (v j z) -
    s z (Γ z (v j z) (v j z)))
  let derivativePair (z : Plane) : ℝ :=
    weight z * ∑ j, inner ℝ (fderiv ℝ φ z (v j z)) (s z (v j z))
  let divergencePair (z : Plane) : ℝ := weight z * inner ℝ (φ z) (trace z)
  have hφ : ContDiffOn ℝ ∞ φ U := contDiff_fst.comp_contDiffOn hb
  have hDφ : ContDiffOn ℝ ∞ (fderiv ℝ φ) U := hφ.fderiv_of_isOpen d.1.domain (by simp)
  have hg : ContDiff ℝ ∞ g := L.adjoint.contDiff.comp hf
  have hSmooth : ContDiff ℝ ∞ s := hg.fderiv_right (by simp)
  have hSnd : ContDiff ℝ ∞ (fderiv ℝ s) := hSmooth.fderiv_right (by simp)
  have hV (j : Fin 4) : ContDiffOn ℝ ∞ (v j) U :=
    d.1.fr.clm_apply contDiffOn_const
  have hWeight : ContDiffOn ℝ ∞ weight U := d.1.half.pow 2
  have hWeightRead (z : Plane) (hz : z ∈ U) : weight z = ρ z :=
    Real.sq_sqrt (d.2 z hz).1.le
  have hTrace : ContDiffOn ℝ ∞ trace U := by
    refine (ContDiffOn.sum (fun j _ => ?_)).neg
    exact ((hSnd.contDiffOn.clm_apply (hV j)).clm_apply (hV j)).sub
      (hSmooth.contDiffOn.clm_apply ((d.1.conn.clm_apply (hV j)).clm_apply (hV j)))
  have hA : ContDiffOn ℝ ∞ derivativePair U :=
    hWeight.mul (ContDiffOn.sum (fun j _ => ContDiffOn.inner ℝ (hDφ.clm_apply (hV j))
      (hSmooth.contDiffOn.clm_apply (hV j))))
  have hB : ContDiffOn ℝ ∞ divergencePair U :=
    hWeight.mul (ContDiffOn.inner ℝ hφ hTrace)
  have hgSupport : tsupport g ⊆ tsupport f := by
    apply closure_minimal _ (isClosed_tsupport _)
    intro z hz
    exact subset_tsupport _ (fun he => hz (by simp [g, he]))
  have hsSupport : tsupport s ⊆ tsupport f := (tsupport_fderiv_subset ℝ).trans hgSupport
  have hCompact : HasCompactSupport s :=
    IsCompact.of_isClosed_subset hk (isClosed_tsupport _) hsSupport
  have haInt : IntegrableOn derivativePair U := by
    refine interior_integrable U d.1.domain _ hA.continuousOn (tsupport f) hk hu ?_
    intro z _ hz
    have hZero : s z = 0 := image_eq_zero_of_notMem_tsupport (fun h => hz (hsSupport h))
    simp [derivativePair, hZero]
  have hbInt : IntegrableOn divergencePair U := by
    refine interior_integrable U d.1.domain _ hB.continuousOn (tsupport f) hk hu ?_
    intro z _ hz
    have hz' : z ∉ tsupport s := fun h => hz (hsSupport h)
    have hZero : s z = 0 := image_eq_zero_of_notMem_tsupport hz'
    have hDZero : fderiv ℝ s z = 0 := fderiv_of_notMem_tsupport ℝ hz'
    simp [divergencePair, trace, hZero, hDZero]
  have hOrtho : (∫ z in U, ρ z * inner ℝ (φ z) (trace z)) = 0 :=
    gradient_ortho d b hs hp g hg
      (IsCompact.of_isClosed_subset hk (isClosed_tsupport _) hgSupport) (hgSupport.trans hu)
  calc
    _ = ∫ z in U, derivativePair z := by
      apply setIntegral_congr_fun d.1.domain.measurableSet
      intro z hz
      have hφd := (hφ.contDiffAt (d.1.domain.mem_nhds hz)).differentiableAt (by simp)
      change ρ z * (∑ j, inner ℝ (fderiv ℝ f z (v j z))
        (fderiv ℝ (L ∘ φ) z (v j z))) =
          weight z * (∑ j, inner ℝ (fderiv ℝ φ z (v j z)) (s z (v j z)))
      rw [hWeightRead z hz]
      congr 1
      refine Finset.sum_congr rfl (fun j _ => ?_)
      exact (gradient_pair_read L φ z hφd f (hf.differentiable (by simp) z) (v j z)).symm.trans
        (real_inner_comm _ _)
    _ = ∫ z in U, divergencePair z :=
      chart_divergence d.1 φ s hφ hSmooth.contDiffOn hCompact (hsSupport.trans hu)
        derivativePair divergencePair haInt hbInt (fun _ _ => rfl) (fun _ _ => rfl)
    _ = ∫ z in U, ρ z * inner ℝ (φ z) (trace z) := by
      apply setIntegral_congr_fun d.1.domain.measurableSet
      intro z hz
      change weight z * inner ℝ (φ z) (trace z) = _
      rw [hWeightRead z hz]
    _ = 0 := hOrtho

#print axioms dual_gradient

end Knot036.Tail
end
