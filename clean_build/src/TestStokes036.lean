import TwelvePrimal
import OutgoingRetainedBand
import TwinSquare
import OriginalPhysicalSquare
import SlidePoint036
import AbsolutePair036
import ChangeMark036
import LiftingForms036
import SurfaceJoin036
import StokesPlane036
import SectionPath036
import ClassEquivalence036
import NativeChain036
import SurfaceRep036
import RawSquare036
import RawTest036
import TopPatch036
import TwoThom036
import ModelPairing036
import TwoLinearAction036
import CrossInduction036
import CastTwo036
import FrameMarked036
import UnitCup036
import ChartRay036
import ExceptionalMatrix036
import RealTopCup036
import RationalAW036
import BallAngles036
import RatKronecker036

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option quotPrecheck false
set_option maxHeartbeats 2400000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false

open Set Filter Function Topology MeasureTheory
open scoped ContDiff Topology BigOperators

namespace Knot036.Coh
open Knot036.Chart Knot036.Forms
open KnotHolonomy.ContractRevision20261117.SourceForward0306

private theorem wedge_left_zero (k : ℕ) (b : Plane [⋀^Fin k]→L[ℝ] ℂ) :
    SC03.complexWedge₁ k (0 : Plane [⋀^Fin 1]→L[ℝ] ℂ) b = 0 := by
  apply ContinuousAlternatingMap.ext
  intro v
  simp [SC03.complexWedge₁_apply]

private theorem support_of_wedge {E : Type*} [Zero E] (f : Plane → E)
    (a : Plane → Plane [⋀^Fin 1]→L[ℝ] ℂ) (h : ∀ z, a z = 0 → f z = 0) :
    tsupport f ⊆ tsupport a := by
  apply closure_minimal _ (isClosed_tsupport a)
  intro z hz
  by_contra hn
  exact hz (h z (image_eq_zero_of_notMem_tsupport hn))

theorem test_stokes (U : Set Plane) (hu : IsOpen U)
    (α : Plane → Plane [⋀^Fin 1]→L[ℝ] ℂ) (β : Plane → Plane [⋀^Fin 2]→L[ℝ] ℂ)
    (ha : ContDiffOn ℝ ∞ α U) (hb : ContDiffOn ℝ ∞ β U)
    (hk : HasCompactSupport α) (hs : tsupport α ⊆ U)
    (hint : IntegrableOn (fun z => (SC03.complexWedge₂₂ (extDerivWithin α U z) (β z) unit).re) U)
    (hz : (∫ z in U, (SC03.complexWedge₂₂ (extDerivWithin α U z) (β z) unit).re) = 0) :
    (∫ z in U, (SC03.complexWedge₁ 3 (α z) (extDerivWithin β U z) unit).re) = 0 := by
  let w (z : Plane) := SC03.complexWedge₁ 2 (α z) (β z)
  let F (z : Plane) := (SC03.complexWedge₂₂ (extDerivWithin α U z) (β z) unit).re
  let G (z : Plane) := (SC03.complexWedge₁ 3 (α z) (extDerivWithin β U z) unit).re
  have hwSupp : tsupport w ⊆ tsupport α := support_of_wedge w α (fun z h => by
    change SC03.complexWedge₁ 2 (α z) (β z) = 0
    rw [h, wedge_left_zero])
  have hwCompact : HasCompactSupport w := hk.of_isClosed_subset (isClosed_tsupport w) hwSupp
  have hwSmooth : ContDiffOn ℝ ∞ w U := SC03.complexWedge₁_smooth ha hb
  have hStokes := three_integral_zero U hu w hwSmooth hwCompact (hwSupp.trans hs)
  have hDβ : ContDiffOn ℝ ∞ (fun z => extDerivWithin β U z) U := by
    let Λ := ContinuousAlternatingMap.alternatizeUncurryFinCLM (n:=2) ℝ Plane ℂ
    have hD : ContDiffOn ℝ ∞ (extDeriv β) U := by
      have he : ContDiffOn ℝ ∞ (Λ ∘ (fderiv ℝ β)) U :=
        Λ.contDiff.comp_contDiffOn (hb.fderiv_of_isOpen (m := ∞) hu (by simp))
      exact he
    exact hD.congr (fun z hz => d_open hu hz β)
  have hGon : ContinuousOn G U :=
    Complex.continuous_re.comp_continuousOn
      ((SC03.complexWedge₁_smooth ha hDβ).continuousOn.eval_const unit)
  have hGSupp : tsupport G ⊆ tsupport α := support_of_wedge G α (fun z h => by
    change (SC03.complexWedge₁ 3 (α z) (extDerivWithin β U z) unit).re = 0
    rw [h, wedge_left_zero] <;> rfl)
  have hGcontinuous : Continuous G := by
    apply continuous_iff_continuousAt.mpr
    intro z
    by_cases h : z ∈ tsupport α
    · exact hGon.continuousAt (hu.mem_nhds (hs h))
    · exact (continuousAt_const (y := (0 : ℝ))).congr_of_eventuallyEq
        (notMem_tsupport_iff_eventuallyEq.mp (fun h' => h (hGSupp h')))
  have hG : Integrable G (volume.restrict U) :=
    (hGcontinuous.integrable_of_hasCompactSupport
      (hk.of_isClosed_subset (isClosed_tsupport G) hGSupp)).integrableOn
  have hF : Integrable F (volume.restrict U) := hint
  have hRead (z : Plane) (hz : z ∈ U) :
      ((extDerivWithin w U z) unit).re = F z - G z := by
    have h := SC03.localWedgeLeibniz₁₂ α β U z ha hb hz (hu.uniqueDiffOn z hz)
    simpa only [ContinuousAlternatingMap.sub_apply, Complex.sub_re] using
      congrArg (fun t : Plane [⋀^Fin 4]→L[ℝ] ℂ => (t unit).re) h
  have hDifference : (∫ z in U, F z - G z) = 0 :=
    (setIntegral_congr_fun hu.measurableSet hRead).symm.trans hStokes
  have hFzero : (∫ z in U, F z) = 0 := hz
  rw [integral_sub hF hG, hFzero, zero_sub] at hDifference
  exact neg_eq_zero.mp hDifference

#print axioms test_stokes
end Knot036.Coh
end
