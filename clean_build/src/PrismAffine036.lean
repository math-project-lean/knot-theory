import FoldedBall036
import TwelvePrimal
import OutgoingRetainedBand
import TwinSquare
import OriginalPhysicalSquare
import SlidePoint036
import AbsolutePair036
import ChangeMark036
import LiftingForms036
import SurfaceJoin036
import TwoLinear036
import SectionPath036
import ClassEquivalence036
import PointSplit036
import NativeChain036
import SurfaceRep036
import RawSquare036
import RawTest036
import TwoThom036
import ModelPairing036
import TwoLinearAction036
import CrossInduction036
import CastTwo036
import UnitCup036
import ChartRay036
import BallAngles036

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2200000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology CategoryTheory CategoryTheory.Limits
open scoped Topology Simplicial ContDiff
namespace Knot036.Chains
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open SC20Actual AD01Reentry1013 AD01Reentry1014 AD02Reentry1015 AD03Reentry1023 P009Relative

variable {M : Type} [TopologicalSpace M] {N : NativeAtlasData M}


private theorem radial_segment (a : N.Model) {x : N.Model} {r : ℝ}
    (hx : x ∈ Metric.ball a r) (t : unitInterval) :
    (1 - (t : ℝ)) • x + (t : ℝ) • a ∈ Metric.ball a r := by
  have hr : 0 < r := lt_of_le_of_lt dist_nonneg (Metric.mem_ball.mp hx)
  exact convex_ball a r hx (Metric.mem_ball_self hr)
    (sub_nonneg.mpr t.property.2) t.property.1 (sub_add_cancel 1 (t : ℝ))

theorem radial_prism (B : NativeAtlasLaws N) (i : N.Chart) (a : N.Model) {r : ℝ}
    (hb : Metric.ball a r ⊆ N.domain i) {T : TopCat.of M ⟶ TopCat.of M}
    (H : TopCat.Homotopy (𝟙 (TopCat.of M)) T)
    (h : ∀ x ∈ Metric.ball a r, ∀ t : unitInterval,
      H (t, N.projection i x) =
        N.projection i ((1 - (t : ℝ)) • x + (t : ℝ) • a)) :
    nativeMove N (N.projection i '' Metric.ball a r) H := by
  refine ⟨⟨N.projection i a, ?_⟩, ?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    calc
      _ = H (1, N.projection i x) := (H.map_one_left _).symm
      _ = N.projection i ((1 - (1 : ℝ)) • x + (1 : ℝ) • a) := h x hx 1
      _ = _ := by simp
  · rintro t _ ⟨x, hx, rfl⟩
    exact ⟨_, radial_segment a hx t, (h x hx t).symm⟩
  · intro k s hs hn z
    let E := Fin (k+1) → ℝ
    let z₀ : E := fun j => z.1.weights j
    obtain ⟨j, V, hV, hzV, F, hF, hFD, hRead⟩ := hn z.1
    obtain ⟨x, hx, he⟩ := hs z.1
    have hxRead : N.projection j (F z₀) = N.projection i x :=
      (hRead z.1 hzV).trans he.symm
    obtain ⟨q, hSource, hTarget, hzq, hqx⟩ :=
      B.lift_complete j i (F z₀) x (hFD hzV) (hb hx) hxRead
    let W : Set E := V ∩ F ⁻¹' N.arrowDomain q
    let f : E → N.Model := N.arrow q ∘ F
    have hW : IsOpen W := hF.continuousOn.isOpen_inter_preimage hV (N.arrowDomain_open q)
    have hf : ContDiffOn ℝ ∞ f W :=
      (N.arrow_smooth q).comp (hF.mono inter_subset_left) (fun _ hw => hw.2)
    let W₁ : Set E := W ∩ f ⁻¹' Metric.ball a r
    have hW₁ : IsOpen W₁ := hf.continuousOn.isOpen_inter_preimage hW Metric.isOpen_ball
    have hzW₁ : z₀ ∈ W₁ := ⟨⟨hzV, hzq⟩, show N.arrow q (F z₀) ∈ Metric.ball a r by rw [hqx]; exact hx⟩
    let P : Set (E × ℝ) := Prod.fst ⁻¹' W₁
    let G : E × ℝ → N.Model := fun y => (1 - y.2) • f y.1 + y.2 • a
    have hP : IsOpen P := hW₁.preimage continuous_fst
    have hf₁ : ContDiffOn ℝ ∞ (fun y : E × ℝ => f y.1) P :=
      (hf.mono (show W₁ ⊆ W from inter_subset_left)).comp contDiff_fst.contDiffOn (fun _ hy => hy)
    have hsnd : ContDiffOn ℝ ∞ (Prod.snd : E × ℝ → ℝ) P := contDiff_snd.contDiffOn
    have hG : ContDiffOn ℝ ∞ G P :=
      ((contDiffOn_const.sub hsnd).smul hf₁).add (hsnd.smul contDiffOn_const)
    let Ω : Set (E × ℝ) := P ∩ G ⁻¹' N.domain i
    have hΩ : IsOpen Ω := hG.continuousOn.isOpen_inter_preimage hP (N.domain_open i)
    have hzΩ : prismCoordinates z ∈ Ω := by
      refine ⟨hzW₁, ?_⟩
      exact hb (radial_segment a hzW₁.2 z.2)
    refine ⟨i, Ω, hΩ, hzΩ, G, hG.mono inter_subset_left, (fun _ hy => hy.2), ?_⟩
    intro w hw
    let v : E := fun j => w.1.weights j
    have hv : v ∈ W₁ := hw.1
    have hvRead : N.projection i (f v) = spl s w.1 := by
      have hArrow := N.arrow_projection q (F v) hv.1.2
      rw [hSource, hTarget] at hArrow
      exact hArrow.trans (hRead w.1 hv.1.1)
    change N.projection i ((1 - (w.2 : ℝ)) • f v + (w.2 : ℝ) • a) =
      H (w.2, spl s w.1)
    rw [← hvRead]
    exact (h (f v) hv.2 w.2).symm

#print axioms radial_prism

end Knot036.Chains

end
