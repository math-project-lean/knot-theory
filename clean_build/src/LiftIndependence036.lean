import FiniteBranch036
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
set_option maxHeartbeats 3300000
set_option maxRecDepth 17000
set_option backward.isDefEq.respectTransparency false
open Set Filter Topology CategoryTheory Convexity
open scoped Topology Simplicial ContDiff
namespace Knot036.Forms
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open OX07 SC24 SC22R1

variable {M : Type} [TopologicalSpace M] {N : NativeAtlasData M}
  {k : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem read_unique_open (B : NativeAtlasLaws N) (a : InvariantForm N k)
    (i j : N.Chart) {U : Set E} (hu : IsOpen U)
    {f g : E → N.Model} (hf : ContDiffOn ℝ ∞ f U) (hg : ContDiffOn ℝ ∞ g U)
    (hm : MapsTo f U (N.domain i)) (hn : MapsTo g U (N.domain j))
    (h : ∀ x ∈ U, N.projection i (f x) = N.projection j (g x)) :
    EqOn (liftRead a i f) (liftRead a j g) U := by
  apply on_dense_eq _ hu _ _ (lift_smooth a i hu hf hm).continuousOn
    (lift_smooth a j hu hg hn).continuousOn
  intro V hv hne hsub
  obtain ⟨x,hx⟩ := hne
  obtain ⟨p,rfl,rfl,hp,_⟩ := B.lift_complete i j _ _ (hm (hsub hx)) (hn (hsub hx))
    (h x (hsub hx))
  let W := V ∩ f ⁻¹' N.arrowDomain p
  let t := N.arrow p ∘ f
  have hw : IsOpen W := (hf.continuousOn.mono hsub).isOpen_inter_preimage hv
    (N.arrowDomain_open p)
  have hwu : W ⊆ U := inter_subset_left.trans hsub
  have htw : MapsTo f W (N.arrowDomain p) := fun _ hy => hy.2
  have ht := (N.arrow_smooth p).comp (hf.mono hwu) htw
  have hm' : MapsTo t W (N.domain (N.targetChart p)) := fun _ hy => N.arrow_mem p _ hy.2
  let I₀ := N.order (N.targetChart p)
  letI : NeZero (N.order (N.targetChart p)) := ⟨(N.order_pos _).ne'⟩
  let b := fun r : ZMod I₀ => N.deck (N.targetChart p) r ∘ t
  have he (z) (hz : z ∈ W) : ∃ r, b r z = g z := by
    apply (N.projection_fibres _ _ _ (hm' hz) (hn (hwu hz))).mp
    exact (N.arrow_projection p _ hz.2).trans (h z (hwu hz))
  have hb (r) : ContinuousOn (b r) W :=
    (N.deck_smooth _ r).continuousOn.comp ht.continuousOn hm'
  obtain ⟨y,hy,r,hr⟩ := common_germ W hw ⟨x,hx,hp⟩ b g hb (hg.continuousOn.mono hwu) he
  have h₀ := arrow_read a p ((hf.contDiffAt (hu.mem_nhds (hwu hy))).differentiableAt
    (by simp)) hy.2
  have h₁ := deck_read a _ r ((ht.contDiffAt (hw.mem_nhds hy)).differentiableAt (by simp))
    (hm' hy)
  refine ⟨y,hy.1,h₀.symm.trans (h₁.symm.trans ?_)⟩
  change liftRead a _ (b r) y = _
  unfold liftRead
  rw [hr.eq_of_nhds,hr.fderiv_eq]

theorem read_unique (B : NativeAtlasLaws N) (a : InvariantForm N k) (i j : N.Chart)
    {W U V : Set E} (hw : closure (interior W) = W) (hu : IsOpen U) (hv : IsOpen V)
    {f g : E → N.Model} (hf : ContDiffOn ℝ ∞ f U) (hg : ContDiffOn ℝ ∞ g V)
    (hm : MapsTo f U (N.domain i)) (hn : MapsTo g V (N.domain j))
    (h : ∀ x ∈ W, x ∈ U → x ∈ V → N.projection i (f x) = N.projection j (g x))
    (x : E) (hx : x ∈ W) (hxU : x ∈ U) (hxV : x ∈ V) :
    liftRead a i f x = liftRead a j g x := by
  let G := interior W ∩ (U ∩ V)
  have hgu : G ⊆ U := inter_subset_right.trans inter_subset_left
  have hgv : G ⊆ V := inter_subset_right.trans inter_subset_right
  have hop : IsOpen G := isOpen_interior.inter (hu.inter hv)
  have he := read_unique_open B a i j hop (hf.mono hgu) (hg.mono hgv)
    (hm.mono_left hgu) (hn.mono_left hgv)
    (fun y hy => h y (interior_subset hy.1) hy.2.1 hy.2.2)
  have hh : W ∩ (U ∩ V) ⊆ closure G := by
    rintro y ⟨hy,hyi⟩
    have hyp : y ∈ closure (interior W) := by rw [hw]; exact hy
    rw [mem_closure_iff] at hyp ⊢
    intro O hO hyo
    obtain ⟨q,⟨hq,hqq⟩,hq'⟩ := hyp (O ∩ (U ∩ V)) (hO.inter (hu.inter hv)) ⟨hyo,hyi⟩
    exact ⟨q,hq,hq',hqq⟩
  exact he.of_subset_closure
    ((lift_smooth a i hu hf hm).continuousOn.mono (inter_subset_right.trans inter_subset_left))
    ((lift_smooth a j hv hg hn).continuousOn.mono (inter_subset_right.trans inter_subset_right))
    (fun _ hz => ⟨interior_subset hz.1,hz.2⟩) hh ⟨hx,hxU,hxV⟩

#print axioms read_unique_open
#print axioms read_unique
end Knot036.Forms
end
