import ScaledDerivative036
import ZeroPatch036
import K036IncomingDeep
import K036OutgoingDeep
import K036OriginalDiagonal
import K036OutgoingMixed
import K036CapDiagonalIncoming
import K036CapDiagonalOutgoing
import K036SourceExtensionality
import K036CompactDiagonal
import EvalT036

noncomputable section
open Set Function Filter Bundle Manifold CategoryTheory
open scoped Topology ContDiff Manifold unitInterval
namespace Knot036.Two

open KnotHolonomy.ContractRevision20261117.SourceForward0306
open Knot036.Chart DG01 DG01.RationalCap P040SigmaModel P040DG11 P040DG11.Coefficient
open KnotHolonomy.Dots.SharedGeometry

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option maxRecDepth 10000

local instance : NormedAddCommGroup TE09.Plane := inferInstanceAs (NormedAddCommGroup Axis2)
local instance : NormedSpace ℝ TE09.Plane := inferInstanceAs (NormedSpace ℝ Axis2)
local instance : FiniteDimensional ℝ TE09.Plane := inferInstanceAs (FiniteDimensional ℝ Axis2)
local instance : CompleteSpace TE09.Plane := inferInstanceAs (CompleteSpace Axis2)

local notation "I₂" => 𝓘(ℝ, TE09.Plane)
variable {M : Type} [TopologicalSpace M] [ChartedSpace TE09.Plane M]
  [IsManifold I₂ ∞ M]
local notation "TM" => TangentBundle I₂ M

variable [T2Space M] [CompactSpace M]
local notation "B₀" => lowerZero M
local notation "HH" => (PD05.supportPair (B₀)).singularCohomology coeff ℚ coeff 2

theorem patch_orientation (p : M) (e : OpenPartialHomeomorph M Axis2)
    (hp : p ∈ e.source) (i : C(Axis2,M)) (hs : MapsTo i ({0}ᶜ) ({p}ᶜ))
    (hi : ∀ v, i v ∈ e.source) (r : ℝ) (hr : 0 < r)
    (he : ∀ᶠ v in 𝓝 (0 : Axis2), e (i v) = e p + r • v) :
    supportMap coeff 2 {0} {p} i hs modelTwoCubeClass =
      chartPointClass 2 e p hp PD04.literalPlaneTwo := by
  obtain ⟨U,hU,hO,h0⟩ := mem_nhds_iff.mp he
  obtain ⟨L,hL,hdet⟩ := positive_dilation r hr
  have hmem (v) (_ : v ∈ U) : i v ∈ e.source := hi v
  have hx (v) (hv : v ∈ U) : e (i v) - e p = L v := by
    have hv' : e (i v) = e p + r • v := hU hv
    rw [hv',hL,add_sub_cancel_left]
  have h := positive_parametrization_rational_at 2 (by simp) e p hp i hs U hO h0 hmem L hdet hx
    PD04.literalPlaneTwo
  rw [← literalPlane_rational_model]
  k036_done h

theorem patch_index (T : (HH)) (a : TE09.SmoothBaseChart M)
    (Z : Set M) (fin : Z.Finite) (f : C(M,TM)) (hf : MapsTo f Zᶜ (B₀)ᶜ)
    (p : Z) (hp : p.val ∈ a.val.source)
    (hT : (TopPair.singularCohomologyMap (R:=coeff) (k:=ℚ) (M:=coeff)
        (lift_plane a p.val) 2).hom T = planeNormalizedClass)
    (g : Axis2 → Axis2)
    (hG : let e : OpenPartialHomeomorph M Axis2 := a.val
          (∀ y ∈ e.source, f y = ⟨y,tag_back a y (g (e y))⟩) ∧
            ContDiffOn ℝ ∞ g e.target ∧ g (e p.val) = 0 ∧
            Function.Bijective (fderiv ℝ g (e p.val))) :
    let e : OpenPartialHomeomorph M Axis2 := a.val
    ∃ (i : C(Axis2,M)) (hit : ∀ v, i v ∈ Z ↔ v = 0), i 0 = p.val ∧
      supportMap coeff 2 {0} {p.val} i (pointParamPuncture Z 0 i hit p) modelTwoCubeClass =
        chartPointClass 2 e p.val hp PD04.literalPlaneTwo ∧
      evalT T (supportMap coeff 2 Z (B₀) f hf
        (pointParamPush coeff 2 Z 0 i hit modelTwoCubeClass)) =
        ((SignType.sign (fderiv ℝ g (e p.val)).det : ℤ) : ℚ) := by
  let e : OpenPartialHomeomorph M Axis2 := a.val
  obtain ⟨i,r,hr,hi₀,hit,hi,ht,he⟩ := zero_patch e p.val hp Z fin p.property
  refine ⟨i,hit,hi₀,patch_orientation p.val e hp i _ hi r hr he,?_⟩
  obtain ⟨hh,hg,hg₀,hj⟩ := hG
  let q : C(Axis2,Axis2) := ⟨g ∘ e ∘ i,
    hg.continuousOn.comp_continuous (e.continuousOn.comp_continuous i.continuous hi)
      (fun v => e.map_source (hi v))⟩
  have hr' (v : Axis2) : f (i v) = ⟨i v,tag_back a (i v) (q v)⟩ := hh (i v) (hi v)
  have hq : MapsTo q ({(0 : Axis2)}ᶜ) ({(0:Axis2)}ᶜ) := by
    intro v hv h
    have hm : i v ∈ Zᶜ := fun h' => hv ((hit v).mp h')
    have ha : q v = 0 := h
    apply hf hm
    rw [hr',ha,map_zero]
    rfl
  have h₀ : q 0 = 0 := by
    change g (e (i 0)) = 0
    rw [hi₀]
    exact hg₀
  have hEq : ∀ᶠ v in 𝓝 (0 : Axis2), q v = g (e p.val + r • v) :=
    he.mono (fun v h => congrArg g h)
  have hsm := hg.contDiffAt (e.open_target.mem_nhds (e.map_source hp))
  obtain ⟨L,hd,hs⟩ := scaled_derivative g q (e p.val) r hr hsm hj hEq
  exact (eval_point T a p.val hp hT Z f hf i hit q hq hr' hi ht L h₀ hd).trans
    (congrArg (fun t : SignType => ((t:ℤ):ℚ)) hs)
#print axioms patch_orientation
#print axioms patch_index
end Knot036.Two
end
