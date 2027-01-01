import K036CapDiagonalIncoming
import K036CapDiagonalOutgoing
import K036SourceExtensionality
import K036CompactDiagonal
import OutgoingMass
import LeftBackEnergy
import CoordinateSymbol
import AddedMove
import SlidePoint036
import PointSplit036
import ClosedCoreDiagonal
import ThomSign036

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
local notation "HB" => Coefficient.supportH coeff 2 (B₀)

noncomputable def evalT (T : (HH)) : (HB) →ₗ[ℚ] ℚ where
  toFun v := ((PD05.supportPair (B₀)).singularKronecker (R:=coeff) (M:=coeff)
    ℚ 2 T v).down
  map_add' a b := by rw [map_add]; rfl
  map_smul' c v := by
    exact congrArg ULift.down (((PD05.supportPair (B₀)).singularKronecker (R:=coeff)
      (M:=coeff) ℚ 2 T).hom.map_smul c v)

theorem eval_point (T : (HH)) (a : TE09.SmoothBaseChart M) (p : M) (hp : p ∈ a.val.source)
    (hT : (TopPair.singularCohomologyMap (R:=coeff) (k:=ℚ) (M:=coeff)
      (lift_plane a p) 2).hom T = planeNormalizedClass)
    (Z : Set M) (f : C(M,TM)) (hf : MapsTo f Zᶜ (B₀)ᶜ)
    (i : C(Axis2,M)) (hit : ∀ w, i w ∈ Z ↔ w = 0)
    (q : C(Axis2,Axis2)) (hq : MapsTo q ({(0:Axis2)}ᶜ) ({(0:Axis2)}ᶜ))
    (hr : ∀ v, f (i v) = ⟨i v, tag_back a (i v) (q v)⟩)
    (hi : ∀ v, i v ∈ a.val.source)
    (ht : let e : OpenPartialHomeomorph M Axis2 := a.val
          ∀ v (t : unitInterval), (1-(t:ℝ)) • e (i v) + (t:ℝ) • e p ∈ e.target)
    (L : Axis2 ≃L[ℝ] Axis2) (h0 : q 0 = 0)
    (hd : HasFDerivAt q L.toContinuousLinearMap 0) :
    evalT T (supportMap coeff 2 Z (B₀) f hf
      (pointParamPush coeff 2 Z 0 i hit modelTwoCubeClass)) = ((SignType.sign L.toLinearMap.det : ℤ):ℚ) := by
  have h := (slide_point a p hp Z f hf i hit q hq hr hi ht).congr_singularHomologyMap coeff 2
  have h₁ := thom_sign T (lift_plane a p) hT q L h0 hd hq
  rw [← h] at h₁
  rw [TopPair.singularHomologyMap_comp] at h₁
  k036_done congrArg ULift.down h₁
#print axioms evalT
#print axioms eval_point
end Knot036.Two
end
