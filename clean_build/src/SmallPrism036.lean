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
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false

open Set Function Filter Topology CategoryTheory CategoryTheory.Limits
open scoped Topology Simplicial BigOperators

namespace Knot036.Chains

open KnotHolonomy.ContractRevision20261117.SourceForward0306
open SC20Actual AD01Reentry1013 AD01Reentry1014 AD02Reentry1015 AD03Reentry1023 P009Relative

private theorem inside_affine {M : Type} [TopologicalSpace M] (U : Set M) :
    AffineClosed (insideSubcomplex U) := by
  have htop : AffineClosed (⊤ : Species M) := by
    intro m k s hs v
    exact Set.mem_univ _
  have hS : AffineClosed (supported (⊤ : Species M) U) :=
    supported_affine_closed _ htop U
  have hE : supported (⊤ : Species M) U = insideSubcomplex U := top_inf_eq _
  rw [hE] at hS
  exact @hS

private theorem fits_mono_shrink {M : Type} [TopologicalSpace M] {K L : Species M}
    (h : K ≤ L) (n : ℕ) : fits K n ≤ fits L n := by
  intro c hc
  obtain ⟨z, rfl⟩ := hc
  let F := (SSet.chainComplexFunctor (ModuleCat ℚ)).obj rationalCoeff
  let i := SSet.Subcomplex.homOfLE h
  have hi : SSet.chainComplexMap i rationalCoeff ≫ inclusion L = inclusion K := by
    change F.map i ≫ F.map L.ι = F.map K.ι
    rw [← F.map_comp, SSet.Subcomplex.homOfLE_ι h]
  refine ⟨((SSet.chainComplexMap i rationalCoeff).f n).hom z, ?_⟩
  exact congrArg
    (fun f : chains K ⟶ (Singular (Y := M)).chainComplex rationalCoeff => (f.f n).hom z) hi

private theorem prismIter_same_ambient {M : Type} [TopologicalSpace M] (K L : Species M)
    (hK : AffineClosed K) (hL : AffineClosed L) (n k : ℕ)
    (c : (chains K).X n) (d : (chains L).X n)
    (h : ((inclusion K).f n).hom c = ((inclusion L).f n).hom d) :
    ((inclusion K).f (n + 1)).hom (prismIter K hK n k c) =
      ((inclusion L).f (n + 1)).hom (prismIter L hL n k d) := by
  unfold prismIter
  rw [map_sum,map_sum]
  refine Finset.sum_congr rfl ?_
  intro i _
  have hsd :
      ((inclusion K).f n).hom (sdIter K hK n i c) =
        ((inclusion L).f n).hom (sdIter L hL n i d) := by
    rw [sdIter_readback K hK (subdivisionPacket K hK),
      sdIter_readback L hL (subdivisionPacket L hL), h]
  have hl := ConcreteCategory.congr_hom (prism_inclusion K hK n) (sdIter K hK n i c)
  have hr := ConcreteCategory.congr_hom (prism_inclusion L hL n) (sdIter L hL n i d)
  exact hl.trans
    ((congrArg ((TauCeti.singularPrismX rationalCoeff (TopCat.of M) n).hom) hsd).trans hr.symm)

theorem shrink_step {M : Type} [TopologicalSpace M] (N : NativeAtlasData M) (U : Set M)
    {ι : Type} (W : ι → Set M) (ho : ∀ i, IsOpen (W i)) (hw : ⋃ i, W i = univ)
    (n : ℕ) (c : Ch M (n + 1)) (hc : c ∈ onSet U (n + 1))
    (hd : face M n c ∈ lifted N n) :
    ∃ b : Ch M (n + 2), b ∈ onSet U (n + 2) ∧
      ∃ a : Ch M (n + 1), a ∈ onSet U (n + 1) ∧
        a ∈ fits (smallSpecies (⊤ : Species M) W) (n + 1) ∧
          c - face M (n + 1) b - a ∈ lifted N (n + 1) := by
  let K := insideSubcomplex U
  let L := nativeSingular N
  have hK : AffineClosed K := inside_affine U
  have hL : AffineClosed L := native_affine_closed SC20.actual AD01Data.actual N
  obtain ⟨c₀, hc₀⟩ := hc
  obtain ⟨d₀, hd₀⟩ := hd
  obtain ⟨k, hk⟩ := eventually_small_all K hK (subdivisionPacket K hK) W ho hw (n + 1) c₀
  let aK := sdIter K hK (n + 1) k c₀
  let bK := prismIter K hK (n + 1) k c₀
  let a := ((inclusion K).f (n + 1)).hom aK
  let b := ((inclusion K).f (n + 2)).hom bK
  obtain ⟨a₀, ha₀⟩ := hk k le_rfl
  have hSmall : a ∈ fits (smallSpecies K W) (n + 1) := by
    refine ⟨a₀, ?_⟩
    have hi := ConcreteCategory.congr_hom (smallForget_inclusion K W (n + 1)) a₀
    exact hi.symm.trans (congrArg ((inclusion K).f (n + 1)).hom ha₀)
  have hSmallLE : smallSpecies K W ≤ smallSpecies (⊤ : Species M) W := by
    unfold smallSpecies
    exact inf_le_inf le_top le_rfl
  let p := ((chains K).d (n + 1) n).hom c₀
  have hBD : ((inclusion K).f n).hom p = ((inclusion L).f n).hom d₀ := by
    calc
      _ = face M n (((inclusion K).f (n + 1)).hom c₀) :=
        (ConcreteCategory.congr_hom ((inclusion K).comm (n + 1) n) c₀).symm
      _ = face M n c := congrArg (face M n) hc₀
      _ = _ := hd₀.symm
  let e := ((inclusion K).f (n + 1)).hom (prismIter K hK n k p)
  have hNative : e ∈ lifted N (n + 1) := by
    refine ⟨prismIter L hL n k d₀, ?_⟩
    exact (prismIter_same_ambient K L hK hL n k p d₀ hBD).symm
  have hFace :
      ((inclusion K).f (n + 1)).hom (((chains K).d (n + 2) (n + 1)).hom bK) =
        face M (n + 1) b :=
    (ConcreteCategory.congr_hom ((inclusion K).comm (n + 2) (n + 1)) bK).symm
  have hBoundary := congrArg ((inclusion K).f (n + 1)).hom
    (prismIter_boundary K hK (subdivisionPacket K hK) n k c₀)
  rw [map_add, map_sub] at hBoundary
  change _ + e = ((inclusion K).f (n+1)).hom c₀ - a at hBoundary
  rw [show ((inclusion K).f (n+1)).hom c₀ = c from hc₀] at hBoundary
  change ((inclusion K).f (n + 1)).hom (((chains K).d (n + 2) (n + 1)).hom bK) + e =
    c - a at hBoundary
  rw [hFace] at hBoundary
  have hDiff : c - face M (n + 1) b - a = e := by
    calc
      _ = (c - a) - face M (n + 1) b := sub_right_comm _ _ _
      _ = e := by rw [← hBoundary,add_sub_cancel_left]
  exact ⟨b, ⟨bK, rfl⟩, a, ⟨aK, rfl⟩, fits_mono_shrink hSmallLE (n + 1) hSmall,
    hDiff.symm ▸ hNative⟩

#print axioms shrink_step

end Knot036.Chains
end
