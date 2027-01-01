import K036CapDiagonalIncoming
import K036CapDiagonalOutgoing
import K036SourceExtensionality
import K036CompactDiagonal
import OutgoingMass
import LeftBackEnergy
import CoordinateSymbol
import AddedMove
import ClosedCoreDiagonal
import PositiveChart036
import RationalAbs036
import TwoLog036
import MiddleSign036
import RationalReps036
import CastRead036
import RawTests036
import ThomSign036
import ChainSupport036
import SurfaceMarks036
import LiftIndependence036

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
open OX07 SC24

local instance (X : SSet.{0}) (i : ℕ) : AddCommGroup (SC20Actual.Cochain X i) :=
  inferInstanceAs (AddCommGroup (((X.chainComplex rationalCoeff).X i) ⟶ complexCoeff))


theorem extend_closed {M : Type} [TopologicalSpace M] (N : NativeAtlasData M) (n : ℕ)
    (h : capOk N Set.univ (n + 1)) (a : SC20Actual.Cochain (nativeSSet N) n)
    (ha : cochainD _ n a = 0) :
    ∃ b : SC20Actual.Cochain (ordinarySSet (M := M)) n,
      cochainD _ n b = 0 ∧ cochainPullback (nativeInclusion N) n b = a := by
  let C := (nativeSSet N).chainComplex rationalCoeff
  let F := SSet.chainComplexMap (nativeInclusion N) rationalCoeff
  let i (k : ℕ) : ↥(C.X k) →ₗ[ℚ] Ch M k := (F.f k).hom
  let dn : ↥(C.X (n + 1)) →ₗ[ℚ] ↥(C.X n) := (C.d (n + 1) n).hom
  let B : Submodule ℚ (Ch M n) := LinearMap.range (face M n)
  let J : ↥(C.X n) →ₗ[ℚ] (Ch M n ⧸ B) := B.mkQ.comp (i n)
  have hInjective : Function.Injective (i n) :=
    (ModuleCat.mono_iff_injective (F.f n)).1 (inclusion_mono (nativeSingular N) n)
  have hNatural (v : ↥(C.X (n + 1))) : face M n (i (n + 1) v) = i n (dn v) := by
    exact congrArg (fun f => ModuleCat.Hom.hom f v) (F.comm (n + 1) n)
  have hKer : LinearMap.ker J ≤ LinearMap.ker a.hom := by
    intro t ht
    have htB : B.mkQ (i n t) = 0 := ht
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at htB
    obtain ⟨z, hz⟩ := htB
    have hTop : z ∈ onSet (Set.univ : Set M) (n + 1) :=
      (onSet_iff Set.univ z).mpr (fun _ _ _ => Set.mem_univ _)
    have hBoundary : bd M (n + 1) z ∈ lifted N (n + 1 - 1) := by
      change face M n z ∈ lifted N n
      exact ⟨t, hz.symm⟩
    obtain ⟨w, _, hw⟩ := h z hTop hBoundary
    obtain ⟨v, hv⟩ := hw
    have hZero : face M n (face M (n + 1) w) = 0 := bd_twice (n := n + 1) w
    have hReplace : i (n + 1) v = z - face M (n + 1) w := hv
    have hNative : i n t = i n (dn v) := by
      calc
        _ = face M n z := hz.symm
        _ = face M n (z - face M (n + 1) w) := by rw [map_sub, hZero, sub_zero]
        _ = face M n (i (n + 1) v) := congrArg (face M n) hReplace.symm
        _ = _ := hNatural v
    change a.hom t = 0
    rw [hInjective hNative]
    exact congrArg (fun d => ModuleCat.Hom.hom d v) ha
  let aR : LinearMap.range J →ₗ[ℚ] ℂ :=
    ((LinearMap.ker J).liftQ a.hom hKer).comp J.quotKerEquivRange.symm.toLinearMap
  obtain ⟨L, hL⟩ := LinearMap.exists_extend aR
  have hRead (t : ↥(C.X n)) : L (J t) = a.hom t := by
    let tR : LinearMap.range J := ⟨J t, ⟨t, rfl⟩⟩
    have h := LinearMap.congr_fun hL tR
    change L (J t) = aR tR at h
    have hValue : aR tR = a.hom t := by
      change ((LinearMap.ker J).liftQ a.hom hKer)
        (J.quotKerEquivRange.symm ⟨J t, ⟨t, rfl⟩⟩) = a.hom t
      rw [LinearMap.quotKerEquivRange_symm_apply_image] <;> rfl
    exact h.trans hValue
  let b : SC20Actual.Cochain (ordinarySSet (M := M)) n := ModuleCat.ofHom (L.comp B.mkQ)
  refine ⟨b, ?_, ?_⟩
  · apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro z
    change L (B.mkQ (face M n z)) = 0
    have hz : B.mkQ (face M n z) = 0 := by
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      exact ⟨z, rfl⟩
    rw [hz, map_zero]
  · apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro t
    exact hRead t

#print axioms extend_closed

end Knot036.Chains
end
