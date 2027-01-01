import DeckSmooth036
import PositiveQuotient036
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
open Set
open Filter
open Function
open MeasureTheory
open Topology
open scoped ContDiff Topology BigOperators Matrix
open Knot036.Chart
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.FullContracts20261013.ASDGeometry
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.P007I13.GaugeTrace
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open NativeFiniteJets
open NativeInvariantSmoothing
open P038Geometry


open SC01
open Manifold
open scoped Manifold
universe u v w
variable {M : Type u} [TopologicalSpace M] [ChartedSpace Plane M] {k : ℕ}
local notation "eu" => 𝓘(ℝ,Plane)

variable [IsManifold (eu) ∞ M]
local notation "PS" => (Plane × ℝ)
local notation "euS" => 𝓘(ℝ,Plane × ℝ)
local notation "piH" => (eu).prod 𝓘(ℝ,ℝ)
local notation "PSC" n:arg => ((Plane × ℝ) [⋀^Fin n]→L[ℝ] ℂ)

open P043LocalQuotientAtlas
open P037OriginalFlat
variable [T2Space M] {n : ℕ} {ι : Type u} {X : Type u} [TopologicalSpace X]
  (C : ι → Patch M) (base : ZMod n → Diffeomorph (eu) (eu) M M ∞)
  (D : CoverData (eu) C base X)
local notation "A" => P043LocalQuotientAtlas.atlas (eu) C base D
local notation "J" => P043LocalQuotientAtlas.Arrow (ι:=ι) (n:=n)
local notation "ds" => changeMap (eu) C base
local notation "dl" => changeDerivative (eu) C base

include D in
theorem pull_power (a : NForm M k) (c : ℂ) (h : pb (base 1).contMDiff k a = c • a)
    (l : ZMod n) [NeZero n] : pb (base l).contMDiff k a = c ^ l.val • a := by
  have step (j : ℕ) : pb (base (j:ZMod n)).contMDiff k a = c ^ j • a := by
    induction j with
    | zero =>
      rw [Nat.cast_zero,pow_zero,one_smul]
      apply Subtype.ext
      apply coord_ext C D.chart_cover
      intro i z hz
      rw [coord_pb _ _ _ _ hz]
      have he : ⇑(base 0) ∘ (C i).symm = ⇑(C i).symm := funext (fun y => D.base_zero _)
      rw [he]
      rfl
    | succ j ih =>
      have hm : pb (base ((j:ZMod n)+1)).contMDiff k a =
          pb (base 1).contMDiff k (pb (base (j:ZMod n)).contMDiff k a) := by
        apply Subtype.ext
        apply coord_ext C D.chart_cover
        intro i z hz
        rw [coord_pb _ _ _ _ hz,coord_pb _ _ _ _ hz]
        have hh := (C i).symm.contMDiffOn.contMDiffAt ((C i).open_target.mem_nhds hz)
        rw [face_pb _ _ ((base 1).contMDiff.contMDiffAt.comp z hh)]
        exact congrArg (fun f : Plane → M => face f a.val z) (funext fun t =>
          D.base_add _ _ ((C i).symm t))
      rw [Nat.cast_succ,hm,ih,map_smul,h,pow_succ,mul_smul]
  simpa only [ZMod.natCast_zmod_val] using step l.val

theorem deck_values (a : NForm M k) (χ : ZMod n → ℂ)
    (h : ∀ l, pb (base l).contMDiff k a = χ l • a) :
    follows_deck C base (fun i => coord (C i) a.val) χ := by
  intro l i j z hz v
  have hx : z ∈ (C i).target := ((change_source _ _ _ _ _ _ _).mp hz).1
  rw [← pb_arrow C base a l i j z hz,h]
  rfl

#print axioms pull_power
#print axioms deck_values
end Knot036.Tail
end
