import OneChart036
import P053E29OriginalLocalQuotientAtlas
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
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus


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

def follows_deck (a : ι → Plane → PE k) (χ : ZMod n → ℂ) : Prop :=
  ∀ l i j z, z ∈ ((ds) l i j).source → ∀ v,
    a j ((ds) l i j z) ((dl) l i j z ∘ v) = χ l * a i z v

theorem pb_arrow (a : NForm M k) (l : ZMod n) (i j : ι)
    (z : Plane) (hz : z ∈ ((ds) l i j).source) (v : Fin k → Plane) :
    coord (C i) (pb (base l).contMDiff k a).val z v =
      coord (C j) a.val ((ds) l i j z) ((dl) l i j z ∘ v) := by
  obtain ⟨hy,hj⟩ := (change_source (eu) C base l i j z).mp hz
  rw [coord_pb_arrow _ _ _ (C i) (C j) z hy hj]
  change ((coord (C j) a.val ((ds) l i j z)).compContinuousLinearMap
    (fderiv ℝ ((ds) l i j) z)) v = _
  rw [← changeDerivative_fderiv _ _ _ _ _ _ z hz]
  rfl

include D in
theorem from_deck (a : ι → Plane → PE k) (χ : ZMod n → ℂ)
    (hχ : χ 0 = 1) (hs : ∀ i, ContDiffOn ℝ ∞ (a i) (C i).target)
    (h : follows_deck C base a χ) :
    ∃ b : NForm M k, (∀ i z, z ∈ (C i).target → coord (C i) b.val z = a i z) ∧
      ∀ l, pb (base l).contMDiff k b = χ l • b := by
  have hc (i j : ι) : let e := (C i).symm.trans (C j)
      ∀ z ∈ e.source, (a j (e z)).compContinuousLinearMap (fderiv ℝ e z) = a i z := by
    intro e z hz
    have ht : z ∈ ((ds) 0 i j).source := by rw [change_source,D.base_zero]; exact hz
    have he : ⇑((ds) 0 i j) = ⇑e := by
      funext y
      change C j (base 0 ((C i).symm y)) = C j ((C i).symm y)
      rw [D.base_zero]
    apply ContinuousAlternatingMap.ext
    intro v
    rw [← he,← changeDerivative_fderiv _ _ _ _ _ _ z ht]
    exact (h 0 i j z ht v).trans (by rw [hχ,one_mul])
  obtain ⟨b,hb⟩ := assemble_smooth C D.chart_cover a hs hc
  refine ⟨b,hb,fun l => Subtype.ext (coord_ext C D.chart_cover ?_)⟩
  intro i z hz
  obtain ⟨j,hj⟩ := D.chart_cover (base l ((C i).symm z))
  have ht := (change_source (eu) C base l i j z).mpr ⟨hz,hj⟩
  have hy : ((ds) l i j z) ∈ (C j).target := (C j).toPartialEquiv.map_source hj
  apply ContinuousAlternatingMap.ext
  intro v
  change coord (C i) (pb (base l).contMDiff k b).val z v = χ l * (coord (C i) b.val z v)
  rw [pb_arrow C base b l i j _ ht,hb _ _ hy,hb _ _ hz]
  exact h _ _ _ _ ht _

#print axioms follows_deck
#print axioms pb_arrow
#print axioms from_deck
end Knot036.Tail
end
