import EntryCharts036
import PositiveQuotient036
import EnergyBook036
import NativeChartRules036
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


open SC01 Manifold
open scoped Manifold
universe u v w
variable {M : Type u} [TopologicalSpace M] [ChartedSpace Plane M] {k : ℕ}
local notation "eu" => 𝓘(ℝ,Plane)

variable [IsManifold (eu) ∞ M]
local notation "PSC" n:arg => ((Plane × ℝ) [⋀^Fin n]→L[ℝ] ℂ)

open P043LocalQuotientAtlas P037OriginalFlat
variable [T2Space M] {n : ℕ} {ι : Type u} {X : Type u} [TopologicalSpace X]
  (C : ι → Patch M) (base : ZMod n → Diffeomorph (eu) (eu) M M ∞)
  (D : CoverData (eu) C base X)
local notation "J" => P043LocalQuotientAtlas.Arrow (ι:=ι) (n:=n)

variable (g : NativeMetricData (P043LocalQuotientAtlas.atlas (eu) C base D))
local notation "R" => fun i => onFrame (C i).target (g.tensor i) (g.symmetric i) (g.positive i)

theorem quotient_book :
    energy_book C (fun i z => density4 (g.tensor i z)) (R) := by
  refine ⟨positive_quotient C base D g,?_,?_,?_⟩
  · intro i
    exact coframeField_inverse_smooth _ _ (g.symmetric i) (g.positive i)
      (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis (g.smooth i)
  · intro i z hz
    refine (frame_volume _ _ ?_ (onFrame_metric _ _ (g.symmetric i) (g.positive i) z hz)).2
    rw [funext (onFrame_basis _ _ (g.symmetric i) (g.positive i) z hz)]
    exact frame_oriented g i z hz
  intro i j e z hz
  let a : J := ⟨i,j,0⟩
  let t := changeMap (eu) C base 0 i j
  have ht : z ∈ t.source := by
    rw [show t.source = (changeMap (eu) C base 0 i j).source from rfl,change_source,D.base_zero]
    exact hz
  have he : ⇑t = ⇑e := by
    funext y
    change C j (base 0 ((C i).symm y)) = C j ((C i).symm y)
    rw [D.base_zero]
  let L : Plane →L[ℝ] Plane := (changeDerivative (eu) C base 0 i j z).toContinuousLinearMap
  have hl : L = fderiv ℝ e z := by
    rw [← he]
    exact changeDerivative_fderiv _ _ _ _ _ _ _ ht
  have hy : e z ∈ (C j).target := (C j).toPartialEquiv.map_source hz.2
  refine ⟨g.tensor j (e z),onFrame_metric _ _ (g.symmetric j) (g.positive j) _ hy,?_⟩
  intro l k
  have h : g.tensor j (t z) (L (frameVector ((R) i z) l)) (L (frameVector ((R) i z) k)) =
      g.tensor i z (frameVector ((R) i z) l) (frameVector ((R) i z) k) :=
    g.arrow_covariant a z ht _ _
  rw [he,hl] at h
  exact h.trans (onFrame_metric _ _ (g.symmetric i) (g.positive i) z hz.1 l k)

#print axioms quotient_book
end Knot036.Tail
end
