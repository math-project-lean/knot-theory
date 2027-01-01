import GP031059ActualGlobalSurfaceOrientationRayV2
import Mathlib.Geometry.Manifold.PartitionOfUnity
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Manifold Filter Topology
open scoped Manifold ContDiff Topology
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031061.SurfaceOrient
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031042RadialV2
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031042Band
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031043Outgoing
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031043OverlapV2
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031044Record
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031045V2
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031045Divisor
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031046
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031047
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031048
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031049
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031050
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031051
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031052
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031053
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031054
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031055

open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031056

open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031058

open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031059
local notation "V" => Model 2
local notation "I4" => 𝓡 2
local notation "TopForm" => V [⋀^Fin 2]→L[ℝ] ℝ

section
variable {X ι : Type*} [TopologicalSpace X] [ChartedSpace V X] [IsManifold I4 ∞ X]
    [Fintype ι] (p : SmoothPartitionOfUnity ι I4 X univ) (A : ι → X → TopForm)

def partitionTopForm (q : X) : TopForm := ∑ i, p i q • A i q

omit [IsManifold I4 ∞ X] in
theorem partitionTopForm_apply (q : X) (v : Fin 2 → V) :
    partitionTopForm p A q v = ∑ i, p i q * A i q v := by
  classical
  simp [partitionTopForm,ContinuousAlternatingMap.sum_apply,ContinuousAlternatingMap.smul_apply,smul_eq_mul]

omit [IsManifold I4 ∞ X] in
theorem partitionTopForm_positive (R : X → (Fin 2 → V) → Prop)
    (hA : ∀ (i : ι) (q : X), p i q ≠ 0 → ∀ v, 0 < A i q v ↔ R q v)
    (q : X) (v : Fin 2 → V) : 0 < partitionTopForm p A q v ↔ R q v := by
  classical
  rw [partitionTopForm_apply]
  have hw : ∃ i, 0 < p i q := by
    by_contra! hn
    have hz : ∀ i, p i q = 0 := fun i => le_antisymm (hn i) (p.nonneg i q)
    have hs := p.sum_eq_one (mem_univ q)
    simp only [hz] at hs
    norm_num at hs
  constructor
  · contrapose!
    intro h
    apply Finset.sum_nonpos
    intro i hi
    by_cases hpi : p i q = 0
    · simp [hpi]
    · exact mul_nonpos_of_nonneg_of_nonpos (p.nonneg i q)
        (le_of_not_gt (fun hp => h ((hA i q hpi v).mp hp)))
  · intro h
    obtain ⟨i,hi⟩ := hw
    apply Finset.sum_pos'
    · intro j hj
      by_cases hp : p j q = 0
      · simp [hp]
      · exact mul_nonneg (p.nonneg j q) ((hA j q hp v).mpr h).le
    · exact ⟨i,Finset.mem_univ _,mul_pos hi ((hA i q hi.ne' v).mpr h)⟩

/-- A partition-of-unity realization of a compatible oriented atlas ray
by a genuine smoothly varying, everywhere nonvanishing top form. -/
def smoothOrientationByPartition
    (R : X → (Fin 2 → V) → Prop)
    (hA : ∀ (i : ι) (q : X), p i q ≠ 0 → ∀ v, 0 < A i q v ↔ R q v)
    (hR : ∀ q, ∃ v, R q v)
    (hs : ∀ (i : ι) (a : X), let e := extChartAt I4 a
        ContDiffOn ℝ ∞ (fun z => p i (e.symm z) * A i (e.symm z) (chartFrame a z)) e.target) :
    SmoothOrientation (n := 2) X where
  topForm := partitionTopForm p A
  nonvanishing q := by
    obtain ⟨v,hv⟩ := hR q
    intro he
    have hp := (partitionTopForm_positive p A R hA q v).mpr hv
    rw [he] at hp
    exact (lt_irrefl 0) hp
  coefficients_smooth a := by
    let e := extChartAt I4 a
    change ContDiffOn ℝ ∞ (fun z => partitionTopForm p A (e.symm z) (chartFrame a z)) e.target
    have hq : ContDiffOn ℝ ∞ (fun z => ∑ i, p i (e.symm z) * A i (e.symm z) (chartFrame a z)) e.target :=
      by apply ContDiffOn.sum; intro i hi; exact hs i a
    exact hq.congr (fun z _ => partitionTopForm_apply p A (e.symm z) (chartFrame a z))
end
#print axioms smoothOrientationByPartition
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031061.SurfaceOrient
