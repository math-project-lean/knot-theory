import SC25SupportCechComparison
import SC25SupportConvexModels

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
open Set CategoryTheory
open scoped Simplicial Manifold

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC25
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open SourceCapFilledChartedSpace AD05H1051 AD05T1059

def chartSubcover (V : Set E4) {m : ℕ} (U : Fin m → Set E4) (i : Fin m) : Set V :=
  Subtype.val ⁻¹' U i

def chartCell (V : Set E4) {m k : ℕ} (U : Fin m → Set E4)
    (l : actualOrderedLabels (ι:=Fin m) k) : Set E4 :=
  {z | z ∈ V ∧ ∀ j, z ∈ U (l j)}

def chartCellHomeomorph (V : Set E4) {m k : ℕ} (U : Fin m → Set E4)
    (l : actualOrderedLabels (ι:=Fin m) k) :
    (actualLabelIntersection (chartSubcover V U) l) ≃ₜ chartCell V U l where
  toFun z := ⟨z.val.val,z.val.property,z.property⟩
  invFun z := ⟨⟨z.val,z.property.1⟩,z.property.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)

theorem chart_finite_convex_cover_quasiIso (p : SC01.Filled x d n)
    (V : Set E4)
    (htarget : letI := capFilledChartedSpace x d n hn
      V ⊆ (extChartAt (𝓡∂4) p).target)
    {m : ℕ} (U : Fin m → Set E4) (hU : ∀ i, IsOpen (U i))
    (hcov : ∀ z ∈ V, ∃ i, z ∈ U i)
    (hconv : ∀ (k : ℕ) (l : actualOrderedLabels (ι:=Fin m) (k+1)),
      Convex ℝ (chartCell V U l)) :
    QuasiIso (P013Local.absoluteInclusion x d n hn
      (chartDomainInclusion x d n hn p V htarget)) := by
  classical
  let ι := chartDomainInclusion x d n hn p V htarget
  apply localSmooth_comparison_of_cover x d n hn ι (chartSubcover V U)
  · intro i
    exact (hU i).preimage continuous_subtype_val
  · apply Set.eq_univ_of_forall
    intro z
    obtain ⟨i,hi⟩ := hcov z.val z.property
    exact mem_iUnion.mpr ⟨i,hi⟩
  · intro k l
    let e := chartCellHomeomorph V U l
    by_cases he : Nonempty (chartCell V U l)
    · let b := Classical.choice he
      exact convex_chart_model_quasiIso x d n hn
        (localRestriction x d n ι (actualLabelIntersection (chartSubcover V U) l))
        p (chartCell V U l) (hconv k l) e b (fun z hz => htarget hz.1)
        (fun _ => rfl)
    · letI : IsEmpty (actualLabelIntersection (chartSubcover V U) l) :=
        ⟨fun z => he ⟨e z⟩⟩
      exact empty_local_quasiIso x d n hn _

end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC25
