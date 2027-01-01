import SC25SupportBoxGeometry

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

def chartModelSubcover {X : Type} [TopologicalSpace X] {V : Set E4}
    (e : X ≃ₜ V) {m : ℕ} (U : Fin m → Set E4) (i : Fin m) : Set X :=
  (fun z => (e z).val) ⁻¹' U i

def chartModelCellHomeomorph {X : Type} [TopologicalSpace X] {V : Set E4}
    (e : X ≃ₜ V) {m k : ℕ} (U : Fin m → Set E4)
    (l : actualOrderedLabels (ι:=Fin m) k) :
    (actualLabelIntersection (chartModelSubcover e U) l) ≃ₜ chartCell V U l where
  toFun z := ⟨(e z.val).val,(e z.val).property,z.property⟩
  invFun z := ⟨e.symm ⟨z.val,z.property.1⟩,by
    change ∀ j, (e (e.symm ⟨z.val,z.property.1⟩)).val ∈ U (l j)
    rw [e.apply_symm_apply]
    exact z.property.2⟩
  left_inv z := by apply Subtype.ext; exact e.symm_apply_apply z.val
  right_inv z := by
    apply Subtype.ext
    change (e (e.symm ⟨z.val,z.property.1⟩)).val = z.val
    rw [e.apply_symm_apply]
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)

theorem chart_model_cover_quasiIso {X : Type} [TopologicalSpace X]
    (ι : C(X,SC01.Filled x d n)) (p : SC01.Filled x d n) (V : Set E4) (e : X ≃ₜ V)
    (htarget : letI := capFilledChartedSpace x d n hn
      V ⊆ (extChartAt (𝓡∂4) p).target)
    (hι : ∀ y, ι y = chartDomainInclusion x d n hn p V htarget (e y))
    {m : ℕ} (U : Fin m → Set E4) (hU : ∀ i, IsOpen (U i))
    (hcov : ∀ z ∈ V, ∃ i, z ∈ U i)
    (hconv : ∀ (k : ℕ) (l : actualOrderedLabels (ι:=Fin m) (k+1)),
      Convex ℝ (chartCell V U l)) :
    QuasiIso (P013Local.absoluteInclusion x d n hn ι) := by
  classical
  apply localSmooth_comparison_of_cover x d n hn ι (chartModelSubcover e U)
  · intro i
    exact (hU i).preimage (continuous_subtype_val.comp e.continuous)
  · apply Set.eq_univ_of_forall
    intro z
    obtain ⟨i,hi⟩ := hcov (e z).val (e z).property
    exact mem_iUnion.mpr ⟨i,hi⟩
  · intro k l
    let ecell := chartModelCellHomeomorph e U l
    by_cases he : Nonempty (chartCell V U l)
    · let b := Classical.choice he
      apply convex_chart_model_quasiIso x d n hn
        (localRestriction x d n ι (actualLabelIntersection (chartModelSubcover e U) l))
        p (chartCell V U l) (hconv k l) ecell b (fun z hz => htarget hz.1)
      intro z
      change ι z.val = _
      rw [hι]
      rfl
    · letI : IsEmpty (actualLabelIntersection (chartModelSubcover e U) l) :=
        ⟨fun z => he ⟨ecell z⟩⟩
      exact empty_local_quasiIso x d n hn _

def outsideBoxDomain (V : Set E4) (a b : Fin 4 → ℝ) : Set V :=
  {z | z.val ∉ coordinateBox a b}

def outsideBoxHomeomorph (V : Set E4) (a b : Fin 4 → ℝ) :
    outsideBoxDomain V a b ≃ₜ ↥(V \ coordinateBox a b) where
  toFun z := ⟨z.val.val,z.val.property,z.property⟩
  invFun z := ⟨⟨z.val,z.property.1⟩,z.property.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

theorem chart_box_boundary_comparison (p : SC01.Filled x d n)
    (V : Set E4) (hV : Convex ℝ V)
    (htarget : letI := capFilledChartedSpace x d n hn
      V ⊆ (extChartAt (𝓡∂4) p).target) (a b : Fin 4 → ℝ) :
    QuasiIso (P013Local.absoluteInclusion x d n hn
      (localRestriction x d n (chartDomainInclusion x d n hn p V htarget)
        (outsideBoxDomain V a b))) :=
  chart_model_cover_quasiIso x d n hn _ p (V \ coordinateBox a b)
    (outsideBoxHomeomorph V a b) (fun _ hz => htarget hz.1) (fun _ => rfl)
    (boxSide a b) (boxSide_open a b) (fun _ hz => boxSide_covers a b hz.2)
    (box_complement_cell_convex V hV a b)

end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC25
