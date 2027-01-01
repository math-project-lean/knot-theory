import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC03UniqueInPhaseBox
import Mathlib.Analysis.Matrix.PosDef
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open Set Filter
open scoped ContDiff Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GC03
theorem chart_interval_unique {m : ℕ} (g : MetricCoeff m) (U : Set (Coord m))
    (hs : ∀ p ∈ U, ∀ i j, ContDiffAt ℝ ∞ (fun y => g y i j) p)
    (hn : ∀ p ∈ U, (g p).det ≠ 0)
    {a b t₀ : ℝ} (ht₀ : t₀ ∈ Ioo a b) (Y Z : ℝ → Coord m × Coord m)
    (h0 : Y t₀ = Z t₀) (hU : ∀ t ∈ Ioo a b, (Y t).1 ∈ U)
    (hY : ∀ t ∈ Ioo a b, HasDerivAt Y (spray g (Y t)) t)
    (hZ : ∀ t ∈ Ioo a b, HasDerivAt Z (spray g (Z t)) t) :
    EqOn Y Z (Ioo a b) := by
  let I := Ioo a b
  let A : Set I := {s | Y s.val = Z s.val}
  have cY : ContinuousOn Y I := fun t ht => (hY t ht).continuousAt.continuousWithinAt
  have cZ : ContinuousOn Z I := fun t ht => (hZ t ht).continuousAt.continuousWithinAt
  have hcl : IsClosed A := isClosed_eq (continuousOn_iff_continuous_restrict.mp cY)
    (continuousOn_iff_continuous_restrict.mp cZ)
  have hop : IsOpen A := by
    apply isOpen_iff_mem_nhds.mpr
    intro t ht
    have hI : I ∈ 𝓝 t.val := isOpen_Ioo.mem_nhds t.property
    have h := geodesic_germ_unique g t.val Y Z ht (hs _ (hU _ t.property))
      (hn _ (hU _ t.property)) (Filter.mem_of_superset hI fun y hy => hY y hy) (Filter.mem_of_superset hI fun y hy => hZ y hy)
    exact continuous_subtype_val.continuousAt.preimage_mem_nhds h
  letI : PreconnectedSpace I := Subtype.preconnectedSpace isPreconnected_Ioo
  have eq := (show IsClopen A from ⟨hcl,hop⟩).eq_univ ⟨⟨t₀,ht₀⟩,h0⟩
  intro t ht
  have : (⟨t,ht⟩ : I) ∈ A := eq.symm ▸ mem_univ _
  exact this
#check Matrix.PosDef.det_pos
#print axioms chart_interval_unique
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC03
