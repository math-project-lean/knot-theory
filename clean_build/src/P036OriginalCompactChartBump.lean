import P036OriginalLocalSmoothingCore

/-! A produced smooth cutoff equal to one on an arbitrary compact full
native chart set, with compact support strictly inside the same domain. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
open Set Function
open scoped Topology ContDiff
namespace KnotHolonomy.P036OriginalCompactChartBump
open KnotHolonomy.ContractRevision20261117.SourceForward0306

structure CompactSmoothCutoff (C U : Set (NativeE 4)) where
  val : NativeE 4 → ℝ
  smooth : ContDiff ℝ ∞ val
  compact : HasCompactSupport val
  support_subset : tsupport val ⊆ U
  one : ∀ x ∈ C, val x = 1

theorem exists_compactSmoothCutoff (C U : Set (NativeE 4))
    (hC : IsCompact C) (hU : IsOpen U) (hCU : C ⊆ U) :
    Nonempty (CompactSmoothCutoff C U) := by
  obtain ⟨W,hW,hCW,hWU⟩ := normal_exists_closure_subset hC.isClosed hU hCU
  obtain ⟨K,hK,hCK⟩ := exists_compact_superset hC
  let O := W ∩ interior K
  have hO : IsOpen O := hW.inter isOpen_interior
  have hCO : C ⊆ O := fun x hx => ⟨hCW hx,hCK hx⟩
  have hclU : closure O ⊆ U := (closure_mono inter_subset_left).trans hWU
  have hclK : closure O ⊆ K :=
    (closure_mono inter_subset_right).trans (closure_minimal interior_subset hK.isClosed)
  obtain ⟨f,hf,_hrange,hsupport,hone⟩ :=
    exists_contDiff_support_eq_eq_one_iff (n := ⊤) hO hC.isClosed hCO
  have hts : tsupport f = closure O := by
    change closure (Function.support f) = closure O
    rw [hsupport]
  refine ⟨⟨f,hf,?_,?_,fun x hx => (hone x).mp hx⟩⟩
  · change IsCompact (tsupport f)
    rw [hts]
    exact hK.of_isClosed_subset isClosed_closure hclK
  · exact hts ▸ hclU

def compactSmoothCutoff (C U : Set (NativeE 4))
    (hC : IsCompact C) (hU : IsOpen U) (hCU : C ⊆ U) :
    CompactSmoothCutoff C U :=
  Classical.choice (exists_compactSmoothCutoff C U hC hU hCU)

#print axioms exists_compactSmoothCutoff
end KnotHolonomy.P036OriginalCompactChartBump
