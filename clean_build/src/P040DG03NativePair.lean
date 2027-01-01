-- Exact retained DG03NativeGlobalPunctureIso proof, compiled under the P040 module name.
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.DG02
noncomputable section
set_option autoImplicit false
open Set Filter Bundle Manifold CategoryTheory
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.DG03
open GC02 GC03 GC04 GC05 GC07 DG02
universe u
variable {m : ℕ} {E H Y : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace Y] [ChartedSpace H Y]
    [IsManifold I ∞ Y] [FiniteDimensional ℝ E] [CompactSpace Y] [T2Space Y]
    {G : FibreTensor (M:=Y) I} {F M collar : Set Y} {height : Y → ℝ}
    {Z : GC07Data I m G F M collar height} (D : DG02Data Z)
variable (sm : ChartSmoothTensorOn I G univ) (sym : ∀ q u v, G q u v = G q v u) (pos : ∀ q v, v ≠ 0 → 0 < G q v v)
include sm sym pos in
theorem global_zero_iff (q : D.W) : (D.pair q).val.snd = 0 ↔ q.val.val.2 = q.val.val.1 := by
  obtain ⟨i,hh⟩ := mem_iUnion.mp q.val.property
  obtain ⟨_,hm⟩ := mem_iUnion.mp hh
  obtain ⟨e,D',B,src,law⟩ := everyBall_log_domain Z sm sym pos i
  let b := q.val.val
  let w := (e.chart b.1,e.chart b.2)
  have h := law q.val hm.1 hm.2
  have hw : w ∈ B.chart.target := h.1
  have hz := zero_iff_diagonal B (Subset.rfl) (B.chart.map_target hw)
  rw [B.chart.right_inv hw] at hz
  have hd := inverseChart_deriv_inj e (e.chart.map_source (src hm.1))
  rw [D.native_log]
  change chosenWindowLog Z q.val = 0 ↔ _
  rw [h.2]
  constructor
  · intro he
    have v := hd (he.trans (map_zero _).symm)
    exact e.chart.injOn (src hm.2) (src hm.1) (hz.mp v)
  · intro he
    have v := hz.mpr (congrArg e.chart he)
    change mfderiv _ _ e.chart.symm _ (B.chart.symm w).2 = _
    exact (congrArg (mfderiv 𝓘(ℝ,Coord m) I e.chart.symm (e.chart b.1)) v).trans (map_zero _)
include sm sym pos in
def globalPunctureIso :
    TopPair.ofSubset (X:=TopCat.of D.W) {q | q.val.val.2 ≠ q.val.val.1} ≅
    TopPair.ofSubset (X:=TopCat.of D.V) {v | v.val.snd ≠ 0} :=
  TopPair.ofSubsetIso D.pair (fun q => not_congr (global_zero_iff D sm sym pos q).symm)
theorem support_radial (q : D.W) (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) (C : Set Y) :
    let z := (D.pair q).val
    let v : D.V := ⟨fiberScale (t,z),D.star z (D.pair q).property t ht⟩
    (D.exp v.val).1 ∉ C ↔ q.val.val.1 ∉ C := by
  intro z v
  have eq := congrArg (fun a : TangentBundle I Y => a.proj) (D.native_log (D.pair.symm v))
  rw [D.pair.apply_symm_apply] at eq
  have eq' := congrArg (fun a : TangentBundle I Y => a.proj) (D.native_log q)
  rw [D.exp_eq v]
  change (D.pair.symm v).val.val.1 ∉ C ↔ _
  have h : (D.pair.symm v).val.val.1 = q.val.val.1 := eq.symm.trans eq'
  rw [h]
#print axioms globalPunctureIso
#print axioms support_radial
end KnotHolonomy.ContractRevision20261117.SourceForward0306.DG03
