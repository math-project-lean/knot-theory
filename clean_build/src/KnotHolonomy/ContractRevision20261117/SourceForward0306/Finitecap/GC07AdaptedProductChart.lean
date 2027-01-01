import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC07ProductCoordinateSplit
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC07OrdinaryManifoldChart
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open Set Filter Bundle Manifold
open scoped ContDiff Manifold Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GC07
open GC02 GC03
variable {m : ℕ} {E H M B : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [TopologicalSpace M] [ChartedSpace H M]
  [TopologicalSpace B] [ChartedSpace (Coord m) B] [IsManifold 𝓘(ℝ,Coord m) ∞ B]
local notation "J" => 𝓘(ℝ,Coord m)
local notation "Jp" => ModelWithCorners.prod (𝓘(ℝ,Coord m)) 𝓘(ℝ,ℝ)
def signedAdaptedChart (C : SignedProductCollarData (M:=M) (B:=B) I J) (b : B) :
    OrdinaryChart (M:=M) I (m+1) := by
  letI : ChartedSpace (Coord m × ℝ) (Coord m × ℝ) := chartedSpaceSelf _
  let a := chartAt (Coord m) b
  let P := a.prod (OpenPartialHomeomorph.refl ℝ)
  let L := (coordinateSplit m).symm
  let e := (C.toProduct.trans P).trans L.toHomeomorph.toOpenPartialHomeomorph
  have psm : ContMDiffOn Jp 𝓘(ℝ,Coord m × ℝ) ∞ P P.source := by
    intro z hz
    have h := ((contMDiffOn_chart (I:=J) (n:=∞) (x:=b)).contMDiffAt
      (a.open_source.mem_nhds hz.1)).prodMap (contMDiffAt_id (I:=𝓘(ℝ,ℝ)) (x:=z.2) (n:=∞))
    nth_rw 2 [← modelWithCornersSelf_prod] at h
    rw [chartedSpaceSelf_prod] at h
    apply ContMDiffAt.contMDiffWithinAt; exact h
  have psi : ContMDiffOn 𝓘(ℝ,Coord m × ℝ) Jp ∞ P.symm P.target := by
    intro z hz
    have h := ((contMDiffOn_chart_symm (I:=J) (n:=∞) (x:=b)).contMDiffAt
      (a.open_target.mem_nhds hz.1)).prodMap (contMDiffAt_id (I:=𝓘(ℝ,ℝ)) (x:=z.2) (n:=∞))
    nth_rw 1 [← modelWithCornersSelf_prod] at h
    rw [chartedSpaceSelf_prod] at h
    apply ContMDiffAt.contMDiffWithinAt; exact h
  have H := psm.comp (C.smooth.mono inter_subset_left) inter_subset_right
  have K := C.smooth_inv.comp (psi.mono inter_subset_left) inter_subset_right
  exact ⟨e,(L.contDiff.contMDiff.comp_contMDiffOn H).mono inter_subset_left,
    K.comp L.symm.contDiff.contMDiff.contMDiffOn inter_subset_right⟩
#print axioms signedAdaptedChart
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC07
