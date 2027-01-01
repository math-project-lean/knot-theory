import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC07AdaptedInverseDerivative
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
local notation "V" => Coord (m+1)
def adaptedBaseForm (hB : FibreTensor (M:=B) J) (b : B) (x : Coord m) : Coord m →L[ℝ] Coord m →L[ℝ] ℝ :=
  let a := chartAt (Coord m) b
  let L := mfderiv J J a.symm x
  (L.precomp ℝ).comp ((hB (a.symm x)).comp L)
variable [FiniteDimensional ℝ E] [IsManifold I ∞ M] [CompactSpace B] [T2Space B]
theorem adapted_native_product (C : SignedProductCollarData (M:=M) (B:=B) I J) (b : B)
    (G : FibreTensor (M:=M) I) (hB : FibreTensor (M:=B) J)
    (prod : ∀ p ∈ C.toProduct.source, G p = genericSignedCollarProductPullback I J C.toProduct hB p)
    (x : V) (hx : x ∈ (signedAdaptedChart I C b).chart.target) :
    nativeChartMatrix I G (signedAdaptedChart I C b).chart x = productCoefficients (adaptedBaseForm hB b) x := by
  let a := chartAt (Coord m) b
  let Z : B × ℝ := (a.symm (tailCoords x),x 0)
  let P := fun (i : Fin (m+1)) => (mfderiv J J a.symm (tailCoords x) (tailCoords (axisVector i)),axisVector i 0)
  have ht : Z ∈ C.toProduct.target := hx.2.2
  ext i j
  unfold nativeChartMatrix
  rw [adapted_inverse_derivative I C b x (axisVector i) hx,
    adapted_inverse_derivative I C b x (axisVector j) hx]
  change G (C.toProduct.symm Z) (mfderiv Jp I C.toProduct.symm Z (P i))
    (mfderiv Jp I C.toProduct.symm Z (P j)) = _
  rw [prod _ (C.toProduct.map_target ht),genericSignedCollarProductPullback_apply,
    collar_inverse_frame I J C Z ht (P i),collar_inverse_frame I J C Z ht (P j),
    C.toProduct.right_inv ht]
  rfl
#print axioms adapted_native_product
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC07
