import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC07AdaptedProductChart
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
theorem adapted_inverse_derivative (C : SignedProductCollarData (M:=M) (B:=B) I J) (b : B)
    (x v : V) (hx : x ∈ (signedAdaptedChart I C b).chart.target) :
    let a := chartAt (Coord m) b
    let Z : B × ℝ := (a.symm (tailCoords x),x 0)
    mfderiv 𝓘(ℝ,V) I (signedAdaptedChart I C b).chart.symm x v =
      mfderiv Jp I C.toProduct.symm Z
        (mfderiv J J a.symm (tailCoords x) (tailCoords v),v 0) := by
  intro a Z
  letI : ChartedSpace (Coord m × ℝ) (Coord m × ℝ) := chartedSpaceSelf _
  let L := coordinateSplit m
  let P := Prod.map (a.symm : Coord m → B) (id : ℝ → ℝ)
  have zt : Z ∈ C.toProduct.target := hx.2.2
  have xt : tailCoords x ∈ a.target := hx.2.1.1
  have md := ((contMDiffOn_chart_symm (I:=J) (n:=∞) (x:=b)).contMDiffAt (a.open_target.mem_nhds xt)).mdifferentiableAt (by simp)
  have dP := md.prodMap (mdifferentiableAt_id (I:=𝓘(ℝ,ℝ)) (x:=x 0))
  nth_rw 1 [← modelWithCornersSelf_prod] at dP
  rw [chartedSpaceSelf_prod] at dP
  have dC : MDifferentiableAt Jp I C.toProduct.symm Z := (C.smooth_inv.contMDiffAt (C.toProduct.open_target.mem_nhds zt)).mdifferentiableAt (by simp)
  have dL := (L.contDiff (n:=∞)).contMDiff.mdifferentiable (by simp) x
  change mfderiv 𝓘(ℝ,V) I (C.toProduct.symm ∘ (P ∘ L)) x v = _
  rw [mfderiv_comp x dC (dP.comp x dL),mfderiv_comp x dP dL]
  change (mfderiv Jp I C.toProduct.symm Z) (mfderiv 𝓘(ℝ,Coord m × ℝ) Jp P (L x)
    ((mfderiv 𝓘(ℝ,V) 𝓘(ℝ,Coord m × ℝ) L x) v)) = _
  have lin : (mfderiv 𝓘(ℝ,V) 𝓘(ℝ,Coord m × ℝ) L x : V →L[ℝ] Coord m × ℝ) = L.toContinuousLinearMap := calc
    _ = fderiv ℝ L x := mfderiv_eq_fderiv
    _ = _ := L.toContinuousLinearMap.fderiv
  have linv := congrArg (fun P : V →L[ℝ] Coord m × ℝ => P v) lin
  change (mfderiv 𝓘(ℝ,V) 𝓘(ℝ,Coord m × ℝ) L x) v = L v at linv
  rw [linv]
  have pp : mfderiv Jp Jp P (tailCoords x,x 0) = _ :=
    mfderiv_prodMap md (mdifferentiableAt_id (I:=𝓘(ℝ,ℝ)) (x:=x 0))
  nth_rw 1 [← modelWithCornersSelf_prod] at pp
  rw [chartedSpaceSelf_prod,mfderiv_id] at pp
  change (mfderiv Jp I C.toProduct.symm Z) (mfderiv 𝓘(ℝ,Coord m × ℝ) Jp P (tailCoords x,x 0) (L v)) = _
  have point := congrArg (fun T : (Coord m × ℝ) →L[ℝ] (Coord m × ℝ) => T (L v)) pp
  exact congrArg (fun w : Coord m × ℝ => mfderiv Jp I C.toProduct.symm Z w) point
#print axioms adapted_inverse_derivative
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC07
