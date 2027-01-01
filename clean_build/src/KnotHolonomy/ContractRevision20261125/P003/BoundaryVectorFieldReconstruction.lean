import KnotHolonomy.ContractRevision20261125.P003.BoundaryVectorFieldCoordinates

/-! Local smoothness of an actual tangent field follows from its coefficients
in any retained regular chart, by the actual inverse tangent map. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
open Set Function Filter Manifold Bundle
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261125.P003.BoundaryVectorFieldReconstruction
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013.CovariantSobolev
open BoundaryI01Atlas BoundaryVectorFieldCoordinates
abbrev E3 := BoundaryI01Atlas.E3

theorem fieldTotal_contMDiffAt_of_chartVector (K : Representative) (a q : Complement K)
    (X : VectorField (n := 3) (M := Complement K))
    (hq : q ∈ (regularChart K a).source)
    (hX : ContDiffAt ℝ ∞ (chartVector a X) (regularChart K a q)) :
    ContMDiffAt (𝓡 3) (𝓡 3).tangent ∞ (fieldTotal K X) q := by
  let W : E3 → TangentBundle 𝓘(ℝ,E3) E3 := fun x =>
    ⟨x,(NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm (chartVector a X x)⟩
  have hW : ContMDiffAt 𝓘(ℝ,E3) 𝓘(ℝ,E3).tangent ∞ W (regularChart K a q) := by
    apply contMDiffAt_vectorSpace_iff_contDiffAt.mpr
    exact hX
  have hc := (regularChartPartial K a).contMDiffOn.contMDiffAt
    ((regularChart K a).open_source.mem_nhds hq)
  have hh := hW.comp q hc
  have ht := (regularChartPartial K a).contMDiffOn_invFun.contMDiffOn_tangentMapWithin
    (m := ∞) (by simp) (regularChart K a).open_target.uniqueMDiffOn
  have hproj : ContMDiff 𝓘(ℝ,E3).tangent 𝓘(ℝ,E3) ∞
      (fun z : TangentBundle 𝓘(ℝ,E3) E3 => z.proj) :=
    Bundle.contMDiff_proj (TangentSpace 𝓘(ℝ,E3))
  have hp : (fun z : TangentBundle 𝓘(ℝ,E3) E3 => z.proj) ⁻¹'
      (regularChart K a).target ∈ 𝓝 (W (regularChart K a q)) :=
    ((regularChart K a).open_target.preimage
      hproj.continuous).mem_nhds
        ((regularChart K a).map_source hq)
  have h := (ht.contMDiffAt hp).comp q hh
  apply h.congr_of_eventuallyEq
  filter_upwards [(regularChart K a).open_source.mem_nhds hq] with r hr
  have hr' := (regularChart K a).map_source hr
  have he := (fieldTotal_reconstruct K a r X hr).symm
  simp only [W,regularChartPartial,Function.comp_apply,tangentMapWithin,tangentMap,
    mfderivWithin_of_isOpen (regularChart K a).open_target hr']
  convert he using 1 <;> rfl

#print axioms fieldTotal_contMDiffAt_of_chartVector
end KnotHolonomy.ContractRevision20261125.P003.BoundaryVectorFieldReconstruction
