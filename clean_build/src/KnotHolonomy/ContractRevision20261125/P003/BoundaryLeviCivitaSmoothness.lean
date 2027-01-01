import KnotHolonomy.ContractRevision20261125.P003.BoundaryLeviCivitaRegular
import KnotHolonomy.ContractRevision20261125.P003.BoundaryVectorFieldReconstruction

/-! The original Levi-Civita formula preserves local smoothness on every
open physical domain of the same boundary complement. No globally smooth
extension of a tangent field is required. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
open Set Function Filter Manifold Bundle
open scoped Topology ContDiff Manifold

namespace KnotHolonomy.ContractRevision20261125.P003.BoundaryLeviCivitaSmoothness
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.FullContracts20261013
open CovariantSobolev
open BoundaryI01Atlas BoundaryVectorFieldCoordinates BoundaryVectorFieldReconstruction
open BoundaryLeviCivitaRegular

universe u
variable {K : Representative} {d : ImmersedDisk K} {n : ℕ} {omega : ℝ}
abbrev E3 := BoundaryI01Atlas.E3

theorem leviCivita_chartVector_smoothOn (S : ASDSetup.Raw.{u} d n omega)
    (hS : S.GeometryConditions) (side : Bool)
    (a : Complement (ASDGeometry.endKnot (K := K) side))
    (Y X : VectorField (n := 3) (M := Complement (ASDGeometry.endKnot (K := K) side)))
    (V : Set (Complement (ASDGeometry.endKnot (K := K) side))) (hV : IsOpen V)
    (hX : ContMDiffOn (𝓡 3) (𝓡 3).tangent ∞ (fieldTotal _ X) V)
    (hY : ContMDiffOn (𝓡 3) (𝓡 3).tangent ∞ (fieldTotal _ Y) V) :
    ContDiffOn ℝ ∞ (chartVector a (leviCivitaFormula (boundaryMetric S hS side) Y X))
      ((regularChart _ a).target ∩ (regularChart _ a).symm ⁻¹' V) := by
  let R := ASDGeometry.endKnot (K := K) side
  let U := (regularChart R a).target ∩ (regularChart R a).symm ⁻¹' V
  have hU : IsOpen U := (regularChart R a).isOpen_inter_preimage_symm hV
  have hXC : ContDiffOn ℝ ∞ (chartVector a X) U := chartVector_contDiffOn R a X V hX
  have hYC : ContDiffOn ℝ ∞ (chartVector a Y) U := chartVector_contDiffOn R a Y V hY
  have hD : ContDiffOn ℝ ∞ (fun x => fderiv ℝ (chartVector a Y) x) U :=
    hYC.fderiv_of_isOpen hU (by simp)
  have hG : ContDiffOn ℝ ∞ (regularGamma S hS side a) U :=
    (regularGamma_smooth S hS side a).mono inter_subset_left
  have hR := (hD.clm_apply hXC).add ((hG.clm_apply hXC).clm_apply hYC)
  apply hR.congr
  intro x hx
  have hq := (regularChart R a).map_target hx.1
  have hYq := hY.contMDiffAt (hV.mem_nhds hx.2)
  have he := leviCivita_fixed_chart S hS side a ((regularChart R a).symm x) Y X hq hYq
  have hi : regularChart R a ((regularChart R a).symm x) = x :=
    (regularChart R a).right_inv hx.1
  rw [hi] at he
  rw [regularGamma_apply]
  exact he

/-- Local smoothness is preserved on the SAME open physical set. This is
the supplier required by the original ordered tensor-jet induction, whose
canonical tangent extensions are only locally smooth. -/
theorem leviCivita_contMDiffOn (S : ASDSetup.Raw.{u} d n omega)
    (hS : S.GeometryConditions) (side : Bool)
    (Y X : VectorField (n := 3) (M := Complement (ASDGeometry.endKnot (K := K) side)))
    (V : Set (Complement (ASDGeometry.endKnot (K := K) side))) (hV : IsOpen V)
    (hX : ContMDiffOn (𝓡 3) (𝓡 3).tangent ∞ (fieldTotal _ X) V)
    (hY : ContMDiffOn (𝓡 3) (𝓡 3).tangent ∞ (fieldTotal _ Y) V) :
    ContMDiffOn (𝓡 3) (𝓡 3).tangent ∞
      (fieldTotal _ (leviCivitaFormula (boundaryMetric S hS side) Y X)) V := by
  intro q hq
  let R := ASDGeometry.endKnot (K := K) side
  have hqa : q ∈ (regularChart R q).source := mem_chart_source E3 q
  have hU := (regularChart R q).isOpen_inter_preimage_symm hV
  have hi : (regularChart R q).symm (regularChart R q q) = q :=
    (regularChart R q).left_inv hqa
  have hqm : regularChart R q q ∈ (regularChart R q).symm ⁻¹' V := by
    change (regularChart R q).symm (regularChart R q q) ∈ V
    rw [hi]
    exact hq
  have hc := (leviCivita_chartVector_smoothOn S hS side q Y X V hV hX hY).contDiffAt
    (hU.mem_nhds ⟨(regularChart R q).map_source hqa,hqm⟩)
  exact (fieldTotal_contMDiffAt_of_chartVector R q q
    (leviCivitaFormula (boundaryMetric S hS side) Y X) hqa hc).contMDiffWithinAt

#print axioms leviCivita_chartVector_smoothOn
#print axioms leviCivita_contMDiffOn

end KnotHolonomy.ContractRevision20261125.P003.BoundaryLeviCivitaSmoothness
