import KnotHolonomy.ContractRevision20261125.P003.BoundaryActualCoreSmoothness
import KnotHolonomy.ContractRevision20261125.P003.BoundaryLeviCivitaOriginal

/-! Local smoothness and change of coordinates for actual tangent fields on
the original boundary complement. All chart maps are the retained charts. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Manifold Bundle
open scoped Topology ContDiff Manifold

namespace KnotHolonomy.ContractRevision20261125.P003.BoundaryVectorFieldCoordinates
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013.CovariantSobolev
open BoundaryI01Atlas BoundaryActualCoreRecovery BoundaryActualCoreSmoothness

abbrev E3 := BoundaryI01Atlas.E3

def fieldTotal (K : Representative) (X : VectorField (n := 3) (M := Complement K))
    (p : Complement K) : TangentBundle (𝓡 3) (Complement K) := ⟨p,X p⟩

theorem chartVector_eq_forward (K : Representative) (a : Complement K)
    (X : VectorField (n := 3) (M := Complement K)) (x : E3) :
    chartVector a X x = chartForward K a (fieldTotal K X ((regularChart K a).symm x)) := rfl

theorem chartVector_at (K : Representative) (a q : Complement K)
    (X : VectorField (n := 3) (M := Complement K))
    (hq : q ∈ (regularChart K a).source) :
    chartVector a X (regularChart K a q) = chartForward K a (fieldTotal K X q) := by
  rw [chartVector_eq_forward,(regularChart K a).left_inv hq]

theorem chartVector_contDiffAt (K : Representative) (a : Complement K)
    (X : VectorField (n := 3) (M := Complement K)) (x : E3)
    (hx : x ∈ (regularChart K a).target)
    (hX : ContMDiffAt (𝓡 3) (𝓡 3).tangent ∞ (fieldTotal K X)
      ((regularChart K a).symm x)) :
    ContDiffAt ℝ ∞ (chartVector a X) x := by
  have hg := (regularChartPartial K a).contMDiffOn_invFun.contMDiffAt
    ((regularChart K a).open_target.mem_nhds hx)
  have hh := hX.comp x hg
  have hproj : ContMDiff (𝓡 3).tangent (𝓡 3) ∞
      (fun z : TangentBundle (𝓡 3) (Complement K) => z.proj) :=
    Bundle.contMDiff_proj (TangentSpace (𝓡 3))
  have hp : (fun z : TangentBundle (𝓡 3) (Complement K) => z.proj) ⁻¹'
      (regularChart K a).source ∈ 𝓝 (fieldTotal K X ((regularChart K a).symm x)) :=
    ((regularChart K a).open_source.preimage hproj.continuous).mem_nhds
        ((regularChart K a).map_target hx)
  exact ((chartForward_smoothOn K a).contMDiffAt hp |>.comp x hh).contDiffAt

theorem chartVector_contDiffOn (K : Representative) (a : Complement K)
    (X : VectorField (n := 3) (M := Complement K)) (V : Set (Complement K))
    (hX : ContMDiffOn (𝓡 3) (𝓡 3).tangent ∞ (fieldTotal K X) V) :
    ContDiffOn ℝ ∞ (chartVector a X)
      ((regularChart K a).target ∩ (regularChart K a).symm ⁻¹' V) := by
  have hg : ContMDiffOn 𝓘(ℝ,E3) (𝓡 3) ∞ (regularChart K a).symm
      ((regularChart K a).target ∩ (regularChart K a).symm ⁻¹' V) :=
    (regularChartPartial K a).contMDiffOn_invFun.mono inter_subset_left
  have hh := hX.comp hg (fun _ hx => hx.2)
  have hf := (chartForward_smoothOn K a).comp hh
    (fun _ hx => (regularChart K a).map_target hx.1)
  exact hf.contDiffOn

theorem fieldTotal_reconstruct (K : Representative) (a q : Complement K)
    (X : VectorField (n := 3) (M := Complement K))
    (hq : q ∈ (regularChart K a).source) :
    tangentMap 𝓘(ℝ,E3) (𝓡 3) (regularChart K a).symm
      (⟨regularChart K a q,
        (NormedSpace.fromTangentSpace (𝕜 := ℝ) (regularChart K a q)).symm
          (chartVector a X (regularChart K a q))⟩ : TangentBundle 𝓘(ℝ,E3) E3) =
      fieldTotal K X q := by
  rw [chartVector_at K a q X hq]
  simpa only [chartForward,fieldTotal,ContinuousLinearEquiv.symm_apply_apply,tangentMap] using
    nativeChart_tangent_inverse_at K a q hq (X q)

#print axioms chartVector_contDiffAt
#print axioms chartVector_contDiffOn
#print axioms fieldTotal_reconstruct

end KnotHolonomy.ContractRevision20261125.P003.BoundaryVectorFieldCoordinates
